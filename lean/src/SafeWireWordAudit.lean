import SafeWireGeometryCompute
import SafeWireWordData
import RefActionWord
import RootRepresentatives
import RefWireCore
namespace HyperbolicBugma.GlobalTransport
open HyperbolicBugma.Physical HyperbolicBugma.LocalGeometry HyperbolicBugma.GlobalGeometry HyperbolicBugma.Periodic
open HyperbolicBugma.GlobalTransport.Thin
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

def checkOneWireWord (A : Atlas) (P : Array Nat) (c : SafeWireWord) : Bool :=
  match ownerGroup c.src with
  | none=>false
  | some gi=>refWordRun A gi P[c.src]! c.dirs == some P[c.dst]!

def matchWireWord (w : RefWire) (c : SafeWireWord) : Bool :=
  c.src==2*w.src && c.dst==2*w.dst && decide (c.dirs.length≤2*w.weight)

def safeWireWordCheck : Bool :=
  match buildThin refAtlas with
  | none=>false
  | some T=>safeWireWords.all (checkOneWireWord refAtlas T.ports) &&
    refWires.all (fun w=>safeWireWords.any (matchWireWord w))

theorem refWordRun_compute (A : Atlas) (gi u : Nat) (ds : List Nat) :
    refWordRun A gi u ds=geometryWordRun A gi u ds := by
  induction ds generalizing u with
  | nil=>rfl
  | cons d ds ih=>
    have he : refSafeStep A gi u d=geometrySafeStep A gi u d:=rfl
    simp only [refWordRun,geometryWordRun,he]
    cases h : geometrySafeStep A gi u d <;> simp [h,ih,Option.bind]

theorem checkOneWord_compute (A : Atlas) (P : Array Nat) (c : SafeWireWord) :
    checkOneWireWord A P c=geometryWordCheck A P c := by
  unfold checkOneWireWord geometryWordCheck
  cases he : ownerGroup c.src <;> simp only [he,refWordRun_compute]

theorem safeWireWord_of_geometry (h : safeWireGeometryCheck=true)
    (hcov : refWires.all (fun w=>safeWireWords.any (matchWireWord w))=true) :
    safeWireWordCheck=true := by
  unfold safeWireWordCheck safeWireGeometryCheck at *
  change (match buildThin refAtlas with
    | none=>false
    | some T=>safeWireWords.all (geometryWordCheck refAtlas T.ports))=true at h
  cases he : buildThin refAtlas with
  | none=>simp [he] at h
  | some T=>
    simp only [he,Bool.and_eq_true]
    constructor
    · have H : safeWireWords.all (geometryWordCheck refAtlas T.ports)=true:=by simpa only [he] using h
      apply List.all_eq_true.mpr
      intro c hc
      rw [checkOneWord_compute]
      exact List.all_eq_true.mp H c hc
    · exact hcov

theorem safeWireWord_extract {T : Network} (hT : periodicReference=some T)
    (hc : safeWireWordCheck=true) {w : RefWire} (hw : w∈refWires)
    {kind : WindowKind} {l k : Nat}
    (hs : w.src=8*l+k) (hclass : classOK kind l k 0=true) :
    ∃ m,m≤2*w.weight ∧ RefActionPath kind T.ports[2*w.src]! T.ports[2*w.dst]! m := by
  have ht:=hT
  unfold periodicReference at ht
  rw [buildNetwork_thin] at ht
  change (buildThin refAtlas).map thick=some T at ht
  cases he : buildThin refAtlas with
  | none=>simp [he] at ht
  | some U=>
    have hTU : T=thick U := by simpa [he] using ht.symm
    subst T
    unfold safeWireWordCheck at hc
    rw [he] at hc
    simp only [Bool.and_eq_true] at hc
    obtain ⟨c,hm,hh⟩:=List.any_eq_true.mp (List.all_eq_true.mp hc.2 w hw)
    unfold matchWireWord at hh
    simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at hh
    obtain ⟨⟨hsrc,hdst⟩,hlen⟩:=hh
    obtain ⟨gi,hgi,hmem⟩:=classOK_extract hclass
    have he' : ownerGroup c.src=some gi := by rw [hsrc,hs];simpa using hgi
    have H:=List.all_eq_true.mp hc.1 c hm
    unfold checkOneWireWord at H
    rw [he'] at H
    have hrun : refWordRun refAtlas gi U.ports[c.src]! c.dirs=some U.ports[c.dst]!:=beq_iff_eq.mp H
    have hp:=refWordRun_sound hmem hrun
    rw [hsrc,hdst] at hp
    exact ⟨c.dirs.length,hlen,hp⟩
end HyperbolicBugma.GlobalTransport

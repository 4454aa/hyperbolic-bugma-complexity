import WireProjection
import NetworkPortIndex
namespace HyperbolicBugma.GlobalTransport
open HyperbolicBugma.Physical HyperbolicBugma.LocalGeometry HyperbolicBugma.GlobalGeometry HyperbolicBugma.Periodic
open HyperbolicBugma.FastDistances HyperbolicBugma.Segments HyperbolicBugma.RecursivePhysical
open HyperbolicBugma.LockCheck
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

theorem imagePort_regular {kind : WindowKind} {n l k : Nat} (hk : k<8) :
    imagePort kind n (8*l+k)=8*(kind.layerImage n l)+k := by
  simp [imagePort,show (8*l+k)/8=l by omega,show (8*l+k)%8=k by omega]

theorem relaxed_port_project {n : Nat} {T U : Network}
    (hT : periodicReference=some T) (hU : buildPeriodic n=some U)
    (hcheck : checkReference T=true) (hsingle : singleReferenceChecked=true)
    (hn : 3≤n) {l k r l' k' r' d : Nat}
    (hl : l<n) (hk : k<8) (hr : r<2) (hl' : l'<n) (hk' : k'<8) (hr' : r'<2)
    (w : FastDistances.Walk (next U (2*(8*l+k)+r)) (special U) U.ports[2*(8*l'+k')+r']! d)
    (get : Nat→Seed) :
    ∃ m,WPath (@RecursivePhysical.Edge n) ⟨8*l+k,stockLabels n get⟩ ⟨8*l'+k',stockLabels n get⟩ m ∧ m≤3*d := by
  let rep:=rootRep n l k
  have hgeom:=rootRep_geometry hn hl (k:=k)
  have hrep : rep.layer<4:=hgeom.1
  have hroot : 2*(8*rep.layer+k)+r<64:=by omega
  obtain ⟨a,ha,hallow,himage,hwalk⟩:=(all_walks_to_port hT hU hcheck hsingle hn hl hk hr hl' hk' hr').mp w
  have hsize:=periodic_ports_size (buildPeriodic_reference hT)
  have hdst : 2*(8*a+k')+r'<T.ports.size := by rw [hsize];omega
  obtain ⟨c,hle,htrip⟩:=reference_port_reachable hcheck hroot hdst hwalk
  have hs : (2*(8*rep.layer+k)+r)/2=8*rep.layer+k:=by omega
  have ht : (2*(8*a+k')+r')/2=8*a+k':=by omega
  have hsrcImg : imagePort rep.kind n (8*rep.layer+k)=8*l+k := by
    rw [imagePort_regular hk,hgeom.2.2.2]
  have hdstImg : imagePort rep.kind n (8*a+k')=8*l'+k' := by
    rw [imagePort_regular hk',himage]
  by_cases he:8*rep.layer+k=8*a+k'
  · have hp:8*l+k=8*l'+k':=hsrcImg.symm.trans ((congrArg (imagePort rep.kind n) he).trans hdstImg)
    rw [hp];exact ⟨0,WPath.nil _,by omega⟩
  · let t : Trip:=⟨2*(8*rep.layer+k)+r,some (2*(8*a+k')+r'),c⟩
    have hne:t.src/2≠(2*(8*a+k')+r')/2:=by change (2*(8*rep.layer+k)+r)/2≠_;rwa [hs,ht]
    obtain ⟨v,hm,hvs,hvd,hvc⟩:=trip_refWire htrip rfl hne
    change v.src=(2*(8*rep.layer+k)+r)/2 at hvs
    rw [hs] at hvs
    rw [ht] at hvd
    have hsa:rep.kind.allowedLayer (v.src/8) := by
      rw [hvs,show (8*rep.layer+k)/8=rep.layer by omega]
      exact hgeom.2.2.1
    have hda:rep.kind.allowedLayer (v.dst/8) := by
      rw [hvd,show (8*a+k')/8=a by omega];exact hallow
    have hedge:=mapped_refWire_edge (get:=get) hn hgeom.2.1 hm hsa hda
    rw [hvs,hvd,hsrcImg,hdstImg] at hedge
    change v.weight≤3*c at hvc
    exact ⟨v.weight,by simpa using WPath.cons hedge (WPath.nil _),by omega⟩

theorem reference_win_reachable {T : Network} (hcheck : checkReference T=true) {r d : Nat}
    (hr : r<64) (w : FastDistances.Walk (next T r) (special T) (win T) d) :
    ∃ c,c≤d ∧ (⟨r,none,c⟩:Trip)∈expected := by
  obtain ⟨i,hi,hck,hs,hw⟩:=root_window_group (root_window_test hcheck hr).1
  have hroot:=checked_present_root hck
  obtain ⟨a,ha⟩:=Option.isSome_iff_exists.mp hroot
  have hcc := hck
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at hcc
  rw [hcc.1] at ha
  have ha0:a=⟨0,special T⟩ := (Option.some.inj ha).symm
  subst a
  obtain ⟨b,hb,hbound⟩:=FastDistances.walk_bound hck w hcc.1
  exact ⟨b.cost,by simpa using hbound,(reference_expected hcheck hr _).mp
    (result_win_iff.mpr ⟨b,hb,rfl⟩) |>.1⟩

theorem relaxed_win_port {n : Nat} {T U : Network}
    (hT : periodicReference=some T) (hU : buildPeriodic n=some U)
    (hcheck : checkReference T=true) (hsingle : singleReferenceChecked=true)
    (hn : 3≤n) {l k r d : Nat}
    (hl : l<n) (hk : k<8) (hr : r<2)
    (w : FastDistances.Walk (next U (2*(8*l+k)+r)) (special U) (win U) d) :
    l=0 ∧ k=5 ∧ 10≤3*d := by
  let rep:=rootRep n l k
  have hgeom:=rootRep_geometry hn hl (k:=k)
  have hroot : 2*(8*rep.layer+k)+r<64:=by have h:=hgeom.1;change rep.layer<4 at h;omega
  have hw:=(all_walks_to_win hT hU hcheck hsingle hn hl hk hr).mp w
  obtain ⟨c,hc,htrip⟩:=reference_win_reachable hcheck hroot hw
  have hh:=trip_win_source htrip rfl
  change (2*(8*rep.layer+k)+r)/2=5 ∧ 10≤3*c at hh
  have hL : rep.layer=0:=by omega
  have hK : k=5:=by omega
  have hl0 : l=0 := by
    have hallow:=hgeom.2.2.1
    have himage:=hgeom.2.2.2
    change rep.kind.allowedLayer rep.layer at hallow
    change rep.kind.layerImage n rep.layer=l at himage
    rw [hL] at hallow himage
    cases hkind:rep.kind <;> simp [hkind,WindowKind.allowedLayer,WindowKind.layerImage] at hallow himage <;> omega
  exact ⟨hl0,hK,by omega⟩

end HyperbolicBugma.GlobalTransport

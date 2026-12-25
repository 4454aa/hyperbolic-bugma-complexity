import FramePorts
import FullGeometry

/-! Canonical port normalisation is independent of the frame search path.
The theorem allows any injective string encoding of exact centres (in the
JavaScript level file this is the comma-separated six signed integers). -/
namespace HyperbolicBugma.CanonicalFrame
open HyperbolicBugma.CoefficientBound
open HyperbolicBugma.Physical HyperbolicBugma.LocalGeometry
open HyperbolicBugma.Periodic HyperbolicBugma.SweepBound HyperbolicBugma.GramInverse
open HyperbolicBugma.FrameUniqueness HyperbolicBugma.FramePorts
open HyperbolicBugma.RoomTransport HyperbolicBugma.RoomSweep

def decimalKey (v : Vec) : String := String.intercalate ","
  [toString v.k.a,toString v.k.b,toString v.x.a,toString v.x.b,toString v.y.a,toString v.y.b]

def portKey (key : Vec→String) (F : Frame) (i : Fin 4) : String :=
  key (nextFrame F i.val).c0

def minPort (f : Fin 4→String) (a b : Fin 4) : Fin 4 :=
  if f a≤f b then a else b

theorem min_left (f : Fin 4→String) (a b : Fin 4) :
    f (minPort f a b)≤f a := by
  unfold minPort
  split
  · exact String.le_refl _
  · rename_i h
    rcases String.le_total (f a) (f b) with h'|h'
    · contradiction
    · exact h'

theorem min_right (f : Fin 4→String) (a b : Fin 4) :
    f (minPort f a b)≤f b := by
  unfold minPort
  split
  · assumption
  · exact String.le_refl _

def canonicalPort (key : Vec→String) (F : Frame) : Fin 4 :=
  let f := portKey key F
  minPort f (minPort f 0 1) (minPort f 2 3)

theorem port_cases : ∀ i : Fin 4, i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by decide

theorem canonical_min (key : Vec→String) (F : Frame) (i : Fin 4) :
    portKey key F (canonicalPort key F)≤portKey key F i := by
  let f := portKey key F
  change f (minPort f (minPort f 0 1) (minPort f 2 3))≤f i
  rcases port_cases i with h|h|h|h <;> subst i
  · exact String.le_trans (min_left f _ _) (min_left f _ _)
  · exact String.le_trans (min_left f _ _) (min_right f _ _)
  · exact String.le_trans (min_right f _ _) (min_left f _ _)
  · exact String.le_trans (min_right f _ _) (min_right f _ _)

theorem neighbor_template_injective : ∀ i j : Fin 4,
    moveVec i.val unitK=moveVec j.val unitK → i=j := by native_decide

theorem neighbor_injective (F : Frame) (hg : gramValid F=true) (i j : Fin 4)
    (h : (nextFrame F i.val).c0=(nextFrame F j.val).c0) : i=j := by
  have H := congrArg (inverseShift F) h
  change inverseShift F (shift F (moveVec i.val unitK))=inverseShift F (shift F (moveVec j.val unitK)) at H
  rw [inverseShift_shift_general F _ hg,inverseShift_shift_general F _ hg] at H
  exact neighbor_template_injective i j H

def unshiftPort (i j : Fin 4) : Fin 4 :=
  ⟨(i.val+4-j.val)%4,Nat.mod_lt _ (by decide)⟩

theorem unshift_right : ∀ i j : Fin 4, shiftPort (unshiftPort i j) j=i := by decide
theorem unshift_left : ∀ i j : Fin 4, unshiftPort (shiftPort i j) j=i := by decide

theorem canonical_rotate (key : Vec→String) (key_inj : ∀ {u v : Vec}, key u=key v → u=v)
    (F : Frame) (hf : gramValid F=true) (j : Fin 4) :
    shiftPort (canonicalPort key (compose F (rotationFrame j))) j=canonicalPort key F := by
  let G := compose F (rotationFrame j)
  let a := canonicalPort key F
  let b := canonicalPort key G
  let i := unshiftPort a j
  have hkey (d : Fin 4) : portKey key G d = portKey key F (shiftPort d j) := by
    unfold portKey G
    rw [neighboring_ports_rotate F j d]
  have h1 := canonical_min key F (shiftPort b j)
  have h2 := canonical_min key G i
  change portKey key G b≤portKey key G i at h2
  rw [hkey b,hkey i] at h2
  have hsi : shiftPort i j=a := unshift_right a j
  rw [hsi] at h2
  have h3 := String.le_antisymm h2 h1
  exact neighbor_injective F hf _ _ (key_inj h3)

theorem rotation_product : ∀ i j : Fin 4,
    compose (rotationFrame i) (rotationFrame j)=rotationFrame (shiftPort j i) := by native_decide
theorem rotation_det : ∀ i : Fin 4, det (rotationFrame i)=Phi.one := by decide
theorem rotation_gram : ∀ i : Fin 4, gramValid (rotationFrame i)=true := by decide
theorem rotation_center : ∀ i : Fin 4, (rotationFrame i).c0=unitK := by decide

def canonicalNormalize (key : Vec→String) (F : Frame) : Frame :=
  compose F (rotationFrame (canonicalPort key F))

theorem normalized_center (key : Vec→String) (F : Frame) :
    (canonicalNormalize key F).c0=F.c0 := by
  unfold canonicalNormalize compose
  rw [rotation_center]
  change shift F unitFrame.c0=F.c0
  have H := congrArg Frame.c0 (compose_unit_right F)
  exact H

theorem normalized_gram (key : Vec→String) (F : Frame) (hg : gramValid F=true) :
    gramValid (canonicalNormalize key F)=true := gram_compose F _ hg (rotation_gram _)

theorem normalized_det (key : Vec→String) (F : Frame) (hd : det F=Phi.one) :
    det (canonicalNormalize key F)=Phi.one := by
  unfold canonicalNormalize
  rw [det_mul,hd,rotation_det]
  decide

theorem normalized_unique (key : Vec→String) (key_inj : ∀ {u v : Vec}, key u=key v → u=v)
    (F G : Frame) (hf : gramValid F=true) (hg : gramValid G=true) (hc : F.c0=G.c0)
    (hfd : det F=Phi.one) (hgd : det G=Phi.one) :
    canonicalNormalize key F=canonicalNormalize key G := by
  obtain ⟨j,hj⟩ := same_center_rotation F G hf hg hc hfd hgd
  rw [hj]
  unfold canonicalNormalize
  rw [compose_assoc,rotation_product,canonical_rotate key key_inj F hf]

def canonicalResolve (key : Vec→String) (target : Vec) : Option Frame :=
  (resolveFrame target).map (canonicalNormalize key)

theorem canonical_resolve_correct (key : Vec→String)
    (key_inj : ∀ {u v : Vec}, key u=key v → u=v)
    (ds : List (Fin 4)) :
    canonicalResolve key (follow origin ds).c0=some (canonicalNormalize key (follow origin ds)) := by
  have H := resolved_word_frame ds
  obtain ⟨hg,hd⟩ := follow_frame_valid origin ds origin_gram origin_det
  unfold canonicalResolve
  cases he : resolveFrame (follow origin ds).c0 with
  | none => simp [he] at H
  | some F =>
    obtain ⟨ht,hgf,hdf⟩ := HyperbolicBugma.AddressEnumerate.enumerate_sound (extra:=fun F=>det F=Phi.one) he
    have H' := normalized_unique key key_inj (follow origin ds) F hg hgf ht.symm hd (by simpa using hdf)
    simp [he,H']

end HyperbolicBugma.CanonicalFrame

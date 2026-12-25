import PortWindow
import LockPlacementGeneral
namespace HyperbolicBugma.GlobalTransport
open HyperbolicBugma.Physical HyperbolicBugma.LocalGeometry HyperbolicBugma.Periodic HyperbolicBugma.GlobalGeometry

theorem first_core_nonpos {b : Nat} (hb : b<2) {x : Vec} (hx : x∈compactCore) :
    nonpos (forward seam0.v (shift (lockFrame 0 b) x)) := by
  have h := List.all_eq_true.mp guards_checked.1 _ (core_first_placed hb hx)
  simp only [openA,Bool.and_eq_true,decide_eq_true_eq] at h
  exact h.1

theorem middle_core_zone {b : Nat} (hb : b<2) {x : Vec} (hx : x∈compactCore) :
    middleZone (shift (lockFrame 1 b) x) := by
  have h := List.all_eq_true.mp guards_checked.2.2.1 _ (core_middle_placed hb hx)
  simp only [openM,Bool.and_eq_true,decide_eq_true_eq] at h
  exact h.1

theorem later_core_pos {l b : Nat} (hl : 1≤l) (hb : b<2) {x : Vec} (hx : x∈compactCore) :
    strictPos (forward seam0.v (shift (lockFrame l b) x)) := by
  rw [show l=(l-1)+1 by omega,lockFrame_add]
  exact zone_growth (middle_core_zone hb hx).1 _

theorem layer_core_disjoint {l l' b b' : Nat} (hb : b<2) (hb' : b'<2)
    {x y : Vec} (hx : x∈compactCore) (hy : y∈compactCore)
    (he : shift (lockFrame l b) x=shift (lockFrame l' b') y) : l=l' := by
  have hsmall {a c e f : Nat} (he0 : e<2) (hf0 : f<2) (hac : a<c)
      {u v : Vec} (hu : u∈compactCore) (hv : v∈compactCore)
      (hh : shift (lockFrame a e) u=shift (lockFrame c f) v) : False := by
    have h0 : c=a+(c-a) := by omega
    have hp : shift (lockFrame 0 e) u=shift (lockFrame (c-a) f) v := by
      apply iterate_inj a
      rw [← lockFrame_add,← lockFrame_add,Nat.add_zero,← h0]
      exact hh
    have hpos:=later_core_pos (by omega : 1≤c-a) hf0 hv
    rw [← hp] at hpos
    exact pos_not_nonpos hpos (first_core_nonpos he0 hu)
  by_cases h : l=l'
  · exact h
  · by_cases hlt : l<l'
    · exact False.elim (hsmall hb hb' hlt hx hy he)
    · exact False.elim (hsmall hb' hb (by omega) hy hx he.symm)

theorem first_lock_pair_disjoint :
    (compactCore.map (shift (lockFrame 0 0))).all
      (fun x=>!(compactCore.map (shift (lockFrame 0 1))).contains x)=true := by native_decide

theorem base_core_disjoint {b b' : Nat} (hb : b<2) (hb' : b'<2) {x y : Vec}
    (hx : x∈compactCore) (hy : y∈compactCore)
    (he : shift (lockFrame 0 b) x=shift (lockFrame 0 b') y) : b=b' := by
  have h01 (x y : Vec) (hx : x∈compactCore) (hy : y∈compactCore)
      (he : shift (lockFrame 0 0) x=shift (lockFrame 0 1) y) : False := by
    have h:=List.all_eq_true.mp first_lock_pair_disjoint _ (List.mem_map.mpr ⟨x,hx,rfl⟩)
    rw [he] at h
    have hh : (compactCore.map (shift (lockFrame 0 1))).contains (shift (lockFrame 0 1) y)=true :=
      List.contains_iff_mem.mpr (List.mem_map.mpr ⟨y,hy,rfl⟩)
    rw [hh] at h
    contradiction
  by_cases h : b=b'
  · exact h
  · have he' : (b=0∧b'=1)∨(b=1∧b'=0) := by omega
    rcases he' with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact False.elim (h01 x y hx hy he)
    · exact False.elim (h01 y x hy hx he.symm)

theorem compact_modules_disjoint {l l' b b' : Nat} (hb : b<2) (hb' : b'<2)
    {x y : Vec} (hx : x∈compactCore) (hy : y∈compactCore)
    (he : shift (lockFrame l b) x=shift (lockFrame l' b') y) :
    l=l' ∧ b=b' ∧ x=y := by
  have h:=layer_core_disjoint hb hb' hx hy he
  subst l'
  have h0 : shift (lockFrame 0 b) x=shift (lockFrame 0 b') y := by
    apply iterate_inj l
    rw [← lockFrame_add,← lockFrame_add,Nat.add_zero]
    exact he
  have hh:=base_core_disjoint hb hb' hx hy h0
  subst b'
  exact ⟨rfl,rfl,lockFrame_inj hb he⟩

end HyperbolicBugma.GlobalTransport

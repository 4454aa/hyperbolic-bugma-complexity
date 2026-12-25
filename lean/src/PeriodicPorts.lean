import GuardValidation
import ChartMove
namespace HyperbolicBugma.GlobalTransport
open HyperbolicBugma.Physical HyperbolicBugma.Periodic HyperbolicBugma.GlobalGeometry

def portBase (front : Bool) (k : Nat) : Vec := if front then portForwards[k]! else portCenters[k]!
def portPoint (front : Bool) (l k : Nat) : Vec := iterate frame l (portBase front k)
def portsN (front : Bool) (n : Nat) : List Vec := (List.range (8*n)).map fun i=>portPoint front (i/8) (i%8)

def portPrototypeOK (k : Nat) : Bool :=
  ([false,true]).all fun front=>firstOpen.contains (portPoint front 0 k) &&
    middleOpen.contains (portPoint front 1 k) && lastOpen.contains (portPoint front 2 k)

set_option maxHeartbeats 0 in
theorem port_prototypes_checked : (List.range 8).all portPrototypeOK=true := by native_decide

theorem port_reference_checked : portsN false 4=portCenters ∧ portsN true 4=portForwards := by native_decide

theorem port_bases_nodup : (List.range 8 |>.map (portBase false)).Nodup := by native_decide

theorem port_prototype {k : Nat} (hk : k<8) (front : Bool) :
    portPoint front 0 k∈firstOpen ∧ portPoint front 1 k∈middleOpen ∧ portPoint front 2 k∈lastOpen := by
  have h:=List.all_eq_true.mp port_prototypes_checked k (List.mem_range.mpr hk)
  have h' := List.all_eq_true.mp h front (by cases front <;> simp)
  simpa only [Bool.and_eq_true,List.contains_iff_mem, and_assoc] using h'

theorem port_point_add (front : Bool) (j l k : Nat) :
    portPoint front (j+l) k=iterate frame j (portPoint front l k) := by
  unfold portPoint; exact iterate_add frame j l _

theorem port_point_succ (front : Bool) (l k : Nat) : portPoint front (l+1) k=shift frame (portPoint front l k) := rfl

theorem port_point_inverse (front : Bool) (l k : Nat) : shift inverse (portPoint front (l+1) k)=portPoint front l k := by
  rw [port_point_succ,shift_inverse_l]

theorem port_open {n l k : Nat} (hn : 3≤n) (hl : l<n) (hk : k<8) (front : Bool) :
    portPoint front l k∈periodicMap n := by
  have h:=port_prototype hk front
  by_cases hz : l=0
  · subst l; exact first_open h.1 n
  · by_cases he : l+1=n
    · have hj : l=(n-3)+2 := by omega
      rw [hj,port_point_add]
      exact last_open h.2.2 n
    · have hj : l=(l-1)+1 := by omega
      rw [hj,port_point_add]
      exact middle_open h.2.1 (by omega)

theorem port_first_zone {k : Nat} (hk : k<8) (front : Bool) :
    nonpos (forward seam0.v (portPoint front 0 k)) := by
  have h := List.all_eq_true.mp guards_checked.1 _ (port_prototype hk front).1
  simp only [openA,Bool.and_eq_true,decide_eq_true_eq] at h
  exact h.1

theorem port_middle_zone {k : Nat} (hk : k<8) (front : Bool) : middleZone (portPoint front 1 k) := by
  have h := List.all_eq_true.mp guards_checked.2.2.1 _ (port_prototype hk front).2.1
  simp only [openM,Bool.and_eq_true,decide_eq_true_eq] at h
  exact h.1

theorem port_last_zone {k : Nat} (hk : k<8) (front : Bool) : lastZone (portPoint front 2 k) := by
  have h := List.all_eq_true.mp guards_checked.2.2.2.2.1 _ (port_prototype hk front).2.2
  simp only [openZ,Bool.and_eq_true,decide_eq_true_eq] at h
  exact h.1

theorem port_later_positive {l k : Nat} (hl : 1≤l) (hk : k<8) (front : Bool) :
    strictPos (forward seam0.v (portPoint front l k)) := by
  have he : l=(l-1)+1 := by omega
  rw [he,port_point_add]
  exact zone_growth (port_middle_zone hk front).1 _

theorem port_after_middle_positive {l k : Nat} (hl : 2≤l) (hk : k<8) (front : Bool) :
    strictPos (forward seam1.v (portPoint front l k)) := by
  have he : l=(l-2+1)+1 := by omega
  rw [he,port_point_add]
  exact zone_after (port_middle_zone hk front).1 _

theorem port_first_only {l k : Nat} (hk : k<8) {front : Bool}
    (h : nonpos (forward seam0.v (portPoint front l k))) : l=0 := by
  by_cases hz : l=0
  · exact hz
  · exact False.elim (pos_not_nonpos (port_later_positive (by omega) hk front) h)

theorem port_middle_only {l k : Nat} (hk : k<8) {front : Bool}
    (h : middleZone (portPoint front l k)) : l=1 := by
  by_cases hz : l=0
  · subst l; exact False.elim (pos_not_nonpos h.1.1 (port_first_zone hk front))
  · by_cases he : l=1
    · exact he
    · exact False.elim (pos_not_nonpos (port_after_middle_positive (by omega) hk front) h.2)

theorem port_last_only {l k : Nat} (hk : k<8) {front : Bool}
    (h : lastZone (portPoint front l k)) : 2≤l := by
  by_cases hz : l=0
  · subst l; exact False.elim (pos_not_nonpos h.1.1 (port_first_zone hk front))
  · by_cases he : l=1
    · subst l; exact False.elim (pos_not_nonpos h.2 (port_middle_zone hk front).2)
    · omega

theorem port_first_query_only {l k : Nat} (hk : k<8) {front : Bool} (h : firstQuery (portPoint front l k)) : l≤1 := by
  rcases h with h|h
  · have hh:=port_first_only hk h; omega
  · have hh:=port_middle_only hk h; omega

theorem port_middle_query_only {l k : Nat} (hk : k<8) {front : Bool} (h : middleQuery (portPoint front l k)) : l=1∨l=2 := by
  rcases h with h|h
  · exact Or.inl (port_middle_only hk h)
  · cases l with
    | zero=>
      have he:=zone_growth h.1 1
      simp only [iterate,shift_inverse_r] at he
      exact False.elim (pos_not_nonpos he (port_first_zone hk front))
    | succ l=>
      rw [port_point_inverse] at h
      have he:=port_middle_only hk h
      exact Or.inr (by omega)

theorem port_last_query_only {l k : Nat} (hk : k<8) {front : Bool} (h : lastQuery (portPoint front l k)) : 2≤l := by
  have hg : grows (shift inverse (portPoint front l k)) := by rcases h with h|h; exact h.1; exact h.1
  cases l with
  | zero=>
    have he:=zone_growth hg 1
    simp only [iterate,shift_inverse_r] at he
    exact False.elim (pos_not_nonpos he (port_first_zone hk front))
  | succ l=>
    rcases h with h|h
    · rw [port_point_inverse] at h
      have he:=port_middle_only hk h; omega
    · rw [port_point_inverse] at h
      have he:=port_last_only hk h; omega

end HyperbolicBugma.GlobalTransport

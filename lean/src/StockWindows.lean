import PeriodicParkedCore
import PeriodicMap
import ChartMove
namespace HyperbolicBugma.GlobalTransport
open HyperbolicBugma.Physical HyperbolicBugma.LocalGeometry HyperbolicBugma.Periodic HyperbolicBugma.GlobalGeometry

def stockSlab (l : Nat) : List Vec := parkedAt l 0++parkedAt l 1

theorem stock_slab_member {l : Nat} {x : Vec} :
    x∈stockSlab l ↔ ∃ b<2,x∈parkedAt l b := by
  constructor
  · intro h
    rcases List.mem_append.mp h with h|h
    · exact ⟨0,by decide,h⟩
    · exact ⟨1,by decide,h⟩
  · rintro ⟨b,hb,h⟩
    have he : b=0∨b=1 := by omega
    rcases he with rfl|rfl <;> simp [stockSlab,h]

theorem parked_shift {l b : Nat} {x : Vec} :
    x∈parkedAt (l+1) b ↔ ∃ y∈parkedAt l b,x=shift frame y := by
  constructor
  · intro h
    obtain ⟨v,hv,he⟩:=List.mem_map.mp h
    refine ⟨shift (lockFrame l b) v,List.mem_map.mpr ⟨v,hv,rfl⟩,?_⟩
    rw [←he,show l+1=1+l by omega,lockFrame_add]
    rfl
  · rintro ⟨y,hy,rfl⟩
    obtain ⟨v,hv,he⟩:=List.mem_map.mp hy
    rw [←he]
    apply List.mem_map.mpr
    refine ⟨v,hv,?_⟩
    rw [show l+1=1+l by omega,lockFrame_add]
    rfl

def stockTail : Nat→List Vec
  | 0=>stockSlab 1++stockSlab 2
  | k+1=>stockSlab 1++(stockTail k).map (shift frame)

theorem stock_tail_member (k : Nat) {x : Vec} :
    x∈stockTail k ↔ ∃ l,1≤l ∧ l≤k+2 ∧ x∈stockSlab l := by
  induction k generalizing x with
  | zero=>
    constructor
    · intro h
      rcases List.mem_append.mp h with h|h
      · exact ⟨1,by omega,by omega,h⟩
      · exact ⟨2,by omega,by omega,h⟩
    · rintro ⟨l,h1,h2,h⟩
      have he : l=1∨l=2 := by omega
      rcases he with rfl|rfl <;> simp [stockTail,h]
  | succ k ih=>
    constructor
    · intro h
      rcases List.mem_append.mp h with h|h
      · exact ⟨1,by omega,by omega,h⟩
      · obtain ⟨y,hy,rfl⟩:=List.mem_map.mp h
        obtain ⟨l,h1,h2,hl⟩:=ih.mp hy
        obtain ⟨b,hb,hb'⟩:=stock_slab_member.mp hl
        exact ⟨l+1,by omega,by omega,stock_slab_member.mpr ⟨b,hb,parked_shift.mpr ⟨y,hb',rfl⟩⟩⟩
    · rintro ⟨l,h1,h2,h⟩
      by_cases he : l=1
      · subst l;exact List.mem_append.mpr (Or.inl h)
      · obtain ⟨b,hb,hb'⟩:=stock_slab_member.mp h
        rw [show l=(l-1)+1 by omega] at hb'
        obtain ⟨y,hy,rfl⟩:=parked_shift.mp hb'
        exact List.mem_append.mpr (Or.inr (List.mem_map.mpr
          ⟨y,ih.mpr ⟨l-1,by omega,by omega,stock_slab_member.mpr ⟨b,hb,hy⟩⟩,rfl⟩))

theorem parked_decompose {n : Nat} (hn : 3≤n) {x : Vec} :
    x∈parkedN n ↔ x∈stockSlab 0++stockTail (n-3) := by
  constructor
  · intro h
    obtain ⟨l,hl,b,hb,hx⟩:=parkedN_members.mp h
    by_cases he : l=0
    · subst l;exact List.mem_append.mpr (Or.inl (stock_slab_member.mpr ⟨b,hb,hx⟩))
    · exact List.mem_append.mpr (Or.inr ((stock_tail_member _).mpr ⟨l,by omega,by omega,stock_slab_member.mpr ⟨b,hb,hx⟩⟩))
  · intro h
    rcases List.mem_append.mp h with h|h
    · obtain ⟨b,hb,hx⟩:=stock_slab_member.mp h
      exact parkedN_members.mpr ⟨0,by omega,b,hb,hx⟩
    · obtain ⟨l,h1,h2,hl⟩:=(stock_tail_member _).mp h
      obtain ⟨b,hb,hx⟩:=stock_slab_member.mp hl
      exact parkedN_members.mpr ⟨l,by omega,b,hb,hx⟩

/-- Direct, tiny exact check of the 44 physical parked positions in each
slab. This is independent of the LongLock traversal certificates. -/
theorem stock_slab_subsets_checked : (stockSlab 0).all A.contains=true ∧
    (stockSlab 1).all M.contains=true ∧ (stockSlab 2).all Zbase.contains=true := by native_decide

theorem stock_first_subset {x : Vec} (h : x∈stockSlab 0) : x∈A :=
  List.contains_iff_mem.mp (List.all_eq_true.mp stock_slab_subsets_checked.1 x h)

theorem stock_middle_subset {x : Vec} (h : x∈stockSlab 1) : x∈M :=
  List.contains_iff_mem.mp (List.all_eq_true.mp stock_slab_subsets_checked.2.1 x h)

theorem stock_last_subset {x : Vec} (h : x∈stockSlab 2) : x∈Zbase :=
  List.contains_iff_mem.mp (List.all_eq_true.mp stock_slab_subsets_checked.2.2 x h)

theorem stock_tail_subset {k : Nat} {x : Vec} : x∈stockTail k→x∈tailSlabs k := by
  induction k generalizing x with
  | zero=>intro h;rcases List.mem_append.mp h with h|h
          · exact List.mem_append.mpr (Or.inl (stock_middle_subset h))
          · exact List.mem_append.mpr (Or.inr (stock_last_subset h))
  | succ k ih=>intro h;rcases List.mem_append.mp h with h|h
               · exact List.mem_append.mpr (Or.inl (stock_middle_subset h))
               · obtain ⟨y,hy,rfl⟩:=List.mem_map.mp h
                 exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨y,ih hy,rfl⟩))

theorem stock_middle_base {k : Nat} {x : Vec} (h : middleZone x) :
    x∈stockTail k ↔ x∈stockSlab 1 := by
  cases k with
  | zero=>
    change x∈stockSlab 1++stockSlab 2 ↔ _
    have hnot : x∉stockSlab 2 := fun hx=>pos_not_nonpos (Z_ok (stock_last_subset hx)).2.2.2 h.2
    simp [hnot]
  | succ k=>
    change x∈stockSlab 1++(stockTail k).map (shift frame) ↔ _
    have hnot : x∉(stockTail k).map (shift frame) := by
      intro hx;obtain ⟨y,hy,rfl⟩:=List.mem_map.mp hx
      exact pos_not_nonpos (shifted_tail_right (stock_tail_subset hy)) h.2
    simp [hnot]

theorem shifted_middle_stock {x : Vec} (h : middleZone x) (k j : Nat) (hj : j≤k) :
    iterate frame j x∈stockTail k ↔ x∈stockSlab 1 := by
  induction j generalizing k with
  | zero=>exact stock_middle_base h
  | succ j ih=>
    cases k with
    | zero=>omega
    | succ k=>
      rw [stockTail,iterate,List.mem_append,mem_shift_iff]
      have hn : shift frame (iterate frame j x)∉stockSlab 1 :=
        fun hm=>pos_not_nonpos (zone_after h.1 j) (M_ok (stock_middle_subset hm)).2.2.2
      simp [hn,ih k (by omega)]

theorem shifted_last_stock {x : Vec} (h : lastZone x) (k : Nat) :
    iterate frame k x∈stockTail k ↔ x∈stockSlab 2 := by
  induction k with
  | zero=>
    change x∈stockSlab 1++stockSlab 2 ↔ _
    have hn : x∉stockSlab 1 := fun hm=>pos_not_nonpos h.2 (M_ok (stock_middle_subset hm)).2.2.2
    simp [hn]
  | succ k ih=>
    rw [stockTail,iterate,List.mem_append,mem_shift_iff]
    have hn : shift frame (iterate frame k x)∉stockSlab 1 :=
      fun hm=>pos_not_nonpos (zone_after h.1 k) (M_ok (stock_middle_subset hm)).2.2.2
    simp [hn,ih]

theorem middle_parked {n j : Nat} (hn : 3≤n) (hj : j≤n-3) {x : Vec} (hx : middleZone x) :
    iterate frame j x∈parkedN n ↔ x∈stockSlab 1 := by
  rw [parked_decompose hn,List.mem_append]
  have hn' : iterate frame j x∉stockSlab 0 := fun hm=>pos_not_nonpos (zone_growth hx.1 j) (A_ok (stock_first_subset hm))
  simp [hn',shifted_middle_stock hx (n-3) j hj]

theorem last_parked {n : Nat} (hn : 3≤n) {x : Vec} (hx : lastZone x) :
    iterate frame (n-3) x∈parkedN n ↔ x∈stockSlab 2 := by
  rw [parked_decompose hn,List.mem_append]
  have hn' : iterate frame (n-3) x∉stockSlab 0 := fun hm=>pos_not_nonpos (zone_growth hx.1 _) (A_ok (stock_first_subset hm))
  simp [hn',shifted_last_stock hx (n-3)]

/-- Periodic charts preserve membership in every parked-inventory
cell, including stock on other locks than the current transport pair. -/
theorem first_window_parked {n : Nat} (hn : 3≤n) {x : Vec} (hx : firstQuery x) :
    x∈parkedN n ↔ x∈parkedN 4 := by
  rcases hx with hx|hx
  · have f {m : Nat} (hm : 3≤m) : x∈parkedN m ↔ x∈stockSlab 0 := by
      rw [parked_decompose hm,List.mem_append]
      have hnot : x∉stockTail (m-3) := fun h=>pos_not_nonpos (tail_left (stock_tail_subset h)) hx
      simp [hnot]
    exact (f hn).trans (f (m:=4) (by decide)).symm
  · simpa [iterate] using (middle_parked hn (j:=0) (by omega) hx).trans
      (middle_parked (n:=4) (j:=0) (by decide) (by decide) hx).symm

theorem middle_window_parked {n j : Nat} (hn : 3≤n) (hj : j+1≤n-3)
    {x : Vec} (hx : middleQuery x) :
    iterate frame j x∈parkedN n ↔ x∈parkedN 4 := by
  rcases hx with hx|hx
  · simpa [iterate] using (middle_parked hn (by omega : j≤n-3) hx).trans
      (middle_parked (n:=4) (j:=0) (by decide) (by decide) hx).symm
  · let y:=shift inverse x
    have hy : shift frame y=x := shift_inverse_r _
    change middleZone y at hx
    rw [←hy,iterate_shift]
    have hh := middle_parked hn hj hx
    have hr := middle_parked (n:=4) (j:=1) (by decide) (by decide) hx
    simpa [iterate] using hh.trans hr.symm

theorem last_window_parked {n : Nat} (hn : 3≤n) {x : Vec} (hx : lastQuery x) :
    iterate frame (n-3) (shift inverse x)∈parkedN n ↔ x∈parkedN 4 := by
  rcases hx with hx|hx
  · simpa [iterate,shift_inverse_r] using
      (middle_parked hn (Nat.le_refl _) hx).trans
      (middle_parked (n:=4) (j:=1) (by decide) (by decide) hx).symm
  · simpa [iterate,shift_inverse_r] using
      (last_parked hn hx).trans (last_parked (n:=4) (by decide) hx).symm

theorem window_parked_iff {kind : WindowKind} {n : Nat} (hn : 3≤n) (hg : kind.good n)
    {x : Vec} (hx : kind.query x) :
    x∈parkedCells ↔ (kind.chart n).pt x∈parkedN n := by
  rw [←parked_reference]
  cases kind with
  | first=>exact (first_window_parked hn hx).symm
  | middle j=>
    change x∈parkedN 4 ↔ (chartPower j).pt x∈parkedN n
    rw [chartPower_pt]
    exact (middle_window_parked hn hg hx).symm
  | single j=>
    change x∈parkedN 4 ↔ (chartPower j).pt x∈parkedN n
    rw [chartPower_pt]
    simpa [iterate] using
      (middle_parked (n:=4) (j:=0) (by decide) (by decide) hx).trans (middle_parked hn hg hx).symm
  | last=>
    change x∈parkedN 4 ↔ (chartPower (n-3)).pt (shift inverse x)∈parkedN n
    rw [chartPower_pt]
    exact (last_window_parked hn hx).symm

end HyperbolicBugma.GlobalTransport

import LockPlacement
namespace HyperbolicBugma.GlobalTransport
open HyperbolicBugma.Physical HyperbolicBugma.LocalGeometry HyperbolicBugma.Periodic HyperbolicBugma.GlobalGeometry
open HyperbolicBugma.GramInverse

theorem lockFrame_gram {l b : Nat} (hb : b<2) : gramValid (lockFrame l b)=true := by
  unfold lockFrame
  induction l with
  | zero=>exact (lock_placement_data (by omega : b<8)).1
  | succ l ih=>exact compose_gram frame_gram ih

theorem lockFrame_inj {l b : Nat} (hb : b<2) {x y : Vec}
    (h : shift (lockFrame l b) x=shift (lockFrame l b) y) : x=y := by
  have hh:=congrArg (shift (invFrame (lockFrame l b))) h
  rw [shift_compose,shift_compose,invFrame_left _ (lockFrame_gram hb)] at hh
  simpa only [shift_unit] using hh

theorem core_first_placed {b : Nat} (hb : b<2) {x : Vec} (hx : x∈compactCore) :
    shift (lockFrame 0 b) x∈firstOpen := by
  rw [lockFrame_reference (by omega : 0<4) hb]
  have he:= (lock_placement_data (i:=2*0+b) (by omega)).2.1 x hx
  have h : b=0∨b=1 := by omega
  rcases h with rfl|rfl
  · exact List.mem_append.mpr (Or.inl he)
  · exact List.mem_append.mpr (Or.inr he)

theorem core_middle_placed {b : Nat} (hb : b<2) {x : Vec} (hx : x∈compactCore) :
    shift (lockFrame 1 b) x∈middleOpen := by
  rw [lockFrame_reference (by omega : 1<4) hb]
  have he:= (lock_placement_data (i:=2*1+b) (by omega)).2.1 x hx
  have h : b=0∨b=1 := by omega
  rcases h with rfl|rfl
  · exact List.mem_append.mpr (Or.inl he)
  · exact List.mem_append.mpr (Or.inr he)

theorem core_last_placed {b : Nat} (hb : b<2) {x : Vec} (hx : x∈compactCore) :
    shift (lockFrame 2 b) x∈lastOpen := by
  have he : shift (lockFrame 2 b) x=shift inverse (shift (lockFrame 3 b) x) := by
    have h := lockFrame_add 1 2 b x
    change shift (lockFrame 3 b) x=shift frame (shift (lockFrame 2 b) x) at h
    rw [h,shift_inverse_l]
  rw [he,lockFrame_reference (by omega : 3<4) hb]
  have h:= (lock_placement_data (i:=2*3+b) (by omega)).2.1 x hx
  apply List.mem_map.mpr
  refine ⟨_,?_ ,rfl⟩
  have hb' : b=0∨b=1 := by omega
  rcases hb' with rfl|rfl
  · exact List.mem_append.mpr (Or.inl h)
  · exact List.mem_append.mpr (Or.inr h)

theorem wall_first_placed {b : Nat} (hb : b<2) {x : Vec} (hx : x∈compactWalls) :
    shift (lockFrame 0 b) x∈firstWall := by
  rw [lockFrame_reference (by omega : 0<4) hb]
  have he:= (lock_placement_data (i:=2*0+b) (by omega)).2.2.1 x hx
  have h : b=0∨b=1 := by omega
  rcases h with rfl|rfl
  · exact List.mem_append.mpr (Or.inl he)
  · exact List.mem_append.mpr (Or.inr he)

theorem wall_middle_placed {b : Nat} (hb : b<2) {x : Vec} (hx : x∈compactWalls) :
    shift (lockFrame 1 b) x∈middleWall := by
  rw [lockFrame_reference (by omega : 1<4) hb]
  have he:= (lock_placement_data (i:=2*1+b) (by omega)).2.2.1 x hx
  have h : b=0∨b=1 := by omega
  rcases h with rfl|rfl
  · exact List.mem_append.mpr (Or.inl he)
  · exact List.mem_append.mpr (Or.inr he)

theorem wall_last_placed {b : Nat} (hb : b<2) {x : Vec} (hx : x∈compactWalls) :
    shift (lockFrame 2 b) x∈lastWall := by
  have he : shift (lockFrame 2 b) x=shift inverse (shift (lockFrame 3 b) x) := by
    have h := lockFrame_add 1 2 b x
    change shift (lockFrame 3 b) x=shift frame (shift (lockFrame 2 b) x) at h
    rw [h,shift_inverse_l]
  rw [he,lockFrame_reference (by omega : 3<4) hb]
  have h:= (lock_placement_data (i:=2*3+b) (by omega)).2.2.1 x hx
  apply List.mem_map.mpr
  refine ⟨_,?_ ,rfl⟩
  have hb' : b=0∨b=1 := by omega
  rcases hb' with rfl|rfl
  · exact List.mem_append.mpr (Or.inl h)
  · exact List.mem_append.mpr (Or.inr h)

theorem compact_lock_open {n l b : Nat} (hn : 3≤n) (hl : l<n) (hb : b<2)
    {x : Vec} (hx : x∈compactCore) : shift (lockFrame l b) x∈periodicMap n := by
  by_cases hz : l=0
  · subst l; exact first_open (core_first_placed hb hx) n
  · by_cases he : l+1=n
    · rw [show l=(n-3)+2 by omega,lockFrame_add]
      exact last_open (core_last_placed hb hx) n
    · rw [show l=(l-1)+1 by omega,lockFrame_add]
      exact middle_open (core_middle_placed hb hx) (by omega)

theorem compact_lock_wall {n l b : Nat} (hn : 3≤n) (hl : l<n) (hb : b<2)
    {x : Vec} (hx : x∈compactWalls) : shift (lockFrame l b) x∉periodicMap n := by
  by_cases hz : l=0
  · subst l; exact first_wall (wall_first_placed hb hx) n
  · by_cases he : l+1=n
    · rw [show l=(n-3)+2 by omega,lockFrame_add]
      exact last_wall (wall_last_placed hb hx) n
    · rw [show l=(l-1)+1 by omega,lockFrame_add]
      exact middle_wall (wall_middle_placed hb hx) (by omega)

theorem compact_lock_port {l b k : Nat} (hb : b<2) (hk : k<4) :
    shift (lockFrame l b) (compactCutFrame k).c0=portPoint false l (4*b+k) ∧
    shift (lockFrame l b) (RoomTransport.nextFrame (compactCutFrame k) 0).c0=portPoint true l (4*b+k) := by
  have h := (lock_placement_data (i:=b) (by omega)).2.2.2 k hk
  have h0 : lockFrame 0 b=lockPlacement[b]! := rfl
  have h1 : shift (lockFrame l b) (compactCutFrame k).c0=iterate frame l (shift (lockFrame 0 b) (compactCutFrame k).c0) := by
    simpa only [Nat.add_zero] using lockFrame_add l 0 b (compactCutFrame k).c0
  have h2 : shift (lockFrame l b) (RoomTransport.nextFrame (compactCutFrame k) 0).c0=iterate frame l (shift (lockFrame 0 b) (RoomTransport.nextFrame (compactCutFrame k) 0).c0) := by
    simpa only [Nat.add_zero] using lockFrame_add l 0 b (RoomTransport.nextFrame (compactCutFrame k) 0).c0
  rw [h1,h2,h0,h.1,h.2]
  exact ⟨rfl,rfl⟩

end HyperbolicBugma.GlobalTransport

import WriteFrame
namespace HyperbolicBugma.CellList
open HyperbolicBugma.Game HyperbolicBugma.WriteFrame
abbrev Object := Nat × Nat × Nat

def objEntity (o : Object) : Entity := ⟨o.2.1,if o.2.1=0 then 0 else o.2.2⟩
def install (s : State) (o : Object) : State := write s o.1 o.2.1 o.2.2
def readObj (q : Nat) (a : Entity) (o : Object) : Entity :=
  if o.1=q then objEntity o else a
def objectCell (xs : List Object) (q : Nat) : Entity :=
  xs.foldl (readObj q) default

theorem install_size (s : State) (o : Object) : (install s o).cells.size=s.cells.size := by
  exact write_size _ _ _ _
theorem install_player (s : State) (o : Object) : (install s o).player=s.player := rfl
theorem install_status (s : State) (o : Object) : (install s o).status=s.status := rfl

theorem fold_install_size (s : State) (xs : List Object) : (xs.foldl install s).cells.size=s.cells.size := by
  induction xs generalizing s with
  | nil=>rfl
  | cons a xs ih=>rw [List.foldl_cons,ih,install_size]
theorem fold_install_player (s : State) (xs : List Object) : (xs.foldl install s).player=s.player := by
  induction xs generalizing s with
  | nil=>rfl
  | cons a xs ih=>rw [List.foldl_cons,ih,install_player]
theorem fold_install_status (s : State) (xs : List Object) : (xs.foldl install s).status=s.status := by
  induction xs generalizing s with
  | nil=>rfl
  | cons a xs ih=>rw [List.foldl_cons,ih,install_status]

theorem fold_install_read {s : State} {q : Nat} (hq : q<s.cells.size) (xs : List Object) :
    (xs.foldl install s).cells[q]! = xs.foldl (readObj q) s.cells[q]! := by
  induction xs generalizing s with
  | nil=>rfl
  | cons a xs ih=>
    rw [List.foldl_cons,List.foldl_cons,ih (by rw [install_size];exact hq)]
    congr 1
    exact write_read hq

theorem read_absent {q : Nat} (xs : List Object) (a : Entity)
    (ha : ∀ o∈xs,o.1≠q) : xs.foldl (readObj q) a=a := by
  induction xs generalizing a with
  | nil=>rfl
  | cons o xs ih=>
    rw [List.foldl_cons,ih _ (fun v hv=>ha v (List.mem_cons_of_mem _ hv))]
    simp [readObj,ha o (by simp)]

theorem read_constant {q : Nat} (xs : List Object) (a : Entity)
    (ha : ∀ o∈xs,o.1=q→objEntity o=a) : xs.foldl (readObj q) a=a := by
  induction xs with
  | nil=>rfl
  | cons o xs ih=>
    rw [List.foldl_cons]
    have hr : readObj q a o=a := by
      unfold readObj
      split
      · exact ha o (by simp) (by assumption)
      · rfl
    rw [hr]
    exact ih (fun v hv=>ha v (List.mem_cons_of_mem _ hv))

theorem read_present {q : Nat} {o : Object} {xs : List Object} (a : Entity)
    (hm : o∈xs) (hidx : o.1=q)
    (ha : ∀ v∈xs,v.1=q→objEntity v=objEntity o) :
    xs.foldl (readObj q) a=objEntity o := by
  induction xs generalizing a with
  | nil=>simp at hm
  | cons x xs ih=>
    rw [List.foldl_cons]
    rcases List.mem_cons.mp hm with h|h
    · subst x
      simp only [readObj,hidx,if_true]
      exact read_constant _ _ (fun v hv=>ha v (List.mem_cons_of_mem _ hv))
    · exact ih _ h (fun v hv=>ha v (List.mem_cons_of_mem _ hv))

theorem objectCell_absent {q : Nat} {xs : List Object} (ha : ∀ o∈xs,o.1≠q) :
    objectCell xs q=default := read_absent xs default ha
theorem objectCell_present {q : Nat} {o : Object} {xs : List Object}
    (hm : o∈xs) (hidx : o.1=q)
    (ha : ∀ v∈xs,v.1=q→objEntity v=objEntity o) :
    objectCell xs q=objEntity o := read_present default hm hidx ha

theorem initial_read (N p : Nat) (xs : List Object) (q : Nat) (hq : q<N) :
    (xs.foldl install ⟨Array.replicate N default,p,0⟩).cells[q]! = objectCell xs q := by
  rw [fold_install_read (by simpa using hq)]
  have hrep : q<(Array.replicate N (default : Entity)).size := by simpa using hq
  change xs.foldl (readObj q) (Array.replicate N (default : Entity))[q]! = objectCell xs q
  rw [getElem!_pos (Array.replicate N (default : Entity)) q hrep]
  simp [objectCell]

end HyperbolicBugma.CellList

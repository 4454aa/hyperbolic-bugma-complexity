import GameRules
import PushFrame

namespace HyperbolicBugma.WriteFrame
open HyperbolicBugma.Game
open HyperbolicBugma.PushFrame (heading relabel)

theorem write_size (s : State) (q id h : Nat) :
    (write s q id h).cells.size=s.cells.size := by
  simp [write,Array.set!_eq_setIfInBounds]

theorem write_read {s : State} {q i id h : Nat} (hi : i<s.cells.size) :
    (write s q id h).cells[i]! =
    if q=i then ⟨id,if id=0 then 0 else h⟩ else s.cells[i]! := by
  have h' : i<(write s q id h).cells.size := by rw [write_size]; exact hi
  rw [getElem!_pos s.cells i hi,getElem!_pos (write s q id h).cells i h']
  simp only [write,Array.set!_eq_setIfInBounds]
  exact Array.getElem_setIfInBounds hi

theorem clear_size (s : State) (q : Nat) : (clear s q).cells.size=s.cells.size := write_size _ _ _ _
theorem write_outside {s : State} {q i id h : Nat} (hi : i<s.cells.size) (hne : q≠i) :
    (write s q id h).cells[i]! = s.cells[i]! := by simp [write_read hi,hne]

def applyMove (s : State) (m : Nat×Nat×Nat) : State :=
  let (a,b,h) := m
  clear (write s b s.cells[a]!.id h) a

theorem move_size (s : State) (m : Nat×Nat×Nat) : (applyMove s m).cells.size=s.cells.size := by
  rcases m with ⟨a,b,h⟩
  simp [applyMove,clear_size,write_size]

theorem move_outside {s : State} {m : Nat×Nat×Nat} {i : Nat}
    (hi : i<s.cells.size) (ha : m.1≠i) (hb : m.2.1≠i) :
    (applyMove s m).cells[i]! = s.cells[i]! := by
  rcases m with ⟨a,b,h⟩
  simp only [applyMove,clear]
  have hs : i<(write s b s.cells[a]!.id h).cells.size := by rw [write_size]; exact hi
  rw [write_outside hs ha,write_outside hi hb]

theorem fold_size (s : State) (ms : List (Nat×Nat×Nat)) :
    (ms.foldl applyMove s).cells.size=s.cells.size := by
  induction ms generalizing s with
  | nil => rfl
  | cons m ms ih => simp [List.foldl_cons,ih,move_size]

theorem fold_outside {s : State} {ms : List (Nat×Nat×Nat)} {i : Nat}
    (hi : i<s.cells.size) (h : ∀ m∈ms, m.1≠i ∧ m.2.1≠i) :
    (ms.foldl applyMove s).cells[i]! = s.cells[i]! := by
  induction ms generalizing s with
  | nil => rfl
  | cons m ms ih =>
    simp only [List.foldl_cons]
    have h' : i<(applyMove s m).cells.size := by rw [move_size]; exact hi
    have hm := h m (by simp)
    rw [ih h' (fun a ha => h a (by simp [ha])),move_outside hi hm.1 hm.2]

theorem commit_size (s : State) (ms : List (Nat×Nat×Nat)) :
    (commitPush s ms).cells.size=s.cells.size := fold_size s ms.reverse

theorem commit_outside {s : State} {ms : List (Nat×Nat×Nat)} {i : Nat}
    (hi : i<s.cells.size) (h : ∀ m∈ms, m.1≠i ∧ m.2.1≠i) :
    (commitPush s ms).cells[i]! = s.cells[i]! :=
  fold_outside hi (fun m hm => h m (by simpa using hm))



def mapEntity (off : Nat → Nat) (q : Nat) (a : Entity) : Entity :=
  ⟨a.id,if a.id=0 then 0 else heading off q a.h⟩

def agreeBoard (R : Nat → Prop) (f off : Nat → Nat) (s t : State) : Prop :=
  ∀ q, R q → q<s.cells.size ∧ f q<t.cells.size ∧ t.cells[f q]! = mapEntity off q s.cells[q]!

def injectOn (R : Nat → Prop) (f : Nat → Nat) : Prop :=
  ∀ {p q}, R p → R q → f p=f q → p=q

theorem write_commutes {R : Nat → Prop} {f off : Nat → Nat} {s t : State}
    (hm : agreeBoard R f off s t) (hi : injectOn R f) {p id h : Nat} (hp : R p) :
    agreeBoard R f off (write s p id h) (write t (f p) id (heading off p h)) := by
  intro q hq
  obtain ⟨hs,ht,he⟩ := hm q hq
  refine ⟨by simpa [write_size] using hs,by simpa [write_size] using ht,?_⟩
  rw [write_read hs,write_read ht]
  by_cases heq : p=q
  · subst q
    by_cases hid : id=0 <;> simp [mapEntity,hid]
  · have hf : f p≠f q := by intro h'; exact heq (hi hp hq h')
    simp [heq,hf,he]

theorem clear_commutes {R : Nat → Prop} {f off : Nat → Nat} {s t : State}
    (hm : agreeBoard R f off s t) (hi : injectOn R f) {p : Nat} (hp : R p) :
    agreeBoard R f off (clear s p) (clear t (f p)) := by
  have h := write_commutes hm hi (id:=0) (h:=0) hp
  simpa [clear,write] using h

theorem move_commutes {R : Nat → Prop} {f off : Nat → Nat} {s t : State}
    (hm : agreeBoard R f off s t) (hi : injectOn R f) {a b h : Nat}
    (ha : R a) (hb : R b) :
    agreeBoard R f off (applyMove s (a,b,h)) (applyMove t (f a,f b,heading off b h)) := by
  have hId : t.cells[f a]!.id=s.cells[a]!.id := by simp [(hm a ha).2.2,mapEntity]
  unfold applyMove
  simp only [hId]
  exact clear_commutes (write_commutes hm hi hb) hi ha

theorem fold_commutes {R : Nat → Prop} {f off : Nat → Nat} {s t : State}
    (hm : agreeBoard R f off s t) (hi : injectOn R f) {ms : List (Nat×Nat×Nat)}
    (h : ∀ m∈ms, R m.1 ∧ R m.2.1) :
    agreeBoard R f off (ms.foldl applyMove s) ((relabel f off ms).foldl applyMove t) := by
  induction ms generalizing s t with
  | nil => exact hm
  | cons m ms ih =>
    rcases m with ⟨a,b,hh⟩
    have h' := h (a,b,hh) (by simp)
    have hM := move_commutes hm hi (h:=hh) h'.1 h'.2
    simpa [relabel,List.foldl_cons] using ih hM (fun m hmem => h m (by simp [hmem]))

/-- Reindexing a protected local board region commutes with simultaneous
    reversible application of a previously computed push plan. -/
theorem commit_commutes {R : Nat → Prop} {f off : Nat → Nat} {s t : State}
    (hm : agreeBoard R f off s t) (hi : injectOn R f) {ms : List (Nat×Nat×Nat)}
    (h : ∀ m∈ms, R m.1 ∧ R m.2.1) :
    agreeBoard R f off (commitPush s ms) (commitPush t (relabel f off ms)) := by
  have hh := fold_commutes hm hi (ms:=ms.reverse) (fun m hmem => h m (by simpa using hmem))
  simpa [commitPush,relabel,applyMove,List.map_reverse] using hh

end HyperbolicBugma.WriteFrame

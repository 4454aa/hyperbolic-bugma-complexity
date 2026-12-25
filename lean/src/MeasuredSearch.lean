import FullSearch

/-! An execution-tree resource annotation of the actual numeric midpoint
search. Sequential calls contribute max, not sum, to live stack depth.
The annotation is for the original tail counter; it is not the algorithm
that must be run on a large instance. -/
namespace HyperbolicBugma.MeasuredSearch
open HyperbolicBugma FullState FullRules FullSearch SpaceBound SpaceBound.Divide

def measuredAny (p : Nat → Bool×Nat) : Nat→Bool×Nat
  | 0 => (false,0)
  | m+1 =>
    let a := p m
    if a.1 then a else
      let b := measuredAny p m
      (b.1,max a.2 b.2)

theorem measuredAny_value (p : Nat→Bool×Nat) (m : Nat) :
    (measuredAny p m).1=existsBelow (fun i=>(p i).1) m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    by_cases h : (p m).1=true <;> simp [measuredAny,existsBelow,h,ih]

theorem measuredAny_depth (p : Nat→Bool×Nat) (m B : Nat)
    (h : ∀ i<m, (p i).2≤B) : (measuredAny p m).2≤B := by
  induction m with
  | zero => simp [measuredAny]
  | succ m ih =>
    by_cases he : (p m).1=true
    · simpa [measuredAny,he] using h m (by omega)
    · simp only [measuredAny,he,if_false]
      exact Nat.max_le.mpr ⟨h m (by omega),ih (fun i hi=>h i (by omega))⟩

def measuredAnd (a : Bool×Nat) (b : Unit→Bool×Nat) : Bool×Nat :=
  if a.1 then
    let v := b ()
    (v.1,max a.2 v.2)
  else a

theorem measuredAnd_value (a : Bool×Nat) (b : Unit→Bool×Nat) :
    (measuredAnd a b).1=(a.1 && (b ()).1) := by
  unfold measuredAnd
  split
  · simp_all
  · simp_all

theorem measuredAnd_depth (a : Bool×Nat) (b : Unit→Bool×Nat) (B : Nat)
    (h1 : a.2≤B) (h2 : (b ()).2≤B) : (measuredAnd a b).2≤B := by
  unfold measuredAnd
  split
  · exact Nat.max_le.mpr ⟨h1,h2⟩
  · exact h1

def checkMeasured {M : Nat} (edge : Fin M→Fin M→Bool) :
    Nat→Fin M→Fin M→Bool×Nat
  | 0,s,t => (s==t || edge s t,1)
  | k+1,s,t =>
    let r := measuredAny (fun i =>
      if hi : i<M then
        measuredAnd (checkMeasured edge k s ⟨i,hi⟩)
          (fun _=>checkMeasured edge k ⟨i,hi⟩ t)
      else (false,0)) M
    (r.1,r.2+1)

theorem checkMeasured_value {M : Nat} (edge : Fin M→Fin M→Bool) (k : Nat) (s t : Fin M) :
    (checkMeasured edge k s t).1=checkReach edge k s t := by
  induction k generalizing s t with
  | zero => rfl
  | succ k ih =>
    unfold checkMeasured checkReach
    rw [measuredAny_value]
    congr 1
    funext i
    split
    · rename_i hi
      simp only [hi,measuredAnd_value]
      rw [ih,ih]
    · simp_all

theorem checkMeasured_depth {M : Nat} (edge : Fin M→Fin M→Bool) (k : Nat) (s t : Fin M) :
    (checkMeasured edge k s t).2≤k+1 := by
  induction k generalizing s t with
  | zero => simp [checkMeasured]
  | succ k ih =>
    unfold checkMeasured
    have H := measuredAny_depth (fun i=>
      if hi : i<M then measuredAnd (checkMeasured edge k s ⟨i,hi⟩)
        (fun _=>checkMeasured edge k ⟨i,hi⟩ t)
      else (false,0)) M (k+1) (by
        intro i hi
        simp only [hi,ite_true,dif_pos]
        exact measuredAnd_depth _ _ _ (ih s ⟨i,hi⟩) (ih ⟨i,hi⟩ t))
    dsimp only
    omega

def winMeasured {n : Nat} (g : Geometry n) (s : State n) : Bool×Nat :=
  let a := measuredAny (fun t =>
    if ht : t<stateBound n then
      if (stableDecode ⟨t,ht⟩).terminal==1 then checkMeasured (encodedEdge g) (bits n) (stableCode s) ⟨t,ht⟩
      else (false,0)
    else (false,0)) (stateBound n)
  (a.1,a.2+1)

theorem winMeasured_value {n : Nat} (g : Geometry n) (s : State n) :
    (winMeasured g s).1=checkWin g s := by
  unfold winMeasured checkWin
  rw [measuredAny_value]
  congr 1
  funext t
  split
  · rename_i ht
    try simp only [ht,dif_pos]
    split
    · rename_i he
      rw [checkMeasured_value]
      simp [he]
    · simp_all
  · simp_all

theorem winMeasured_depth {n : Nat} (g : Geometry n) (s : State n) :
    (winMeasured g s).2≤bits n+2 := by
  unfold winMeasured
  have H := measuredAny_depth (fun t =>
    if ht : t<stateBound n then
      if (stableDecode ⟨t,ht⟩).terminal==1 then checkMeasured (encodedEdge g) (bits n) (stableCode s) ⟨t,ht⟩
      else (false,0)
    else (false,0)) (stateBound n) (bits n+1) (by
      intro i hi
      simp only [hi,dif_pos]
      split
      · exact checkMeasured_depth _ _ _ _
      · simp)
  dsimp only
  omega

theorem measured_win_correct {n : Nat} (g : Geometry n) (s : State n) :
    (winMeasured g s).1=true ↔ winnable g s := by
  rw [winMeasured_value,checkWin_sound_complete]

end HyperbolicBugma.MeasuredSearch

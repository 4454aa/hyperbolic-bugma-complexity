import FullGeometry
import SweepBound

/-! The exact contact data cannot secretly contain an exponential number
of breakpoints: four quadratic halfspaces contribute at most eight roots,
and each test of a root or adjacent interval contributes at most one new
interval. -/
namespace HyperbolicBugma.ContactBound
open HyperbolicBugma.Physical HyperbolicBugma.LocalGeometry
open HyperbolicBugma.RoomSweep HyperbolicBugma.FullGeometry

theorem roots_length (p : Poly) : (roots p).length≤2 := by
  unfold roots
  split
  · split <;> simp
  · split <;> dsimp only <;> split
    all_goals try split
    all_goals simp

theorem polynomial_count (F : Frame) (k : Nat) :
    (contactPolys F k).length=4 := by simp [contactPolys]

theorem root_list_bound (ps : List Poly) : (ps.flatMap roots).length≤2*ps.length := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    simp only [List.flatMap_cons,List.length_append,List.length_cons]
    have h := roots_length p
    omega

theorem sortRoot_fold_bound (xs rev : List Root) :
    (xs.foldl (fun (rev : List Root) r =>
      match rev with | []=>[r] | a::_=>if cmp a r=0 then rev else r::rev) rev).length ≤ rev.length+xs.length := by
  induction xs generalizing rev with
  | nil => simp
  | cons a xs ih =>
    simp only [List.foldl_cons,List.length_cons]
    cases rev with
    | nil =>
      have H := ih [a]
      simp only [List.length_nil,List.length_cons] at *
      omega
    | cons r rs =>
      by_cases h : cmp r a=0
      · have H := ih (r::rs)
        simp [h] at *
        omega
      · have H := ih (a::r::rs)
        simp [h] at *
        omega

theorem sortRoots_length (xs : List Root) : (sortRoots xs).length≤xs.length := by
  unfold sortRoots
  rw [List.length_reverse]
  have h := sortRoot_fold_bound (xs.mergeSort (fun a b=>cmp a b≤0)) []
  simpa using h

def cutsOf (F : Frame) (k : Nat) : List Root :=
  sortRoots ([zeroRoot,endRoot] ++ ((contactPolys F k).flatMap roots).filter (fun r=>cmp r zeroRoot≥0 && cmp r endRoot≤0))

theorem cuts_bound (F : Frame) (k : Nat) : (cutsOf F k).length≤10 := by
  have h := root_list_bound (contactPolys F k)
  rw [polynomial_count] at h
  unfold cutsOf
  apply Nat.le_trans (sortRoots_length _)
  simp only [List.length_append,List.length_cons,List.length_nil]
  have H := List.length_filter_le (p := fun r => decide (cmp r zeroRoot≥0) && decide (cmp r endRoot≤0)) ((contactPolys F k).flatMap roots)
  omega

theorem appendInterval_bound (xs : List (Root×Root)) (a b : Root) :
    (appendInterval xs a b).length≤xs.length+1 := by
  cases xs with
  | nil => simp [appendInterval]
  | cons v vs =>
    obtain ⟨x,y⟩ := v
    simp only [appendInterval]
    split <;> simp

def contactStep (ps : List Poly) (cuts : List Root) (i : Nat)
    (out : List (Root×Root)) : List (Root×Root) := Id.run do
  let r := cuts[i]!
  let mut out := out
  if ps.all (fun p=>evalAt p r≥0) then out:=appendInterval out r r
  if let some z := cuts[i+1]? then
    if ps.all (fun p=>after p r≥0) then out:=appendInterval out r z
  return out

theorem contactStep_bound (ps : List Poly) (cuts : List Root) (i : Nat)
    (out : List (Root×Root)) :
    (contactStep ps cuts i out).length≤out.length+2 := by
  unfold contactStep
  simp only [Id.run,bind,Pure.pure]
  split
  · cases hz : cuts[i+1]? with
    | none =>
      simp only [hz]
      have H := appendInterval_bound out cuts[i]! cuts[i]!
      omega
    | some z =>
      simp only [hz]
      split
      · have H := appendInterval_bound out cuts[i]! cuts[i]!
        have H' := appendInterval_bound (appendInterval out cuts[i]! cuts[i]!) cuts[i]! z
        omega
      · have H := appendInterval_bound out cuts[i]! cuts[i]!
        omega
  · cases hz : cuts[i+1]? with
    | none => simp [hz]
    | some z =>
      simp only [hz]
      split
      · have H := appendInterval_bound out cuts[i]! z
        omega
      · omega

def contactFold (ps : List Poly) (cuts : List Root) (is : List Nat) (out : List (Root×Root)) :=
  is.foldl (fun acc i=>contactStep ps cuts i acc) out

theorem contactFold_bound (ps : List Poly) (cuts : List Root) (is : List Nat) (out : List (Root×Root)) :
    (contactFold ps cuts is out).length≤out.length+2*is.length := by
  induction is generalizing out with
  | nil => simp [contactFold]
  | cons i is ih =>
    simp only [contactFold,List.foldl_cons,List.length_cons]
    have H := contactStep_bound ps cuts i out
    have H' := ih (contactStep ps cuts i out)
    unfold contactFold at H'
    omega

theorem contactLoop_eq (ps : List Poly) (cuts : List Root) (is : List Nat) (out : List (Root×Root)) :
    (forIn (m:=Id) is out (fun i acc => pure (.yield (contactStep ps cuts i acc)))) =
      contactFold ps cuts is out := by
  induction is generalizing out with
  | nil => rfl
  | cons i is ih =>
    rw [List.forIn_cons]
    exact ih _

theorem exactContact_fold (F : Frame) (k : Nat) :
    exactContact F k =
    (contactFold (contactPolys F k) (cutsOf F k) (List.range (cutsOf F k).length) []).reverse := by
  unfold exactContact cutsOf
  simp only [Id.run,bind,Pure.pure]
  rw [Std.Range.forIn_eq_forIn_range']
  simp only [Std.Range.size,Nat.sub_zero,Nat.add_sub_cancel,Nat.div_one,← List.range_eq_range']
  rw [← contactLoop_eq]
  congr 2
  funext i acc
  unfold contactStep
  simp only [Id.run,bind,Pure.pure]
  generalize hz : (sortRoots ([zeroRoot,endRoot] ++ ((contactPolys F k).flatMap roots).filter (fun r=>cmp r zeroRoot≥0 && cmp r endRoot≤0)))[i+1]? = z
  cases z <;> simp only
  all_goals split
  all_goals try split
  all_goals rfl

theorem exactContact_bound (F : Frame) (k : Nat) : (exactContact F k).length≤20 := by
  rw [exactContact_fold,List.length_reverse]
  have H := contactFold_bound (contactPolys F k) (cutsOf F k) (List.range (cutsOf F k).length) []
  have h := cuts_bound F k
  simp at H
  omega

theorem sweepItems_bound (k : Nat) (mayExpand : Vec→Bool) (fuel : Nat) (w : SweepWork) :
    (sweepLoop k mayExpand fuel w).items.length≤w.items.length+20*fuel := by
  induction fuel generalizing w with
  | zero => simp [sweepLoop]
  | succ f ih =>
    cases w with
    | mk queue seen items =>
      cases queue with
      | nil => simp [sweepLoop]
      | cons v vs =>
        simp only [sweepLoop]
        split
        · have H := ih ⟨vs,seen,items⟩
          simp at *
          omega
        ·
          let hits := exactContact v k
          let z : SweepWork := ⟨vs++(if !hits.isEmpty && mayExpand v.c0 then neighborsFrames v else []),v.c0::seen,items++hits.map (fun (a,b)=>(v.c0,a,b))⟩
          change (sweepLoop k mayExpand f z).items.length≤items.length+20*(f+1)
          have H := ih z
          have H' := exactContact_bound v k
          change (sweepLoop k mayExpand f z).items.length≤(items++hits.map (fun (pair : Root×Root) => (v.c0,pair.1,pair.2))).length+20*f at H
          rw [List.length_append,List.length_map] at H
          change hits.length≤20 at H'
          omega

theorem long_items_bound {n : Nat} (fs : Vector Frame n) (F : Frame) (k : Nat) :
    (longWork fs F k).items.length≤20*(4*n+1) := by
  unfold longWork sweepWork
  simpa using sweepItems_bound k (fun c => (findIndex fs (shift F c)).isSome) (4*n+1) ⟨[northStart k],[],[]⟩

end HyperbolicBugma.ContactBound

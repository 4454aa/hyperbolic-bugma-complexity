import FullGeometry
import PeriodicAlgebra

/-! The long-contact queue has a strictly decreasing potential consisting of
its current length plus four times the number of eligible centres not yet
seen. This justifies the 4n+1 budget without checking finitely many maps. -/
namespace HyperbolicBugma.SweepBound
open HyperbolicBugma
open HyperbolicBugma.Physical HyperbolicBugma.LocalGeometry
open HyperbolicBugma.RoomSweep HyperbolicBugma.RoomTransport
open HyperbolicBugma.FullState HyperbolicBugma.FullGeometry
open HyperbolicBugma.Periodic

def remaining : List Vec → List Vec → Nat
  | [],_ => 0
  | c::cs,seen => remaining cs seen+(if seen.contains c then 0 else 1)

theorem remaining_le (cs seen : List Vec) (x : Vec) :
    remaining cs (x::seen)≤remaining cs seen := by
  induction cs with
  | nil => simp [remaining]
  | cons c cs ih =>
    by_cases he : c=x <;> by_cases hseen : c∈seen <;>
      simp [remaining,he,hseen] <;> omega

theorem remaining_strict (cs seen : List Vec) (x : Vec)
    (hx : x ∈ cs) (hn : seen.contains x=false) :
    remaining cs (x::seen)+1≤remaining cs seen := by
  have hnot : x∉seen := by simpa using hn
  induction cs with
  | nil => simp at hx
  | cons c cs ih =>
    rcases List.mem_cons.mp hx with he|hm
    · subst c
      have H := remaining_le cs seen x
      simp [remaining,hnot]
      omega
    · have H := ih hm
      by_cases he : c=x <;> by_cases hseen : c∈seen <;>
        simp [remaining,he,hseen] <;> omega

theorem remaining_empty (cs : List Vec) : remaining cs []=cs.length := by
  induction cs <;> simp [remaining, *]

def budgetMeasure (eligible : List Vec) (w : SweepWork) : Nat :=
  w.queue.length+4*(remaining eligible w.seen)

theorem neighbor_count (f : Frame) : (neighborsFrames f).length=4 := by simp [neighborsFrames]

theorem loop_exhaustion (k : Nat) (mayExpand : Vec → Bool) (eligible : List Vec)
    (he : ∀ c, mayExpand c=true → c∈eligible)
    (fuel : Nat) (w : SweepWork) (hb : budgetMeasure eligible w≤fuel) :
    (sweepLoop k mayExpand fuel w).queue=[] := by
  induction fuel generalizing w with
  | zero =>
    simp only [sweepLoop]
    unfold budgetMeasure at hb
    exact List.length_eq_zero_iff.mp (by omega)
  | succ fuel ih =>
    cases w with
    | mk queue seen items =>
      cases queue with
      | nil => rfl
      | cons f fs =>
        simp only [sweepLoop]
        split
        · apply ih
          unfold budgetMeasure at *
          simp at *
          omega
        · rename_i hn
          have hnf : seen.contains f.c0=false := Bool.eq_false_iff.mpr hn
          let hits := exactContact f k
          by_cases hexpand : (!hits.isEmpty && mayExpand f.c0)=true
          · have hm : f.c0∈eligible := he _ (by simpa using (Bool.and_eq_true_iff.mp hexpand).2)
            have H := remaining_strict eligible seen f.c0 hm hnf
            change (sweepLoop k mayExpand fuel ⟨fs++(if (!hits.isEmpty && mayExpand f.c0) then neighborsFrames f else []),f.c0::seen,items++hits.map (fun (a,b)=>(f.c0,a,b))⟩).queue=[]
            simp only [hexpand,if_true]
            apply ih
            unfold budgetMeasure at *
            simp [neighbor_count] at *
            omega
          · have H := remaining_le eligible seen f.c0
            change (sweepLoop k mayExpand fuel ⟨fs++(if (!hits.isEmpty && mayExpand f.c0) then neighborsFrames f else []),f.c0::seen,items++hits.map (fun (a,b)=>(f.c0,a,b))⟩).queue=[]
            simp only [hexpand,if_false,List.append_nil]
            apply ih
            unfold budgetMeasure at *
            simp at *
            omega

theorem inverseShift_shift_general (F : Frame) (c : Vec)
    (hg : gramValid F=true) : inverseShift F (shift F c)=c := by
  have ⟨g00,g11,g22,g01,g02,g12⟩ := of_decide_eq_true hg
  have g10 := (TailSeparation.dot_swap F.c1 F.c0).trans g01
  have g20 := (TailSeparation.dot_swap F.c2 F.c0).trans g02
  have g21 := (TailSeparation.dot_swap F.c2 F.c1).trans g12
  unfold inverseShift shift
  simp only [dot_add_right,dot_scale_right,g00,g11,g22,g01,g02,g12,g10,g20,g21]
  apply vec_ext <;> apply phi_ext <;>
  simp [Phi.add,Phi.mul,Phi.one,Phi.zero] <;> omega

private theorem find_sound {α : Type} (f : α → Bool) (xs : List α) {x : α}
    (h : xs.find? f=some x) : x∈xs ∧ f x=true := by
  induction xs with
  | nil => simp at h
  | cons z zs ih =>
    simp only [List.find?_cons] at h
    split at h
    · rename_i hh
      simp only [Option.some.injEq] at h
      subst z; exact ⟨by simp,hh⟩
    · obtain ⟨hm,hx⟩ := ih h
      exact ⟨by simp [hm],hx⟩

def eligible {n : Nat} (fs : Vector Frame n) (F : Frame) : List Vec :=
  (List.finRange n).map (fun q => inverseShift F fs[q].c0)

theorem eligible_length {n : Nat} (fs : Vector Frame n) (F : Frame) :
    (eligible fs F).length=n := by simp [eligible]

theorem mayExpand_eligible {n : Nat} (fs : Vector Frame n) (F : Frame) (hg : gramValid F=true)
    (c : Vec) (hc : (findIndex fs (shift F c)).isSome=true) : c∈eligible fs F := by
  cases he : findIndex fs (shift F c) with
  | none => simp [he] at hc
  | some q =>
    have h' : ((List.finRange n).find? (fun i => fs[i].c0==shift F c))=some q := he
    obtain ⟨hm,hq⟩ := find_sound _ _ h'
    have hh : fs[q].c0=shift F c := beq_iff_eq.mp hq
    unfold eligible
    apply List.mem_map.mpr
    exact ⟨q,hm,by rw [hh,inverseShift_shift_general F c hg]⟩

/-- Long sweeps terminate within exactly the original bound 4N+1 queue
pops for every input whose base frame has the declared Gram matrix. -/
theorem longWork_complete {n : Nat} (fs : Vector Frame n) (F : Frame) (k : Nat)
    (hg : gramValid F=true) : (longWork fs F k).queue=[] := by
  unfold longWork sweepWork
  apply loop_exhaustion k _ (eligible fs F) (fun c hc => mayExpand_eligible fs F hg c hc)
  unfold budgetMeasure
  simp [remaining_empty,eligible_length]
  omega

end HyperbolicBugma.SweepBound

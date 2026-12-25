import ContactLedger
import SweepBound

/-! The actual exact sweep expansion stores only a linear number of
open/frontier frames and linearly many contacts. Every stored coefficient
is bounded exponentially in the number of local transitions, i.e. has
linear binary bit length. -/
namespace HyperbolicBugma.SweepPayload
open HyperbolicBugma.Physical HyperbolicBugma.LocalGeometry HyperbolicBugma.RoomSweep
open HyperbolicBugma.FullGeometry HyperbolicBugma.CoefficientBound
open HyperbolicBugma.RoomTransport
open HyperbolicBugma.AlgebraPayload HyperbolicBugma.RadicalPayload HyperbolicBugma.ContactLedger

def cap (k M : Nat) := rootBudget (1260*M*4^k)

theorem rootBudget_mono {a b : Nat} (h : a≤b) : rootBudget a≤rootBudget b := by
  have hsq := Nat.mul_le_mul h h
  unfold rootBudget
  omega

theorem cap_mono (k : Nat) {a b : Nat} (h : a≤b) : cap k a≤cap k b := by
  unfold cap
  exact rootBudget_mono (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 1260 h))

structure Payload (k M : Nat) (w : SweepWork) : Prop where
  queue : ∀ f∈w.queue, fn f≤M
  seen : ∀ v∈w.seen, vn v≤M
  items : ∀ x∈w.items, vn x.1≤M ∧ rootBound (cap k M) x.2.1 ∧ rootBound (cap k M) x.2.2

theorem payload_mono {k M N : Nat} {w : SweepWork} (h : M≤N) (hw : Payload k M w) :
    Payload k N w := by
  refine ⟨fun f hf=>Nat.le_trans (hw.queue f hf) h,fun v hv=>Nat.le_trans (hw.seen v hv) h,?_⟩
  intro x hx
  obtain ⟨h1,h2,h3⟩ := hw.items x hx
  exact ⟨Nat.le_trans h1 h,rootBound_mono (cap_mono k h) h2,rootBound_mono (cap_mono k h) h3⟩

theorem neighbor_payload (F : Frame) (M : Nat) (hF : fn F≤M)
    (f : Frame) (hf : f∈neighborsFrames F) : fn f≤12*M := by
  obtain ⟨d,hd,he⟩ := List.mem_map.mp hf
  subst f
  exact Nat.le_trans (step_growth F d (List.mem_range.mp hd)) (Nat.mul_le_mul_left 12 hF)

theorem item_payload (k M : Nat) (F : Frame) (hF : fn F≤M)
    (x : Vec×Root×Root)
    (hx : x∈(exactContact F k).map (fun (a,b)=>(F.c0,a,b))) :
    vn x.1≤M ∧ rootBound (cap k M) x.2.1 ∧ rootBound (cap k M) x.2.2 := by
  obtain ⟨r,hr,he⟩ := List.mem_map.mp hx
  subst x
  obtain ⟨h1,h2⟩ := contact_roots_payload F k r hr
  have hM : rootBudget (contactBudget F k)≤cap k M := by exact cap_mono k hF
  exact ⟨Nat.le_trans (show vn F.c0≤fn F by unfold fn; omega) hF,
    rootBound_mono hM h1,rootBound_mono hM h2⟩

theorem sweepPayload_bound (k : Nat) (expand : Vec→Bool) (fuel M : Nat)
    (w : SweepWork) (hw : Payload k M w) :
    Payload k (12^fuel*M) (sweepLoop k expand fuel w) := by
  induction fuel generalizing w M with
  | zero => simpa [sweepLoop] using hw
  | succ fuel ih =>
    have he : 12^(fuel+1)*M=12^fuel*(12*M) := by rw [Nat.pow_succ,Nat.mul_assoc]
    rw [he]
    have hM : M≤12*M := by omega
    cases w with
    | mk queue seen items =>
      cases queue with
      | nil =>
        simp only [sweepLoop]
        have hp : 1≤12^fuel := by have h := Nat.pow_pos (a:=12) (n:=fuel) (by decide); omega
        exact payload_mono (Nat.le_trans hM (by simpa using Nat.mul_le_mul_right (12*M) hp)) hw
      | cons F fs =>
        simp only [sweepLoop]
        have hF := hw.queue F (List.mem_cons_self ..)
        have hq : ∀ f∈fs, fn f≤M := by
          intro f hf
          exact hw.queue f (List.mem_cons_of_mem F hf)
        split
        ·
          apply ih _ _
          refine ⟨fun f hf=>Nat.le_trans (hq f hf) hM,?_,?_⟩
          · intro v hv; exact Nat.le_trans (hw.seen v hv) hM
          · intro x hx
            obtain ⟨h1,h2,h3⟩ := hw.items x hx
            exact ⟨Nat.le_trans h1 hM,rootBound_mono (cap_mono k hM) h2,rootBound_mono (cap_mono k hM) h3⟩
        ·
          apply ih _ _
          refine ⟨?_,?_,?_⟩
          · intro f hf
            rcases List.mem_append.mp hf with hr|hr
            · exact Nat.le_trans (hq f hr) hM
            · split at hr
              · exact neighbor_payload F M hF f hr
              · simp at hr
          · intro v hv
            rcases List.mem_cons.mp hv with hv|hv
            · subst v
              exact Nat.le_trans (Nat.le_trans (show vn F.c0≤fn F by unfold fn; omega) hF) hM
            · exact Nat.le_trans (hw.seen v hv) hM
          · intro x hx
            rcases List.mem_append.mp hx with hx|hx
            · obtain ⟨h1,h2,h3⟩ := hw.items x hx
              exact ⟨Nat.le_trans h1 hM,rootBound_mono (cap_mono k hM) h2,rootBound_mono (cap_mono k hM) h3⟩
            · obtain ⟨h1,h2,h3⟩ := item_payload k M F hF x hx
              exact ⟨Nat.le_trans h1 hM,rootBound_mono (cap_mono k hM) h2,rootBound_mono (cap_mono k hM) h3⟩

theorem north_fold_bound (xs : List Nat) (F : Frame) :
    fn (xs.foldl (fun f _=>nextFrame f 0) F)≤12^xs.length*fn F := by
  induction xs generalizing F with
  | nil => simp
  | cons a xs ih =>
    simp only [List.foldl_cons,List.length_cons]
    calc
      _ ≤ 12^xs.length*fn (nextFrame F 0) := ih _
      _ ≤ 12^xs.length*(12*fn F) := Nat.mul_le_mul_left _ (step_growth F 0 (by decide))
      _ = _ := by rw [Nat.pow_succ,Nat.mul_assoc]

theorem northStart_bound (k : Nat) : fn (northStart k)≤12^k*3 := by
  unfold northStart
  simpa [origin_norm] using north_fold_bound (List.range k) HyperbolicBugma.RoomTransport.origin

theorem long_payload {n : Nat} (fs : Vector Frame n) (F : Frame) (k : Nat) :
    Payload k (12^(4*n+1)*(12^k*3)) (longWork fs F k) := by
  unfold longWork sweepWork
  apply sweepPayload_bound
  refine ⟨?_,?_,?_⟩
  · intro v hv
    simp at hv; subst v
    exact northStart_bound k
  · intro v hv; simp at hv
  · intro x hx; simp at hx

theorem sweep_queue_seen_bound (k : Nat) (expand : Vec→Bool) (fuel : Nat)
    (w : SweepWork) :
    (sweepLoop k expand fuel w).queue.length≤w.queue.length+4*fuel ∧
    (sweepLoop k expand fuel w).seen.length≤w.seen.length+fuel := by
  induction fuel generalizing w with
  | zero => simp [sweepLoop]
  | succ f ih =>
    cases w with
    | mk queue seen items =>
      cases queue with
      | nil => simp [sweepLoop]
      | cons F fs =>
        simp only [sweepLoop]
        split
        · have H := ih ⟨fs,seen,items⟩
          simp at *
          omega
        ·
          let hits := exactContact F k
          let new : SweepWork := ⟨fs++(if !hits.isEmpty && expand F.c0 then neighborsFrames F else []),
            F.c0::seen,items++hits.map (fun (a,b)=>(F.c0,a,b))⟩
          have H := ih new
          have hnew : new.queue.length≤fs.length+4 := by
            change (fs++(if !hits.isEmpty && expand F.c0 then neighborsFrames F else [])).length≤_
            rw [List.length_append]
            split
            · simp [neighborsFrames]
            · simp
          change (sweepLoop k expand f new).queue.length≤(F::fs).length+4*(f+1) ∧
            (sweepLoop k expand f new).seen.length≤seen.length+(f+1)
          have hseen : new.seen.length=seen.length+1 := rfl
          simp only [List.length_cons] at *
          omega

end HyperbolicBugma.SweepPayload

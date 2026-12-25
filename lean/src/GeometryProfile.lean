import BaseAlgebra
import GeometryBitBudget
import RankPayload
import EvalPayload
import FollowScratch

/-! All data stored by a concrete exact geometry query have polynomial
length in the number of open cells N, and linear bit magnitude in N and
the encoded centre-coordinate bit length B. -/
namespace HyperbolicBugma.GeometryProfile
set_option maxRecDepth 100000
open HyperbolicBugma.Physical HyperbolicBugma.RoomSweep
open HyperbolicBugma.FullGeometry HyperbolicBugma.FullRules HyperbolicBugma.FullState
open HyperbolicBugma.CoefficientBound HyperbolicBugma.AlgebraPayload
open HyperbolicBugma.RadicalPayload HyperbolicBugma.ContactLedger HyperbolicBugma.ContactBound
open HyperbolicBugma.EdgeScratch HyperbolicBugma.EdgeScratchSharp HyperbolicBugma.SweepPayload HyperbolicBugma.SweepBound
open HyperbolicBugma.GeometryBitBudget HyperbolicBugma.BaseAlgebra HyperbolicBugma.RankPayload
open HyperbolicBugma.RadicalBitOps HyperbolicBugma.EvalPayload HyperbolicBugma.FollowScratch

def workOf {n : Nat} (fs : Vector Frame n) (F : Frame) (k : Nat) : SweepWork :=
  if k≤5 then shortWork k else longWork fs F k

def commonFuel (n : Nat) := 50000+4*n+1
def frameBits (n : Nat) := localFrameBits (commonFuel n) n
def rootBits (n : Nat) := localRootBits (commonFuel n) n
def scalarBits (n B : Nat) := 1000*(rootBits n)+1000+B

theorem fuel_ge_short (n : Nat) : 50000≤commonFuel n := by unfold commonFuel; omega
theorem fuel_ge_long (n : Nat) : 4*n+1≤commonFuel n := by unfold commonFuel; omega

theorem exactSweep_workOf {n : Nat} (fs : Vector Frame n) (p : Fin n)
    (d h : Facing) (k : Nat) :
    exactSweep fs p d h k = sortedEvents fs (base fs[p] d h) (ranked (workOf fs (base fs[p] d h) k).items) := by
  unfold exactSweep workOf shortEvents
  split <;> simp_all

theorem work_payload {n : Nat} (fs : Vector Frame n) (F : Frame) (k : Nat)
    (hk : k≤n) : Payload k (2^(frameBits n)) (workOf fs F k) := by
  unfold workOf
  split
  · unfold shortWork
    have H := sweepWork_bits k 50000 (fun _=>true)
    have he : localFrameBits 50000 k≤frameBits n := by simp [frameBits,localFrameBits,commonFuel]; omega
    exact payload_mono (Nat.pow_le_pow_right (by decide) he) H
  · have H := longWork_bits fs F k
    have he : localFrameBits (4*n+1) k≤frameBits n := by simp [frameBits,localFrameBits,commonFuel]; omega
    exact payload_mono (Nat.pow_le_pow_right (by decide) he) H

theorem work_roots {n : Nat} (fs : Vector Frame n) (F : Frame) (k : Nat) (hk : k≤n)
    (x : Vec×Root×Root) (hx : x∈(workOf fs F k).items) :
    rootBound (2^(rootBits n)) x.2.1 ∧ rootBound (2^(rootBits n)) x.2.2 := by
  obtain ⟨_,h1,h2⟩ := (work_payload fs F k hk).items x hx
  have H := cap_exp (M:=2^(frameBits n)) (B:=frameBits n) (Nat.le_refl _) k
  have he : 2*(frameBits n+2*k+11)+4≤rootBits n := by
    unfold rootBits localRootBits frameBits
    omega
  have H' := Nat.le_trans H (Nat.pow_le_pow_right (by decide) he)
  exact ⟨rootBound_mono H' h1,rootBound_mono H' h2⟩

theorem work_counts {n : Nat} (fs : Vector Frame n) (F : Frame) (k : Nat) :
    (workOf fs F k).queue.length≤1+4*commonFuel n ∧
    (workOf fs F k).seen.length≤commonFuel n ∧
    (workOf fs F k).items.length≤eventCap n := by
  unfold workOf
  split
  · rename_i hk
    have H := sweep_queue_seen_bound k (fun _=>true) 50000 ⟨[northStart k],[],[]⟩
    have HS : (shortWork k).queue.length≤1+4*50000 ∧ (shortWork k).seen.length≤50000 := by
      unfold shortWork sweepWork
      simpa only [List.length_cons,List.length_nil,Nat.zero_add,Nat.add_zero] using H
    have H' := short_bound_sharp ⟨k,by omega⟩
    unfold shortEvents at H'
    rw [ranked_length] at H'
    change (shortWork k).items.length≤144 at H'
    clear H
    have hF := fuel_ge_short n
    have he : 144≤eventCap n := Nat.le_max_left ..
    omega
  · have H := sweep_queue_seen_bound k (fun c=>(findIndex fs (shift F c)).isSome)
      (4*n+1) ⟨[northStart k],[],[]⟩
    have HS : (longWork fs F k).queue.length≤1+4*(4*n+1) ∧
      (longWork fs F k).seen.length≤4*n+1 := by
      unfold longWork sweepWork
      simpa only [List.length_cons,List.length_nil,Nat.zero_add,Nat.add_zero] using H
    clear H
    have H' := long_items_bound fs F k
    have hF := fuel_ge_long n
    have he : 20*(4*n+1)≤eventCap n := Nat.le_max_right ..
    omega

theorem short_zero_complete : (shortWork 0).queue=[] := by native_decide

theorem work_complete {n : Nat} (fs : Vector Frame n) (F : Frame) (k : Nat)
    (hg : gramValid F=true) : (workOf fs F k).queue=[] := by
  unfold workOf
  split
  · rename_i hk
    by_cases h0 : k=0
    · subst k
      exact short_zero_complete
    · have H : k∈[1,2,3,4,5] := by simp; omega
      have h := List.all_eq_true.mp shortTemplates_complete k H
      exact List.isEmpty_iff.mp h
  · exact longWork_complete fs F k hg

theorem source_time_contact_complete {n : Nat} (fs : Vector Frame n)
    (hf : ∀ i : Fin n, gramValid fs[i]=true)
    (p : Fin n) (d h : Facing) (k : Nat) :
    (workOf fs (base fs[p] d h) k).queue=[] :=
  work_complete fs _ k (baseGram fs[p] d h (hf p))

theorem global_contact_bits {n B : Nat} (fs : Vector Frame n) (F : Frame) (k : Nat)
    (hk : k≤n) (hF : fn F≤2^B) (x : Vec×Root×Root)
    (hx : x∈(workOf fs F k).items) :
    vn (shift F x.1)≤2^(B+frameBits n+1) := by
  have h := ((work_payload fs F k hk).items x hx).1
  have H := Nat.le_trans (shift_bound F x.1) (Nat.mul_le_mul (Nat.mul_le_mul_left 2 hF) h)
  calc
    _ ≤ 2*2^B*2^(frameBits n) := H
    _ = _ := by
      rw [Nat.mul_assoc,←Nat.pow_add,Nat.mul_comm]
      change 2^(B+frameBits n)*2^1=_
      rw [←Nat.pow_add]

theorem contact_poly_root_bits {n k : Nat} {F : Frame} (hk : k≤n)
    (hF : fn F≤2^(frameBits n)) (p : Poly) (hp : p∈contactPolys F k) :
    polyBound (2^(rootBits n)) p := by
  obtain ⟨h1,h2,h3⟩ := contactPolys_bound F k p hp
  have H := contact_cap_exp hF k
  have he : frameBits n+2*k+11≤rootBits n := by unfold rootBits localRootBits frameBits; omega
  have H' := Nat.le_trans H (Nat.pow_le_pow_right (by decide) he)
  exact ⟨Nat.le_trans h1 H',Nat.le_trans h2 H',Nat.le_trans h3 H'⟩

theorem all_geometry_compare_bits {n B : Nat} {a b : Root}
    (ha : rootBound (2^(rootBits n)) a) (hb : rootBound (2^(rootBits n)) b) :
    allBits (scalarBits n B) (cmpTemps a b) :=
  all_relax (A:=160*rootBits n+159) (by unfold scalarBits; omega) (cmp_bits ha hb)

theorem all_geometry_eval_bits {n B : Nat} {p : Poly} {r : Root}
    (hp : polyBound (2^(rootBits n)) p) (hr : rootBound (2^(rootBits n)) r) :
    allBits (scalarBits n B) (afterTemps p r) :=
  all_relax (A:=50*rootBits n+49) (by unfold scalarBits; omega) (after_bits hp hr)

/-- The sign comparator itself adds only another fixed linear factor.
The scalar budget is large enough for the signs of every cmp temporary. -/
theorem all_geometry_sign_bits {n B : Nat} {a b : Root}
    (ha : rootBound (2^(rootBits n)) a) (hb : rootBound (2^(rootBits n)) b)
    (c : Phi) (hc : c∈cmpTemps a b) :
    ∀ x∈signTemps c, IBits (scalarBits n B) x := by
  have H := cmp_bits ha hb c hc
  have H' := sign_bits H
  intro x hx
  apply iRelax (A:=6*(160*rootBits n+159)+8) _ (H' x hx)
  unfold scalarBits
  omega

end HyperbolicBugma.GeometryProfile

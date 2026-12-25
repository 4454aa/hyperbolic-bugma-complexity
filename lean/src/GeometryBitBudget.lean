import SweepPayload
import AddressBitBound

namespace HyperbolicBugma.GeometryBitBudget
open HyperbolicBugma.Physical HyperbolicBugma.RoomSweep
open HyperbolicBugma.CoefficientBound HyperbolicBugma.AlgebraPayload
open HyperbolicBugma.RadicalPayload HyperbolicBugma.ContactLedger HyperbolicBugma.SweepPayload
open HyperbolicBugma.FullGeometry

theorem frame_pow_bound (fuel k : Nat) :
    12^fuel*(12^k*3)≤2^(4*(fuel+k)+2) := by
  have hf : 12^fuel≤16^fuel := Nat.pow_le_pow_left (by decide) _
  have hk : 12^k≤16^k := Nat.pow_le_pow_left (by decide) _
  have h := Nat.mul_le_mul hf (Nat.mul_le_mul_right 3 hk)
  calc
    _ ≤ 16^fuel*(16^k*3) := h
    _ ≤ 16^fuel*(16^k*4) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by decide))
    _ = 2^(4*(fuel+k)+2) := by
      rw [←Nat.mul_assoc,←Nat.pow_add]
      change (2^4)^(fuel+k)*2^2=_
      rw [←Nat.pow_mul,←Nat.pow_add]

theorem contact_cap_exp {M B : Nat} (hM : M≤2^B) (k : Nat) :
    1260*M*4^k≤2^(B+2*k+11) := by
  calc
    _ ≤ 2048*2^B*4^k := Nat.mul_le_mul_right (4^k) (Nat.mul_le_mul (by decide) hM)
    _ = _ := by
      change 2^11*2^B*(2^2)^k=_
      rw [←Nat.pow_mul,←Nat.pow_add,←Nat.pow_add]
      congr 1
      omega

theorem root_budget_exp {P E : Nat} (h : P≤2^E) :
    rootBudget P≤2^(2*E+4) := by
  have hp : P*P≤2^(2*E) := by
    have h' := Nat.mul_le_mul h h
    rwa [←Nat.pow_add,show E+E=2*E by omega] at h'
  have ht : P≤2^(2*E) :=
    Nat.le_trans h (Nat.pow_le_pow_right (by decide) (by omega))
  have hpos : 0<2^(2*E) := Nat.pow_pos (by decide)
  unfold rootBudget
  rw [Nat.pow_add]
  change 10*(P*P)+2*P+3≤2^(2*E)*16
  omega

theorem cap_exp {M B : Nat} (hM : M≤2^B) (k : Nat) :
    cap k M≤2^(2*(B+2*k+11)+4) :=
  root_budget_exp (contact_cap_exp hM k)

def localFrameBits (fuel k : Nat) := 4*(fuel+k)+2
def localRootBits (fuel k : Nat) := 2*(localFrameBits fuel k+2*k+11)+4

theorem sweepWork_payload (k fuel : Nat) (expand : Vec→Bool) :
    Payload k (12^fuel*(12^k*3)) (sweepWork k fuel expand) := by
  unfold sweepWork
  apply sweepPayload_bound
  refine ⟨?_,?_,?_⟩
  · intro f hf
    simp at hf
    subst f
    exact northStart_bound k
  · intro v hv; simp at hv
  · intro x hx; simp at hx

theorem sweepWork_bits (k fuel : Nat) (expand : Vec→Bool) :
    Payload k (2^(localFrameBits fuel k)) (sweepWork k fuel expand) :=
  payload_mono (frame_pow_bound fuel k) (sweepWork_payload k fuel expand)

theorem sweepWork_root_bits (k fuel : Nat) (expand : Vec→Bool)
    (x : Vec×Root×Root) (hx : x∈(sweepWork k fuel expand).items) :
    rootBound (2^(localRootBits fuel k)) x.2.1 ∧
    rootBound (2^(localRootBits fuel k)) x.2.2 := by
  obtain ⟨_,h1,h2⟩ := (sweepWork_bits k fuel expand).items x hx
  have hC := cap_exp (M:=2^(localFrameBits fuel k)) (B:=localFrameBits fuel k) (Nat.le_refl _) k
  exact ⟨rootBound_mono hC h1,rootBound_mono hC h2⟩

theorem longWork_bits {n : Nat} (fs : Vector Frame n) (F : Frame) (k : Nat) :
    Payload k (2^(localFrameBits (4*n+1) k)) (longWork fs F k) := by
  unfold longWork
  exact sweepWork_bits k (4*n+1) _

theorem longWork_root_bits {n : Nat} (fs : Vector Frame n) (F : Frame) (k : Nat)
    (x : Vec×Root×Root) (hx : x∈(longWork fs F k).items) :
    rootBound (2^(localRootBits (4*n+1) k)) x.2.1 ∧
    rootBound (2^(localRootBits (4*n+1) k)) x.2.2 := by
  unfold longWork at hx
  exact sweepWork_root_bits k (4*n+1) _ x hx

theorem shortWork_root_bits (k : Nat) (x : Vec×Root×Root) (hx : x∈(shortWork k).items) :
    rootBound (2^(localRootBits 50000 k)) x.2.1 ∧ rootBound (2^(localRootBits 50000 k)) x.2.2 := by
  unfold shortWork at hx
  exact sweepWork_root_bits k 50000 _ x hx

end HyperbolicBugma.GeometryBitBudget

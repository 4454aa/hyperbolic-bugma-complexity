import GeometryProfile
import FullSearch
import AddressBitBound

/-! A concrete binary workspace budget for the finite-state reachability
algorithm, with separate address resolution, one edge, and midpoint
search control. The generous constants allow independent copies of every
listed fixed-width record and a stack of N heart/ray frames. -/
namespace HyperbolicBugma.WorkspaceCount
open HyperbolicBugma.GeometryProfile HyperbolicBugma.FollowScratch
open HyperbolicBugma.FullSearch HyperbolicBugma.SpaceBound
open HyperbolicBugma.GeometryBitBudget HyperbolicBugma.AddressCoefficients

def geometryRecords (n : Nat) := 40*(commonFuel n+1)^2
def ruleRecords (n : Nat) := 20*(n+1)^2*(eventCap n+1)
def recordCap (n : Nat) := geometryRecords n+ruleRecords n+n+1
def edgeWorkspace (n B : Nat) := 64*recordCap n*(scalarBits n B+bits n+1)*(n+1)
def preprocessBits (n B : Nat) := 64*(n+1)*(4*B+20)
def searchBits (n : Nat) := (4*bits n+16)*(bits n+2)
def workspace (n B : Nat) := preprocessBits n B+edgeWorkspace n (4*B+17)+searchBits n

theorem eventCap_le (n : Nat) : eventCap n≤144*(n+1) := by
  unfold eventCap
  exact Nat.max_le.mpr ⟨by omega,by omega⟩

theorem fuel_le (n : Nat) : commonFuel n+1≤50006*(n+1) := by unfold commonFuel; omega

theorem geom_records_le (n : Nat) : geometryRecords n≤100024001440*(n+1)^2 := by
  have H := Nat.mul_le_mul (fuel_le n) (fuel_le n)
  simp only [Nat.pow_succ,Nat.pow_zero,Nat.one_mul] at *
  unfold geometryRecords
  rw [Nat.pow_succ,Nat.pow_succ,Nat.pow_zero,Nat.one_mul]
  calc
    _ ≤ 40*((50006*(n+1))*(50006*(n+1))) := Nat.mul_le_mul_left 40 H
    _ = 100024001440*((n+1)*(n+1)) := by
      calc
        _ = (40*50006*50006)*((n+1)*(n+1)) := by ac_rfl
        _ = _ := rfl

theorem rule_records_le (n : Nat) : ruleRecords n≤2900*(n+1)^3 := by
  have he : eventCap n+1≤145*(n+1) := by have H := eventCap_le n; omega
  unfold ruleRecords
  calc
    _ ≤ 20*(n+1)^2*(145*(n+1)) := Nat.mul_le_mul_left _ he
    _ = 2900*(n+1)^3 := by
      rw [show (n+1)^3=(n+1)^2*(n+1) by rw [Nat.pow_succ]]
      calc
        _ = (20*145)*((n+1)^2*(n+1)) := by ac_rfl
        _ = _ := rfl

theorem record_cap_le (n : Nat) : recordCap n≤101000000000*(n+1)^3 := by
  have hG := geom_records_le n
  have hR := rule_records_le n
  have hp : (n+1)^2≤(n+1)^3 := Nat.pow_le_pow_right (by omega) (by decide)
  have hG' := Nat.le_trans hG (Nat.mul_le_mul_left _ hp)
  have hN : n+1≤(n+1)^3 := by
    have H : (n+1)^1≤(n+1)^3 := Nat.pow_le_pow_right (by omega) (by decide)
    simpa using H
  unfold recordCap
  omega

theorem rootBits_le (n : Nat) : rootBits n≤400038*(n+1) := by
  unfold rootBits localRootBits localFrameBits commonFuel
  omega

theorem scalar_le (n B : Nat) : scalarBits n (4*B+17)+bits n+1≤400050000*(n+B+1) := by
  have h := rootBits_le n
  unfold scalarBits bits
  omega

theorem edge_workspace_le (n B : Nat) :
    edgeWorkspace n (4*B+17)≤10000000000000000000000*(n+B+1)^5 := by
  let L := n+B+1
  have hL : n+1≤L := by unfold L; omega
  have hR : recordCap n≤101000000000*L^3 :=
    Nat.le_trans (record_cap_le n) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hL _))
  have hS : scalarBits n (4*B+17)+bits n+1≤400050000*L := scalar_le n B
  unfold edgeWorkspace
  change 64*recordCap n*(scalarBits n (4*B+17)+bits n+1)*(n+1)≤10000000000000000000000*L^5
  calc
    _ ≤ 64*(101000000000*L^3)*(400050000*L)*L :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 64 hR) hS) hL
    _ = (64*101000000000*400050000)*L^5 := by
      rw [show L^5=(L^3*L)*L by rw [Nat.pow_succ,Nat.pow_succ]]
      ac_rfl
    _ ≤ _ := Nat.mul_le_mul_right _ (by decide)

theorem preprocess_le (n B : Nat) : preprocessBits n B≤1280*(n+B+1)^2 := by
  let L := n+B+1
  have h1 : n+1≤L := by unfold L; omega
  have h2 : 4*B+20≤20*L := by unfold L; omega
  unfold preprocessBits
  change 64*(n+1)*(4*B+20)≤1280*L^2
  calc
    _ ≤ (64*L)*(20*L) := Nat.mul_le_mul (Nat.mul_le_mul_left _ h1) h2
    _ = 1280*L^2 := by
      rw [Nat.pow_succ,Nat.pow_one]
      calc
        _ = (64*20)*(L*L) := by ac_rfl
        _ = _ := rfl

theorem search_le (n B : Nat) : searchBits n≤320*(n+B+1)^2 := by
  let L := n+B+1
  have h1 : 4*bits n+16≤40*L := by unfold bits L; omega
  have h2 : bits n+2≤8*L := by unfold bits L; omega
  unfold searchBits
  change (4*bits n+16)*(bits n+2)≤320*L^2
  calc
    _ ≤ (40*L)*(8*L) := Nat.mul_le_mul h1 h2
    _ = 320*L^2 := by
      rw [Nat.pow_succ,Nat.pow_one]
      calc
        _ = (40*8)*(L*L) := by ac_rfl
        _ = _ := rfl

/-- Explicit polynomial workspace majorant, in terms of the open-cell count
and binary centre coefficient size. This counts the payload and the
specified deterministic evaluator's bounded stack, not its running time. -/
theorem workspace_polynomial (n B : Nat) :
    workspace n B≤100000000000000000000000*(n+B+1)^5 := by
  let L := n+B+1
  have hp : L^2≤L^5 := Nat.pow_le_pow_right (by unfold L; omega) (by decide)
  have h1 := Nat.le_trans (preprocess_le n B) (Nat.mul_le_mul_left _ hp)
  have h2 := edge_workspace_le n B
  change edgeWorkspace n (4*B+17)≤10000000000000000000000*L^5 at h2
  have h3 := Nat.le_trans (search_le n B) (Nat.mul_le_mul_left _ hp)
  unfold workspace
  change preprocessBits n B+edgeWorkspace n (4*B+17)+searchBits n≤100000000000000000000000*L^5
  omega

end HyperbolicBugma.WorkspaceCount

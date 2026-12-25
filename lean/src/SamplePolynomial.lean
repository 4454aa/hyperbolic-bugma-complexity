import SampleTransfer
import FieldMetric

namespace HyperbolicBugma.SamplePolynomial
open HyperbolicBugma.Physical HyperbolicBugma.Periodic HyperbolicBugma.AddressCoefficients
open HyperbolicBugma.DistanceCoefficient HyperbolicBugma.ExactVoronoi HyperbolicBugma.QuadraticOrder
open HyperbolicBugma.PhiInequalities HyperbolicBugma.SampleMargins HyperbolicBugma.SampleTransfer
open HyperbolicBugma.FieldSampleApprox HyperbolicBugma.SampleBracket HyperbolicBugma.RationalHyperboloid
open HyperbolicBugma.CoefficientBound HyperbolicBugma.LorentzCone HyperbolicBugma.FieldMetric
open HyperbolicBugma.RoomTransport HyperbolicBugma.ActualNearest HyperbolicBugma.BoundedCenterSearch

/-- Absolute coordinate bound including the denominator. -/
def Small (B : Nat) (p : RationalPoint) : Prop :=
  p.x.natAbs≤B ∧ p.y.natAbs≤B ∧ p.d.natAbs≤B

theorem abs_h1 {B : Nat} {p : RationalPoint} (hp : Small B p) :
    (h1 p).natAbs≤2*(B*B) := by
  unfold h1
  rw [Int.natAbs_mul,Int.natAbs_mul,show (2:Int).natAbs=2 by decide]
  have hh := Nat.mul_le_mul hp.1 hp.2.2
  have hh' := Nat.mul_le_mul_left 2 hh
  rwa [←Nat.mul_assoc] at hh'

theorem abs_h2 {B : Nat} {p : RationalPoint} (hp : Small B p) :
    (h2 p).natAbs≤3*(B*B) := by
  unfold h2
  have h1:=Int.natAbs_sub_le (p.x*p.x+p.y*p.y) (p.d*p.d)
  have h2:=Int.natAbs_add_le (p.x*p.x) (p.y*p.y)
  simp only [Int.natAbs_mul] at h1 h2
  have hx := Nat.mul_le_mul hp.1 hp.1
  have hy := Nat.mul_le_mul hp.2.1 hp.2.1
  have hd := Nat.mul_le_mul hp.2.2 hp.2.2
  omega

theorem spatial_size {B : Nat} {p r : RationalPoint} (hp : Small B p) (hr : Small B r) :
    (spatial p r).natAbs≤13*((B*B)*(B*B)) := by
  unfold spatial
  have h:=Int.natAbs_add_le (h1 p*h1 r) (h2 p*h2 r)
  rw [Int.natAbs_mul,Int.natAbs_mul] at h
  have hA:=Nat.mul_le_mul (abs_h1 hp) (abs_h1 hr)
  have hB:=Nat.mul_le_mul (abs_h2 hp) (abs_h2 hr)
  have he1 : 2*(B*B)*(2*(B*B))=4*((B*B)*(B*B)) := by rw [show (4:Nat)=2*2 by decide]; ac_rfl
  have he2 : 3*(B*B)*(3*(B*B))=9*((B*B)*(B*B)) := by rw [show (9:Nat)=3*3 by decide]; ac_rfl
  rw [he1] at hA
  rw [he2] at hB
  omega

def precision (B : Nat) : Nat := 78*((B*B)*(B*B))+1

theorem precision_pos (B : Nat) : 1≤precision B := by unfold precision; omega

theorem precision_enough {B : Nat} {p r : RationalPoint} (hp : Small B p) (hr : Small B r) :
    6*((spatial p r).natAbs:Int)≤(precision B:Int) := by
  have h:=spatial_size hp hr
  have hm : 6*(spatial p r).natAbs≤precision B := by unfold precision; omega
  have he : (6:Int)*((spatial p r).natAbs:Int)=((6*(spatial p r).natAbs:Nat):Int) := by simp
  rw [he]
  omega

theorem uniform_scale (B : Nat) : ∃ q : Nat,q≤precision B ∧
    NN (defect (precision B) q) ∧ Lt (defect (precision B) q) (Z (4*(precision B:Int)+2)) ∧
    ∀ p r : RationalPoint,Small B p→Small B r→6*((spatial p r).natAbs:Int)≤(precision B:Int) := by
  obtain ⟨q,hq,hd,hδ⟩:=small_defect (precision B)
  exact ⟨q,hq,hd,hδ,fun _ _=>precision_enough⟩

theorem time_size {B : Nat} {p : RationalPoint} (hp : Small B p) :
    time p≤3*((B:Int)*(B:Int)) := by
  unfold time
  have hx := Nat.mul_le_mul hp.1 hp.1
  have hy := Nat.mul_le_mul hp.2.1 hp.2.1
  have hd := Nat.mul_le_mul hp.2.2 hp.2.2
  have hsq (a : Int) : a*a=(a.natAbs:Int)*(a.natAbs:Int) := by
    have h:=Int.natAbs_of_nonneg (intSq_nonneg a)
    rw [Int.natAbs_mul,Int.natCast_mul] at h
    exact h.symm
  rw [hsq p.x,hsq p.y,hsq p.d]
  have hx' : (p.x.natAbs:Int)*(p.x.natAbs:Int)≤(B:Int)*(B:Int) := by
    exact Int.mul_self_le_mul_self (by omega) (by have :=hp.1; omega)
  have hy' : (p.y.natAbs:Int)*(p.y.natAbs:Int)≤(B:Int)*(B:Int) := by
    exact Int.mul_self_le_mul_self (by omega) (by have :=hp.2.1; omega)
  have hd' : (p.d.natAbs:Int)*(p.d.natAbs:Int)≤(B:Int)*(B:Int) := by
    exact Int.mul_self_le_mul_self (by omega) (by have :=hp.2.2; omega)
  omega

theorem field_origin_bound {B : Nat} {p : RationalPoint} (hp : Small B p)
    {n q : Int} (hn : 1≤n) (hd : NN (defect n q)) :
    closeSq (3*n*(B:Int)*(B:Int)) unitK (fieldSample p n q) := by
  let w:=fieldSample p n q
  let K:=3*n*(B:Int)*(B:Int)
  have hk : 0≤K := Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (by decide) (by omega)) (by omega)) (by omega)
  obtain ⟨hwp,hnw⟩ := sample_valid p (show 0<n by omega) hd
  have htime : n*time p≤K := by
    have hh := Int.mul_le_mul_of_nonneg_left (time_size hp) (by omega : 0≤n)
    unfold K; simpa only [Int.mul_assoc,Int.mul_comm,Int.mul_left_comm] using hh
  have hdot : dot unitK w=Z (n*time p) := by rw [TailSeparation.dot_swap,dot_unit_right]; rfl
  have h0 : Le (dot unitK w) (Z K) := by rw [hdot]; exact le_z htime
  have h0' := le_sq h0 (Or.inr (future_product unitK_future (sample_future hwp hnw))) (integer_nn _ hk)
  rw [z_sq] at h0'
  unfold closeSq
  rw [show dot unitK unitK=Phi.one by decide,pone_mul]
  have hN : Le Phi.one (dot w w) := hnw
  have hN' := le_mul_left hN (integer_nn (K*K) (intSq_nonneg _))
  change Le ((Z (K*K)).mul Phi.one) _ at hN'
  rw [pmul_one] at hN'
  exact le_trans h0' hN'

/-- All actual lattice cells in a fixed-radius sample tube have polynomial
    coefficient magnitude in the global rational chart bound B.  This
    proves the logarithmic address bit budget without real arithmetic. -/
theorem tube_center_bound {B : Nat} {p : RationalPoint} (hp : Small B p)
    {n q : Int} (hn : 1≤n) (hd : NN (defect n q))
    {a : Vec} (ha : dot a a=Phi.one) (hap : a.k.positive=true)
    (htube : closeSq 192 a (fieldSample p n q)) :
    vn a≤100*((1152*n.natAbs*B*B)+2)*((1152*n.natAbs*B*B)+2) := by
  obtain ⟨hwp,hnw⟩ := sample_valid p (show 0<n by omega) hd
  have hF := center_future ha hap
  have hW := sample_future hwp hnw
  have h0 := field_origin_bound hp hn hd
  have hclose := close_triangle unitK_future hW hF h0 (close_symm htube)
  let M : Nat := 1152*n.natAbs*B*B
  have hM : (M:Int)=2*(3*n*(B:Int)*(B:Int))*192 := by
    unfold M
    rw [Int.natCast_mul,Int.natCast_mul,Int.natCast_mul,Int.natAbs_of_nonneg (by omega)]
    simp only [Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]
    congr
    <;> omega
  have hpos : 0<M := by
    unfold M
    have hB : 0<B := by
      have hd:=p.dpos
      have hD:=hp.2.2
      omega
    exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) (by omega)) hB) hB
  rw [←hM] at hclose
  have hle := close_center_le unitK_future hF (by decide) ha (by omega : (0:Int)<M) hclose
  rw [TailSeparation.dot_swap,dot_unit_right] at hle
  have hf:=nn_not_negative hle
  rw [neg_sub_swap] at hf
  exact center_radius_coeff ha hap hf

end HyperbolicBugma.SamplePolynomial

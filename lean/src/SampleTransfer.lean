import SampleMargins

namespace HyperbolicBugma.SampleTransfer
open HyperbolicBugma.Physical HyperbolicBugma.Periodic HyperbolicBugma.AddressCoefficients
open HyperbolicBugma.DistanceCoefficient HyperbolicBugma.ExactVoronoi HyperbolicBugma.QuadraticOrder
open HyperbolicBugma.PhiInequalities HyperbolicBugma.FieldSampleApprox HyperbolicBugma.SampleMargins
open HyperbolicBugma.RationalHyperboloid

theorem hnum_ge (p r : RationalPoint) : weight p*weight r≤2*hnum p r := by
  rw [weight_product]
  unfold hnum hden
  have hx:=intSq_nonneg (p.x*r.d-r.x*p.d)
  have hy:=intSq_nonneg (p.y*r.d-r.y*p.d)
  omega

theorem pairWeight_pos (p r : RationalPoint) : 0<weight p*weight r :=
  Int.mul_pos (weight_pos p) (weight_pos r)

theorem nn_sample_dot {n q : Int} (hn : 1≤n) (hd : NN (defect n q))
    (hs : Lt (defect n q) (Z (4*n+2))) (p r : RationalPoint)
    (hsp : 6*((spatial p r).natAbs:Int)≤n) :
    NN (dot (fieldSample p n q) (fieldSample r n q)) := by
  have hp:=pairWeight_pos p r
  have hm := hnum_ge p r
  have hn2 := Int.mul_nonneg (by omega : 0≤n) (by omega : 0≤n)
  have he := Int.mul_le_mul_of_nonneg_left (by omega : 1≤2*hnum p r) hn2
  simp only [Int.mul_one] at he
  exact le_nonneg (integer_nn _ (by omega)) (dot_interval hn hd hs p r hsp).1

/-- The chart's t-close samples become uniformly close homogeneous
    integral points: normalized dot product at most 3.  The same bracket
    and scale may be used for every sample in a network. -/
theorem transfer_close {n q : Int} (hn : 1≤n) (hd : NN (defect n q))
    (hs : Lt (defect n q) (Z (4*n+2))) (p r : RationalPoint)
    (hp : 6*((spatial p p).natAbs:Int)≤n) (hr : 6*((spatial r r).natAbs:Int)≤n)
    (hpr : 6*((spatial p r).natAbs:Int)≤n)
    (hclose : 2*hnum p r≤2*(weight p*weight r)) :
    closeSq 3 (fieldSample p n q) (fieldSample r n q) := by
  let W:=weight p*weight r
  let T:=n*n*W
  have hW := pairWeight_pos p r
  have hn2 := Int.mul_pos (by omega : 0<n) (by omega : 0<n)
  have hT : 0<T := Int.mul_pos hn2 hW
  have h1 := dot_interval hn hd hs p r hpr
  have hm1 := Int.mul_le_mul_of_nonneg_left hclose (by omega : 0≤n*n)
  have hm2 := Int.mul_le_mul_of_nonneg_left (show 1≤W by exact (by omega : 1≤weight p*weight r)) (by omega : 0≤n*n)
  have he1 : n*n*(2*W)=2*T := by unfold T; ac_rfl
  rw [he1] at hm1
  simp only [Int.mul_one] at hm2
  have hbound : Le (dot (fieldSample p n q) (fieldSample r n q)) (Z (3*T)) :=
    le_trans h1.2 (le_z (by change n*n*(2*hnum p r)+n*n≤3*T; omega))
  have hsq:=le_sq hbound (nn_sample_dot hn hd hs p r hpr) (integer_nn _ (by omega))
  rw [z_sq,show (3*T)*(3*T)=9*(T*T) by rw [show (9:Int)=3*3 by decide]; ac_rfl] at hsq
  have hN := (normProduct_interval hn hd hs p r hp hr).1
  change Le (Z (T*T)) _ at hN
  have hN' := le_mul_left hN (integer_nn 9 (by decide))
  change Le ((Z 9).mul (Z (T*T))) _ at hN'
  rw [z_mul] at hN'
  exact le_trans hsq hN'

/-- A chart separation exceeding 4B in normalized dot survives the
    homogeneous field approximation as a separation exceeding B. -/
theorem transfer_far {n q B : Int} (hn : 1≤n) (hd : NN (defect n q))
    (hs : Lt (defect n q) (Z (4*n+2))) (p r : RationalPoint)
    (hp : 6*((spatial p p).natAbs:Int)≤n) (hr : 6*((spatial r r).natAbs:Int)≤n)
    (hpr : 6*((spatial p r).natAbs:Int)≤n)
    (hB : 1≤B) (hfar : 4*B*(weight p*weight r)<2*hnum p r) :
    farSq B (fieldSample p n q) (fieldSample r n q) := by
  let W:=weight p*weight r
  let T:=n*n*W
  have hW := pairWeight_pos p r
  have hn2 := Int.mul_pos (by omega : 0<n) (by omega : 0<n)
  have hT : 0<T := Int.mul_pos hn2 hW
  have h1 := dot_interval hn hd hs p r hpr
  have hm := Int.mul_le_mul_of_nonneg_left (show 4*B*W+1≤2*hnum p r by change 4*B*(weight p*weight r)+1≤_; omega) (by omega : 0≤n*n)
  rw [Int.mul_add,Int.mul_one,show n*n*(4*B*W)=4*B*T by unfold T; ac_rfl] at hm
  have h2 : Le (Z (4*B*T)) (dot (fieldSample p n q) (fieldSample r n q)) :=
    le_trans (le_z (by omega)) h1.1
  have hpos := Int.mul_pos (Int.mul_pos (by decide : 0<(4:Int)) (show 0<B by omega)) hT
  have hsq := le_sq h2 (integer_nn _ (by omega)) (nn_sample_dot hn hd hs p r hpr)
  rw [z_sq,show (4*B*T)*(4*B*T)=16*(B*B)*(T*T) by rw [show (16:Int)=4*4 by decide]; ac_rfl] at hsq
  have hnorm := (normProduct_interval hn hd hs p r hp hr).2
  change Le _ (Z (4*(T*T))) at hnorm
  have hN := le_mul_left hnorm (integer_nn (B*B) (intSq_nonneg _))
  change Le _ ((Z (B*B)).mul (Z (4*(T*T)))) at hN
  rw [z_mul,show B*B*(4*(T*T))=4*(B*B)*(T*T) by ac_rfl] at hN
  have hBT := Int.mul_pos (Int.mul_pos (show 0<B by omega) (show 0<B by omega)) (Int.mul_pos hT hT)
  have hstrict : Lt (Z (4*(B*B)*(T*T))) (Z (16*(B*B)*(T*T))) := by
    apply lt_z
    simpa only [Int.mul_assoc] using Int.mul_lt_mul_of_pos_right (by decide : (4:Int)<16) hBT
  exact lt_trans_le (le_trans_lt hN hstrict) hsq

end HyperbolicBugma.SampleTransfer

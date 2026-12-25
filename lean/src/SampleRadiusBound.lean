import SampleTransfer

namespace HyperbolicBugma.SampleRadiusBound
open HyperbolicBugma.Physical HyperbolicBugma.Periodic HyperbolicBugma.AddressCoefficients
open HyperbolicBugma.DistanceCoefficient HyperbolicBugma.ExactVoronoi HyperbolicBugma.QuadraticOrder
open HyperbolicBugma.PhiInequalities HyperbolicBugma.FieldSampleApprox HyperbolicBugma.SampleMargins
open HyperbolicBugma.RationalHyperboloid


open HyperbolicBugma.SampleTransfer
theorem transfer_close_bound {n q B : Int} (hn : 1≤n) (hd : NN (defect n q))
    (hs : Lt (defect n q) (Z (4*n+2))) (p r : RationalPoint)
    (hp : 6*((spatial p p).natAbs:Int)≤n) (hr : 6*((spatial r r).natAbs:Int)≤n)
    (hpr : 6*((spatial p r).natAbs:Int)≤n)
    (hB : 1≤B) (hclose : 2*hnum p r≤B*(weight p*weight r)) :
    closeSq (B+1) (fieldSample p n q) (fieldSample r n q) := by
  let W:=weight p*weight r
  let T:=n*n*W
  have hW := pairWeight_pos p r
  have hn2 := Int.mul_pos (by omega : 0<n) (by omega : 0<n)
  have hT : 0<T := Int.mul_pos hn2 hW
  have h1 := dot_interval hn hd hs p r hpr
  have hm1 := Int.mul_le_mul_of_nonneg_left hclose (by omega : 0≤n*n)
  have hm2 := Int.mul_le_mul_of_nonneg_left (show 1≤W by exact (by omega : 1≤weight p*weight r)) (by omega : 0≤n*n)
  have he1 : n*n*(B*W)=B*T := by unfold T; ac_rfl
  rw [he1] at hm1
  simp only [Int.mul_one] at hm2
  have hbound : Le (dot (fieldSample p n q) (fieldSample r n q)) (Z ((B+1)*T)) :=
    le_trans h1.2 (le_z (by
      change n*n*(2*hnum p r)+n*n≤(B+1)*T
      have hm2' : n*n≤T := hm2
      rw [Int.add_mul,Int.one_mul]
      exact Int.add_le_add hm1 hm2'))
  have hsq:=le_sq hbound (nn_sample_dot hn hd hs p r hpr) (integer_nn _ (Int.mul_nonneg (by omega) (by omega)))
  rw [z_sq,show ((B+1)*T)*((B+1)*T)=(B+1)*(B+1)*(T*T) by ac_rfl] at hsq
  have hN := (normProduct_interval hn hd hs p r hp hr).1
  change Le (Z (T*T)) _ at hN
  have hN' := le_mul_left hN (integer_nn ((B+1)*(B+1)) (intSq_nonneg _))
  change Le ((Z ((B+1)*(B+1))).mul (Z (T*T))) _ at hN'
  rw [z_mul] at hN'
  exact le_trans hsq hN'


end HyperbolicBugma.SampleRadiusBound

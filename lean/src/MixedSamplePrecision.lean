import FieldMetric
import SampleTransfer

namespace HyperbolicBugma.MixedSamplePrecision
open HyperbolicBugma.Physical HyperbolicBugma.Periodic HyperbolicBugma.AddressCoefficients
open HyperbolicBugma.DistanceCoefficient HyperbolicBugma.ExactVoronoi HyperbolicBugma.QuadraticOrder
open HyperbolicBugma.PhiInequalities HyperbolicBugma.SampleBracket HyperbolicBugma.FieldSampleApprox
open HyperbolicBugma.SampleMargins HyperbolicBugma.FieldMetric HyperbolicBugma.LorentzCone
open HyperbolicBugma.RationalHyperboloid

/-- Two independent rational lower brackets on 1/sqrt(phi). -/
def mixedDefect (n q m r : Int) : Phi := ⟨n*m,-(q*r)⟩

theorem mixed_defect_symm (n q m r : Int) :
    mixedDefect n q m r=mixedDefect m r n q := by
  apply phi_ext <;> simp [mixedDefect,Int.mul_comm]

theorem mixed_field_dot (p s : RationalPoint) (n q m r : Int) :
    dot (fieldSample p n q) (fieldSample s m r)=
      (Z (n*m*(2*hnum p s))).add ((mixedDefect n q m r).mul (Z (spatial p s))) := by
  have he:=chart_identity p s
  apply phi_ext
  · simp [dot,fieldSample,mixedDefect,Z,Phi.mul,Phi.add,Phi.sub,phi,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]
    have hm:=congrArg (fun x=>n*m*x) he
    change n*m*(time p*time s-spatial p s)=n*m*(2*hnum p s) at hm
    simp only [Int.mul_sub] at hm
    simp only [Int.mul_assoc,Int.mul_comm,Int.mul_left_comm] at hm
    omega
  · simp [dot,fieldSample,mixedDefect,Z,spatial,Phi.mul,Phi.add,Phi.sub,phi,
      Int.mul_assoc,Int.mul_comm,Int.mul_left_comm,Int.mul_add,Int.add_mul,Int.neg_mul,Int.mul_neg] <;> omega

theorem mixed_upper_aux {n q m r s W : Int} (hn : 1≤n) (hm : 1≤m) (hq : 0≤q)
    (hqr : m*q≤n*r) (hs : 0≤s)
    (herr : Le ((defect n q).mul (Z s)) (Z (n*n*W))) :
    Le ((mixedDefect n q m r).mul (Z s)) (Z (n*m*W)) := by
  have hn0 : 0≤n := by omega
  have hm0 : 0≤m := by omega
  have hmq : 0≤m*q := Int.mul_nonneg hm0 hq
  have hg:=Int.mul_nonneg hmq (show 0≤n*r-m*q by omega)
  have h0 : Le ((mixedDefect n q m r).mul (Z (n*m))) ((defect n q).mul (Z (m*m))) := by
    unfold Le
    have he : ((defect n q).mul (Z (m*m))).sub
        ((mixedDefect n q m r).mul (Z (n*m))) =
        phi.mul (Z (m*q*(n*r-m*q))) := by
      apply phi_ext <;> simp [mixedDefect,defect,Z,Phi.mul,Phi.sub,phi,
        Int.mul_assoc,Int.mul_comm,Int.mul_left_comm,Int.mul_sub,Int.sub_mul,Int.mul_neg,Int.neg_mul] <;> omega
    rw [he]
    exact nn_mul (Or.inr (by decide)) (integer_nn _ hg)
  have h1:=le_mul_right h0 (integer_nn s hs)
  have h2:=le_mul_right herr (integer_nn _ (intSq_nonneg m))
  have hl : ((mixedDefect n q m r).mul (Z (n*m))).mul (Z s)=
      ((mixedDefect n q m r).mul (Z s)).mul (Z (n*m)) := by
    simp only [pmul_assoc]; rw [pmul_comm (Z (n*m)) (Z s)]
  have hr : ((defect n q).mul (Z (m*m))).mul (Z s)=
      ((defect n q).mul (Z s)).mul (Z (m*m)) := by
    simp only [pmul_assoc]; rw [pmul_comm (Z (m*m)) (Z s)]
  change Le (((mixedDefect n q m r).mul (Z (n*m))).mul (Z s)) (((defect n q).mul (Z (m*m))).mul (Z s)) at h1
  change Le (((defect n q).mul (Z s)).mul (Z (m*m))) ((Z (n*n*W)).mul (Z (m*m))) at h2
  rw [hl,hr] at h1
  have h3:=le_trans h1 h2
  rw [z_mul] at h3
  have he : n*n*W*(m*m)=(n*m*W)*(n*m) := by ac_rfl
  rw [he,←z_mul (n*m*W) (n*m)] at h3
  exact le_cancel_right h3 (integer_pos _ (Int.mul_pos (by omega) (by omega)))

theorem error_upper_relative {n q s W : Int} (hn : 1≤n) (hdef : NN (defect n q))
    (hsmall : Lt (defect n q) (Z (4*n+2)))
    (hsize : 6*(s.natAbs:Int)≤n*W) :
    Le ((defect n q).mul (Z s)) (Z (n*n*W)) := by
  have hs : s≤(s.natAbs:Int) := Int.le_natAbs
  have ha : 0≤(s.natAbs:Int) := by omega
  have hδ : Le (defect n q) (Z (6*n)) :=
    le_trans (lt_le hsmall) (le_z (by omega))
  have h1 := le_mul_left (le_z hs) hdef
  have h2 := le_mul_right hδ (integer_nn _ ha)
  change Le ((defect n q).mul (Z (s.natAbs:Int))) ((Z (6*n)).mul (Z (s.natAbs:Int))) at h2
  rw [z_mul] at h2
  have hm := Int.mul_le_mul_of_nonneg_left hsize (by omega : 0≤n)
  have he : n*(6*(s.natAbs:Int))=(6*n)*(s.natAbs:Int) := by ac_rfl
  rw [he,←Int.mul_assoc] at hm
  exact le_trans h1 (le_trans h2 (le_z hm))

theorem mixed_error_upper {n q m r s W : Int}
    (hn : 1≤n) (hm : 1≤m) (hq : 0≤q) (hr : 0≤r) (hs : 0≤s)
    (hdn : NN (defect n q)) (hsn : Lt (defect n q) (Z (4*n+2)))
    (hdm : NN (defect m r)) (hsm : Lt (defect m r) (Z (4*m+2)))
    (hSizeN : 6*(s.natAbs:Int)≤n*W) (hSizeM : 6*(s.natAbs:Int)≤m*W) :
    Le ((mixedDefect n q m r).mul (Z s)) (Z (n*m*W)) := by
  have hnerr:=error_upper_relative hn hdn hsn hSizeN
  have hmerr:=error_upper_relative hm hdm hsm hSizeM
  by_cases h : m*q≤n*r
  · exact mixed_upper_aux hn hm hq h hs hnerr
  · have h' := mixed_upper_aux hm hn hr (show n*r≤m*q by omega) hs hmerr
    rw [mixed_defect_symm m r n q,Int.mul_comm m n] at h'
    exact h'

theorem norm_lower {n q : Int} (p : RationalPoint) (hd : NN (defect n q)) :
    Le (Z ((n*weight p)*(n*weight p))) (dot (fieldSample p n q) (fieldSample p n q)) := by
  rw [field_norm]
  have hs : 0≤spatial p p := by
    unfold spatial
    have h1 := intSq_nonneg (h1 p)
    have h2 := intSq_nonneg (h2 p)
    omega
  unfold Le
  change NN (((Z ((n*weight p)*(n*weight p))).add ((defect n q).mul (Z (spatial p p)))).sub (Z ((n*weight p)*(n*weight p))))
  rw [normSum_sub]
  exact nn_mul hd (integer_nn _ hs)

/-- The fixed cutoff/tail precision and a fresh global precision give
    centers within normalized Lorentz distance ≤2 of one another for
    the same rational chart sample.  This removes the hidden dependency
    on the numerical precision chosen in the finite prefix certificates. -/
theorem same_chart_mixed_close (p : RationalPoint) {n q m r : Int}
    (hn : 1≤n) (hm : 1≤m) (hq : 0≤q) (hr : 0≤r)
    (hdn : NN (defect n q)) (hsn : Lt (defect n q) (Z (4*n+2)))
    (hdm : NN (defect m r)) (hsm : Lt (defect m r) (Z (4*m+2)))
    (hSizeN : 6*((spatial p p).natAbs:Int)≤n*(weight p*weight p)) (hSizeM : 6*((spatial p p).natAbs:Int)≤m*(weight p*weight p)) :
    closeSq 2 (fieldSample p n q) (fieldSample p m r) := by
  let W := weight p*weight p
  let T := n*m*W
  have hW : 0<W := Int.mul_pos (weight_pos p) (weight_pos p)
  have hnm : 0<n*m := Int.mul_pos (by omega) (by omega)
  have hT : 0<T := Int.mul_pos hnm hW
  have hs : 0≤spatial p p := by
    unfold spatial; have h1:=intSq_nonneg (h1 p); have h2:=intSq_nonneg (h2 p); omega
  have hmixed:=mixed_error_upper hn hm hq hr hs hdn hsn hdm hsm hSizeN hSizeM
  have hdot:=le_add_left (c:=Z T) hmixed
  have he : dot (fieldSample p n q) (fieldSample p m r)=
      (Z T).add ((mixedDefect n q m r).mul (Z (spatial p p))) := by
    rw [mixed_field_dot,self_hnum]
  change Le ((Z T).add ((mixedDefect n q m r).mul (Z (spatial p p)))) ((Z T).add (Z T)) at hdot
  rw [←he,z_add] at hdot
  have hdot2 : Le (dot (fieldSample p n q) (fieldSample p m r)) (Z (2*T)) :=
    le_trans hdot (le_z (by omega))
  obtain ⟨hnp,hnn⟩:=sample_valid p (by omega : 0<n) hdn
  obtain ⟨hmp,hmn⟩:=sample_valid p (by omega : 0<m) hdm
  have hF1 := sample_future hnp hnn
  have hF2 := sample_future hmp hmn
  have hsq:=le_sq hdot2 (Or.inr (future_product hF1 hF2)) (integer_nn _ (by omega))
  rw [z_sq,show (2*T)*(2*T)=4*(T*T) by rw [show (4:Int)=2*2 by decide]; ac_rfl] at hsq
  have hnL:=norm_lower p hdn
  have hmL:=norm_lower p hdm
  have hN:=le_mul hnL hmL (integer_nn _ (intSq_nonneg _))
    (le_nonneg (integer_nn _ (intSq_nonneg _)) hnL)
  rw [z_mul] at hN
  have he' : (n*weight p*(n*weight p))*(m*weight p*(m*weight p))=T*T := by
    unfold T W; ac_rfl
  rw [he'] at hN
  have hN' := le_mul_left hN (integer_nn 4 (by decide))
  change Le ((Z 4).mul (Z (T*T))) _ at hN'
  rw [z_mul] at hN'
  exact le_trans hsq hN'

end HyperbolicBugma.MixedSamplePrecision

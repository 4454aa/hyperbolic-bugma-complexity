import PhiInequalities
import StripRationalSamples

namespace HyperbolicBugma.SampleMargins
open HyperbolicBugma.Physical HyperbolicBugma.Periodic HyperbolicBugma.AddressCoefficients
open HyperbolicBugma.DistanceCoefficient HyperbolicBugma.ExactVoronoi HyperbolicBugma.QuadraticOrder
open HyperbolicBugma.PhiInequalities HyperbolicBugma.SampleBracket HyperbolicBugma.FieldSampleApprox
open HyperbolicBugma.RationalHyperboloid

def closeSq (K : Int) (p r : Vec) : Prop :=
  Le (sq (dot p r)) ((Z (K*K)).mul ((dot p p).mul (dot r r)))

def farSq (K : Int) (p r : Vec) : Prop :=
  Lt ((Z (K*K)).mul ((dot p p).mul (dot r r))) (sq (dot p r))

theorem error_upper {n q : Int} (hn : 1≤n) (hdef : NN (defect n q))
    (hsmall : Lt (defect n q) (Z (4*n+2))) (s : Int)
    (hsize : 6*(s.natAbs:Int)≤n) :
    Le ((defect n q).mul (Z s)) (Z (n*n)) := by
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
  rw [he] at hm
  exact le_trans h1 (le_trans h2 (le_z hm))

theorem error_lower {n q : Int} (hn : 1≤n) (hdef : NN (defect n q))
    (hsmall : Lt (defect n q) (Z (4*n+2))) (s : Int)
    (hsize : 6*(s.natAbs:Int)≤n) :
    Le (Z (-(n*n))) ((defect n q).mul (Z s)) := by
  have h := le_neg (error_upper hn hdef hsmall (-s) (by simpa using hsize))
  rw [z_neg] at h
  have he : pneg ((defect n q).mul (Z (-s)))=(defect n q).mul (Z s) := by
    apply phi_ext <;> simp [Z,pneg,Phi.mul,Phi.sub,Phi.zero,Int.mul_neg]
  rwa [he] at h

theorem dot_interval {n q : Int} (hn : 1≤n) (hdef : NN (defect n q))
    (hsmall : Lt (defect n q) (Z (4*n+2))) (p r : RationalPoint)
    (hsize : 6*((spatial p r).natAbs:Int)≤n) :
    Le (Z (n*n*(2*hnum p r)-n*n)) (dot (fieldSample p n q) (fieldSample r n q)) ∧
      Le (dot (fieldSample p n q) (fieldSample r n q)) (Z (n*n*(2*hnum p r)+n*n)) := by
  rw [field_dot]
  have h1 := le_add_left (c:=Z (n*n*(2*hnum p r))) (error_lower hn hdef hsmall _ hsize)
  have h2 := le_add_left (c:=Z (n*n*(2*hnum p r))) (error_upper hn hdef hsmall _ hsize)
  rw [z_add] at h1 h2
  have he : n*n*(2*hnum p r)+ -(n*n)=n*n*(2*hnum p r)-n*n := by omega
  rw [he] at h1
  exact ⟨h1,h2⟩

theorem norm_interval {n q : Int} (hn : 1≤n) (hdef : NN (defect n q))
    (hsmall : Lt (defect n q) (Z (4*n+2))) (p : RationalPoint)
    (hsize : 6*((spatial p p).natAbs:Int)≤n) :
    Le (Z ((n*weight p)*(n*weight p))) (dot (fieldSample p n q) (fieldSample p n q)) ∧
      Le (dot (fieldSample p n q) (fieldSample p n q)) (Z (2*((n*weight p)*(n*weight p)))) := by
  rw [field_norm]
  have hs : 0≤spatial p p := by
    unfold spatial; have h1:=intSq_nonneg (h1 p); have h2:=intSq_nonneg (h2 p); omega
  have hδ := nn_mul hdef (integer_nn _ hs)
  have h1 : Le (Z ((n*weight p)*(n*weight p))) ((Z ((n*weight p)*(n*weight p))).add ((defect n q).mul (Z (spatial p p)))) := by
    unfold Le
    rw [normSum_sub]
    exact hδ
  have h2 := le_add_left (c:=Z ((n*weight p)*(n*weight p))) (error_upper hn hdef hsmall _ hsize)
  rw [z_add] at h2
  have hw := weight_pos p
  have hnw : n≤n*weight p := by simpa using Int.mul_le_mul_of_nonneg_left (by omega : 1≤weight p) (by omega : 0≤n)
  have hsq := Int.mul_self_le_mul_self (by omega : 0≤n) hnw
  exact ⟨h1,le_trans h2 (le_z (by omega))⟩

theorem normProduct_interval {n q : Int} (hn : 1≤n) (hd : NN (defect n q))
    (hs : Lt (defect n q) (Z (4*n+2))) (p r : RationalPoint)
    (hsp : 6*((spatial p p).natAbs:Int)≤n) (hsr : 6*((spatial r r).natAbs:Int)≤n) :
    Le (Z ((n*n*(weight p*weight r))*(n*n*(weight p*weight r))))
      ((dot (fieldSample p n q) (fieldSample p n q)).mul (dot (fieldSample r n q) (fieldSample r n q))) ∧
    Le ((dot (fieldSample p n q) (fieldSample p n q)).mul (dot (fieldSample r n q) (fieldSample r n q)))
      (Z (4*((n*n*(weight p*weight r))*(n*n*(weight p*weight r))))) := by
  obtain ⟨hp1,hp2⟩ := norm_interval hn hd hs p hsp
  obtain ⟨hr1,hr2⟩ := norm_interval hn hd hs r hsr
  have hpos (w : Int) : NN (Z (w*w)) := integer_nn _ (intSq_nonneg _)
  have h1 := le_mul hp1 hr1 (hpos _) (le_nonneg (hpos _) hp1)
  rw [z_mul] at h1
  have he : (n*weight p*(n*weight p))*(n*weight r*(n*weight r))=
      (n*n*(weight p*weight r))*(n*n*(weight p*weight r)) := by ac_rfl
  rw [he] at h1
  have h2 := le_mul hp2 hr2 (le_nonneg (hpos _) hr1)
    (le_nonneg (le_nonneg (hpos _) hp1) hp2)
  rw [z_mul,show (2*(n*weight p*(n*weight p)))*(2*(n*weight r*(n*weight r)))=
    4*((n*weight p*(n*weight p))*(n*weight r*(n*weight r))) by
      rw [show (4:Int)=2*2 by decide]; ac_rfl,he] at h2
  exact ⟨h1,h2⟩

end HyperbolicBugma.SampleMargins

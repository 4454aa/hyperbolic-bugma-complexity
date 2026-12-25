import AnnulusStagesActual
import GeneralAnnulusSeparation

namespace HyperbolicBugma.OldTailChartExclusion
set_option maxRecDepth 10000
set_option maxHeartbeats 5000000
open HyperbolicBugma.RationalDisk HyperbolicBugma.RationalHyperboloid HyperbolicBugma.RadialMetric
open HyperbolicBugma.AnnulusAngle HyperbolicBugma.AngularMetric HyperbolicBugma.AnnulusArithmetic
open HyperbolicBugma.DyadicAnnulus HyperbolicBugma.AnnulusStageList HyperbolicBugma.AnnulusCanonicalStep
open HyperbolicBugma.GeneralAnnulusSeparation

theorem chart_far_symm {p q : RationalPoint} {B : Int} :
    B*hden p q<hnum p q ↔ B*hden q p<hnum q p := by
  have hd : hden p q=hden q p := by unfold hden; ac_rfl
  have hn : hnum p q=hnum q p := by
    unfold hnum
    rw [show p.x*q.d-q.x*p.d=-(q.x*p.d-p.x*q.d) by omega,
      show p.y*q.d-q.y*p.d=-(q.y*p.d-p.y*q.d) by omega]
    simp only [Int.neg_mul,Int.mul_neg,Int.neg_neg]
    have he : 2*p.y*q.y*p.d*q.d=2*q.y*p.y*q.d*p.d := by ac_rfl
    rw [he]
  rw [hd,hn]

theorem small_stage_drift {G a b : Int} (hG : 0<G)
    (hshift1 : -(4*angleDenFor G)≤b-a) (hshift2 : b-a≤4*angleDenFor G)
    (p : ShiftedSample G a b) (hj : p.j<64) :
    -(stages:Int)*G≤p.num-(stages:Int)*a ∧
      p.num-(stages:Int)*a≤(stages:Int)*G := by
  have h:=angular_change_ordered (W:=(stages:Int)) (s:=0) (t:=(p.j:Int))
    (a:=a) (b:=b) (d:=63) (M:=4*angleDenFor G)
    (by omega) (by omega) (by unfold angleDenFor; omega) hshift1 hshift2
  have h0 : AnnulusArithmetic.angle (stages:Int) 0 a b=(stages:Int)*a := by
    simp [AnnulusArithmetic.angle]
  rw [h0] at h
  change -(63*(4*angleDenFor G))≤annAngle p.j a b-(stages:Int)*a ∧
    annAngle p.j a b-(stages:Int)*a≤63*(4*angleDenFor G) at h
  have h1:=p.driftLo
  have h2:=p.driftHi
  unfold angleDenFor at *
  change -(4294967296:Int)*G≤p.num-4294967296*a ∧ p.num-4294967296*a≤4294967296*G
  change -(63*(4*(1000000*G)))≤annAngle p.j a b-4294967296*a ∧ annAngle p.j a b-4294967296*a≤63*(4*(1000000*G)) at h
  rw [show (63:Int)*(4*(1000000*G))=252000000*G by omega] at h
  omega

theorem low_base (j : Nat) : (2^102:Int)≤lowR j := by
  exact Int.le_trans (by decide : (2^102:Int)≤lowR 0) (low_mono (by omega))

theorem old_tail_chart_far {G a b z R : Int} (hG : 0<G)
    (hR : 1≤R) (hRhi : R≤2^102)
    (hshift1 : -(4*angleDenFor G)≤b-a) (hshift2 : b-a≤4*angleDenFor G)
    (p : ShiftedSample G a b)
    (hGap : R<2^16 ∨
      (4*(stages:Int)*G≤z-(stages:Int)*a ∧ z-(stages:Int)*a≤4*annDen G-4*(stages:Int)*G) ∨
      (4*(stages:Int)*G≤(stages:Int)*a-z ∧ (stages:Int)*a-z≤4*annDen G-4*(stages:Int)*G)) :
    (2^60)*hden (samplePoint p hG) (pointAt z (annDen G) R (annDen_pos hG) hR)<
      hnum (samplePoint p hG) (pointAt z (annDen G) R (annDen_pos hG) hR) := by
  let den:=annDen G
  let hd:=annDen_pos hG
  have hpR := Int.le_trans (low_base p.j) p.rlo
  have hpos : 0<(stages:Int)*G := Int.mul_pos (by decide) hG
  have hdenexact : den=1000000*((stages:Int)*G) := by unfold den annDen angleDenFor; rw [Int.mul_left_comm]
  have hdeneq : den≤1000000*((stages:Int)*G) := by rw [hdenexact]; exact Int.le_refl _
  unfold samplePoint pointAt diskAt
  by_cases hsmall : R<2^16
  · have hrat : 16*(2^60:Int)*R≤p.radius := by omega
    exact radial_ratio_far (AnnulusAngle.angle p.num den hd) (AnnulusAngle.angle z den hd)
      p.radius R (2^60) (by omega) hR (by decide) hrat
  by_cases hj : 64≤p.j
  · have hlarge:=Int.le_trans (low_mono hj) p.rlo
    have hlarge' : (2^166:Int)≤p.radius := by exact Int.le_trans (by decide : (2^166:Int)≤lowR 64) hlarge
    have hrat : 16*(2^60:Int)*R≤p.radius := by omega
    exact radial_ratio_far (AnnulusAngle.angle p.num den hd) (AnnulusAngle.angle z den hd)
      p.radius R (2^60) (by omega) hR (by decide) hrat
  have hdrift := small_stage_drift hG hshift1 hshift2 p (by omega)
  have hdriftLo : -((stages:Int)*G)≤p.num-(stages:Int)*a := by simpa only [Int.neg_mul] using hdrift.1
  have hdriftHi : p.num-(stages:Int)*a≤(stages:Int)*G := hdrift.2
  have hprod : 64*(2^60:Int)*2000000000000≤p.radius*R := by
    have h1 := Int.mul_le_mul_of_nonneg_right hpR (show 0≤R by omega)
    have h2:=Int.mul_le_mul_of_nonneg_left (show (2^16:Int)≤R by omega) (by decide : 0≤(2^102:Int))
    exact Int.le_trans (by decide : (64*(2^60:Int)*2000000000000)≤2^102*2^16) (Int.le_trans h2 h1)
  have hdenGap : annDen G=1000000*((stages:Int)*G) := hdenexact
  rw [hdenGap,Int.mul_assoc (4:Int) (stages:Int) G] at hGap
  have hdenNorm : den=1000000*((stages:Int)*G) := hdenexact
  rcases hGap with hbad|hgap|hgap
  · omega
  · exact rational_angle_far_general p.num z den ((stages:Int)*G) p.radius R (2^60)
      hd hpos (by omega) (by rw [hdenNorm]; omega) hdeneq (by omega) (by omega) (by decide) hprod
  · apply chart_far_symm.mp
    have hprod' : 64*(2^60:Int)*2000000000000≤R*p.radius := by simpa only [Int.mul_comm R p.radius] using hprod
    exact rational_angle_far_general z p.num den ((stages:Int)*G) R p.radius (2^60)
      hd hpos (by omega) (by rw [hdenNorm]; omega) hdeneq (by omega) (by omega) (by decide) hprod'

end HyperbolicBugma.OldTailChartExclusion

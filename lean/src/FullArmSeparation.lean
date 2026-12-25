import CompleteCutArms
namespace HyperbolicBugma.FullArmSeparation
set_option maxRecDepth 10000
set_option maxHeartbeats 5000000
open HyperbolicBugma.RationalDisk HyperbolicBugma.RationalHyperboloid HyperbolicBugma.RadialMetric
open HyperbolicBugma.AnnulusAngle HyperbolicBugma.AngularMetric HyperbolicBugma.AnnulusArithmetic
open HyperbolicBugma.DyadicAnnulus HyperbolicBugma.AnnulusStageList HyperbolicBugma.AnnulusCanonicalStep
open HyperbolicBugma.CompleteCutArms
open HyperbolicBugma.CutEndpointBridge HyperbolicBugma.CutSampleData

/-- Inclusive envelope for both the initial straight entrance and
    every subsequent interpolating stage; near-stage comparisons lose
    two additional indices but retain the same large angular margin. -/
structure EnvelopeSample (G a b : Int) where
  j : Nat
  radius : Int
  num : Int
  jlt : j<stages
  rlo : stageLow j≤radius
  rhi : radius≤stageHigh (j+2)
  driftLo : -(4*angleDenFor G)≤num-annAngle j a b
  driftHi : num-annAngle j a b≤4*angleDenFor G

def envPoint {G a b : Int} (p : EnvelopeSample G a b) (hG : 0<G) : RationalPoint :=
  pointAt p.num (annDen G) p.radius (annDen_pos hG) (by have h:=stageLow_ge p.j; have h' :=p.rlo; omega)

def shiftEnvelope {G a b : Int} (p : ShiftedSample G a b) : EnvelopeSample G a b :=
  ⟨p.j,p.radius,p.num,p.jlt,Int.le_trans (by
    unfold lowR stageLow
    exact Int.mul_le_mul_of_nonneg_left (pow2_mono (by omega)) (by decide : 0≤baseR)) p.rlo,
    p.rhi,p.driftLo,p.driftHi⟩

theorem shifted_env_point {G a b : Int} (p : ShiftedSample G a b) (hG : 0<G) :
    envPoint (shiftEnvelope p) hG=samplePoint p hG := by rfl

theorem arm_envelope {W : Int} {hW : 0<W} {lock : Bool} {i : Fin 4}
    (hD : lowR stages≤annDen (scaleG W)) {p : RationalPoint}
    (hp : p∈arm W hW lock i) :
    ∃ s : EnvelopeSample (scaleG W) (W*cutStart lock i) (W*cutEnd lock i),p=envPoint s (scaleG_pos hW) := by
  rcases arm_member hD hp with h|h
  · obtain ⟨R,hR,hlo,hhi,hp⟩:=h
    have hD0 : 0≤4*angleDenFor (scaleG W) := by unfold angleDenFor; have :=scaleG_pos hW; omega
    have h0 : stageLow 0≤R := Int.le_trans (by decide : stageLow 0≤2^100) (Int.le_trans (cut_r_interval lock i).1 hlo)
    have h1 : R≤stageHigh (0+2) := Int.le_trans hhi (by decide : lowR 0≤stageHigh (0+2))
    exact ⟨⟨0,R,annAngle 0 (W*cutStart lock i) (W*cutEnd lock i),by decide,h0,h1,by omega,by omega⟩,hp⟩
  · obtain ⟨s,hs⟩:=h
    exact ⟨shiftEnvelope s,hs.trans (shifted_env_point s (scaleG_pos hW)).symm⟩

theorem angular_stage_gap86 {G a c b d : Int} {j k : Nat}
    (hG : 0<G) (hj : j<stages) (hk : k<stages)
    (h1 : 3*G≤c-a) (h2 : 3*G≤d-b)
    (h3 : 3*G≤a+4*angleDenFor G-c) (h4 : 3*G≤b+4*angleDenFor G-d)
    (hjk : j≤k+86) (hkj : k≤j+86)
    (hshift1 : -(4*angleDenFor G)≤d-c) (hshift2 : d-c≤4*angleDenFor G)
    {x y : Int} (hx1 : -(4*angleDenFor G)≤x-annAngle j a b)
    (hx2 : x-annAngle j a b≤4*angleDenFor G)
    (hy1 : -(4*angleDenFor G)≤y-annAngle k c d)
    (hy2 : y-annAngle k c d≤4*angleDenFor G) :
    (stages:Int)*G≤y-x ∧ (stages:Int)*G≤4*annDen G-(y-x) := by
  have hC : 0≤4*angleDenFor G := by unfold angleDenFor; omega
  have h := asynchronous_circular_gap (W:=(stages:Int)) (s:=(j:Int)) (t:=(k:Int))
    (a:=a) (a':=c) (b:=b) (b':=d) (g:=3*G) (C:=4*angleDenFor G)
    (d:=86) (M:=4*angleDenFor G) (by omega) (by omega) h1 h2 h3 h4
    (by omega) (by omega) hC hshift1 hshift2
  change (stages:Int)*(3*G)-86*(4*angleDenFor G)≤annAngle k c d-annAngle j a b ∧
    (stages:Int)*(3*G)-86*(4*angleDenFor G)≤annAngle j a b+(stages:Int)*(4*angleDenFor G)-annAngle k c d at h
  change (4294967296:Int)*(3*G)-86*(4*angleDenFor G)≤annAngle k c d-annAngle j a b ∧
    (4294967296:Int)*(3*G)-86*(4*angleDenFor G)≤annAngle j a b+4294967296*(4*angleDenFor G)-annAngle k c d at h
  unfold annDen
  change (4294967296:Int)*G≤y-x ∧ (4294967296:Int)*G≤4*(4294967296*angleDenFor G)-(y-x)
  unfold angleDenFor at *
  omega


theorem separated_envelopes {G a c b d : Int} (hG : 0<G)
    (h1 : 3*G≤c-a) (h2 : 3*G≤d-b)
    (h3 : 3*G≤a+4*angleDenFor G-c) (h4 : 3*G≤b+4*angleDenFor G-d)
    (hshift1 : -(4*angleDenFor G)≤d-c) (hshift2 : d-c≤4*angleDenFor G)
    (p : EnvelopeSample G a b) (r : EnvelopeSample G c d) :
    let hpDen : 0<annDen G:=annDen_pos hG
    let u:=AnnulusAngle.angle p.num (annDen G) hpDen
    let v:=AnnulusAngle.angle r.num (annDen G) hpDen
    (2^80)*hden (cayley (radial u p.radius (by have h:=stageLow_ge p.j; have h':=p.rlo; omega)))
      (cayley (radial v r.radius (by have h:=stageLow_ge r.j; have h':=r.rlo; omega)))<
    hnum (cayley (radial u p.radius (by have h:=stageLow_ge p.j; have h':=p.rlo; omega)))
      (cayley (radial v r.radius (by have h:=stageLow_ge r.j; have h':=r.rlo; omega))) := by
  dsimp only
  let den:=annDen G
  have hdenpos : 0<den := annDen_pos hG
  let u:=AnnulusAngle.angle p.num den hdenpos
  let v:=AnnulusAngle.angle r.num den hdenpos
  have hpR : (2^100:Int)≤p.radius := Int.le_trans (stageLow_ge _) p.rlo
  have hrR : (2^100:Int)≤r.radius := Int.le_trans (stageLow_ge _) r.rlo
  by_cases hfar : p.j+87≤r.j
  · have hs := stage_ratio (j:=p.j+2) (k:=r.j) (by omega) p.rhi r.rlo
    -- radial_ratio_far is stated with the larger radius first.
    have h := radial_ratio_far v u r.radius p.radius (2^80) (by omega) (by omega) (by decide) hs
    have hd : hden (cayley (radial v r.radius (by omega))) (cayley (radial u p.radius (by omega)))=
      hden (cayley (radial u p.radius (by omega))) (cayley (radial v r.radius (by omega))) := by unfold hden; ac_rfl
    have hn : hnum (cayley (radial v r.radius (by omega))) (cayley (radial u p.radius (by omega)))=
      hnum (cayley (radial u p.radius (by omega))) (cayley (radial v r.radius (by omega))) := by
      unfold hnum
      rw [show (cayley (radial v r.radius (by omega))).x*(cayley (radial u p.radius (by omega))).d-
          (cayley (radial u p.radius (by omega))).x*(cayley (radial v r.radius (by omega))).d=
          -((cayley (radial u p.radius (by omega))).x*(cayley (radial v r.radius (by omega))).d-
          (cayley (radial v r.radius (by omega))).x*(cayley (radial u p.radius (by omega))).d) by omega,
          show (cayley (radial v r.radius (by omega))).y*(cayley (radial u p.radius (by omega))).d-
          (cayley (radial u p.radius (by omega))).y*(cayley (radial v r.radius (by omega))).d=
          -((cayley (radial u p.radius (by omega))).y*(cayley (radial v r.radius (by omega))).d-
          (cayley (radial v r.radius (by omega))).y*(cayley (radial u p.radius (by omega))).d) by omega]
      simp only [Int.neg_mul,Int.mul_neg,Int.neg_neg]
      have he : 2*(cayley (radial v r.radius (by omega))).y*(cayley (radial u p.radius (by omega))).y*
          (cayley (radial v r.radius (by omega))).d*(cayley (radial u p.radius (by omega))).d=
          2*(cayley (radial u p.radius (by omega))).y*(cayley (radial v r.radius (by omega))).y*
          (cayley (radial u p.radius (by omega))).d*(cayley (radial v r.radius (by omega))).d := by ac_rfl
      rw [he]
    rw [hd,hn] at h
    exact h
  · by_cases hfar' : r.j+87≤p.j
    · exact radial_ratio_far u v p.radius r.radius (2^80) (by omega) (by omega) (by decide) (stage_ratio (j:=r.j+2) (k:=p.j) (by omega) r.rhi p.rlo)
    · have hg:=angular_stage_gap86 hG p.jlt r.jlt h1 h2 h3 h4 (by omega) (by omega) hshift1 hshift2 p.driftLo p.driftHi r.driftLo r.driftHi
      have hpos : 0<(stages:Int)*G := Int.mul_pos (by decide) hG
      have he : den≤1000000*((stages:Int)*G) := by unfold den annDen angleDenFor; rw [Int.mul_left_comm]; exact Int.le_refl _
      exact rational_angle_far p.num r.num den ((stages:Int)*G) p.radius r.radius hdenpos hpos hg.1 (by omega) he hpR hrR


/-- For any two distinct finished arms at a single lock or crossing,
    their entire chart tubes (not merely synchronous samples) enjoy
    the exact large exclusion bound. -/
theorem complete_arm_far {W : Int} {hW : 0<W} (lock : Bool) {i k : Fin 4} (hik : i<k)
    (hD : lowR stages≤annDen (scaleG W)) {p r : RationalPoint}
    (hp : p∈arm W hW lock i) (hr : r∈arm W hW lock k) :
    (2^80)*hden r p<hnum r p := by
  obtain ⟨x,hx⟩:=arm_envelope hD hp
  obtain ⟨y,hy⟩:=arm_envelope hD hr
  obtain ⟨h1,h2,h3,h4⟩:=cut_pair_gaps lock i k hik
  have hw : 0≤W := by omega
  have h1' := Int.mul_le_mul_of_nonneg_left h1 hw
  have h2' := Int.mul_le_mul_of_nonneg_left h2 hw
  have h3' := Int.mul_le_mul_of_nonneg_left h3 hw
  have h4' := Int.mul_le_mul_of_nonneg_left h4 hw
  rw [Int.mul_sub,show W*(3*gapNumerator)=3*scaleG W by unfold scaleG; ac_rfl] at h1' h2'
  rw [Int.mul_sub,Int.mul_add,show W*(3*gapNumerator)=3*scaleG W by unfold scaleG; ac_rfl,
    show W*(4*angleDen)=4*angleDenFor (scaleG W) by rw [angleDen_scaled]; ac_rfl] at h3' h4'
  rw [hx,hy]
  exact separated_envelopes (scaleG_pos hW) h1' h2' (by omega) (by omega)
    (scale_shift hW lock i).1 (scale_shift hW lock i).2 y x

end HyperbolicBugma.FullArmSeparation

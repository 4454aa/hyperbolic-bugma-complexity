import AnnulusStagesActual
namespace HyperbolicBugma.ShiftedAnnulusSeparation
set_option maxRecDepth 10000
set_option maxHeartbeats 5000000
open HyperbolicBugma.RationalDisk HyperbolicBugma.RationalHyperboloid HyperbolicBugma.RadialMetric
open HyperbolicBugma.AnnulusAngle HyperbolicBugma.AngularMetric HyperbolicBugma.AnnulusArithmetic
open HyperbolicBugma.DyadicAnnulus HyperbolicBugma.AnnulusStageList
theorem low_big (j : Nat) : (2^100:Int)≤lowR j := stageLow_ge (j+2)
theorem separated_shifted_samples {G a c b d : Int} (hG : 0<G)
    (h1 : 3*G≤c-a) (h2 : 3*G≤d-b)
    (h3 : 3*G≤a+4*angleDenFor G-c) (h4 : 3*G≤b+4*angleDenFor G-d)
    (hshift1 : -(4*angleDenFor G)≤d-c) (hshift2 : d-c≤4*angleDenFor G)
    (p : ShiftedSample G a b) (r : ShiftedSample G c d) :
    let hpDen : 0<annDen G:=annDen_pos hG
    let u:=AnnulusAngle.angle p.num (annDen G) hpDen
    let v:=AnnulusAngle.angle r.num (annDen G) hpDen
    (2^80)*hden (cayley (radial u p.radius (by have h:=low_big p.j; have h':=p.rlo; omega)))
      (cayley (radial v r.radius (by have h:=low_big r.j; have h':=r.rlo; omega)))<
    hnum (cayley (radial u p.radius (by have h:=low_big p.j; have h':=p.rlo; omega)))
      (cayley (radial v r.radius (by have h:=low_big r.j; have h':=r.rlo; omega))) := by
  dsimp only
  let den:=annDen G
  have hdenpos : 0<den := annDen_pos hG
  let u:=AnnulusAngle.angle p.num den hdenpos
  let v:=AnnulusAngle.angle r.num den hdenpos
  have hpR : (2^100:Int)≤p.radius := Int.le_trans (low_big _) p.rlo
  have hrR : (2^100:Int)≤r.radius := Int.le_trans (low_big _) r.rlo
  by_cases hfar : p.j+85≤r.j
  · have hs := stage_ratio (j:=p.j+2) (k:=r.j+2) (by omega) p.rhi r.rlo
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
  · by_cases hfar' : r.j+85≤p.j
    · exact radial_ratio_far u v p.radius r.radius (2^80) (by omega) (by omega) (by decide) (stage_ratio (j:=r.j+2) (k:=p.j+2) (by omega) r.rhi p.rlo)
    · have hg:=angular_stage_gap hG p.jlt r.jlt h1 h2 h3 h4 (by omega) (by omega) hshift1 hshift2 p.driftLo p.driftHi r.driftLo r.driftHi
      have hpos : 0<(stages:Int)*G := Int.mul_pos (by decide) hG
      have he : den≤1000000*((stages:Int)*G) := by unfold den annDen angleDenFor; rw [Int.mul_left_comm]; exact Int.le_refl _
      exact rational_angle_far p.num r.num den ((stages:Int)*G) p.radius r.radius hdenpos hpos hg.1 (by omega) he hpR hrR


end HyperbolicBugma.ShiftedAnnulusSeparation

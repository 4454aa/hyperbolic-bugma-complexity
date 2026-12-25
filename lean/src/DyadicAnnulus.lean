import AnnulusAngle
import AnnulusArithmetic

namespace HyperbolicBugma.DyadicAnnulus
set_option maxRecDepth 10000
set_option maxHeartbeats 5000000
open HyperbolicBugma.RationalDisk HyperbolicBugma.RationalHyperboloid HyperbolicBugma.RadialMetric
open HyperbolicBugma.AnnulusAngle HyperbolicBugma.AngularMetric HyperbolicBugma.AnnulusArithmetic

def stages : Nat := 2^32
def baseR : Int := 2^100

theorem pow2_pos (n : Nat) : 0<(2:Int)^n := by
  induction n with
  | zero=>decide
  | succ n ih=>rw [Int.pow_succ]; exact Int.mul_pos ih (by decide)

theorem pow2_add (i j : Nat) : (2:Int)^(i+j)=(2:Int)^i*(2:Int)^j := by
  induction j with
  | zero=>simp
  | succ j ih=>rw [Nat.add_succ,Int.pow_succ,ih,Int.pow_succ,Int.mul_assoc]

theorem pow2_mono {i j : Nat} (h : i≤j) : (2:Int)^i≤(2:Int)^j := by
  induction h with
  | refl=>exact Int.le_refl _
  | @step j h ih=>
    rw [Int.pow_succ]
    have hh:=Int.mul_le_mul_of_nonneg_left (by decide : (1:Int)≤2) (show 0≤(2:Int)^j from Int.le_of_lt (pow2_pos j))
    simp only [Int.mul_one] at hh
    exact Int.le_trans ih hh

def stageLow (j : Nat) : Int := baseR*(2:Int)^j
def stageHigh (j : Nat) : Int := baseR*(2:Int)^(j+1)

theorem stageLow_ge (j : Nat) : 2^100≤stageLow j := by
  have h:=pow2_mono (i:=0) (j:=j) (by omega)
  change (1:Int)≤2^j at h
  have hh:=Int.mul_le_mul_of_nonneg_left h (by decide : 0≤baseR)
  simpa [stageLow,baseR] using hh

theorem stage_ratio {j k : Nat} {R S : Int} (hjk : j+85≤k)
    (hR : R≤stageHigh j) (hS : stageLow k≤S) :
    16*(2^80:Int)*R≤S := by
  have hpow := pow2_mono hjk
  rw [pow2_add] at hpow
  have hpow' := Int.mul_le_mul_of_nonneg_left hpow (by decide : 0≤baseR)
  have he : baseR*(2^j*2^85)=16*(2^80)*stageHigh j := by
    unfold stageHigh
    rw [show (2^85:Int)=16*(2^80)*2 by decide,show (2:Int)^(j+1)=2^j*2 by rw [Int.pow_succ]]
    ac_rfl
  rw [he] at hpow'
  exact Int.le_trans (Int.mul_le_mul_of_nonneg_left hR (by decide)) (Int.le_trans hpow' hS)

def angleDenFor (G : Int) : Int := 1000000*G
def annDen (G : Int) : Int := (stages:Int)*angleDenFor G
def annAngle (j : Nat) (a b : Int) : Int :=
  AnnulusArithmetic.angle stages j a b

/-- Within one dyadic stage all angular points remain within one maximum
    step of its linear interpolation endpoint.  Different annular arms
    can be sampled asynchronously; no polar or Euclidean continuity
    is postulated here. -/
structure StageSample (G a b : Int) where
  j : Nat
  radius : Int
  num : Int
  jlt : j<stages
  rlo : stageLow j≤radius
  rhi : radius≤stageHigh j
  driftLo : -(4*angleDenFor G)≤num-annAngle j a b
  driftHi : num-annAngle j a b≤4*angleDenFor G

theorem angular_stage_gap {G a c b d : Int} {j k : Nat}
    (hG : 0<G) (hj : j<stages) (hk : k<stages)
    (h1 : 3*G≤c-a) (h2 : 3*G≤d-b)
    (h3 : 3*G≤a+4*angleDenFor G-c) (h4 : 3*G≤b+4*angleDenFor G-d)
    (hjk : j≤k+84) (hkj : k≤j+84)
    (hshift1 : -(4*angleDenFor G)≤d-c) (hshift2 : d-c≤4*angleDenFor G)
    {x y : Int} (hx1 : -(4*angleDenFor G)≤x-annAngle j a b)
    (hx2 : x-annAngle j a b≤4*angleDenFor G)
    (hy1 : -(4*angleDenFor G)≤y-annAngle k c d)
    (hy2 : y-annAngle k c d≤4*angleDenFor G) :
    (stages:Int)*G≤y-x ∧ (stages:Int)*G≤4*annDen G-(y-x) := by
  have hC : 0≤4*angleDenFor G := by unfold angleDenFor; omega
  have h := asynchronous_circular_gap (W:=(stages:Int)) (s:=(j:Int)) (t:=(k:Int))
    (a:=a) (a':=c) (b:=b) (b':=d) (g:=3*G) (C:=4*angleDenFor G)
    (d:=84) (M:=4*angleDenFor G) (by omega) (by omega) h1 h2 h3 h4
    (by omega) (by omega) hC hshift1 hshift2
  change (stages:Int)*(3*G)-84*(4*angleDenFor G)≤annAngle k c d-annAngle j a b ∧
    (stages:Int)*(3*G)-84*(4*angleDenFor G)≤annAngle j a b+(stages:Int)*(4*angleDenFor G)-annAngle k c d at h
  change (4294967296:Int)*(3*G)-84*(4*angleDenFor G)≤annAngle k c d-annAngle j a b ∧
    (4294967296:Int)*(3*G)-84*(4*angleDenFor G)≤annAngle j a b+4294967296*(4*angleDenFor G)-annAngle k c d at h
  unfold annDen
  change (4294967296:Int)*G≤y-x ∧ (4294967296:Int)*G≤4*(4294967296*angleDenFor G)-(y-x)
  unfold angleDenFor at *
  omega

theorem annDen_pos {G : Int} (hG : 0<G) : 0<annDen G := by
  unfold annDen angleDenFor
  exact Int.mul_pos (by decide) (Int.mul_pos (by decide) hG)

/-- Dyadic radial annulus embedding with explicit circular separation.
    Any two distinct interpolating arms, with samples satisfying their
    stage intervals, remain far above the required strip margin. -/
theorem separated_stage_samples {G a c b d : Int} (hG : 0<G)
    (h1 : 3*G≤c-a) (h2 : 3*G≤d-b)
    (h3 : 3*G≤a+4*angleDenFor G-c) (h4 : 3*G≤b+4*angleDenFor G-d)
    (hshift1 : -(4*angleDenFor G)≤d-c) (hshift2 : d-c≤4*angleDenFor G)
    (p : StageSample G a b) (r : StageSample G c d) :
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
  by_cases hfar : p.j+85≤r.j
  · have hs := stage_ratio hfar p.rhi r.rlo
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
    · exact radial_ratio_far u v p.radius r.radius (2^80) (by omega) (by omega) (by decide) (stage_ratio hfar' r.rhi p.rlo)
    · have hg:=angular_stage_gap hG p.jlt r.jlt h1 h2 h3 h4 (by omega) (by omega) hshift1 hshift2 p.driftLo p.driftHi r.driftLo r.driftHi
      have hpos : 0<(stages:Int)*G := Int.mul_pos (by decide) hG
      have he : den≤1000000*((stages:Int)*G) := by unfold den annDen angleDenFor; rw [Int.mul_left_comm]; exact Int.le_refl _
      exact rational_angle_far p.num r.num den ((stages:Int)*G) p.radius r.radius hdenpos hpos hg.1 (by omega) he hpR hrR

end HyperbolicBugma.DyadicAnnulus

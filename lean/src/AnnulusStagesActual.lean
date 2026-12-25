import AnnulusListPrimitives
namespace HyperbolicBugma.AnnulusStageList
set_option maxRecDepth 10000
set_option maxHeartbeats 5000000
open HyperbolicBugma.AnnulusCanonicalStep HyperbolicBugma.DyadicAnnulus
open HyperbolicBugma.RationalHyperboloid HyperbolicBugma.MetricDiscretization
open HyperbolicBugma.AnnulusArithmetic

/-- Actual annulus begins just outside all eight certified cutoff cells.
    Radius 2^102 is two dyadic stages beyond the conservative baseR. -/
def lowR (j : Nat) : Int := stageLow (j+2)
def highR (j : Nat) : Int := lowR (j+1)

theorem low_ge (j : Nat) : (1:Int)≤lowR j := by
  have h:=stageLow_ge (j+2)
  change (2^100:Int)≤lowR j at h
  omega

theorem low_mono {j k : Nat} (hjk : j≤k) : lowR j≤lowR k := by
  unfold lowR stageLow
  apply Int.mul_le_mul_of_nonneg_left
  · exact pow2_mono (by omega)
  · exact (by decide : 0≤baseR)

theorem low_high (j : Nat) : lowR j≤highR j := low_mono (by omega)

theorem high_eq (j : Nat) : highR j=stageHigh (j+2) := by
  unfold highR lowR stageHigh stageLow
  rw [show j+1+2=j+2+1 by omega]

def angleAt (G a b : Int) (j : Nat) (hb : 0<annDen G) : RationalPoint :=
  pointAt (annAngle j a b) (annDen G) (lowR j) hb (low_ge j)

/-- At a stage's low radius, move the angle by integer numerators. At
    its final angle, move outwards by integer radial increments. -/
def stageList (G a b : Int) (j : Nat) (hg : 0<G) : List RationalPoint :=
  splice
    (angularList (annAngle j a b) (annAngle (j+1) a b) (annDen G) (lowR j) (annDen_pos hg) (low_ge j))
    (radialList (annAngle (j+1) a b) (annDen G) (lowR j) (highR j) (annDen_pos hg) (low_ge j))

theorem stageList_route (G a b : Int) (j : Nat) (hg : 0<G) (hD : lowR j≤annDen G) :
    Route ChartClose (angleAt G a b j (annDen_pos hg)) (angleAt G a b (j+1) (annDen_pos hg))
      (stageList G a b j hg) := by
  exact (splice_route
    (angularList_route _ _ _ _ (annDen_pos hg) (low_ge j) hD)
    (radialList_route _ _ _ _ (annDen_pos hg) (low_ge j) (low_high j))).1

/-- Every point in stageList has the precise radial bounds and the
    coarse angular drift used by the asynchronous separation theorem. -/
structure ShiftedSample (G a b : Int) where
  j : Nat
  radius : Int
  num : Int
  jlt : j<stages
  rlo : lowR j≤radius
  rhi : radius≤highR j
  driftLo : -(4*angleDenFor G)≤num-annAngle j a b
  driftHi : num-annAngle j a b≤4*angleDenFor G

def samplePoint {G a b : Int} (s : ShiftedSample G a b) (hg : 0<G) : RationalPoint :=
  pointAt s.num (annDen G) s.radius (annDen_pos hg) (by have h:=low_ge s.j; have h' :=s.rlo; omega)

theorem annAngle_delta (a b : Int) (j : Nat) : annAngle (j+1) a b-annAngle j a b=b-a := by
  unfold annAngle AnnulusArithmetic.angle
  rw [Int.natCast_add,Int.natCast_one]
  simp only [Int.mul_add,Int.mul_sub,Int.sub_mul,Int.add_mul,Int.one_mul]
  omega

theorem angular_drift_generic {x u v D delta : Int}
    (h : v-u=delta) (hlo : -D≤delta) (hhi : delta≤D)
    (hb : (u≤x∧x≤v)∨(v≤x∧x≤u)) :
    -D≤x-u ∧ x-u≤D := by
  rcases hb <;> omega

theorem stageList_member {G a b : Int} {j : Nat} {hg : 0<G}
    (hj : j<stages) (hD : lowR j≤annDen G)
    (hshift1 : -(4*angleDenFor G)≤b-a) (hshift2 : b-a≤4*angleDenFor G)
    {p : RationalPoint} (hp : p∈stageList G a b j hg) :
    ∃ s : ShiftedSample G a b,p=samplePoint s hg := by
  have hsplice := splice_route
    (angularList_route (annAngle j a b) (annAngle (j+1) a b) (annDen G) (lowR j) (annDen_pos hg) (low_ge j) hD)
    (radialList_route (annAngle (j+1) a b) (annDen G) (lowR j) (highR j) (annDen_pos hg) (low_ge j) (low_high j))
  have he:=annAngle_delta a b j
  unfold stageList at hp
  rcases hsplice.2.2 p hp with hp1|hp2
  · obtain ⟨x,hex,hbetween⟩:=angularList_member hp1
    obtain ⟨hx1,hx2⟩:=angular_drift_generic he hshift1 hshift2 hbetween
    exact ⟨⟨j,lowR j,x,hj,Int.le_refl _,low_high j,hx1,hx2⟩,hex⟩
  · obtain ⟨r,hr,her,hlo,hhi⟩:=radialList_member (low_high j) hp2
    exact ⟨⟨j,r,annAngle (j+1) a b,hj,hlo,hhi,by rw [he]; exact hshift1,by rw [he]; exact hshift2⟩,her⟩

/-- Complete executable list of any finite number of consecutive stages. -/
def annulusList (G a b : Int) (hg : 0<G) : Nat→Nat→List RationalPoint
  | 0,j => [angleAt G a b j (annDen_pos hg)]
  | m+1,j => splice (stageList G a b j hg) (annulusList G a b hg m (j+1))

theorem annulusList_route (G a b : Int) (hg : 0<G) (m j : Nat) (hD : lowR (j+m)≤annDen G) :
    Route ChartClose (angleAt G a b j (annDen_pos hg)) (angleAt G a b (j+m) (annDen_pos hg))
      (annulusList G a b hg m j) := by
  induction m generalizing j with
  | zero=>simpa [annulusList] using Route.single (edge:=ChartClose) (angleAt G a b j (annDen_pos hg))
  | succ m ih=>
    have he : j+1+m=j+(m+1) := by omega
    have hsmall := Int.le_trans (low_mono (show j≤j+(m+1) by omega)) hD
    have htail := ih (j+1) (by rwa [he])
    rw [he] at htail
    exact (splice_route (stageList_route G a b j hg hsmall) htail).1

/-- The final singleton is the last stage endpoint, so every sample of
    a positive-length complete list belongs to one of the actual stages. -/
theorem annulusList_member {G a b : Int} {hg : 0<G} {m j : Nat}
    (hm : 0<m) (hj : j+m≤stages) (hD : lowR (j+m)≤annDen G)
    (hshift1 : -(4*angleDenFor G)≤b-a) (hshift2 : b-a≤4*angleDenFor G)
    {p : RationalPoint} (hp : p∈annulusList G a b hg m j) :
    ∃ s : ShiftedSample G a b,p=samplePoint s hg := by
  induction m generalizing j with
  | zero=>omega
  | succ m ih=>
    have hsmall := Int.le_trans (low_mono (show j≤j+(m+1) by omega)) hD
    have he : j+1+m=j+(m+1) := by omega
    have htail := annulusList_route G a b hg m (j+1) (by rwa [he])
    have hsplice := splice_route (stageList_route G a b j hg hsmall) htail
    simp only [annulusList] at hp
    rcases hsplice.2.2 p hp with hp1|hp2
    · exact stageList_member (by omega) hsmall hshift1 hshift2 hp1
    · by_cases hz : m=0
      · subst m
        simp only [annulusList,List.mem_singleton] at hp2
        have he' := route_end (stageList_route G a b j hg hsmall)
        rw [hp2]
        exact stageList_member (by omega) hsmall hshift1 hshift2 he'
      · exact ih (by omega) (show j+1+m≤stages by omega) (by rwa [he]) hp2

/-- The entire arm. The enormous denominator can be chosen once and
    for all. Its size, and the number of generated samples, are fixed
    constants independent of input strip width. -/
def fullArm (G a b : Int) (hg : 0<G) : List RationalPoint :=
  annulusList G a b hg stages 0

theorem fullArm_route (G a b : Int) (hg : 0<G) (hD : lowR stages≤annDen G) :
    Route ChartClose (angleAt G a b 0 (annDen_pos hg)) (angleAt G a b stages (annDen_pos hg))
      (fullArm G a b hg) := by
  simpa [fullArm] using annulusList_route G a b hg stages 0 (by simpa using hD)

theorem fullArm_member {G a b : Int} {hg : 0<G} (hD : lowR stages≤annDen G)
    (hshift1 : -(4*angleDenFor G)≤b-a) (hshift2 : b-a≤4*angleDenFor G)
    {p : RationalPoint} (hp : p∈fullArm G a b hg) :
    ∃ s : ShiftedSample G a b,p=samplePoint s hg :=
  annulusList_member (by decide) (by omega : 0+stages≤stages) (by simpa using hD) hshift1 hshift2 hp

end HyperbolicBugma.AnnulusStageList

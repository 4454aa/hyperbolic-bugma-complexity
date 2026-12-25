import OldTailChartExclusion
import TailOldCompatibility
import ShiftedAnnulusSeparation

namespace HyperbolicBugma.CompleteCutArms
set_option maxRecDepth 10000
set_option maxHeartbeats 5000000
open HyperbolicBugma.RationalDisk HyperbolicBugma.RationalHyperboloid HyperbolicBugma.RadialMetric
open HyperbolicBugma.AnnulusAngle HyperbolicBugma.AngularMetric HyperbolicBugma.AnnulusArithmetic
open HyperbolicBugma.DyadicAnnulus HyperbolicBugma.AnnulusStageList HyperbolicBugma.AnnulusCanonicalStep
open HyperbolicBugma.GeneralAnnulusSeparation HyperbolicBugma.OldTailChartExclusion
open HyperbolicBugma.AnnulusRescale HyperbolicBugma.ShiftedAnnulusSeparation
open HyperbolicBugma.TailOldCompatibility HyperbolicBugma.TailPrefixData HyperbolicBugma.CutSampleData
open HyperbolicBugma.CutEndpointBridge HyperbolicBugma.MetricDiscretization
open HyperbolicBugma.Physical HyperbolicBugma.Periodic

def cutStart (lock : Bool) (i : Fin 4) : Int := if lock then lockStart i else crossStart i
def cutEnd (lock : Bool) (i : Fin 4) : Int := if lock then lockEnd i else crossEnd i
def cutR (lock : Bool) (i : Fin 4) : Int := if lock then lockRadii (portOrder true i) else crossRadii (portOrder false i)
def cutPrefix (lock : Bool) (i : Fin 4) : List RadialAngle := if lock then lockPrefix (portOrder true i) else crossPrefix (portOrder false i)
def cutCell (lock : Bool) (i : Fin 4) : Vec := if lock then lockCut (portOrder true i) else crossCut (portOrder false i)
def oldCenter (lock : Bool) (i : Fin 4) (j : Nat) : Vec :=
  if lock then lockPrefixCenter (portOrder true i) j else crossPrefixCenter (portOrder false i) j

theorem gap_const : angleDen=1000000*gapNumerator := by decide
theorem gap_pos : 0<gapNumerator := by decide

theorem cut_r_interval : ∀ lock : Bool,∀ i : Fin 4,
    (2^100:Int)≤cutR lock i ∧ cutR lock i≤2^102 := by native_decide

theorem cut_shift : ∀ lock : Bool,∀ i : Fin 4,
    -(4*angleDen)≤cutEnd lock i-cutStart lock i ∧ cutEnd lock i-cutStart lock i≤4*angleDen := by native_decide

theorem cut_pair_gaps : ∀ lock : Bool,∀ i j : Fin 4,i<j→
    3*gapNumerator≤cutStart lock i-cutStart lock j ∧
    3*gapNumerator≤cutEnd lock i-cutEnd lock j ∧
    3*gapNumerator≤cutStart lock j+4*angleDen-cutStart lock i ∧
    3*gapNumerator≤cutEnd lock j+4*angleDen-cutEnd lock i := by native_decide

theorem order_injective : ∀ lock : Bool,∀ i j : Fin 4,portOrder lock i=portOrder lock j→i=j := by decide

def scaleG (W : Int) : Int := W*gapNumerator

theorem scaleG_pos {W : Int} (hW : 0<W) : 0<scaleG W := Int.mul_pos hW gap_pos
theorem angleDen_scaled (W : Int) : angleDenFor (scaleG W)=W*angleDen := by
  unfold scaleG angleDenFor
  rw [gap_const,Int.mul_left_comm]

theorem annDen_scaled (W : Int) : annDen (scaleG W)=((stages:Int)*W)*angleDen := by
  unfold annDen
  rw [angleDen_scaled,Int.mul_assoc]

theorem scale_shift {W : Int} (hW : 0<W) (lock : Bool) (i : Fin 4) :
    -(4*angleDenFor (scaleG W))≤W*cutEnd lock i-W*cutStart lock i ∧
    W*cutEnd lock i-W*cutStart lock i≤4*angleDenFor (scaleG W) := by
  obtain ⟨hh,h'⟩:=cut_shift lock i
  have h0:=Int.mul_le_mul_of_nonneg_left hh (show 0≤W by omega)
  have h1:=Int.mul_le_mul_of_nonneg_left h' (show 0≤W by omega)
  rw [angleDen_scaled]
  rw [Int.mul_neg,Int.mul_sub,show W*(4*angleDen)=4*(W*angleDen) by ac_rfl] at h0
  rw [Int.mul_sub,show W*(4*angleDen)=4*(W*angleDen) by ac_rfl] at h1
  exact ⟨h0,h1⟩

theorem annAngle_zero (a b : Int) : annAngle 0 a b=(stages:Int)*a := by
  simp [annAngle,AnnulusArithmetic.angle]

theorem annAngle_last (a b : Int) : annAngle stages a b=(stages:Int)*b := by
  simp [annAngle,AnnulusArithmetic.angle]

/-- The entrance piece covers the gap between the actual verified cutoff
    cell and the common first radius. No angular interpolation occurs here. -/
def entrance (W : Int) (hW : 0<W) (lock : Bool) (i : Fin 4) : List RationalPoint :=
  radialList (annAngle 0 (W*cutStart lock i) (W*cutEnd lock i)) (annDen (scaleG W))
    (cutR lock i) (lowR 0) (annDen_pos (scaleG_pos hW)) (by have h:=cut_r_interval lock i; omega)

def arm (W : Int) (hW : 0<W) (lock : Bool) (i : Fin 4) : List RationalPoint :=
  splice (entrance W hW lock i) (fullArm (scaleG W) (W*cutStart lock i) (W*cutEnd lock i) (scaleG_pos hW))

def firstPoint (W : Int) (hW : 0<W) (lock : Bool) (i : Fin 4) : RationalPoint :=
  pointAt (annAngle 0 (W*cutStart lock i) (W*cutEnd lock i)) (annDen (scaleG W))
    (cutR lock i) (annDen_pos (scaleG_pos hW)) (by have h:=cut_r_interval lock i; omega)

def finalPoint (W : Int) (hW : 0<W) (lock : Bool) (i : Fin 4) : RationalPoint :=
  angleAt (scaleG W) (W*cutStart lock i) (W*cutEnd lock i) stages (annDen_pos (scaleG_pos hW))

theorem entrance_route (W : Int) (hW : 0<W) (lock : Bool) (i : Fin 4) :
    Route ChartClose (firstPoint W hW lock i)
      (angleAt (scaleG W) (W*cutStart lock i) (W*cutEnd lock i) 0 (annDen_pos (scaleG_pos hW)))
      (entrance W hW lock i) := by
  apply radialList_route
  exact Int.le_trans (cut_r_interval lock i).2 (by decide : (2^102:Int)≤lowR 0)

theorem arm_route (W : Int) (hW : 0<W) (lock : Bool) (i : Fin 4)
    (hD : lowR stages≤annDen (scaleG W)) :
    Route ChartClose (firstPoint W hW lock i) (finalPoint W hW lock i) (arm W hW lock i) :=
  (splice_route (entrance_route W hW lock i)
    (fullArm_route (scaleG W) _ _ (scaleG_pos hW) hD)).1

/-- Every route point is either on the initial radial approach, or on a
    certified stage of the angularly interpolated annulus. -/
theorem arm_member {W : Int} {hW : 0<W} {lock : Bool} {i : Fin 4}
    (hD : lowR stages≤annDen (scaleG W)) {p : RationalPoint}
    (hp : p∈arm W hW lock i) :
    (∃ R : Int,∃ hR : 1≤R,cutR lock i≤R ∧ R≤lowR 0 ∧
      p=pointAt (annAngle 0 (W*cutStart lock i) (W*cutEnd lock i)) (annDen (scaleG W)) R
        (annDen_pos (scaleG_pos hW)) hR) ∨
    (∃ s : ShiftedSample (scaleG W) (W*cutStart lock i) (W*cutEnd lock i),
      p=samplePoint s (scaleG_pos hW)) := by
  have h := splice_route (entrance_route W hW lock i) (fullArm_route (scaleG W) _ _ (scaleG_pos hW) hD)
  rcases h.2.2 p hp with h|h
  · obtain ⟨R,hR,he,hl,hu⟩:=radialList_member
      (Int.le_trans (cut_r_interval lock i).2 (by decide : (2^102:Int)≤lowR 0)) h
    exact Or.inl ⟨R,hR,hl,hu,he⟩
  · exact Or.inr (fullArm_member hD (scale_shift hW lock i).1 (scale_shift hW lock i).2 h)

/-- Local angular offsets from the supplied data are exact, rather than
    numerical principal-argument choices. -/
theorem common_cut_end (lock : Bool) (i : Fin 4) :
    (cutStart lock i)%(4*angleDen)=angleNumerator (cutPrefix lock i).getLast! ∧
      cutR lock i=(cutPrefix lock i).getLast!.radius ∧
      cutCell lock i=oldCenter lock i ((cutPrefix lock i).length-1) := by
  have h:=end_matches_all lock i
  unfold endMatches at h
  change decide (_ ∧ _ ∧ _ ∧ _) = true at h
  have h':=of_decide_eq_true h
  cases lock <;> exact ⟨h'.1,h'.2.1,h'.2.2.1⟩

theorem old_lift (lock : Bool) (i : Fin 4) :
    cutStart lock i=angleNumerator (cutPrefix lock i).getLast!+
      4*angleDen*(cutStart lock i/(4*angleDen)) := by
  have h:=Int.ediv_add_emod (cutStart lock i) (4*angleDen)
  rw [(common_cut_end lock i).1] at h
  omega

end HyperbolicBugma.CompleteCutArms

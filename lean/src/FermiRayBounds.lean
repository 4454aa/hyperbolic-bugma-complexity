import FermiHighStripClear

namespace HyperbolicBugma.FermiRayBounds
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000
open HyperbolicBugma.Physical HyperbolicBugma.Periodic HyperbolicBugma.AddressCoefficients
open HyperbolicBugma.DistanceCoefficient HyperbolicBugma.ExactVoronoi HyperbolicBugma.QuadraticOrder
open HyperbolicBugma.FermiFieldOrder HyperbolicBugma.FermiStrip HyperbolicBugma.LorentzCone
open HyperbolicBugma.FermiTemplateWindow HyperbolicBugma.FermiNearestRoute HyperbolicBugma.FermiAxisNearest
open HyperbolicBugma.FermiAdvance HyperbolicBugma.FermiBoost HyperbolicBugma.FermiVerticalRoute
open HyperbolicBugma.FermiHorizontalMetric HyperbolicBugma.FermiHorizontalPoint HyperbolicBugma.FermiHorizontalPointValid
open HyperbolicBugma.FermiHorizontalListSplit HyperbolicBugma.FermiHorizontalPointClose
open HyperbolicBugma.FermiHighRowCrossing HyperbolicBugma.FermiLocalCoordinates
open HyperbolicBugma.FermiRightEndpoint HyperbolicBugma.FermiMirroredShoulder HyperbolicBugma.FermiMarginMonotone
open HyperbolicBugma.ActualCenterRoute HyperbolicBugma.MetricDiscretization HyperbolicBugma.RoomTransport
open HyperbolicBugma.FermiHorizontalAttachSplit HyperbolicBugma.FermiTrimmedRoute HyperbolicBugma.FermiIncident
open HyperbolicBugma.ActualRoomSeparation HyperbolicBugma.FermiEdges HyperbolicBugma.FermiHorizontalSplice
open HyperbolicBugma.FermiOppositeClear HyperbolicBugma.FermiTemplateSize


open HyperbolicBugma.FermiFarIntervals HyperbolicBugma.FermiUnitLine HyperbolicBugma.FermiFarColumnLine
open HyperbolicBugma.FermiElevationLine HyperbolicBugma.FermiElevationClear HyperbolicBugma.FermiFarColumn
open HyperbolicBugma.FermiGridSources (retreat_sample_s_nonpos)
open HyperbolicBugma.FermiStripClearance (translate_fermi ColTube)


open HyperbolicBugma.FermiGridSources (line_c_monoN)
open HyperbolicBugma.FermiStripClearance (line_axis_distance)
open HyperbolicBugma.FermiAxisNearest

theorem axis_nonneg_s (n : Nat) : NN (axis n).s := advanceN_s_nonneg n axisOrigin (Or.inl rfl)

theorem axis_c_mono {i j : Nat} (h : i≤j) : Le (axis i).c (axis j).c := by
  have he : j=j-i+i:=by omega
  have hEq : axis j=advanceN (j-i) (axis i):=by
    have h' := congrArg axis he
    change advanceN j axisOrigin=advanceN (j-i+i) axisOrigin at h'
    rw [advanceN_add] at h'
    exact h'
  rw [hEq]
  exact line_c_monoN _ _ (axis_nonneg_s i)

theorem axis_mul_bounds (n : Nat) (a : LinePoint) (ha : NN a.s) :
    Le (((axis n).c).mul a.c) (advanceN n a).c ∧
    Le (((axis n).s).mul a.c) (advanceN n a).s := by
  induction n with
  | zero =>
    change Le (Phi.one.mul a.c) a.c ∧ Le (Phi.zero.mul a.c) a.s
    rw [pone_mul,pmul_comm Phi.zero,FermiStrip.pmul_zero]
    refine ⟨le_refl _,?_⟩
    unfold Le
    have h : a.s.sub Phi.zero=a.s := by apply phi_ext <;> simp [Phi.sub,Phi.zero]
    rwa [h]
  | succ n ih =>
    obtain ⟨hc,hs⟩:=ih
    constructor
    · change Le ((phi.mul ((axis n).c.add (axis n).s)).mul a.c)
        (phi.mul ((advanceN n a).c.add (advanceN n a).s))
      rw [pmul_assoc,padd_mul]
      exact le_mul_left (le_add hc hs) (Or.inr (by decide))
    · change Le (((axis n).c.add (phi.mul (axis n).s)).mul a.c)
        ((advanceN n a).c.add (phi.mul (advanceN n a).s))
      rw [padd_mul,pmul_assoc]
      exact le_add hc (le_mul_left hs (Or.inr (by decide)))

theorem axis_mul_lower (i j : Nat) : Le ((axis i).c.mul (axis j).c) (axis (i+j)).c := by
  change Le ((axis i).c.mul (axis j).c) (advanceN (i+j) axisOrigin).c
  rw [advanceN_add]
  exact (axis_mul_bounds i (axis j) (axis_nonneg_s j)).1

theorem ray_anchor (i : Nat) : eastCenter i=anchor i 0 := by
  rw [east_center_eq,translate_origin_eq]
  rfl


theorem ray_dot_origin (i : Nat) : dot unitK (eastCenter i)=(axis i).c := by
  rw [east_center_eq,translate_origin_eq,TailSeparation.dot_swap,dot_unitK]
  unfold fermi axisOrigin
  rw [pmul_one]
  rfl

theorem ray_dot (i j : Nat) : dot (eastCenter i) (eastCenter (i+j))=(axis j).c := by
  rw [ray_anchor,ray_anchor]
  unfold anchor
  rw [fermi_dot,line_axis_distance]
  simp only [axis_d,pmul_one,pone_mul,show lineDot (axis 0) (axis 0)=Phi.one by decide,
    show (axis 0).c=Phi.one by decide]
  apply phi_ext <;> simp [Phi.sub,Phi.add,Phi.one] <;> omega

end HyperbolicBugma.FermiRayBounds

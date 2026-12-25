import FermiGridSeparation

namespace HyperbolicBugma.FermiGridEdgeGap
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


open HyperbolicBugma.FermiRayBounds HyperbolicBugma.FermiVerticalRoute


open HyperbolicBugma.FermiRayContinuation HyperbolicBugma.FiniteRouteList
open HyperbolicBugma.ActualCenterRoute HyperbolicBugma.ActualArmTransport HyperbolicBugma.CutArmRay
open HyperbolicBugma.FermiEdges HyperbolicBugma.FramePorts HyperbolicBugma.StraightFrames


open HyperbolicBugma.FermiRayRoutes HyperbolicBugma.FermiAllCardinals
open HyperbolicBugma.FermiShoulderShell
open HyperbolicBugma.ActualArmTransport (transport_route shift_close shift_future)
open HyperbolicBugma.OriginGuard (far_symm)
open HyperbolicBugma.ActualRoomSeparation (shift_unit_center)


open HyperbolicBugma.FermiLocalExtension

open HyperbolicBugma.CardinalRayGap HyperbolicBugma.FermiAllColumns
open HyperbolicBugma.FermiLocalCoordinates HyperbolicBugma.RoomSweep HyperbolicBugma.GramInverse
open HyperbolicBugma.FramePorts HyperbolicBugma.StraightFrames
open HyperbolicBugma.FrameUniqueness (rotationFrame)
open HyperbolicBugma.ActualRouteFrames (frameValid)


open HyperbolicBugma.FermiMacroFrames HyperbolicBugma.FermiRayCutoff
open HyperbolicBugma.FermiMirroredShoulder (chartMap mirror)
open HyperbolicBugma.FermiRightEndpoint (rightFrame)
open HyperbolicBugma.FermiElevationClear HyperbolicBugma.FermiElevationLine HyperbolicBugma.FermiUnitLine
open HyperbolicBugma.ActualRoomSeparation (shift_unit_center)


open HyperbolicBugma.FermiMacroLinks HyperbolicBugma.FermiHorizontalEnds
open HyperbolicBugma.CutExtendedArms HyperbolicBugma.OldPrefixRadiusBound


open HyperbolicBugma.FermiStrongGridScale HyperbolicBugma.FermiHalfspaceRoute
open HyperbolicBugma.FermiAllColumns HyperbolicBugma.FermiHorizontalEnds
open HyperbolicBugma.FermiStripClearance (RowTube horizontal_mem_row)


open HyperbolicBugma.FermiStrongGridHorizontal
open HyperbolicBugma.FermiHighStripClear HyperbolicBugma.FermiAllColumns
open HyperbolicBugma.FermiStripClearance (row_tubes_clear col_tubes_clear row_tube_translate RowTube ColTube)


open HyperbolicBugma.FermiGridSeparation HyperbolicBugma.FermiHighColumn
open HyperbolicBugma.FermiStripClearance (line_axis_distance)

theorem unit_unit_gap {a b : LinePoint} (ha : UnitLine a) (hb : UnitLine b)
    {i q : Nat} (hd : i+2≤q) :
    Le (phi.mul ((advanceN i a).d.mul (advanceN q b).d))
      (lineDot (advanceN i a) (advanceN q b)) := by
  let n:=q-i-1
  have hq : q=i+(n+1):=by dsimp [n]; omega
  have he : advanceN q b=advanceN i (advanceN (n+1) b) := by rw [hq,advanceN_add]
  rw [he,dot_advanceN,advanceN_d,advanceN_d,advanceN_d]
  exact line_interval_gap n (by dsimp [n]; omega) a b ha.2 hb.1

theorem horizontal_units_gap {S : GridScale} {i q j : Nat} (hd : i+2≤q)
    {w z : Vec} (hw : UnitTube ((2^64)*S.R) i (S.row j) w) (hz : UnitTube ((2^64)*S.R) q (S.row j) z) :
    ¬closeSq (4^9) w z := by
  let P:=(2^64:Int)*S.R
  let K:=4*P*P*(4^9)
  have hP:=grid_Ppos S
  have hK:=grid_Kpos S
  obtain ⟨hwF,a,ha,hwa⟩:=hw
  obtain ⟨hzF,b,hb,hzb⟩:=hz
  have hrow : Lt ((Z (2*K)).mul (axis (S.row j)).d) (axis (S.row j)).c := by
    have h:=advance_lower_long (S.row_big j) axisOrigin unit_axis0.1
    rw [axis_d,pmul_one]
    change Le ((Z (2^S.k)).mul Phi.one) (axis (S.row j)).c at h
    rw [pmul_one] at h
    exact lt_trans_le (lt_z S.kBig) h
  have hgap:=high_gap_far (s:=axis (S.row j)) hK (unit_unit_gap ha hb hd) hrow
  have haF:=fermi_future (advanceN i a) (axis (S.row j))
  have hbF:=fermi_future (advanceN q b) (axis (S.row j))
  intro hc
  have h1:=close_triangle haF hwF hzF (close_symm hwa) hc
  have h2:=close_triangle haF hzF hbF h1 hzb
  have hnon : 0≤2*(2*P*(4^9))*P := Int.mul_nonneg (Int.mul_nonneg (by decide) (Int.mul_nonneg (by omega) (by decide))) (by omega)
  have hKS : 2*(2*P*(4^9))*P≤K := by rw [grid_K_eq]; exact Int.le_refl _
  exact not_close_far hgap (close_mono haF hbF hnon hKS h2)

theorem horizontal_edges_nonincident {S : GridScale} {i q j r : Nat}
    (hd : j≠r∨i+2≤q∨q+2≤i) (H : HorizontalTemplate S j) (G : HorizontalTemplate S r)
    {w z : Vec} (hw : w∈H.cells) (hz : z∈G.cells) :
    ¬closeSq (4^9) (xTranslate i w) (xTranslate q z) := by
  let P:=(2^64:Int)*S.R
  let K:=4*P*P*(4^9)
  have hP:=grid_Ppos S
  have hK:=grid_Kpos S
  have hKS : 2*(2*P*(4^9))*P≤K := by rw [grid_K_eq]; exact Int.le_refl _
  rcases hd with hr|h|h
  · have h1:=row_tube_translate i (H.cellRow _ hw)
    have h2:=row_tube_translate q (G.cellRow _ hz)
    rcases Nat.lt_or_gt_of_ne hr with hh|hh
    · exact row_tubes_clear (by omega) (by omega) (by decide) hK hKS (grid_K_small S) (S.row_gap hh) h1 h2
    · intro hc
      exact row_tubes_clear (by omega) (by omega) (by decide) hK hKS (grid_K_small S) (S.row_gap hh) h2 h1 (close_symm hc)
  · by_cases hr : j=r
    · subst r
      exact horizontal_units_gap h (unit_tube_translate _ _ (H.cellTube _ hw)) (unit_tube_translate _ _ (G.cellTube _ hz))
    · have h1:=row_tube_translate i (H.cellRow _ hw)
      have h2:=row_tube_translate q (G.cellRow _ hz)
      rcases Nat.lt_or_gt_of_ne hr with hh|hh
      · exact row_tubes_clear (by omega) (by omega) (by decide) hK hKS (grid_K_small S) (S.row_gap hh) h1 h2
      · intro hc
        exact row_tubes_clear (by omega) (by omega) (by decide) hK hKS (grid_K_small S) (S.row_gap hh) h2 h1 (close_symm hc)
  · by_cases hr : j=r
    · subst r
      intro hc
      exact horizontal_units_gap h (unit_tube_translate _ _ (G.cellTube _ hz)) (unit_tube_translate _ _ (H.cellTube _ hw)) (close_symm hc)
    · have h1:=row_tube_translate i (H.cellRow _ hw)
      have h2:=row_tube_translate q (G.cellRow _ hz)
      rcases Nat.lt_or_gt_of_ne hr with hh|hh
      · exact row_tubes_clear (by omega) (by omega) (by decide) hK hKS (grid_K_small S) (S.row_gap hh) h1 h2
      · intro hc
        exact row_tubes_clear (by omega) (by omega) (by decide) hK hKS (grid_K_small S) (S.row_gap hh) h2 h1 (close_symm hc)

theorem same_column_dot (i j n : Nat) : dot (anchor i j) (anchor i (j+n))=(axis n).c := by
  unfold anchor
  rw [fermi_dot,line_axis_distance,show lineDot (axis i) (axis i)=AddressCoefficients.sq (axis i).d from (axis i).norm]
  rw [axis_d,show AddressCoefficients.sq Phi.one=Phi.one by decide,pmul_one,pone_mul]
  have he : Phi.one.sub Phi.one=Phi.zero := by decide
  rw [he,FermiStrip.pmul_zero,FermiStrip.padd_zero]

theorem vertical_distinct_columns_clear (S : GridScale) {i q j r : Nat} (hd : i≠q) (hj : S.base≤j) :
    ¬closeSq (4^9) (anchor i j) (anchor q r) := by
  have hK : (0:Int)<4^9 := by decide
  have hPow : 2*(4^9:Int)<(2:Int)^S.k := by
    have hp:=grid_Ppos S
    have hk:=S.kBig
    have h1:=Int.mul_self_le_mul_self (show (0:Int)≤1 by decide) (show 1≤(2^64:Int)*S.R by omega)
    have h2:=Int.mul_le_mul_of_nonneg_left h1 (by decide : (0:Int)≤4^9)
    have h3:=Int.mul_le_mul_of_nonneg_left h2 (by decide : (0:Int)≤8)
    have he : 8*((4^9:Int)*(((2^64:Int)*S.R)*((2^64:Int)*S.R)))=2*(4*((2^64:Int)*S.R)*((2^64:Int)*S.R)*(4^9)) := by
      rw [show (8:Int)=2*4 by decide]; ac_rfl
    rw [he] at h3
    omega
  exact not_close_far (high_columns_far hd hK hPow (by have :=S.baseBig; omega))

theorem vertical_same_column_clear (S : GridScale) {i j r : Nat} (hr : j+S.V≤r) :
    ¬closeSq (4^9) (anchor i j) (anchor i r) := by
  intro hc
  have h1 := close_center_le (anchor_actual i j).2 (anchor_actual i r).2 (anchor_actual i j).1 (anchor_actual i r).1 (by decide) hc
  have he : r=j+(r-j):=by omega
  have hh:=congrArg (anchor i) he
  rw [hh,same_column_dot] at h1
  have h2:=ray_radius_lower (show 0<(2^29:Int)*S.R by have :=S.hT; have :=S.hRT; omega) S.vFar
  have h3:=axis_c_mono (i:=S.V) (j:=r-j) (by omega)
  have h4:=le_trans h2 (le_trans h3 h1)
  have h5 : Lt (Z (4^9)) (Z ((2^29)*S.R)):=lt_z (by have :=S.hT; have :=S.hRT; omega)
  have hbad:=lt_trans_le h5 h4
  unfold Lt at hbad
  rw [show (Z (4^9)).sub (Z (4^9))=Phi.zero by decide] at hbad
  contradiction

end HyperbolicBugma.FermiGridEdgeGap

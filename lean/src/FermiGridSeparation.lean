import FermiStrongGridHorizontal

namespace HyperbolicBugma.FermiGridSeparation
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

def BoxTube (S : GridScale) (i j : Nat) (w : Vec) : Prop :=
    Future w ∧ closeSq ((2^64)*S.R) (anchor i (S.row j)) w

theorem box_row {S : GridScale} {i j : Nat} {w : Vec} (h : BoxTube S i j w) :
    RowTube ((2^64)*S.R) (S.row j) w := ⟨h.1,axis i,close_symm h.2⟩

theorem box_col {S : GridScale} {i j : Nat} {w : Vec} (h : BoxTube S i j w) :
    ColTube ((2^64)*S.R) i w := ⟨h.1,axis (S.row j),close_symm h.2⟩

theorem grid_Ppos (S : GridScale) : 0<((2^64:Int)*S.R) := by have :=S.hT; have :=S.hRT; omega

theorem grid_Kpos (S : GridScale) : 0<4*((2^64:Int)*S.R)*((2^64:Int)*S.R)*(4^9) := by
  have h:=grid_Ppos S
  exact Int.mul_pos (Int.mul_pos (Int.mul_pos (by decide) h) h) (by decide)

theorem grid_K_eq (P L : Int) : 2*(2*P*L)*P=4*P*P*L := by rw [show (4:Int)=2*2 by decide]; ac_rfl

theorem grid_K_small (S : GridScale) : 4*((2^64:Int)*S.R)*((2^64:Int)*S.R)*(4^9)<(2:Int)^S.k := by
  have h:=grid_Kpos S
  have :=S.kBig
  omega

theorem box_pair_clear {S : GridScale} {i j q r : Nat}
    (hd : i≠q∨j≠r) {w z : Vec} (hw : BoxTube S i j w) (hz : BoxTube S q r z) :
    ¬closeSq (4^9) w z := by
  let P:=(2^64:Int)*S.R
  let K:=4*P*P*(4^9)
  have hP:=grid_Ppos S
  have hK:=grid_Kpos S
  have hKS : 2*(2*P*(4^9))*P≤K := by rw [grid_K_eq]; exact Int.le_refl _
  rcases hd with hc|hr
  · have hFar:=high_columns_far (i:=i) (q:=q) (j:=S.row j) (r:=S.row r) (k:=S.k) (K:=K)
      hc hK S.kBig (S.row_big j)
    intro h
    have h1:=close_triangle (anchor_actual i (S.row j)).2 hw.1 hz.1 hw.2 h
    have h2:=close_triangle (anchor_actual i (S.row j)).2 hz.1 (anchor_actual q (S.row r)).2 h1 (close_symm hz.2)
    have hn : 0≤2*(2*P*(4^9))*P := Int.mul_nonneg (Int.mul_nonneg (by decide) (Int.mul_nonneg (by omega) (by decide))) (by omega)
    exact not_close_far hFar (close_mono (anchor_actual i (S.row j)).2 (anchor_actual q (S.row r)).2 hn hKS h2)
  · rcases Nat.lt_or_gt_of_ne hr with h|h
    · exact row_tubes_clear (by omega) (by omega) (by decide) hK hKS (grid_K_small S) (S.row_gap h) (box_row hw) (box_row hz)
    · intro hh
      exact row_tubes_clear (by omega) (by omega) (by decide) hK hKS (grid_K_small S) (S.row_gap h) (box_row hz) (box_row hw) (close_symm hh)

/-- A horizontal edge is separated from every nonincident vertex
    box, uniformly in the number of columns. -/
theorem horizontal_box_clear {S : GridScale} {i j q r : Nat} {H : HorizontalTemplate S j}
    (hd : j≠r∨(q≠i∧q≠i+1)) {w z : Vec} (hw : w∈H.cells) (hz : BoxTube S q r z) :
    ¬closeSq (4^9) (xTranslate i w) z := by
  let P:=(2^64:Int)*S.R
  let K:=4*P*P*(4^9)
  have hP:=grid_Ppos S
  have hK:=grid_Kpos S
  have hKS : 2*(2*P*(4^9))*P≤K := by rw [grid_K_eq]; exact Int.le_refl _
  rcases hd with hr|hc
  · have hRow := row_tube_translate i (H.cellRow _ hw)
    rcases Nat.lt_or_gt_of_ne hr with h|h
    · exact row_tubes_clear (by omega) (by omega) (by decide) hK hKS (grid_K_small S) (S.row_gap h) hRow (box_row hz)
    · intro hh
      exact row_tubes_clear (by omega) (by omega) (by decide) hK hKS (grid_K_small S) (S.row_gap h) (box_row hz) hRow (close_symm hh)
  · have hOff : i+2≤q∨q+1≤i:=by omega
    have ht:=unit_tube_translate i (S.row j) (H.cellTube _ hw)
    exact high_unit_col_clear (by omega) (by omega) (by decide) hK hKS S.kBig (S.row_big j) hOff ht (box_col hz)

/-- Any actual vertical center at or above the strip's base is far
    from a nonincident box if its column differs, or if the box row
    is outside its short macro row interval. -/
theorem vertical_box_clear {S : GridScale} {i r q j : Nat} (hR : S.base≤r)
    (hd : i≠q∨r+2*S.k≤S.row j∨S.row j+2*S.k≤r)
    {z : Vec} (hz : BoxTube S q j z) : ¬closeSq (4^9) (anchor i r) z := by
  let P:=(2^64:Int)*S.R
  let K:=4*P*P*(4^9)
  have hP:=grid_Ppos S
  have hK:=grid_Kpos S
  have hK1 : 2*(2*(1:Int)*(4^9))*P≤K := by
    rw [show 2*(2*(1:Int)*(4^9))*P=4*P*(4^9) by omega]
    unfold K
    have h:=Int.mul_le_mul_of_nonneg_right (show 1≤P by omega) (show 0≤P by omega)
    rw [Int.one_mul] at h
    have h':=Int.mul_le_mul_of_nonneg_left h (by decide : (0:Int)≤4)
    have h'':=Int.mul_le_mul_of_nonneg_right h' (by decide : (0:Int)≤4^9)
    simpa only [Int.mul_one,Int.mul_assoc] using h''
  have hK2 : 2*(2*P*(4^9))*1≤K := by
    rw [show 2*(2*P*(4^9))*1=4*P*(4^9) by omega]
    unfold K
    have h:=Int.mul_le_mul_of_nonneg_left (show 1≤P by omega) (show 0≤4*P by omega)
    rw [Int.mul_one] at h
    exact Int.mul_le_mul_of_nonneg_right h (by decide)
  have hv : RowTube 1 r (anchor i r) := ⟨(anchor_actual i r).2,axis i,close_self _⟩
  rcases hd with hc|h|h
  · have hFar := high_columns_far (i:=i) (q:=q) (j:=r) (r:=S.row j) (k:=S.k) (K:=K)
      hc hK S.kBig (by have :=S.baseBig; omega)
    intro hh
    have h1:=close_triangle (anchor_actual i r).2 hz.1 (anchor_actual q (S.row j)).2 hh (close_symm hz.2)
    have hComp : 2*(4^9)*P≤K := by
      -- Use the stronger bound already proved with one extra factor two.
      exact Int.le_trans (by omega : 2*(4^9)*P≤2*(2*1*(4^9))*P) hK1
    exact not_close_far hFar (close_mono (anchor_actual i r).2 (anchor_actual q (S.row j)).2 (by omega) hComp h1)
  · exact row_tubes_clear (by decide) (by omega) (by decide) hK hK1 (grid_K_small S) h hv (box_row hz)
  · intro hh
    exact row_tubes_clear (by omega) (by decide) (by decide) hK hK2 (grid_K_small S) h (box_row hz) hv (close_symm hh)

end HyperbolicBugma.FermiGridSeparation

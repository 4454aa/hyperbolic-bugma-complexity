import FermiEmptyModule
import FermiGridEdgeGap

namespace HyperbolicBugma.FermiGridFamily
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


open HyperbolicBugma.FermiHalfspaceRoute
open HyperbolicBugma.SweepBound (inverseShift_shift_general)
open HyperbolicBugma.FermiMacroLinks


open HyperbolicBugma.FermiGridSides
open HyperbolicBugma.FermiHalfspaceRoute
open HyperbolicBugma.FermiHalfspace
open HyperbolicBugma.FermiHorizontalEnds
open HyperbolicBugma.FermiAllCardinals
open HyperbolicBugma.CardinalRayGap
open HyperbolicBugma.FermiMacroLinks HyperbolicBugma.FermiMacroFrames
open HyperbolicBugma.SweepBound (inverseShift_shift_general)


open HyperbolicBugma.FermiIncidentModuleClear
open HyperbolicBugma.CutDecomposedArms HyperbolicBugma.CutoffLarge
open HyperbolicBugma.CompleteCutArms HyperbolicBugma.CutArmRay
open HyperbolicBugma.FermiStrongGridHorizontal HyperbolicBugma.FermiStrongGridScale
open HyperbolicBugma.OldPrefixRadiusBound


open HyperbolicBugma.FermiDeviceTemplates


open HyperbolicBugma.FermiDeviceTemplates HyperbolicBugma.FermiEmptyModule
open HyperbolicBugma.FermiGridEdgeGap HyperbolicBugma.FermiGridSeparation
open HyperbolicBugma.FermiStrongGridScale HyperbolicBugma.FermiStrongGridHorizontal

/-- At bounded row count one needs only this finite family of constant
    templates; the function presentation merely avoids duplicating row
    indices in subsequent lemmas. -/
structure GridFamily (S : GridScale) where
  horiz : (j : Nat)→HorizontalTemplate S j
  device : (j : Nat)→(lock : Bool)→DeviceTemplate (horiz j) lock

theorem exists_family : ∃ S : GridScale, Nonempty (GridFamily S) := by
  classical
  obtain ⟨S,hR⟩:=exists_grid_scale
  let H : (j : Nat)→HorizontalTemplate S j :=fun j=>Classical.choice (choose_horizontal_template S j)
  let D : (j : Nat)→(lock : Bool)→DeviceTemplate (H j) lock :=
    fun j lock=>Classical.choice (choose_device_template (H j) lock hR)
  exact ⟨S,⟨⟨H,D⟩⟩⟩

def socketCell {S : GridScale} (G : GridFamily S) (p : Nat×Nat) (d : Fin 4) : Vec :=
  shift (macroFrame p.1 (S.row p.2)) (shift (cardFrame d) (eastCenter (rayIndex (G.horiz p.2) d)))

def horizontalCells {S : GridScale} (G : GridFamily S) (p : Nat×Nat) : List Vec :=
  (G.horiz p.2).cells.map (xTranslate p.1)

def verticalCells {S : GridScale} (G : GridFamily S) (p : Nat×Nat) : List Vec :=
  verticalList p.1 (S.row p.2+S.V) (S.step-2*S.V)

/-- Exact actual route corresponding to a single horizontal grid edge. -/
theorem horizontal_grid_route {S : GridScale} (G : GridFamily S) (i j : Nat) :
    Route originalEdge (socketCell G (i,j) 0) (socketCell G (i+1,j) 2) (horizontalCells G (i,j)) := by
  let H:=G.horiz j
  have hr:=transport_route (eastFrame i) (east_frame_valid i).1 (east_frame_valid i).2.2 H.route
  have he : shift (eastFrame i)=xTranslate i := by funext v; exact east_frame_action_all i v
  rw [he] at hr
  unfold socketCell horizontalCells
  change Route originalEdge (shift (macroFrame i (S.row j)) (shift (cardFrame 0) (eastCenter H.east)))
    (shift (macroFrame (i+1) (S.row j)) (shift (cardFrame 2) (eastCenter H.west))) _
  rw [macro_east,macro_west]
  exact hr

/-- Exact central vertical grid edge, between the outer endpoints of
    its two incident module spokes. -/
theorem vertical_grid_route {S : GridScale} (G : GridFamily S) (i j : Nat) :
    Route originalEdge (socketCell G (i,j) 1) (socketCell G (i,j+1) 3) (verticalCells G (i,j)) := by
  unfold socketCell verticalCells
  change Route originalEdge (shift (macroFrame i (S.row j)) (shift (cardFrame 1) (eastCenter S.V)))
    (shift (macroFrame i (S.row (j+1))) (shift (cardFrame 3) (eastCenter S.V))) _
  rw [GridScale.row_succ]
  exact macro_vertical_link i (S.row j) S.step S.V (by have :=S.stepV; omega)

/-- Device/crossing arm installed at a grid site. Its old cut cell
    belongs to the supplied native module chart, its outer end is the
    exact socket cell shared with the corresponding grid edge. -/
theorem device_grid_route {S : GridScale} (G : GridFamily S) (i j : Nat) (lock : Bool) (d : Fin 4) :
    Route originalEdge (shift (macroFrame i (S.row j)) (cutCell lock d))
      (socketCell G (i,j) (cutSector lock d))
      (((G.device j lock).arms d).map (shift (macroFrame i (S.row j)))) :=
  installed_device_routes (G.device j lock) i d

theorem blank_grid_route {S : GridScale} (G : GridFamily S) (i j : Nat) (d : Fin 4) :
    Route originalEdge (anchor i (S.row j)) (socketCell G (i,j) d)
      ((emptySpoke (G.horiz j) d).map (shift (macroFrame i (S.row j)))) :=
  installed_empty_spoke (G.horiz j) d

theorem original_lock_sector_match : ∀ d : Fin 4,
    cutSector true d=([1,0,3,2] : List (Fin 4))[d.val]! := by decide

theorem original_cross_sector_match : ∀ d : Fin 4,
    cutSector false d=([3,2,1,0] : List (Fin 4))[d.val]! := by decide

end HyperbolicBugma.FermiGridFamily

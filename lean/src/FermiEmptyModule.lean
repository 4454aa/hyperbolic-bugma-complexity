import FermiDeviceTemplates

namespace HyperbolicBugma.FermiEmptyModule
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

def emptySpoke {S : GridScale} {j : Nat} (H : HorizontalTemplate S j) (d : Fin 4) : List Vec :=
  (steps eastCenter (rayIndex H d) 0).map (shift (cardFrame d))

theorem empty_spoke_route {S : GridScale} {j : Nat} (H : HorizontalTemplate S j) (d : Fin 4) :
    Route originalEdge unitK (shift (cardFrame d) (eastCenter (rayIndex H d))) (emptySpoke H d) := by
  have hf:=card_frame_valid d
  have h:=transport_route _ hf.1 hf.2.2 (east_ray_route 0 (rayIndex H d))
  change Route originalEdge (shift (cardFrame d) unitK) _ _ at h
  simpa only [card_origin,Nat.zero_add,emptySpoke] using h

theorem empty_spoke_cell {S : GridScale} {j : Nat} (H : HorizontalTemplate S j) (d : Fin 4) {v : Vec}
    (hv : v∈emptySpoke H d) :
    Future v ∧ dot v v=Phi.one ∧ closeSq (6144*(2^39)*S.R) unitK v ∧
      ∃ n,v=shift (cardFrame d) (eastCenter n) := by
  unfold emptySpoke at hv
  obtain ⟨w,hw,rfl⟩:=List.mem_map.mp hv
  obtain ⟨n,hn,hn',rfl⟩:=steps_member eastCenter (rayIndex H d) 0 hw
  have hf:=card_frame_valid d
  have hc:=rayIndex_near H d
  have hEquiv : ∀ k : Nat, closeSq (6144*(2^39)*S.R) (shift (cardFrame d) unitK) (shift (cardFrame d) (eastCenter k))↔
      closeSq (6144*(2^39)*S.R) unitK (eastCenter k) := fun k=>shift_close _ hf.1 _ _ _
  have hc' : closeSq (6144*(2^39)*S.R) unitK (eastCenter (rayIndex H d)):=by
    have h:=hEquiv (rayIndex H d)
    rw [card_origin] at h
    exact h.mp hc
  have hU : 0<(6144*(2^39)*S.R) := by have :=S.hRT; have :=S.hT; omega
  have hN : closeSq (6144*(2^39)*S.R) unitK (eastCenter n) := by
    apply center_le_close unitK_future (ray_actual n).2 (by decide) (ray_actual n).1 (by omega)
    rw [ray_dot_origin]
    exact le_trans (axis_c_mono (by omega)) (ray_radius_upper hU hc')
  refine ⟨shift_future _ hf.1 hf.2.2 (ray_actual n).2,?_,?_,⟨n,rfl⟩⟩
  · rw [dot_shift _ _ _ hf.1]; exact (ray_actual n).1
  · have h:= (hEquiv n).mpr hN; simpa only [card_origin,Nat.zero_add,emptySpoke] using h

/-- Each selected blank-vertex spoke can be transported to its macro
    anchor; any two incident spokes can be joined through the anchor.
    Only the incident directions are opened by the global atlas. -/
theorem installed_empty_spoke {S : GridScale} {j q : Nat} (H : HorizontalTemplate S j) (d : Fin 4) :
    Route originalEdge (anchor q (S.row j))
      (shift (macroFrame q (S.row j)) (shift (cardFrame d) (eastCenter (rayIndex H d))))
      ((emptySpoke H d).map (shift (macroFrame q (S.row j)))) := by
  have hf:=macro_valid q (S.row j)
  have h:=transport_route _ hf.1 hf.2.2 (empty_spoke_route H d)
  rw [shift_unit_center,macro_center] at h
  exact h

end HyperbolicBugma.FermiEmptyModule

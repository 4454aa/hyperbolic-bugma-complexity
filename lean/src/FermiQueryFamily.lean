import FermiGridFamily
import CutQueryExtendedArms
import ProtectedQueryCoverage

namespace HyperbolicBugma.FermiQueryFamily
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


open HyperbolicBugma.FermiGridFamily HyperbolicBugma.CutQueryExtendedArms
open HyperbolicBugma.CutoffLarge HyperbolicBugma.ProtectedQueryCoverage

theorem choose_query_device {S : GridScale} {j : Nat} (H : HorizontalTemplate S j) (lock : Bool)
    (hR : HyperbolicBugma.AnnulusStageList.lowR HyperbolicBugma.DyadicAnnulus.stages=S.R) :
    ∃ D : DeviceTemplate H lock,∀ i,∀ u∈D.arms i,¬closeSq (2^88) unitK u := by
  obtain ⟨T,hT,hEq⟩:=cutoff_radius_div_large
  have hEq' : S.T=T := by have h:=S.hRT; rw [hR] at hEq; omega
  have hST : (2^140:Int)≤S.T := by rwa [hEq']
  obtain ⟨ks,xs,hr,hb,hAll⟩:=query_extended_cut_bundle lock hST S.hRT hR
  obtain ⟨ys,hy,hyb,hyfar,hysplit,hyc,hyp,hyg⟩:=hAll (fun i=>rayIndex H (cutSector lock i))
    (fun i=>rayIndex_far H (cutSector lock i)) (fun i=>rayIndex_near H (cutSector lock i))
  exact ⟨⟨xs,ys,hy,hb,hyb,hysplit,hyc,hyp,hyg⟩,hyfar⟩

theorem exists_query_family : ∃ S : GridScale,∃ G : GridFamily S,
    ∀ j lock i,∀ u∈(G.device j lock).arms i,¬closeSq (2^88) unitK u := by
  classical
  obtain ⟨S,hR⟩:=exists_grid_scale
  let H : (j : Nat)→HorizontalTemplate S j :=fun j=>Classical.choice (choose_horizontal_template S j)
  let D : (j : Nat)→(lock : Bool)→DeviceTemplate (H j) lock :=
    fun j lock=>Classical.choose (choose_query_device (H j) lock hR)
  refine ⟨S,⟨H,D⟩,?_⟩
  intro j lock i u hu
  exact Classical.choose_spec (choose_query_device (H j) lock hR) i u hu

end HyperbolicBugma.FermiQueryFamily

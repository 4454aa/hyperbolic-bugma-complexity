import FermiIncidentModuleClear
import CutDecomposedArms
import CutoffLarge

namespace HyperbolicBugma.FermiDeviceTemplates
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

def rayIndex {S : GridScale} {j : Nat} (H : HorizontalTemplate S j) (s : Fin 4) : Nat :=
  if s.val=0 then H.east else if s.val=2 then H.west else S.V

theorem rayIndex_far {S : GridScale} {j : Nat} (H : HorizontalTemplate S j) (s : Fin 4) :
    ¬closeSq ((2^29)*S.R) unitK (shift (cardFrame s) (eastCenter (rayIndex H s))) := by
  intro hc
  have h:= (shift_close (cardFrame s) (card_frame_valid s).1 unitK (eastCenter (rayIndex H s)) ((2^29)*S.R))
  rw [card_origin] at h
  have h' := h.mp hc
  rcases cardinal_cases s with rfl|rfl|rfl|rfl
  · exact H.eFar h'
  · exact S.vFar h'
  · exact H.wFar h'
  · exact S.vFar h'

theorem rayIndex_near {S : GridScale} {j : Nat} (H : HorizontalTemplate S j) (s : Fin 4) :
    closeSq (6144*(2^39)*S.R) unitK (shift (cardFrame s) (eastCenter (rayIndex H s))) := by
  have h:= (shift_close (cardFrame s) (card_frame_valid s).1 unitK (eastCenter (rayIndex H s)) (6144*(2^39)*S.R))
  rw [card_origin] at h
  apply h.mpr
  have hR :=S.hRT
  have hT :=S.hT
  have hcomp : 4*((2^29)*S.R)≤6144*(2^39)*S.R:=by omega
  rcases cardinal_cases s with rfl|rfl|rfl|rfl
  · rw [show (6144*(2^39)*S.R:Int)=6144*((2^39)*S.R) by omega]; exact H.eNear
  · exact close_mono unitK_future (ray_actual S.V).2 (by omega) hcomp S.vNear
  · rw [show (6144*(2^39)*S.R:Int)=6144*((2^39)*S.R) by omega]; exact H.wNear
  · exact close_mono unitK_future (ray_actual S.V).2 (by omega) hcomp S.vNear

/-- A device/crossing and its four outward arm lists at one fixed
    macro row. All cells are in a fixed radius of the local origin;
    no per-column geometry search is performed. -/
structure DeviceTemplate {S : GridScale} {j : Nat} (H : HorizontalTemplate S j) (lock : Bool) where
  oldArm : Fin 4→List Vec
  arms : Fin 4→List Vec
  route : ∀ i,Route originalEdge (cutCell lock i)
      (shift (cardFrame (cutSector lock i)) (eastCenter (rayIndex H (cutSector lock i)))) (arms i)
  oldBound : ∀ i,∀ u∈oldArm i,Future u ∧ dot u u=Phi.one ∧ closeSq (768*S.R) unitK u
  armBound : ∀ i,∀ u∈arms i,Future u ∧ dot u u=Phi.one ∧ closeSq (6144*(2^39)*S.R) unitK u
  splitArm : ∀ i,∀ u∈arms i,u∈oldArm i∨
     (∃ n,u=shift (cardFrame (cutSector lock i)) (eastCenter n) ∧ ¬closeSq S.T unitK u)
  armClear : ∀ i k : Fin 4,i≠k→∀ u∈arms i,∀ v∈arms k,¬closeSq (4^9) u v
  prefixClear : ∀ i k : Fin 4,i≠k→∀ m,m<(cutPrefix lock i).length→∀ u∈arms k,¬closeSq (4^9) u (oldCenter lock i m)
  guardClear : ∀ i,∀ u∈arms i,∀ v∈(if lock then HyperbolicBugma.TailData.lockGadget.core ++ HyperbolicBugma.TailData.lockGadget.walls else
        HyperbolicBugma.TailData.crossGadget.core ++ HyperbolicBugma.TailData.crossGadget.walls),¬closeSq (4^9) v u

theorem choose_device_template {S : GridScale} {j : Nat} (H : HorizontalTemplate S j) (lock : Bool)
    (hR : HyperbolicBugma.AnnulusStageList.lowR HyperbolicBugma.DyadicAnnulus.stages=S.R) :
    Nonempty (DeviceTemplate H lock) := by
  obtain ⟨T,hT,hEq⟩:=cutoff_radius_div_large
  have hEq' : S.T=T := by have h:=S.hRT; rw [hR] at hEq; omega
  have hST : (2^140:Int)≤S.T := by rwa [hEq']
  obtain ⟨ks,xs,hr,hb,hAll⟩:=decomposed_extended_cut_bundle lock hST S.hRT hR
  obtain ⟨ys,hy,hyb,hysplit,hyc,hyp,hyg⟩:=hAll (fun i=>rayIndex H (cutSector lock i))
    (fun i=>rayIndex_far H (cutSector lock i)) (fun i=>rayIndex_near H (cutSector lock i))
  exact ⟨⟨xs,ys,hy,hb,hyb,hysplit,hyc,hyp,hyg⟩⟩

/-- Device templates at arbitrary strip columns are actual original
    lattice routes, all local cells transported by the one macro frame. -/
theorem installed_device_routes {S : GridScale} {j : Nat} {H : HorizontalTemplate S j} {lock : Bool}
    (D : DeviceTemplate H lock) (q : Nat) (i : Fin 4) :
    Route originalEdge
      (shift (macroFrame q (S.row j)) (cutCell lock i))
      (shift (macroFrame q (S.row j)) (shift (cardFrame (cutSector lock i)) (eastCenter (rayIndex H (cutSector lock i)))))
      ((D.arms i).map (shift (macroFrame q (S.row j)))) := by
  have hf:=macro_valid q (S.row j)
  exact transport_route _ hf.1 hf.2.2 (D.route i)

end HyperbolicBugma.FermiDeviceTemplates

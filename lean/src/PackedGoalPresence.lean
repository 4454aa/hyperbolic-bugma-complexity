import PackedGoalPlacement
namespace HyperbolicBugma.PackedGoalPresence
open HyperbolicBugma.Physical HyperbolicBugma.Periodic HyperbolicBugma.RoomTransport
open HyperbolicBugma.RoomSweep HyperbolicBugma.GramInverse HyperbolicBugma.FramePorts
open HyperbolicBugma.ActualRouteFrames HyperbolicBugma.LorentzCone HyperbolicBugma.FieldMetric
open HyperbolicBugma.HaloFrameAtlas HyperbolicBugma.NativePrefixFrames HyperbolicBugma.PackedAtlasValidity
open HyperbolicBugma.ActualPackedAtlas HyperbolicBugma.PackedGridPlan HyperbolicBugma.FermiGridSeparation
open HyperbolicBugma.FermiStrongGridScale HyperbolicBugma.FermiMacroFrames HyperbolicBugma.FermiVerticalRoute
open HyperbolicBugma.GadgetSource HyperbolicBugma.HubPacking HyperbolicBugma.MacroWireRoute
open HyperbolicBugma.FermiStrip HyperbolicBugma.ActualArmTransport HyperbolicBugma.SampleMargins
open HyperbolicBugma.QuadraticOrder HyperbolicBugma.ActualRoomSeparation
open HyperbolicBugma.OldPrefixRadiusBound HyperbolicBugma.PhiInequalities
open HyperbolicBugma.FermiGridFamily HyperbolicBugma.FermiEmptyModule HyperbolicBugma.FermiDeviceTemplates
open HyperbolicBugma.PackedNativeSeparation HyperbolicBugma.ComputedEdges
open HyperbolicBugma.CompleteCutArms HyperbolicBugma.GuardGeometry
open HyperbolicBugma.ProtectedQueryCoverage HyperbolicBugma.FermiQueryFamily HyperbolicBugma.WideHaloSeparation
open HyperbolicBugma.PackedSiteBox HyperbolicBugma.PackedEdgeQuery HyperbolicBugma.PriorityAtlas
open HyperbolicBugma.GlobalGeometry HyperbolicBugma.SweepBound
set_option maxRecDepth 10000
set_option maxHeartbeats 100000

open HyperbolicBugma.PackedQueryExact HyperbolicBugma.PackedGoalLocal HyperbolicBugma.PackedWideAt

open HyperbolicBugma.FiniteRouteList HyperbolicBugma.FrameUniqueness HyperbolicBugma.BaseAlgebra
open HyperbolicBugma.FermiStrongGridHorizontal
open HyperbolicBugma.FermiAxisNearest HyperbolicBugma.FermiAllCardinals
open HyperbolicBugma.FermiLocalExtension
set_option maxHeartbeats 300000

theorem origin_spoke {S : GridScale} {j : Nat} (H : HorizontalTemplate S j) (i : Fin 4) :
    unitK∈emptySpoke H i := by
  unfold emptySpoke
  refine List.mem_map.mpr ⟨eastCenter 0,?_,?_⟩
  · cases rayIndex H i <;> simp [steps]
  · exact card_origin i

theorem ball_present_local {q:Vec} (hq:q∈ball3.map Frame.c0) :
    q∈(haloFrames (centerFrame unitK)).map Frame.c0 := by
  have hV:=center_frame_spec ⟨unitK_future,by decide⟩
  have ho:frameValid origin:=by unfold frameValid; decide
  obtain ⟨j,hj⟩:=same_center_rotation (centerFrame unitK) origin hV.1.1 ho.1 hV.2 hV.1.2.1 ho.2.1
  obtain ⟨H,hH,rfl⟩:=List.mem_map.mp hq
  obtain ⟨D,hD,hDe⟩:=ball_rotate j hH
  refine List.mem_map.mpr ⟨compose (centerFrame unitK) D,List.mem_map.mpr ⟨D,hD,rfl⟩,?_⟩
  change shift (centerFrame unitK) D.c0=H.c0
  rw [hDe,shift_compose,←hj]
  exact congrArg Frame.c0 (compose_unit_left H)

theorem goal_ball_present {S : GridScale} (G : GridFamily S)
    {I : Instance} {w : Nat} (hI : Valid I) (B : Bandwidth I w)
    {p : Point} (hp : p∈sites hI B) (hr : siteRole hI B p=.plain)
    (hi : (1:Fin 4)∈activeSides hI B p)
    {q : Vec} (hq : q∈ball3.map Frame.c0) :
    (queryChart S p).pt q∈(packedAtlas G hI B).toList.map Frame.c0 := by
  obtain ⟨D,hD,hDe⟩:=List.mem_map.mp (ball_present_local hq)
  let vs:=(activeSides hI B p).flatMap (emptySpoke (G.horiz p.2))
  have hv:unitK∈vs:=List.mem_flatMap.mpr ⟨1,hi,origin_spoke (G.horiz p.2) 1⟩
  have hDz:D∈widen vs:=List.mem_flatMap.mpr ⟨unitK,hv,hD⟩
  apply priority_centers.mpr
  right
  apply List.mem_map.mpr
  refine ⟨(queryChart S p).frm D,?_,congrArg (queryChart S p).pt hDe⟩
  simp only [List.flatten_append,List.mem_append]
  left;right
  apply List.mem_flatten.mpr
  refine ⟨install S p (armLocal G p (siteRole hI B p) (activeSides hI B p)),List.mem_map.mpr ⟨p,hp,rfl⟩,?_⟩
  rw [hr,armLocal]
  exact List.mem_map.mpr ⟨D,hDz,rfl⟩

end HyperbolicBugma.PackedGoalPresence

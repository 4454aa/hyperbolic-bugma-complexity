import EndpointUntilFast
import PackedOutputBound
import PackedLegalCenters
import PackedInitialRep
namespace HyperbolicBugma.PackedReduction
open HyperbolicBugma.Game HyperbolicBugma.Physical HyperbolicBugma.RoomTransport HyperbolicBugma.RoomSweep
open HyperbolicBugma.LocalGeometry HyperbolicBugma.ActualRouteFrames HyperbolicBugma.GramInverse
open HyperbolicBugma.GadgetSource HyperbolicBugma.PrivateHubExpansion HyperbolicBugma.StripStockCore
open HyperbolicBugma.FermiGridFamily HyperbolicBugma.FermiStrongGridScale HyperbolicBugma.FermiGridSources
open HyperbolicBugma.ActualPackedAtlas HyperbolicBugma.PackedGridPlan HyperbolicBugma.PackedOutputBound
open HyperbolicBugma.PackedAtlasValidity HyperbolicBugma.PackedNativeSeparation HyperbolicBugma.PriorityAtlas
open HyperbolicBugma.FermiMacroFrames HyperbolicBugma.PackedLegalCenters HyperbolicBugma.PackedLabels
open HyperbolicBugma.PackedLockRegions HyperbolicBugma.PackedStartPose HyperbolicBugma.AtlasRegionRecords
open HyperbolicBugma.FullAtlasGeometry HyperbolicBugma.GlobalGeometry
open HyperbolicBugma.NetworkBoardRep HyperbolicBugma.EndpointReadyReduction HyperbolicBugma.SafeUntilGoal
open HyperbolicBugma.EndpointInputReduction HyperbolicBugma.ConcreteStockNetwork HyperbolicBugma.ConcreteDispatch
open HyperbolicBugma.RealFirstCompose HyperbolicBugma.InputResolve HyperbolicBugma.InputLength
open HyperbolicBugma.CanonicalGaugeGeometry HyperbolicBugma.CoefficientBound HyperbolicBugma.LongLock
open HyperbolicBugma.PackedTemplateBounds HyperbolicBugma.PackedStripSize HyperbolicBugma.FermiStrip HyperbolicBugma.GadgetEncoding
set_option maxHeartbeats 150000
set_option maxRecDepth 4000
attribute [local irreducible] packedAtlas lockFamily fullG fastPreparedArray centerVector templatePool

noncomputable def reductionConstant {S:GridScale} (G:GridFamily S) (w:Nat):Nat:=
  (7*(templatePool G w).length*(4*pathMax w))*(30*(168+S.row (rowMax w))+6*localBits G w+54)

theorem packed_until_fast {S:GridScale} (G:GridFamily S)
    (hFar:∀ j lock i,∀ u∈(G.device j lock).arms i,¬closeSq (2^88) unitK u)
    {I:Instance} {w:Nat} (hI:Valid I) (B:Bandwidth I w)
    {e eh v vh:Nat} {init:Game.State} {R:Ready}
    (He:eh<4) (Hv:vh<4)
    (Hinit:NetworkBoardRep.Rep (fullG (packedAtlas G hI B)) (lockFamily G hFar hI B).layout
      (nodeAt G hI B) e eh v vh init (initialPhysical actualLongContract B))
    (Hready:R init .start (initialPhysical actualLongContract B).inventory)
    (D:DispatchUntil B (fullG (packedAtlas G hI B)) (cut (nodeAt G hI B))
      (NetworkBoardRep.Rep (fullG (packedAtlas G hI B)) (lockFamily G hFar hI B).layout (nodeAt G hI B) e eh v vh))
    (Lifts:ReadyLifts B (fullG (packedAtlas G hI B)) R)
    (finish:∀ {s st},R s .goal st→clean actualLongContract ⟨loc B .goal,st⟩→
      ∃ t n,t.status=1∧Segments.Path (RawAction (fullG (packedAtlas G hI B))) s t n):
    ∃ J,fastLevel (packedAtlas G hI B) init=some J ∧ legalCenters J.centers ∧
      inputLength J≤ reductionConstant G w*((encode I).length+1)^2 ∧ (solveInput J=true ↔ solvable I) := by
  have hn:((packedAtlas G hI B).toList.map Frame.c0).Nodup:=by
    unfold packedAtlas
    exact priority_nodup (native_base_nodup S hI B)
  have hvalid:∀ p<(packedAtlas G hI B).size,frameValid (packedAtlas G hI B)[p]!:=by
    intro p hp
    apply packed_frame_valid G hI B
    rw [getElem!_pos (packedAtlas G hI B) p hp]
    exact Array.mem_toList.mpr (Array.getElem_mem hp)
  apply actual_until_fast B hI (packed_layout_size G hFar hI B) He Hv Hinit Hready D Lifts finish
    (packed_centers_legal G hI B) hn (fun p hp=>(hvalid p hp).1) (fun p hp=>(hvalid p hp).2.1)
    (encode I).length (7*(templatePool G w).length*(4*pathMax w)) (168+S.row (rowMax w)) (localBits G w)
  · apply Nat.le_trans (atlas_size_bound G hI B)
    exact Nat.mul_le_mul_left _ (by omega)
  · intro i hi
    apply packed_coordinate_repr G hI B
    rw [getElem!_pos (packedAtlas G hI B) i hi]
    exact Array.mem_toList.mpr (Array.getElem_mem hi)
#print axioms packed_until_fast
end HyperbolicBugma.PackedReduction

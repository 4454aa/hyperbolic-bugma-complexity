import PackedGapContact
import PackedGapDispatch
namespace HyperbolicBugma.PackedReduction
open HyperbolicBugma.Game HyperbolicBugma.Physical HyperbolicBugma.RoomTransport HyperbolicBugma.RoomSweep
open HyperbolicBugma.GadgetSource HyperbolicBugma.StripStockCore HyperbolicBugma.RouteContraction
open HyperbolicBugma.ConcreteStockNetwork HyperbolicBugma.LongLock HyperbolicBugma.RealFirstCompose
open HyperbolicBugma.GlobalNoError HyperbolicBugma.NetworkBoardRep HyperbolicBugma.StockBoardCore
open HyperbolicBugma.FullAtlasGeometry HyperbolicBugma.GlobalGeometry HyperbolicBugma.GramInverse
open HyperbolicBugma.ActualPackedAtlas HyperbolicBugma.PackedLabels HyperbolicBugma.PackedGridPlan
open HyperbolicBugma.FermiGridFamily HyperbolicBugma.FermiStrongGridScale HyperbolicBugma.FermiGridSources
open HyperbolicBugma.FermiMacroFrames HyperbolicBugma.FermiStrip HyperbolicBugma.FermiFieldOrder HyperbolicBugma.LorentzCone
open HyperbolicBugma.PackedGoalLocal HyperbolicBugma.PackedGoalStock
open HyperbolicBugma.PackedProtectedEmbed HyperbolicBugma.PackedQueryExact HyperbolicBugma.PackedNoncutNoTags
open HyperbolicBugma.PackedTransportDispatch HyperbolicBugma.SafeUntilGoal HyperbolicBugma.PackedGapDispatch
open HyperbolicBugma.PackedGapAudit HyperbolicBugma.PackedDeviceTagSide HyperbolicBugma.PackedActiveTagContact
open HyperbolicBugma.NativePrefixFrames HyperbolicBugma.CutArmRay HyperbolicBugma.CutEndpointBridge
open HyperbolicBugma.PackedLockRegions HyperbolicBugma.PackedNativeSeparation HyperbolicBugma.PriorityAtlas
open HyperbolicBugma.HubPacking HyperbolicBugma.PrivateHubExpansion HyperbolicBugma.MacroWireRoute
open HyperbolicBugma.LockedInventory HyperbolicBugma.HaloTransport HyperbolicBugma.ActualRouteFrames
open HyperbolicBugma.PackedAtlasValidity HyperbolicBugma.FullAtlasStepLaws
set_option maxHeartbeats 150000
set_option maxRecDepth 4000
attribute [local irreducible] packedAtlas lockFamily fullG

/-- Complete actual soundness and safety until the goal label, for arbitrary
finite valid bounded-bandwidth source and arbitrary represented stocks.
Every physical action is blocked, neutral transport or verified module. -/
theorem packed_universal_dispatch {S:GridScale} (G:GridFamily S)
    (hFar:∀ j lock i,∀ u∈(G.device j lock).arms i,¬closeSq (2^88) unitK u)
    {I:Instance} {w:Nat} (hI:Valid I) (B:Bandwidth I w)
    {e eh v vh:Nat}
    (he:(fromFrames (packedAtlas G hI B)).index.get?
      (shift (macroFrame (socketSite B .goal).1 (S.row (socketSite B .goal).2)) goalEnemyFrame.c0)=some e)
    (hv:(fromFrames (packedAtlas G hI B)).index.get?
      (shift (macroFrame (socketSite B .goal).1 (S.row (socketSite B .goal).2)) goalSupportFrame.c0)=some v)
    (Hgoal:∀ stocks,(∀ i,stocks i∈inventory)→StockGoal (fullG (packedAtlas G hI B))
      (stationary (lockFamily G hFar hI B).layout Stock.entities stocks e eh v vh) e eh v vh):
    DispatchUntil B (fullG (packedAtlas G hI B)) (cut (nodeAt G hI B))
       (NetworkBoardRep.Rep (fullG (packedAtlas G hI B)) (lockFamily G hFar hI B).layout (nodeAt G hI B) e eh v vh):=by
  let fs:=packedAtlas G hI B
  have Hnd:(fs.toList.map Frame.c0).Nodup:=by unfold fs packedAtlas;exact priority_nodup (native_base_nodup S hI B)
  have hvalid:∀ i<fs.size,frameValid fs[i]!:=by
    intro i hi;apply packed_frame_valid G hI B
    rw [getElem!_pos fs i hi];exact Array.mem_toList.mpr (Array.getElem_mem hi)
  have Hg:∀ i<fs.size,gramValid fs[i]! =true:=fun i hi=>(hvalid i hi).1
  have Ho:∀ i<fs.size,det fs[i]! =Phi.one:=fun i hi=>(hvalid i hi).2.1
  apply dispatch_classified G hFar hI B he hv Hgoal
  intro s c d q td p lock k Hrep Hno hd Hstep hp hr hk hqeq HB
  have hsem:=full_step_semantics Hstep
  have hpos:s.player<fs.size:=hsem.1
  have hq:q<fs.size:=hsem.2.2.1
  have Laws:=full_step_laws (by omega :0<fs.size) Hnd Hg Ho
  obtain ⟨i,Hz,Hb⟩:=HB
  change fs[q]!.c0=shift (macroFrame p.1 (S.row p.2)) (sourceFrames lock)[k]!.c0 at hqeq
  rcases Hb with ⟨Hf,H15|H17⟩|⟨Hf,H18⟩
  · rw [H15] at hqeq
    exact packed_inward_case G hFar hI B Hrep he hv (Hgoal _ Hrep.1) hp hr i Hz Hf hqeq hd Hstep
  · rw [H17] at hqeq
    obtain ⟨j,rfl⟩:=cut_index_surj lock i
    obtain ⟨Hplayer,Htarget⟩:=gap_forward_slots G hFar hI B hp hr j hpos hq Hf hqeq
    exact gap_dispatch G hFar hI B hp hr j false he hv Hg Ho Laws Hgoal Hrep Hz hd Hstep Hplayer Htarget
  · rw [H18] at hqeq
    obtain ⟨j,rfl⟩:=cut_index_surj lock i
    obtain ⟨Hplayer,Htarget⟩:=gap_reverse_slots G hFar hI B hp hr j hpos hq Hf hqeq
    exact gap_dispatch G hFar hI B hp hr j true he hv Hg Ho Laws Hgoal Hrep Hz hd Hstep Hplayer Htarget
#print axioms packed_universal_dispatch
end HyperbolicBugma.PackedReduction

import PackedLockSocket
import PackedCutAxis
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
open HyperbolicBugma.PackedCutSocketTravel HyperbolicBugma.PackedReadyPose HyperbolicBugma.PackedOpenClassification
open HyperbolicBugma.PackedDeviceTagSide HyperbolicBugma.PackedPrefixPose HyperbolicBugma.PackedGoalRayPose
open HyperbolicBugma.NativePrefixFrames HyperbolicBugma.CutArmRay HyperbolicBugma.CutEndpointBridge
open HyperbolicBugma.PackedLockRegions HyperbolicBugma.HubPacking HyperbolicBugma.PrivateHubExpansion
open HyperbolicBugma.MacroWireRoute HyperbolicBugma.LockedInventory HyperbolicBugma.Periodic
open HyperbolicBugma.GoalSiteFacts
open HyperbolicBugma.StripLayout HyperbolicBugma.PackedNativeTravel
open HyperbolicBugma.PackedCutAxis
set_option maxHeartbeats 150000
set_option maxRecDepth 4000
attribute [local irreducible] packedAtlas lockFamily fullG siteRole

theorem lock_socket_actual {S:GridScale} (G:GridFamily S)
    (hFar:∀ j lock i,∀ u∈(G.device j lock).arms i,¬closeSq (2^88) unitK u)
    {I:Instance} {w:Nat} (hI:Valid I) (B:Bandwidth I w)
    {e eh v vh:Nat} {stocks:Nat→Stock} (Hw:∀ i,stocks i∈inventory)
    (he:(fromFrames (packedAtlas G hI B)).index.get?
      (shift (macroFrame (socketSite B .goal).1 (S.row (socketSite B .goal).2)) goalEnemyFrame.c0)=some e)
    (hv:(fromFrames (packedAtlas G hI B)).index.get?
      (shift (macroFrame (socketSite B .goal).1 (S.row (socketSite B .goal).2)) goalSupportFrame.c0)=some v)
    (Hgoal:StockGoal (fullG (packedAtlas G hI B)) (stationary (lockFamily G hFar hI B).layout Stock.entities stocks e eh v vh) e eh v vh):
    ∀ p:Port,siteRole hI B (socketSite B (.device p))=.lock→
      (∀ s,ready G hFar hI B e eh v vh s (.device p) stocks→
        ∃ t n,AtCenter (packedAtlas G hI B) (lockFamily G hFar hI B).layout e eh v vh stocks t (socketCell G (socketSite B (.device p)) (cutSector true p.side)) ∧ Segments.Path (RawAction (fullG (packedAtlas G hI B))) s t n) ∧
      (∀ s,AtCenter (packedAtlas G hI B) (lockFamily G hFar hI B).layout e eh v vh stocks s (socketCell G (socketSite B (.device p)) (cutSector true p.side))→
        ∃ t n,ready G hFar hI B e eh v vh t (.device p) stocks ∧ Segments.Path (RawAction (fullG (packedAtlas G hI B))) s t n):=by
  exact lock_socket_transfer G hFar hI B Hw he hv Hgoal
    (fun P hp hr i s H=>cut_axis_ready G hFar hI B hp (lock:=true) hr i H)
#print axioms lock_socket_actual
end HyperbolicBugma.PackedReduction

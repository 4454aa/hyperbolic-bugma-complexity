import PackedGoalFarFinish
import PackedCleanModules
import EndpointReadyReduction
namespace HyperbolicBugma.PackedReadyPose
open HyperbolicBugma.Game HyperbolicBugma.Physical HyperbolicBugma.RoomTransport HyperbolicBugma.RoomSweep
open HyperbolicBugma.GlobalGeometry HyperbolicBugma.GuardGeometry HyperbolicBugma.GadgetSource
open HyperbolicBugma.HubPacking HyperbolicBugma.PrivateHubExpansion HyperbolicBugma.StripLayout HyperbolicBugma.PackedGridPlan
open HyperbolicBugma.ActualPackedAtlas HyperbolicBugma.MacroWireRoute HyperbolicBugma.FermiGridFamily HyperbolicBugma.FermiStrongGridScale
open HyperbolicBugma.PackedProtectedEmbed HyperbolicBugma.PackedQueryExact HyperbolicBugma.PackedLabels HyperbolicBugma.PackedGoalFarRay
open HyperbolicBugma.SampleMargins HyperbolicBugma.PackedLockRegions HyperbolicBugma.FermiMacroFrames
open HyperbolicBugma.CarrierActions HyperbolicBugma.StockBoardCore HyperbolicBugma.LockedInventory HyperbolicBugma.RegionalSnapshot
open HyperbolicBugma.FullAtlasGeometry HyperbolicBugma.ConcreteStockNetwork HyperbolicBugma.LongLock HyperbolicBugma.NetworkBoardRep
open HyperbolicBugma.PackedGoalLocal HyperbolicBugma.PackedGoalRayPose HyperbolicBugma.PackedGoalFarFinish
open HyperbolicBugma.RealFirstCompose HyperbolicBugma.Segments HyperbolicBugma.EndpointReadyReduction
set_option maxHeartbeats 100000
attribute [local irreducible] packedAtlas lockFamily fullG

/-- The physical carrier is at a given actual center, with completely unchanged dormant inventory. -/
def AtCenter (fs:Array Frame) (L:Layout) (e eh v vh:Nat) (stocks:Nat→Stock) (s:State) (x:Vec):Prop:=
  let stock:=stationary L Stock.entities stocks e eh v vh
  ∃ p h a ah,s=make (fullG fs).rows.size stock p h a ah ∧
    (fromFrames fs).index.get? x=some p ∧ Carrier (fullG fs) s p h a ah ∧ stock p=none ∧ stock a=none

def localReady {I:Instance} {w:Nat} (hI:Valid I) (B:Bandwidth I w):Socket→Vec
  | .start=>(nextFrame origin 2).c0
  | .goal=>(rayFrame 16).c0
  | .hub ..=>unitK
  | .device p=>if siteRole hI B (socketSite B (.device p))=.lock then (cutLocal true p.side).c0 else unitK

def readyCenter (S:GridScale) {I:Instance} {w:Nat} (hI:Valid I) (B:Bandwidth I w) (a:Socket):Vec:=
  shift (macroFrame (socketSite B a).1 (S.row (socketSite B a).2)) (localReady hI B a)

def ready {S:GridScale} (G:GridFamily S)
    (hFar:∀ j lock i,∀ u∈(G.device j lock).arms i,¬closeSq (2^88) unitK u)
    {I:Instance} {w:Nat} (hI:Valid I) (B:Bandwidth I w) (e eh v vh:Nat):Ready:=
  fun s a stocks=>AtCenter (packedAtlas G hI B) (lockFamily G hFar hI B).layout e eh v vh stocks s (readyCenter S hI B a)

theorem make_at {fs:Array Frame} {L:Layout} {e eh v vh:Nat} {stocks:Nat→Stock} {s:State} {x:Vec}
    (H:AtCenter fs L e eh v vh stocks s x):
    ∃ p h a ah,s=make (fullG fs).rows.size (stationary L Stock.entities stocks e eh v vh) p h a ah∧
      (fromFrames fs).index.get? x=some p∧Carrier (fullG fs) s p h a ah∧
      stationary L Stock.entities stocks e eh v vh p=none∧stationary L Stock.entities stocks e eh v vh a=none:=H

end HyperbolicBugma.PackedReadyPose

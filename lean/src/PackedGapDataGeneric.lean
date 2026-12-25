import NativeFourPointGap
namespace HyperbolicBugma.PackedGapDataGeneric
open HyperbolicBugma.Game HyperbolicBugma.Physical HyperbolicBugma.RoomTransport HyperbolicBugma.NativeGapAudit
open HyperbolicBugma.GadgetSource HyperbolicBugma.StripStockCore HyperbolicBugma.RouteContraction
open HyperbolicBugma.GlobalNoError HyperbolicBugma.LongLock HyperbolicBugma.ConcreteStockNetwork
open HyperbolicBugma.NetworkBoardRep HyperbolicBugma.StockBoardCore HyperbolicBugma.LockedInventory
open HyperbolicBugma.RemoteSettlement HyperbolicBugma.CarrierActions HyperbolicBugma.BoardTransport
open HyperbolicBugma.FullAtlasFootprint HyperbolicBugma.FullAtlasGeometry HyperbolicBugma.LocalGeometry
open HyperbolicBugma.GramInverse HyperbolicBugma.StripRoutes HyperbolicBugma.OuterGapTransport
open HyperbolicBugma.GapStepClassify HyperbolicBugma.RegionalSnapshot HyperbolicBugma.HaloTransport
open HyperbolicBugma.GlobalGeometry HyperbolicBugma.GuardedScan HyperbolicBugma.GuardGeometry
open HyperbolicBugma.CrossingTransport HyperbolicBugma.CrossingTheorems HyperbolicBugma.FourPointGap
set_option maxHeartbeats 0
set_option maxRecDepth 10000

open HyperbolicBugma.NativeFourPointGap

theorem native_gap_data_local {S:Instance} {w:Nat} (B:Bandwidth S w)
    {g G:Geometry} {R:Nat→Bool} {poses:List (Nat×Nat)} {gap:Nat→Nat→Nat×Nat} {f:Nat→Nat}
    {labels:Nat→Nat→Option Node} {a b:Node} (i:Fin 4)
    (H:gapStraightCheck g R poses gap=true)
    (Hmatch:StepMatch (fun q=>R q=true) f g G)
    (Hinj:∀ k j:Fin 4,f (gap i.val k.val).1=f (gap i.val j.val).1→(gap i.val k.val).1=(gap i.val j.val).1)
    (Hdistinct:gapDistinctCheck gap=true) (Hhead:gapHeadCheck gap=true)
    (H0:∀ d,labels (point f gap i 0) d=some a)
    (H1:∀ d,labels (point f gap i 1) d=none)
    (H2:∀ d,labels (point f gap i 2) d=none)
    (H3:∀ d,labels (point f gap i 3) d=some b)
    (Hlink:∀ st:Nat→Stock,Reach (PhysicalStep actualLongContract B) ⟨a,st⟩ ⟨b,st⟩):
    GapData B G labels (point f gap i) (heading gap i) a b:=by
  refine ⟨?_,gap_head_of_check Hhead i,?_,?_,?_,?_,?_,H0,H1,H2,H3,Hlink⟩
  · intro k j he
    exact gap_distinct_of_check Hdistinct (Hinj _ _ he)
  · intro k
    exact (gap_global_steps H Hmatch i.isLt k.isLt).1
  · exact (gap_global_steps H Hmatch i.isLt (show 1<3 by decide)).2.1 (by decide)
  · exact (gap_global_steps H Hmatch i.isLt (show 2<3 by decide)).2.1 (by decide)
  · intro k
    exact (gap_global_steps H Hmatch i.isLt k.isLt).2.2.1
  · intro k
    exact (gap_global_steps H Hmatch i.isLt k.isLt).2.2.2

#print axioms native_gap_data_local
end HyperbolicBugma.PackedGapDataGeneric

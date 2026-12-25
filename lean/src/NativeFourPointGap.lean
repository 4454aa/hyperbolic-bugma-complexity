import FourPointGap
namespace HyperbolicBugma.NativeFourPointGap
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

def gapDistinctCheck (gap:Nat→Nat→Nat×Nat):Bool :=
  (List.range 4).all fun i=>
    (List.range 4).all fun k=>
      (List.range 4).all fun j=>
        ((gap i k).1==(gap i j).1)==(k==j)
def gapHeadCheck (gap:Nat→Nat→Nat×Nat):Bool :=
  (List.range 4).all fun i=>(List.range 4).all fun k=>decide ((gap i k).2<4)
theorem lock_gap_distinct : gapDistinctCheck lockGapPose=true:=by native_decide
theorem cross_gap_distinct : gapDistinctCheck crossGapPose=true:=by native_decide
theorem lock_gap_head : gapHeadCheck lockGapPose=true:=by native_decide
theorem cross_gap_head : gapHeadCheck crossGapPose=true:=by native_decide

theorem gap_distinct_of_check {gap:Nat→Nat→Nat×Nat} (H:gapDistinctCheck gap=true)
    {i k j:Fin 4} (he:(gap i.val k.val).1=(gap i.val j.val).1):k=j:=by
  have h1:=List.all_eq_true.mp H i.val (List.mem_range.mpr i.isLt)
  have h2:=List.all_eq_true.mp h1 k.val (List.mem_range.mpr k.isLt)
  have h3:=List.all_eq_true.mp h2 j.val (List.mem_range.mpr j.isLt)
  simp [he] at h3
  exact Fin.ext h3

theorem gap_head_of_check {gap:Nat→Nat→Nat×Nat} (H:gapHeadCheck gap=true)
    (i k:Fin 4):(gap i.val k.val).2<4:=by
  have h1:=List.all_eq_true.mp H i.val (List.mem_range.mpr i.isLt)
  exact of_decide_eq_true (List.all_eq_true.mp h1 k.val (List.mem_range.mpr k.isLt))

def point (f:Nat→Nat) (gap:Nat→Nat→Nat×Nat) (i k:Fin 4):Nat:=f (gap i.val k.val).1
def heading (gap:Nat→Nat→Nat×Nat) (i k:Fin 4):Nat:=(gap i.val k.val).2

theorem native_gap_data {S:Instance} {w:Nat} (B:Bandwidth S w)
    {g G:Geometry} {R:Nat→Bool} {poses:List (Nat×Nat)} {gap:Nat→Nat→Nat×Nat} {f:Nat→Nat}
    {labels:Nat→Nat→Option Node} {a b:Node} (i:Fin 4)
    (H:gapStraightCheck g R poses gap=true)
    (Hmatch:StepMatch (fun q=>R q=true) f g G)
    (Hinj:∀ x y,f x=f y→x=y)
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

#print axioms native_gap_data
end HyperbolicBugma.NativeFourPointGap

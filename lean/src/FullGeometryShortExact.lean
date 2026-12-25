import FullGeometry
namespace HyperbolicBugma.FullGeometryShortExact
open HyperbolicBugma.FullGeometry HyperbolicBugma.RoomSweep
attribute [local irreducible] shortEvents events1 events2
set_option maxRecDepth 10000
set_option maxHeartbeats 0
theorem short1_list_exact : shortEvents 1=events1 := by native_decide
theorem short2_list_exact : shortEvents 2=events2 := by native_decide
open HyperbolicBugma.Physical HyperbolicBugma.LocalGeometry
def predecessorsValid (fs : List Frame) (es : List CanonicalEvent) : Bool :=
  es.all fun e =>
    if e.start || e.rankEnd≤e.rank then true else
      match es.filter (fun x => x.rankEnd==e.rank && x.rankEnd>x.rank && x.center != e.center) with
      | [p] => fs.any (fun F => F.c0==e.center && (neighborsOf F).contains p.center)
      | _ => true
theorem predecessor1_valid : predecessorsValid touched1 events1=true := by native_decide
theorem predecessor2_valid : predecessorsValid touched2 events2=true := by native_decide
end HyperbolicBugma.FullGeometryShortExact

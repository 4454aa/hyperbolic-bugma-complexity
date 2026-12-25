import GuardStepAudit19
import LongLockCore
import CrossingTheorems

namespace HyperbolicBugma.ModuleCutGeometry
open HyperbolicBugma.Game HyperbolicBugma.LongLock
open HyperbolicBugma.CrossingTransport HyperbolicBugma.CrossingTheorems
open HyperbolicBugma.GuardGeometry
set_option maxRecDepth 10000
set_option maxHeartbeats 0
attribute [local irreducible] longGeometry longRows cutPoses crossingGeometry normalCutPoses lockR19 crossR19

/-- Tiny finite certificate: all four designated outer cuts and any
actual one-cell carrier ahead, regardless of arrival heading, belong to
the protected active region. Every cut row has exactly four ports. -/
def cutAudit (g : Geometry) (R : Nat→Bool) (poses : List (Nat×Nat)) : Bool :=
  (poses.length==4) &&
  poses.all (fun (p,_)=>R p && decide (p<g.rows.size) && (g.rows[p]!.links.length==4) &&
    (List.range 4).all fun h=>match step g p h with
      | none=>true
      | some (a,ah)=>R a && decide (p≠a) && decide (ah<4))

theorem long_cut_audit : cutAudit longGeometry lockR19 cutPoses=true := by native_decide
theorem cross_cut_audit : cutAudit crossingGeometry crossR19 normalCutPoses=true := by native_decide

end HyperbolicBugma.ModuleCutGeometry

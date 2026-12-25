import ModuleCutAudit
import LongRootFiniteOverlay
namespace HyperbolicBugma.ModuleTailAudit
open HyperbolicBugma.Game HyperbolicBugma.LongLock
open HyperbolicBugma.CrossingTransport HyperbolicBugma.CrossingTheorems
open HyperbolicBugma.GuardGeometry
set_option maxRecDepth 10000
set_option maxHeartbeats 0
attribute [local irreducible] longGeometry longRows cutPoses crossingGeometry normalCutPoses lockR19 crossR19 inventory

/-- The two-cell carrier and the following stop cell at any actual
outer cut are in the protected empty-tail region. Both possible axial
orientations are included; absent side ports are harmless. -/
def tailAudit (g : Geometry) (R : Nat→Bool) (poses : List (Nat×Nat)) (lo : Nat) : Bool :=
  poses.all fun (p,_)=>decide (lo≤p) && (List.range 4).all fun h=>
    match step g p h with
    | none=>true
    | some (a,ah)=>decide (lo≤a) && match step g a ah with
      | none=>true
      | some (b,_)=>R b && decide (lo≤b ∧ b≠p ∧ b≠a)

theorem long_tail_audit : tailAudit longGeometry lockR19 cutPoses 255=true := by native_decide
theorem cross_tail_audit : tailAudit crossingGeometry crossR19 normalCutPoses 0=true := by native_decide

/-- Every dormant real lock inventory is confined to the original core,
and consists solely of hearts, never an enemy or another carrier. -/
def stockAudit : Bool :=
  inventory.all fun r=>r.entities.all fun o=>decide (o.1<255) && heart o.2.1

theorem stock_audit : stockAudit=true := by native_decide

/-- The remote test sentinel lies entirely outside the verified
active source chart, in both local source geometries. -/
def sentinelAudit (g : Geometry) (R : Nat→Bool) : Bool :=
  match poseFor g sentinel with
  | none=>false
  | some (e,eh)=> !R e && (match step g e eh with | none=>false | some (v,_)=> !R v)

theorem long_sentinel_audit : sentinelAudit longGeometry lockR19=true := by native_decide
theorem cross_sentinel_audit : sentinelAudit crossingGeometry crossR19=true := by native_decide

end HyperbolicBugma.ModuleTailAudit

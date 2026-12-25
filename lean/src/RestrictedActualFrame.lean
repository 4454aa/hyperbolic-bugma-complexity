import RestrictedTransitionMain
namespace HyperbolicBugma.RestrictedActualFrame
open HyperbolicBugma.FullState HyperbolicBugma.RestrictedEncoding HyperbolicBugma.RestrictedStateRel
open HyperbolicBugma.RestrictedScanBridge HyperbolicBugma.RestrictedEvents HyperbolicBugma.FullBridge
open HyperbolicBugma.RestrictedTransition HyperbolicBugma.RestrictedTransitionMain
open HyperbolicBugma.FullAtlasGeometry HyperbolicBugma.Physical HyperbolicBugma
theorem transition_on_frame_atlas (fs:Array Frame) {s:Game.State}
    {t:FullState.State (fullG fs).rows.size}
    (H:Rel s t) (Hgood:goodState (fullG fs).rows.size s) (d:Facing)
    {X:Option Game.State} (HX:Game.transition (fullG fs) s d.val=.ok X) :
    MoveRel X (FullRules.transition (adaptGeometry (fullG fs)) t d) :=
  transition_exact (full_step_safe fs) (full_sweep_safe fs) H Hgood d HX
#print axioms HyperbolicBugma.RestrictedTransitionMain.transition_exact
#print axioms transition_on_frame_atlas
end HyperbolicBugma.RestrictedActualFrame

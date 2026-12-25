import WirePortTopology
import PackedCutLabels
namespace HyperbolicBugma.CrossPortTopology
open HyperbolicBugma.GadgetSource HyperbolicBugma.CutArmRay HyperbolicBugma.CutEndpointBridge
open HyperbolicBugma.PackedDeviceTagSide HyperbolicBugma.PackedLabels HyperbolicBugma.WirePortTopology
open HyperbolicBugma.PackedGridPlan HyperbolicBugma.GridDirectedEdges HyperbolicBugma.MacroWireRoute
open HyperbolicBugma.PackedWireList HyperbolicBugma.HubPacking HyperbolicBugma.PackedWireComposition
set_option maxHeartbeats 100000

def nativePort (d:Fin 4):Fin 4:=⟨(d.val+1)%4,by omega⟩
theorem cross_side_pair_checked : ∀ d e:Fin 4,(roomSide d).val%2=(roomSide e).val%2→d≠e→
    cutSector false (cutIndex false (nativePort d))=d ∧cutSector false (cutIndex false (opposite (nativePort d)))=e:=by decide

theorem cross_side_pair (d e:Fin 4) (h:(roomSide d).val%2=(roomSide e).val%2) (hne:d≠e):
    ∃ i:Fin 4,cutSector false (cutIndex false i)=d ∧cutSector false (cutIndex false (opposite i))=e:=
  ⟨nativePort d,cross_side_pair_checked d e h hne⟩

end HyperbolicBugma.CrossPortTopology

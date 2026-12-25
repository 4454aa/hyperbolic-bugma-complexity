import PackedAllLifts
import PackedUniformReduction
namespace HyperbolicBugma.PackedReduction
open HyperbolicBugma.GadgetSource HyperbolicBugma.GadgetEncoding HyperbolicBugma.SourceTotalReduction
open HyperbolicBugma.FermiGridFamily HyperbolicBugma.FermiStrongGridScale HyperbolicBugma.FermiGridSources
open HyperbolicBugma.Physical HyperbolicBugma.RoomTransport
open HyperbolicBugma.InputLength HyperbolicBugma.UpperProfile HyperbolicBugma.WorkspaceCount
open HyperbolicBugma.InputResolve HyperbolicBugma.FullGeometry HyperbolicBugma.PackedAllLifts
set_option maxHeartbeats 100000
set_option maxRecDepth 3000

/-- Actual-game many-one reduction for every fixed positive bandwidth.
The fixed row table is independent of the encoded source instance. Both
directions of game winning equivalence and the polynomial input/workspace
bounds are proved without internal assumptions or sorry. -/
theorem actual_pspace_reduction (w:Nat) (hw:0<w):
    ∃ S:GridScale,∃ T:Array RowData,∃ K:Nat,∀ xs,
      let J:=tableCompile S T w xs
      isLegal J ∧ length J≤K*(xs.length+1)^2 ∧
      (sourceWinnable J.2↔boundedSource w xs) ∧
      UpperCertificate J.2 (4*inputLength J.2+3) ∧
      workspace J.1 (4*inputLength J.2+3)≤1000000000000000000000000000*(inputLength J.2+1)^5 :=by
  obtain ⟨S,T,K,H⟩:=uniform_from_lifts w hw (fun G hFar I hI _ B=>actual_lifts_required G hFar hI B)
  refine ⟨S,T,K,?_⟩
  intro xs
  obtain ⟨hv,hs,hc,hu,hwork⟩:=H xs
  exact ⟨hv,hs,hu.correct.symm.trans hc,hu,hwork⟩
#print axioms actual_pspace_reduction
end HyperbolicBugma.PackedReduction

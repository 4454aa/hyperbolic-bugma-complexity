import PackedFinalAssembly
import FermiQueryFamily
import InputLength
namespace HyperbolicBugma.PackedReduction
open HyperbolicBugma.GadgetSource HyperbolicBugma.GadgetEncoding HyperbolicBugma.SourceTotalReduction
open HyperbolicBugma.FermiGridFamily HyperbolicBugma.FermiStrongGridScale HyperbolicBugma.FermiGridSources
open HyperbolicBugma.Physical HyperbolicBugma.RoomTransport HyperbolicBugma.FermiQueryFamily
open HyperbolicBugma.InputLength HyperbolicBugma.UpperProfile HyperbolicBugma.WorkspaceCount
open HyperbolicBugma.InputResolve HyperbolicBugma.FullGeometry
set_option maxHeartbeats 100000
set_option maxRecDepth 3000

/-- Uniform reduction with *fixed finite constants*; once w is fixed, there
is no input-dependent geometry choice. The actual game solver's independently
proved polynomial-space certificate applies to the emitted levels. -/
theorem uniform_from_lifts (w:Nat) (hw:0<w)
    (HL:∀ {S:GridScale} (G:GridFamily S)
      (hFar:∀ j lock i,∀ u∈(G.device j lock).arms i,¬closeSq (2^88) unitK u)
      {I:Instance} (hI:Valid I) (_:(endpointList I).Nodup) (B:Bandwidth I w),
      LiftsRequired G hFar hI B):
    ∃ S:GridScale,∃ T:Array RowData,∃ K:Nat,∀ xs,
      let J:=tableCompile S T w xs
      isLegal J ∧ length J≤K*(xs.length+1)^2 ∧
      (accepts J↔boundedSource w xs) ∧
      UpperCertificate J.2 (4*inputLength J.2+3) ∧
      workspace J.1 (4*inputLength J.2+3)≤1000000000000000000000000000*(inputLength J.2+1)^5 :=by
  obtain ⟨S,G,hFar⟩:=exists_query_family
  refine ⟨S,constantTable G w,reductionConstant G w+length reject,?_⟩
  intro xs
  dsimp only
  obtain ⟨hv,hs,hc⟩:=final_assembly G hFar hw (fun I hI hn B=>HL G hFar hI hn B) xs
  exact ⟨hv,hs,hc,(actual_pspace_by_input_length _ hv).1,(actual_pspace_by_input_length _ hv).2⟩
#print axioms uniform_from_lifts
end HyperbolicBugma.PackedReduction

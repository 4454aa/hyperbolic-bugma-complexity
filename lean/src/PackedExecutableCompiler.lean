import PackedTotalCompiler
import PackedSeedCorrect
import PackedFiniteTable
namespace HyperbolicBugma.PackedReduction
open HyperbolicBugma.GadgetSource HyperbolicBugma.GadgetEncoding HyperbolicBugma.SourceTotalReduction
open HyperbolicBugma.FermiGridFamily HyperbolicBugma.FermiStrongGridScale HyperbolicBugma.FermiGridSources
open HyperbolicBugma.Physical HyperbolicBugma.RoomTransport HyperbolicBugma.ActualPackedAtlas
open HyperbolicBugma.Game HyperbolicBugma.CanonicalGaugeGeometry HyperbolicBugma.InputLength
open HyperbolicBugma.FullAtlasGeometry HyperbolicBugma.InputResolve
set_option maxHeartbeats 150000
set_option maxRecDepth 3000
attribute [local irreducible] packedAtlas fullG fastPreparedArray centerVector

/-- Executable compiler accepting a finite, bandwidth-dependent geometry table.
It uses only finite list operations and the exact local orientation normalizer;
there is no choice/search over input-dependent hyperbolic geometry. -/
def tableConstruct (S:GridScale) (T:Array RowData) {I:Instance} {w:Nat}
    (hI:Valid I) (_: (endpointList I).Nodup) (B:Bandwidth I w):AnyLevel :=
  let fs:=packedFromTable S T hI B
  match seedFromFrames S fs B with
  | none=>reject
  | some init=>
    match fastLevel fs init with
    | none=>reject
    | some J=>⟨_,J⟩

def tableCompile (S:GridScale) (T:Array RowData) (w:Nat) (xs:List Bool):AnyLevel :=
  total w (fun I hI hn B=>tableConstruct S T hI hn B) xs

theorem table_certificate_correct {S:GridScale} (G:GridFamily S)
    (hFar:∀ j lock i,∀ u∈(G.device j lock).arms i,¬closeSq (2^88) unitK u)
    {I:Instance} {w:Nat} (hI:Valid I) (hn:(endpointList I).Nodup) (B:Bandwidth I w)
    (C:Certificate G hFar hI B)
    (Hinit:seedFromFrames S (packedAtlas G hI B) B=some C.init):
    let J:=tableConstruct S (constantTable G w) hI hn B
    isLegal J ∧ length J≤reductionConstant G w*((encode I).length+1)^2 ∧
    (accepts J↔solvable I) := by
  obtain ⟨J,Hj,Hlegal,Hsize,Hcorrect⟩:=packed_until_fast G hFar hI B C.he C.hv C.initial C.ready C.dispatch C.lifts C.finish
  unfold tableConstruct
  dsimp only
  rw [packed_table_correct G hI B,Hinit]
  dsimp only
  rw [Hj]
  exact ⟨Hlegal,Hsize,Hcorrect⟩

theorem table_compile_correct {S:GridScale} (G:GridFamily S)
    (hFar:∀ j lock i,∀ u∈(G.device j lock).arms i,¬closeSq (2^88) unitK u)
    {w:Nat} (hw:0<w)
    (H:∀ (I:Instance) (hI:Valid I), (endpointList I).Nodup→∀ B:Bandwidth I w,
      ∃ C:Certificate G hFar hI B,seedFromFrames S (packedAtlas G hI B) B=some C.init)
    (xs:List Bool):
    let J:=tableCompile S (constantTable G w) w xs
    isLegal J ∧ length J≤(reductionConstant G w+length reject)*(xs.length+1)^2 ∧
    (accepts J↔boundedSource w xs) := by
  let construct (I:Instance) (hI:Valid I) (hn:(endpointList I).Nodup) (B:Bandwidth I w):AnyLevel:=
    tableConstruct S (constantTable G w) hI hn B
  have Hspec (I:Instance) (hI:Valid I) (hn:(endpointList I).Nodup) (B:Bandwidth I w):
    isLegal (construct I hI hn B) ∧ length (construct I hI hn B)≤reductionConstant G w*((encode I).length+1)^2 ∧
      (accepts (construct I hI hn B)↔solvable I):=by
    obtain ⟨C,HC⟩:=H I hI hn B
    exact table_certificate_correct G hFar hI hn B C HC
  exact ⟨total_legal w construct (fun I hv hn B=>(Hspec I hv hn B).1) xs,
    total_polynomial_length w _ construct (fun I hv hn B=>(Hspec I hv hn B).2.1) xs,
    total_correct w hw construct (fun I hv hn B=>(Hspec I hv hn B).2.2) xs⟩
#print axioms table_compile_correct
end HyperbolicBugma.PackedReduction

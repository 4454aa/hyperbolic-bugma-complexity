import PackedUntilReduction
import SourceTotalSize
import FermiQueryFamily
namespace HyperbolicBugma.PackedReduction
open HyperbolicBugma.GadgetSource HyperbolicBugma.GadgetEncoding HyperbolicBugma.SourceTotalReduction
open HyperbolicBugma.FermiQueryFamily HyperbolicBugma.FermiGridFamily HyperbolicBugma.FermiStrongGridScale
open HyperbolicBugma.FermiGridSources HyperbolicBugma.Physical HyperbolicBugma.RoomTransport
open HyperbolicBugma.ActualPackedAtlas HyperbolicBugma.PackedLockRegions HyperbolicBugma.PackedLabels
open HyperbolicBugma.FullAtlasGeometry HyperbolicBugma.Game HyperbolicBugma.NetworkBoardRep
open HyperbolicBugma.EndpointReadyReduction HyperbolicBugma.SafeUntilGoal HyperbolicBugma.StripStockCore
open HyperbolicBugma.ConcreteStockNetwork HyperbolicBugma.RealFirstCompose HyperbolicBugma.PrivateHubExpansion
open HyperbolicBugma.CanonicalGaugeGeometry HyperbolicBugma.InputResolve HyperbolicBugma.InputLength
set_option maxHeartbeats 150000
set_option maxRecDepth 4000
attribute [local irreducible] packedAtlas lockFamily fullG fastPreparedArray centerVector

/-- The remaining physical theorem is a witness for each valid bounded
bandwidth source. No post-success dynamics or proof of a solved instance
being globally error-free is required. -/
structure Certificate {S:GridScale} (G:GridFamily S)
    (hFar:∀ j lock i,∀ u∈(G.device j lock).arms i,¬closeSq (2^88) unitK u)
    {I:Instance} {w:Nat} (hI:Valid I) (B:Bandwidth I w) where
  e : Nat
  eh : Nat
  v : Nat
  vh : Nat
  init : Game.State
  R : Ready
  he : eh<4
  hv : vh<4
  initial : NetworkBoardRep.Rep (fullG (packedAtlas G hI B)) (lockFamily G hFar hI B).layout
      (nodeAt G hI B) e eh v vh init (initialPhysical actualLongContract B)
  ready : R init .start (initialPhysical actualLongContract B).inventory
  dispatch : DispatchUntil B (fullG (packedAtlas G hI B)) (cut (nodeAt G hI B))
      (NetworkBoardRep.Rep (fullG (packedAtlas G hI B)) (lockFamily G hFar hI B).layout (nodeAt G hI B) e eh v vh)
  lifts : ReadyLifts B (fullG (packedAtlas G hI B)) R
  finish : ∀ {s st},R s .goal st→clean actualLongContract ⟨loc B .goal,st⟩→
      ∃ t n,t.status=1∧Segments.Path (RawAction (fullG (packedAtlas G hI B))) s t n

theorem certificate_level {S:GridScale} (G:GridFamily S)
    (hFar:∀ j lock i,∀ u∈(G.device j lock).arms i,¬closeSq (2^88) unitK u)
    {I:Instance} {w:Nat} (hI:Valid I) (B:Bandwidth I w) (C:Certificate G hFar hI B) :
    ∃ J:AnyLevel, isLegal J ∧ length J≤reductionConstant G w*((encode I).length+1)^2 ∧
      (accepts J↔solvable I) := by
  obtain ⟨J,_,hl,hs,hc⟩:=packed_until_fast G hFar hI B C.he C.hv C.initial C.ready C.dispatch C.lifts C.finish
  exact ⟨⟨_,J⟩,hl,hs,hc⟩

theorem packed_total_of_certificates {S:GridScale} (G:GridFamily S)
    (hFar:∀ j lock i,∀ u∈(G.device j lock).arms i,¬closeSq (2^88) unitK u)
    {w:Nat} (hw:0<w)
    (H:∀ (I:Instance) (hI:Valid I), (endpointList I).Nodup→∀ B:Bandwidth I w,Nonempty (Certificate G hFar hI B)):
    ∃ f:List Bool→AnyLevel, ∃ K:Nat, ∀ xs,
      isLegal (f xs) ∧ length (f xs)≤K*(xs.length+1)^2 ∧
      (accepts (f xs)↔boundedSource w xs) := by
  classical
  have hE (I:Instance) (hI:Valid I) (hN:(endpointList I).Nodup) (B:Bandwidth I w):
    ∃ J:AnyLevel, isLegal J ∧ length J≤reductionConstant G w*((encode I).length+1)^2 ∧
      (accepts J↔solvable I):=certificate_level G hFar hI B (Classical.choice (H I hI hN B))
  let construct (I:Instance) (hI:Valid I) (hN:(endpointList I).Nodup) (B:Bandwidth I w):AnyLevel:=
    Classical.choose (hE I hI hN B)
  refine ⟨total w construct,reductionConstant G w+length reject,fun xs=>⟨?_,?_,?_⟩⟩
  · exact total_legal w construct (fun I hv hn B=>(Classical.choose_spec (hE I hv hn B)).1) xs
  · exact total_polynomial_length w _ construct (fun I hv hn B=>(Classical.choose_spec (hE I hv hn B)).2.1) xs
  · exact total_correct w hw construct (fun I hv hn B=>(Classical.choose_spec (hE I hv hn B)).2.2) xs

#print axioms packed_total_of_certificates
end HyperbolicBugma.PackedReduction

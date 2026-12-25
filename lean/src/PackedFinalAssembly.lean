import PackedSoundness
import PackedReadyEndpoints
namespace HyperbolicBugma.PackedReduction
open HyperbolicBugma.GadgetSource HyperbolicBugma.GadgetEncoding HyperbolicBugma.SourceTotalReduction
open HyperbolicBugma.FermiGridFamily HyperbolicBugma.FermiStrongGridScale HyperbolicBugma.FermiGridSources
open HyperbolicBugma.Physical HyperbolicBugma.RoomTransport HyperbolicBugma.Periodic HyperbolicBugma.GramInverse
open HyperbolicBugma.ActualPackedAtlas HyperbolicBugma.Game HyperbolicBugma.CanonicalGaugeGeometry
open HyperbolicBugma.InputLength HyperbolicBugma.FullAtlasGeometry HyperbolicBugma.InputResolve
open HyperbolicBugma.FullGeometry HyperbolicBugma.RawGauge HyperbolicBugma.ActualInputStep
open HyperbolicBugma.PackedReadyPose HyperbolicBugma.PackedGoalLocal HyperbolicBugma.PackedGridPlan
open HyperbolicBugma.FermiMacroFrames HyperbolicBugma.GlobalGeometry HyperbolicBugma.LongLock
open HyperbolicBugma.LockedInventory HyperbolicBugma.StockBoardCore HyperbolicBugma.PackedLockRegions
open HyperbolicBugma.EndpointReadyReduction HyperbolicBugma.PackedLabels HyperbolicBugma.PrivateHubExpansion
set_option maxHeartbeats 150000
set_option maxRecDepth 4000
attribute [local irreducible] packedAtlas lockFamily fullG fastPreparedArray centerVector

def LiftsRequired {S:GridScale} (G:GridFamily S)
    (hFar:∀ j lock i,∀ u∈(G.device j lock).arms i,¬closeSq (2^88) unitK u)
    {I:Instance} {w:Nat} (hI:Valid I) (B:Bandwidth I w):Prop:=
    ∀ {e eh v vh:Nat},
    (fromFrames (packedAtlas G hI B)).index.get?
      (shift (macroFrame (socketSite B .goal).1 (S.row (socketSite B .goal).2)) goalEnemyFrame.c0)=some e→
    (fromFrames (packedAtlas G hI B)).index.get?
      (shift (macroFrame (socketSite B .goal).1 (S.row (socketSite B .goal).2)) goalSupportFrame.c0)=some v→
    step (fullG (packedAtlas G hI B)) e eh=some (v,vh)→
    (∀ stocks,(∀ i,stocks i∈inventory)→StockGoal (fullG (packedAtlas G hI B))
      (stationary (lockFamily G hFar hI B).layout Stock.entities stocks e eh v vh) e eh v vh)→
    ReadyLifts B (fullG (packedAtlas G hI B)) (ready G hFar hI B e eh v vh)

theorem certificate_of_lifts {S:GridScale} (G:GridFamily S)
    (hFar:∀ j lock i,∀ u∈(G.device j lock).arms i,¬closeSq (2^88) unitK u)
    {I:Instance} {w:Nat} (hI:Valid I) (B:Bandwidth I w)
    (HL:LiftsRequired G hFar hI B):
    ∃ C:Certificate G hFar hI B,seedFromFrames S (packedAtlas G hI B) B=some C.init :=by
  obtain ⟨e,v,r,eh,vh,rd,ed,init,he,hv,hr,hd,Hhe,Hhv,Hstep,_,_,Hgoal,Hrep,hero,heart,h,ah,Hp,Ha,C⟩:=
    endpoint_initial G hFar hI B
  have D:=packed_universal_dispatch G hFar hI B he hv Hgoal
  have HS:=packed_seed_correct G hFar hI B he hv Hstep Hp Ha C Hrep
  have Hready:=endpoint_ready G hFar hI B Hrep C Hp
  have Hlift:=HL he hv Hstep Hgoal
  exact ⟨⟨e,eh,v,vh,init,ready G hFar hI B e eh v vh,Hhe,Hhv,Hrep,Hready,D,Hlift,(fun {_ _} H Hc=>endpoint_finish G hFar hI B hr he hv Hstep H Hc)⟩,HS⟩

theorem final_assembly {S:GridScale} (G:GridFamily S)
    (hFar:∀ j lock i,∀ u∈(G.device j lock).arms i,¬closeSq (2^88) unitK u)
    {w:Nat} (hw:0<w)
    (HL:∀ (I:Instance) (hI:Valid I), (endpointList I).Nodup→∀ B:Bandwidth I w,LiftsRequired G hFar hI B)
    (xs:List Bool):
    let J:=tableCompile S (constantTable G w) w xs
    isLegal J ∧ length J≤(reductionConstant G w+length reject)*(xs.length+1)^2 ∧
    (accepts J↔boundedSource w xs) :=
  table_compile_correct G hFar hw (fun I hI hn B=>certificate_of_lifts G hFar hI B (HL I hI hn B)) xs
#print axioms final_assembly
end HyperbolicBugma.PackedReduction

import PackedGapEndpoints
import PackedGapOut
import PackedTransportDispatch
namespace HyperbolicBugma.PackedGapDispatch
open HyperbolicBugma.Game HyperbolicBugma.Physical HyperbolicBugma.RoomTransport HyperbolicBugma.RoomSweep
open HyperbolicBugma.GlobalGeometry HyperbolicBugma.GuardGeometry HyperbolicBugma.GadgetSource
open HyperbolicBugma.HubPacking HyperbolicBugma.PrivateHubExpansion HyperbolicBugma.StripLayout HyperbolicBugma.PackedGridPlan
open HyperbolicBugma.ActualPackedAtlas HyperbolicBugma.MacroWireRoute HyperbolicBugma.FermiGridFamily HyperbolicBugma.FermiStrongGridScale
open HyperbolicBugma.PackedProtectedEmbed HyperbolicBugma.PackedQueryExact HyperbolicBugma.PackedLabels HyperbolicBugma.PackedGapAudit
open HyperbolicBugma.PackedSiteBox HyperbolicBugma.StripRoutes
open HyperbolicBugma.PackedGapVacant HyperbolicBugma.PackedGapDataGeneric
open HyperbolicBugma.NativeGapAudit HyperbolicBugma.NativeGapReverse HyperbolicBugma.NativeGapBall HyperbolicBugma.NativeFourPointGap
open HyperbolicBugma.SampleMargins HyperbolicBugma.PackedLockRegions HyperbolicBugma.PackedAtlasValidity HyperbolicBugma.PackedNativeSeparation
open HyperbolicBugma.FermiMacroFrames HyperbolicBugma.PackedGoalLocal HyperbolicBugma.ConcreteStockNetwork
open HyperbolicBugma.StripStockCore HyperbolicBugma.LongLock HyperbolicBugma.CrossingTransport HyperbolicBugma.CrossingTheorems
open HyperbolicBugma.RouteContraction HyperbolicBugma.NetworkBoardRep HyperbolicBugma.GlobalNoError
open HyperbolicBugma.LockedInventory HyperbolicBugma.StockBoardCore HyperbolicBugma.RegionalSnapshot HyperbolicBugma.BoardTransport
open HyperbolicBugma.CarrierActions HyperbolicBugma.FullAtlasGeometry HyperbolicBugma.FullAtlasFootprint HyperbolicBugma.FullAtlasStepLaws
open HyperbolicBugma.GuardedScan HyperbolicBugma.HaloTransport HyperbolicBugma.FourPointGap HyperbolicBugma.LocalGeometry HyperbolicBugma.GramInverse
open HyperbolicBugma.PackedGapModule
open HyperbolicBugma.PackedGapEndpoints HyperbolicBugma.PackedGapOut HyperbolicBugma.PackedGapLabels
open HyperbolicBugma.PackedGapActual HyperbolicBugma.PackedTransportDispatch HyperbolicBugma.PackedGapModule
open HyperbolicBugma.PackedDeviceTagSide HyperbolicBugma.CutArmRay HyperbolicBugma.CutEndpointBridge HyperbolicBugma.NativePrefixFrames
set_option maxHeartbeats 400000
set_option maxRecDepth 10000
attribute [local irreducible] packedAtlas nodeAt lockFamily lockFrames crossFrames fullG

theorem gap_dispatch {S:GridScale} (G:GridFamily S)
    (hFar:∀ j lock i,∀ u∈(G.device j lock).arms i,¬closeSq (2^88) unitK u)
    {I:Instance} {w:Nat} (hI:Valid I) (B:Bandwidth I w) {p:Point} {lock:Bool}
    (hp:p∈sites hI B) (hr:siteRole hI B p=roleOf lock) (i:Fin 4) (backwards:Bool)
    {e eh v vh:Nat} {s:State} {c:Config Stock} {d q td:Nat}
    (he:(fromFrames (packedAtlas G hI B)).index.get?
      (shift (macroFrame (socketSite B .goal).1 (S.row (socketSite B .goal).2)) goalEnemyFrame.c0)=some e)
    (hv:(fromFrames (packedAtlas G hI B)).index.get?
      (shift (macroFrame (socketSite B .goal).1 (S.row (socketSite B .goal).2)) goalSupportFrame.c0)=some v)
    (Hg:∀ j<(packedAtlas G hI B).size,gramValid (packedAtlas G hI B)[j]! =true)
    (Hd:∀ j<(packedAtlas G hI B).size,det (packedAtlas G hI B)[j]! =Phi.one)
    (laws:StepLaws (fullG (packedAtlas G hI B)))
    (Hgoal:∀ stocks,(∀ j,stocks j∈inventory)→StockGoal (fullG (packedAtlas G hI B))
      (stationary (lockFamily G hFar hI B).layout Stock.entities stocks e eh v vh) e eh v vh)
    (Hrep:NetworkBoardRep.Rep (fullG (packedAtlas G hI B)) (lockFamily G hFar hI B).layout (nodeAt G hI B) e eh v vh s c)
    (Hz:sideLabel hI B p (cutSector lock (cutIndex lock i))=some c.pos)
    (hd:d<4)
    (Hstep:step (fullG (packedAtlas G hI B)) s.player ((s.cells[s.player]!.h+d)%4)=some (q,td))
    (Hp:s.player=point (ProtectedEmbed.slot (queryChart S p) (sourceFrames lock) (packedAtlas G hI B)) (gapDir lock backwards) i 0)
    (Hq:q=point (ProtectedEmbed.slot (queryChart S p) (sourceFrames lock) (packedAtlas G hI B)) (gapDir lock backwards) i 1):
    LocalUntil B (fullG (packedAtlas G hI B)) (lockFamily G hFar hI B).layout (nodeAt G hI B) e eh v vh s c d:=by
  let f:=ProtectedEmbed.slot (queryChart S p) (sourceFrames lock) (packedAtlas G hI B)
  let g:=gapDir lock backwards
  obtain ⟨h0,b,h3,hl,hr'⟩:=both_gap_endpoints G hFar hI B hp hr i Hz
  have h1:=gap_middle_none G hFar hI B hp hr i 1 (Or.inl rfl)
  have h2:=gap_middle_none G hFar hI B hp hr i 2 (Or.inr rfl)
  have Hnode:nodeAt G hI B s.player s.cells[s.player]!.h=some c.pos:=by
    obtain ⟨_,x,h,a,ah,Hn,_,C,_,_⟩:=Hrep
    rw [C.player,C.hero]
    exact Hn
  have HH:∃ rev:Bool,s.cells[s.player]!.h=(heading g i 0+(if rev then 2 else 0))%4 ∧
      SafeModule actualLongContract B (fullG (packedAtlas G hI B)) (cut (nodeAt G hI B))
      (NetworkBoardRep.Rep (fullG (packedAtlas G hI B)) (lockFamily G hFar hI B).layout (nodeAt G hI B) e eh v vh) s c (!rev):=by
    cases backwards
    · exact packed_gap_module G hFar hI B hp hr i false he hv Hg Hd laws Hgoal h0 h1 h2 h3 hl Hrep Hp
    · have hb:b=c.pos:=by
        have ht:=h3 s.cells[s.player]!.h
        change nodeAt G hI B (point f (gapDir lock true) i 0) s.cells[s.player]!.h=some b at ht
        rw [←Hp] at ht
        exact Option.some.inj (ht.symm.trans Hnode)
      subst b
      exact packed_gap_module G hFar hI B hp hr i true he hv Hg Hd laws Hgoal h3 h2 h1 h0 hr' Hrep Hp
  obtain ⟨rev,hh,M⟩:=HH
  have hout:=gap_out G hFar hI B hp hr i backwards
  have hstep':step (fullG (packedAtlas G hI B)) (point f g i 0) ((s.cells[s.player]!.h+d)%4)=some (point f g i 1,td):=by rwa [←Hp,←Hq]
  have hi:=laws.injectPorts _ _ _ _ _ _ (by omega) (by omega) hstep' hout.1
  have hskip:d≠(if !rev then 0 else 2):=by
    intro heq
    have hh0:heading g i 0<4:=hout.2
    change (s.cells[s.player]!.h+d)%4=(heading g i 0+2)%4 at hi
    rw [heq,hh] at hi
    cases rev <;> simp only [Bool.not_false,Bool.not_true,Bool.false_eq_true,if_false,if_true,Nat.add_zero] at hi <;> omega
  exact .module (!rev) hskip M

#print axioms gap_dispatch
end HyperbolicBugma.PackedGapDispatch

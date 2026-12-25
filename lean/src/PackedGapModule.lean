import PackedGapVacant
import PackedGapAudit
import PackedLabels
import PackedGapDataGeneric
import FullAtlasStepLaws
namespace HyperbolicBugma.PackedGapModule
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
set_option maxHeartbeats 500000
attribute [local irreducible] packedAtlas lockFrames crossFrames lockR19 crossR19 longGeometry crossingGeometry nodeAt lockFamily fullG

def gapDir (lock backwards:Bool):Nat→Nat→Nat×Nat:=if backwards then reverseGap (gapOf lock) else gapOf lock

theorem gap_module_generic {I:Instance} {w:Nat} (B:Bandwidth I w)
    {fs ts:Array Frame} {A:ChartMove} {qs:List Vec} {safe R:Nat→Bool} {g:Geometry} {poses:List (Nat×Nat)} {gap:Nat→Nat→Nat×Nat}
    {labels:Nat→Nat→Option Node} {L:Layout} {e eh v vh:Nat} {s:State} {c:Config Stock} {b:Node} (i:Fin 4)
    (E:ProtectedEmbed A fs ts (fun q=>q∈qs))
    (H:gapStraightCheck g R poses gap=true)
    (Hmatch:StepMatch (fun q=>R q=true) (ProtectedEmbed.slot A fs ts) g (fullG ts))
    (Hdistinct:gapDistinctCheck gap=true) (Hhead:gapHeadCheck gap=true) (Hball:gapBallCheck fs qs gap safe=true)
    (Hg:∀ j<ts.size,gramValid ts[j]! =true) (Hd:∀ j<ts.size,det ts[j]! =Phi.one)
    (laws:StepLaws (fullG ts)) (Hsize:L.size=(fullG ts).rows.size)
    (Hgoal:∀ stocks,(∀ j,stocks j∈inventory)→StockGoal (fullG ts) (stationary L Stock.entities stocks e eh v vh) e eh v vh)
    (Hvacant:∀ stocks,(∀ j,stocks j∈inventory)→∀ q,q<fs.size→fs[q]!.c0∈qs→safe q=true→
      Vacant (fullG ts) (stationary L Stock.entities stocks e eh v vh) e v (ProtectedEmbed.slot A fs ts q))
    (H0:∀ d,labels (point (ProtectedEmbed.slot A fs ts) gap i 0) d=some c.pos)
    (H1:∀ d,labels (point (ProtectedEmbed.slot A fs ts) gap i 1) d=none)
    (H2:∀ d,labels (point (ProtectedEmbed.slot A fs ts) gap i 2) d=none)
    (H3:∀ d,labels (point (ProtectedEmbed.slot A fs ts) gap i 3) d=some b)
    (Hlink':∀ st:Nat→Stock,Reach (PhysicalStep actualLongContract B) ⟨c.pos,st⟩ ⟨b,st⟩)
    (Hrep:NetworkBoardRep.Rep (fullG ts) L labels e eh v vh s c)
    (Hp:s.player=point (ProtectedEmbed.slot A fs ts) gap i 0):
    ∃ rev:Bool,s.cells[s.player]!.h=(heading gap i 0+(if rev then 2 else 0))%4 ∧
      SafeModule actualLongContract B (fullG ts) (cut labels) (NetworkBoardRep.Rep (fullG ts) L labels e eh v vh) s c (!rev):=by
  let p:=point (ProtectedEmbed.slot A fs ts) gap i
  let h:=heading gap i
  have D:=native_gap_data B i H Hmatch E.injective Hdistinct Hhead H0 H1 H2 H3 Hlink'
  have HrepCopy:=Hrep
  obtain ⟨_,x,hd,a,ah,_,_,C,_,_⟩:=HrepCopy
  have hx:x=p 0:=C.player.symm.trans Hp
  have hheading:s.cells[s.player]!.h=hd:=by rw [C.player,C.hero]
  have hs:step (fullG ts) (p 0) hd=some (a,ah):=hx ▸ C.stepAhead
  have hcases:hd=h 0∨hd=(h 0+2)%4:=by
    by_cases hn:hd=h 0∨hd=(h 0+2)%4
    · exact hn
    · have H : h 0 < 4 := D.head 0
      have hdlt:=C.headingBound
      have hc:hd=(h 0+1)%4∨hd=(h 0+3)%4:=by omega
      rcases hc with hc|hc
      · have Hnone:step (fullG ts) (p 0) ((h 0+1)%4)=none:=D.left 0
        rw [hc,Hnone] at hs;contradiction
      · have Hnone:step (fullG ts) (p 0) ((h 0+3)%4)=none:=D.right 0
        rw [hc,Hnone] at hs;contradiction
  have hclear:∀ stocks,(∀ j,stocks j∈inventory)→∀ k:Fin 3,∀ j,
      InBall ts (p ⟨k.val,by omega⟩) j→Vacant (fullG ts) (stationary L Stock.entities stocks e eh v vh) e v j:=by
    intro stocks hi k j hj
    obtain ⟨q,he,hb,hq,hsa⟩:=gap_ball_global Hball E i.isLt k.isLt hj
    rw [he]
    exact Hvacant stocks hi q hb hq hsa
  rcases hcases with hh|hh
  · have hv:s.cells[s.player]!.h=(h 0+(if false then 2 else 0))%4:=by rw [hheading,hh]; exact (Nat.mod_eq_of_lt (show h 0 < 4 from D.head 0)).symm
    exact ⟨false,hv,actual_four_gap B D Hg Hd laws Hsize Hgoal hclear Hrep Hp hv⟩
  · have hv:s.cells[s.player]!.h=(h 0+(if true then 2 else 0))%4:=hheading.trans hh
    exact ⟨true,hv,actual_four_gap B D Hg Hd laws Hsize Hgoal hclear Hrep Hp hv⟩

end HyperbolicBugma.PackedGapModule

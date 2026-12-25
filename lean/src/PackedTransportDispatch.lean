import GapStepClassify
import TaggedNeutral
import TaggedVacant
import SafeUntilGoal
import OuterGapTransport
namespace HyperbolicBugma.PackedTransportDispatch
open HyperbolicBugma.Game HyperbolicBugma.Physical HyperbolicBugma.RoomTransport HyperbolicBugma.RoomSweep
open HyperbolicBugma.GadgetSource HyperbolicBugma.StripStockCore HyperbolicBugma.RouteContraction
open HyperbolicBugma.ConcreteStockNetwork HyperbolicBugma.LongLock HyperbolicBugma.RealFirstCompose
open HyperbolicBugma.GlobalNoError HyperbolicBugma.NetworkBoardRep HyperbolicBugma.StockBoardCore
open HyperbolicBugma.HaloTransport HyperbolicBugma.BoardTransport HyperbolicBugma.CarrierActions
open HyperbolicBugma.FullAtlasGeometry HyperbolicBugma.FullAtlasFootprint HyperbolicBugma.LocalGeometry
open HyperbolicBugma.GramInverse HyperbolicBugma.SafeUntilGoal HyperbolicBugma.OuterGapTransport
open HyperbolicBugma.ConcreteDispatch HyperbolicBugma.TransitionFrame HyperbolicBugma.TaggedNeutral
open HyperbolicBugma.TaggedVacant HyperbolicBugma.PackedLabels HyperbolicBugma.ActualPackedAtlas
open HyperbolicBugma.FermiGridFamily HyperbolicBugma.FermiStrongGridScale HyperbolicBugma.PackedLockRegions
open HyperbolicBugma.PackedAtlasValidity HyperbolicBugma.SampleMargins HyperbolicBugma.PackedTagGeometry
open HyperbolicBugma.ActualRoomSeparation HyperbolicBugma.RegionalSnapshot HyperbolicBugma.LockedInventory
open HyperbolicBugma.StripRoutes HyperbolicBugma.ActualRouteFrames HyperbolicBugma.GlobalGeometry
open HyperbolicBugma.GapStepClassify
set_option maxHeartbeats 400000
attribute [local irreducible] packedAtlas fullG labelRecords

/-- Only ordinary exterior action, or a concrete first-return module.
Goal-labeled states never need to discharge this contract. -/
inductive LocalUntil {I:Instance} {w:Nat} (B:Bandwidth I w) (G:Geometry) (L:Layout)
    (labels:Nat→Nat→Option Node) (e eh v vh:Nat) (s:State) (c:Config Stock) (d:Nat):Prop where
  | blocked (H:step G s.player ((s.cells[s.player]!.h+d)%4)=none)
  | transport
      (Hhalo:∀ p h a ah,Carrier G s p h a ah→
        HaloGeometry (Vacant G (stationary L Stock.entities c.inventory e eh v vh) e v) G p h a ah)
      (Hnode:∀ p h q nh,p=s.player→s.cells[p]!.h=h→labels p h=some c.pos→poseStep G p h d=some (q,nh)→
        ∃ z,labels q nh=some z ∧ Reach (PhysicalStep actualLongContract B) c ⟨z,c.inventory⟩)
  | module (rev:Bool) (Hskip:d≠(if rev then 0 else 2))
       (M:SafeModule actualLongContract B G (cut labels) (NetworkBoardRep.Rep G L labels e eh v vh) s c rev)

theorem dispatch_until_of_cases {S:Instance} {w:Nat} (B:Bandwidth S w)
    {G:Geometry} {L:Layout} {labels:Nat→Nat→Option Node} {e eh v vh:Nat}
    (Hsize:L.size=G.rows.size)
    (Hgoal:∀ stocks,(∀ i,stocks i∈inventory)→StockGoal G (stationary L Stock.entities stocks e eh v vh) e eh v vh)
    (Hcases:∀ s c d,NetworkBoardRep.Rep G L labels e eh v vh s c→c.pos≠loc B .goal→d<4→
      LocalUntil B G L labels e eh v vh s c d):
    DispatchUntil B G (cut labels) (NetworkBoardRep.Rep G L labels e eh v vh):=by
  constructor
  · intro s c H Hneq d hd
    cases Hcases s c d H Hneq hd with
    | blocked Hb=>refine ⟨none,?_⟩;rw [transition_mod];simp [transitionMod,Hb,rep_live H]
    | transport Hhalo Hnode=>exact transport_no_error Hsize H (Hgoal _ H.1) hd Hhalo
    | module rev Hskip M=>
      have hs:((none:Option State).isNone && d==(if rev then 0 else 2))=false:=by simp [Hskip]
      exact M.noError ModuleRun.nil rfl hd hs
  · intro s c t d H Hneq hd ht hu
    cases Hcases s c d H Hneq hd with
    | blocked Hb=>rw [transition_mod] at ht;simp [transitionMod,Hb,rep_live H] at ht
    | transport Hhalo Hnode=>exact Or.inl (local_project_transport B Hsize H (Hgoal _ H.1) Hhalo Hnode hd ht hu)
    | module rev Hskip M=>exact Or.inr (Or.inr ⟨rev,Hskip,M⟩)

theorem tagged_transport_case {S:GridScale} (G:GridFamily S)
    (hFar:∀ j lock i,∀ u∈(G.device j lock).arms i,¬closeSq (2^88) unitK u)
    {I:Instance} {w:Nat} (hI:Valid I) (B:Bandwidth I w)
    {s:State} {c:Config Stock} {d e eh v vh:Nat}
    (H:NetworkBoardRep.Rep (fullG (packedAtlas G hI B)) (lockFamily G hFar hI B).layout (nodeAt G hI B) e eh v vh s c)
    (Hg:∀ i<(packedAtlas G hI B).size,gramValid (packedAtlas G hI B)[i]! =true)
    (Ho:∀ i<(packedAtlas G hI B).size,det (packedAtlas G hI B)[i]! =Phi.one)
    (L:StepLaws (fullG (packedAtlas G hI B)))
    (HgoalClear:∀ j,InBall (packedAtlas G hI B) s.player j→j≠e∧j≠v)
    (Hdst:∀ q td,step (fullG (packedAtlas G hI B)) s.player ((s.cells[s.player]!.h+d)%4)=some (q,td)→
      ∀ nh,∃ z,nodeAt G hI B q nh=some z):
    LocalUntil B (fullG (packedAtlas G hI B)) (lockFamily G hFar hI B).layout (nodeAt G hI B) e eh v vh s c d:=by
  let fs:=packedAtlas G hI B
  refine .transport ?_ ?_
  · intro p h a ah C
    have hnode:nodeAt G hI B p h=some c.pos:=by
      obtain ⟨_,q,hq,b,bh,Hn,_,C',_,_⟩:=H
      have he:p=q:=C.player.symm.trans C'.player
      subst q
      have hh:h=hq:=congrArg Entity.h (C.hero.symm.trans C'.hero)
      subst hq
      exact Hn
    apply full_vacant_halo Hg Ho L (full_step_semantics C.stepAhead).1 C.headingBound C.stepAhead
    intro j hj
    obtain ⟨he,hv⟩:=HgoalClear j (C.player.symm ▸ hj)
    exact tagged_vacant G hFar hI B H.1 hnode hj he hv
  · intro p h q nh Hp Hh Hn Hpose
    obtain ⟨td,Hstep⟩:=pose_has_target Hpose
    have Hs:step (fullG fs) s.player ((s.cells[s.player]!.h+d)%4)=some (q,td):=by
      rwa [Hp,←Hh,Hp] at Hstep
    obtain ⟨z,Hz⟩:=Hdst q td Hs nh
    refine ⟨z,Hz,?_⟩
    obtain ⟨hp,Htag⟩:=nodeAt_record G hI B Hn
    obtain ⟨hq,Htag'⟩:=nodeAt_record G hI B Hz
    have hF:frameValid fs[p]!:=packed_frame_valid G hI B (by change fs[p]!∈fs.toList;rw [getElem!_pos fs p hp];exact Array.mem_toList.mpr (Array.getElem_mem _))
    have hEdge:HyperbolicBugma.ActualCenterRoute.originalEdge fs[p]!.c0 fs[q]!.c0:=by
      have hh:=full_step_semantics Hstep
      rw [hh.2.2.2.2.2]
      exact frame_neighbor_edge fs[p]! hF ⟨(h+d)%4,by omega⟩
    exact tagged_contact_reach G hFar hI B Htag Htag' (Or.inr hEdge) c.inventory

#print axioms tagged_transport_case
end HyperbolicBugma.PackedTransportDispatch

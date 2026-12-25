import OrientationTransport
namespace HyperbolicBugma.WideOrientationLift
open HyperbolicBugma.Game HyperbolicBugma.Physical HyperbolicBugma.RoomTransport
open HyperbolicBugma.FullAtlasGeometry HyperbolicBugma.FullAtlasFootprint
open HyperbolicBugma.HaloTransport HyperbolicBugma.CarrierActions HyperbolicBugma.StockBoardCore
open HyperbolicBugma.BoardTransport HyperbolicBugma.RemoteSettlement HyperbolicBugma.RealFirstCompose
open HyperbolicBugma.FullBallManeuvers HyperbolicBugma.ManeuverBall HyperbolicBugma.ManeuverPrefix
open HyperbolicBugma.GaugeManeuverChart HyperbolicBugma.GaugeManeuverSweep HyperbolicBugma.ManeuverWordsLift
open HyperbolicBugma.LocalGeometry HyperbolicBugma.GramInverse HyperbolicBugma.PushFrame
open HyperbolicBugma.OrientationTransport
set_option maxRecDepth 10000
set_option maxHeartbeats 300000
attribute [local irreducible] center ball3 ball2

def InBallTwo (ts:Array Frame) (p j:Nat) : Prop :=
  j<ts.size∧∃ F∈ball2,ts[j]!.c0=shift ts[p]! F.c0

/-- Universal real carrier orientation at a wide center.
A radius-two hero route plus radius-three consumed queries is enough;
the surrounding room may include additional empty cells. -/
theorem wide_orientation_transport {ts:Array Frame} {stock:Nat→Option Entity} {e eh v vh p h k a ah:Nat}
    (Hwide:WideAt ts p) (Hn:(ts.toList.map Frame.c0).Nodup)
    (Hg:∀ i<ts.size,gramValid ts[i]! = true)
    (Hd:∀ i<ts.size,det ts[i]! = Phi.one)
    (L:StepLaws (fullG ts)) (Hw:WellStock stock) (Hgoal:StockGoal (fullG ts) stock e eh v vh)
    (Hclear:∀ x,InBallTwo ts p x→∀ j,InBall ts x j→Vacant (fullG ts) stock e v j)
    (hk:k<4)
    (C:Carrier (fullG ts) (make (fullG ts).rows.size stock p h a ah) p h a ah)
    (Hfree:stock p=none∧stock a=none) :
    ∃ b bh n,n≤10 ∧ Segments.Path (RawAction (fullG ts))
      (make (fullG ts).rows.size stock p h a ah)
      (make (fullG ts).rows.size stock p k b bh) n ∧
      Carrier (fullG ts) (make (fullG ts).rows.size stock p k b bh) p k b bh ∧ stock p=none∧stock b=none := by
  let E:=wide_embedding Hwide Hn Hg Hd
  let f:=mapIndex ts[p]! ball3.toArray ts
  let off:=mapOffset ts[p]! ball3.toArray ts
  obtain ⟨i,hi,hi'⟩:=heading_surj off center h C.headingBound
  obtain ⟨j,hj,hj'⟩:=heading_surj off center k hk
  have hc:f center=p:=wide_center E Hwide.1
  let ds:=smallOrientWord i j
  have Hdirs:∀ d∈ds,d<4:=small_orientation_dirs i j
  have Hlocal:poseRun maneuverG (center,i) ds=some (center,j):=small_orientation_word hi hj
  have Hglob:poseRun (fullG ts) (f center,heading off center i) ds=some (f center,heading off center j):=
    run_lift (chart_inj E) Hlocal Hdirs (fun _ _ _ _ hs=>chart_step E hs) (fun _ _ _ _ _ hs ho=>chart_sweep_cells E hs ho)
  rw [hc,hi',hj'] at Hglob
  have Hclear':∀ pre post,pre++post=ds→∀ q h',
    poseRun (fullG ts) (p,h) pre=some (q,h')→∀ x,InBall ts q x→Vacant (fullG ts) stock e v x:=by
    intro pre post hp q h' Hrun x Hx
    have hpref:ds.take pre.length=pre:=by rw [←hp,List.take_left]
    have hn:pre.length≤ds.length:=by rw [←hp,List.length_append];omega
    obtain ⟨⟨z,zh⟩,Hpre⟩:=prefix_run Hlocal pre.length
    have Hnear:=prefix_radius hi hj hn Hpre
    rw [hpref] at Hpre
    have HdirPre:∀ d∈pre,d<4:=by intro d hd;apply Hdirs;rw [←hp];exact List.mem_append.mpr (Or.inl hd)
    have Hmap:poseRun (fullG ts) (f center,heading off center i) pre=some (f z,heading off z zh):=
      run_lift (chart_inj E) Hpre HdirPre (fun _ _ _ _ hs=>chart_step E hs) (fun _ _ _ _ _ hs ho=>chart_sweep_cells E hs ho)
    rw [hc,hi',Hrun] at Hmap
    have Hq:q=f z:=congrArg Prod.fst (Option.some.inj Hmap)
    obtain ⟨F,hm,hF⟩:=List.mem_map.mp Hnear.2
    have Hz:=chart_frame E Hnear.1
    apply Hclear q _ x Hx
    rw [Hq]
    exact ⟨Hz.1,F,hm,Hz.2.1.trans (congrArg (shift ts[p]!) hF.symm)⟩
  obtain ⟨b,bh,Hpath,Hc,Hb,Hb'⟩:=poseRun_transport Hg Hd L Hw Hgoal Hglob Hdirs Hclear' C Hfree
  refine ⟨b,bh,ds.length,?_,Hpath,Hc,Hb,Hb'⟩
  unfold ds smallOrientWord
  split <;> decide

end HyperbolicBugma.WideOrientationLift

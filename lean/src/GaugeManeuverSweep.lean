import GaugeManeuverChart
namespace HyperbolicBugma.GaugeManeuverSweep
open HyperbolicBugma.Physical HyperbolicBugma.LocalGeometry HyperbolicBugma.Game
open HyperbolicBugma.RoomTransport HyperbolicBugma.RoomSweep HyperbolicBugma.GlobalGeometry
open HyperbolicBugma.Periodic HyperbolicBugma.GramInverse HyperbolicBugma.FrameUniqueness
open HyperbolicBugma.BaseAlgebra HyperbolicBugma.HaloTransport HyperbolicBugma.FullAtlasGeometry
open HyperbolicBugma.PushFrame HyperbolicBugma.EmptyFastBridge HyperbolicBugma.CarrierProjection
open HyperbolicBugma.GaugeManeuverChart HyperbolicBugma.ManeuverLift
open HyperbolicBugma.ManeuverWordsLift
set_option maxRecDepth 10000
set_option maxHeartbeats 300000

theorem pose_initial_steps {g:Geometry} {p h d q nh:Nat}
    (H:poseStep g p h d=some (q,nh)) :
    ∃ a ah t td,step g p h=some (a,ah)∧step g p ((h+d)%4)=some (t,td) := by
  unfold poseStep at H
  cases hp:step g p ((h+d)%4) with
  | none=>simp [hp,bind,Option.bind] at H
  | some x=>
    rcases x with ⟨t,td⟩
    cases ha:step g p h with
    | none=>simp [hp,ha,bind,Option.bind] at H
    | some y=>
      rcases y with ⟨a,ah⟩
      exact ⟨a,ah,t,td,rfl,rfl⟩

theorem pose_contact_present {g:Geometry} {p h d q nh:Nat}
    (H:poseStep g p h d=some (q,nh)) (hd:d%2=1)
    {e:Event} (he:e∈eventsAt g.rows p ((h+d)%4) h) :
    ∃ i,e.cell=some i := by
  obtain ⟨a,ah,t,td,ha,ht⟩:=pose_initial_steps H
  rw [poseStep_known ha ht] at H
  cases hs:step g t ((td+4-d)%4) with
  | none=>rw [hs] at H;contradiction
  | some z=>
    rw [hs] at H
    have hbad:(eventsAt g.rows p ((h+d)%4) h).any (blocked a t)=false:=by
      by_cases Hbad:(eventsAt g.rows p ((h+d)%4) h).any (blocked a t)=true
      · simp [hd,Hbad] at H
      · exact Bool.eq_false_iff.mpr Hbad
    cases hcell:e.cell with
    | some i=>exact ⟨i,rfl⟩
    | none=>
      have hc:blocked a t e=true:=by simp [blocked,hcell]
      have hb: (eventsAt g.rows p ((h+d)%4) h).any (blocked a t)=true:=List.any_eq_true.mpr ⟨e,he,hc⟩
      rw [hb] at hbad
      contradiction

theorem chart_sweep_cells {F fs ts} (E:GaugeEmbedding F fs ts) {p h d q nh:Nat}
    (H:poseStep (fullG fs) p h d=some (q,nh)) (hd:d%2=1) :
    (eventsAt (fullG ts).rows (mapIndex F fs ts p)
      (heading (mapOffset F fs ts) p ((h+d)%4)) (heading (mapOffset F fs ts) p h)).map Event.cell=
      ((eventsAt (fullG fs).rows p ((h+d)%4) h).map Event.cell).map (Option.map (mapIndex F fs ts)) := by
  obtain ⟨a,ah,t,td,ha,ht⟩:=pose_initial_steps H
  have hh: h<4:=(full_step_semantics ha).2.1
  have hp:p<fs.size:=(full_step_semantics ha).1
  have hpF:=chart_frame E hp
  let j:=mapGauge F fs ts p
  let dp:Fin 4:=⟨(h+d)%4,by omega⟩
  let hhf:Fin 4:=⟨h,hh⟩
  have Hodd:(hhf.val+dp.val)%2=1:=by dsimp [hhf,dp];omega
  have Hd:heading (mapOffset F fs ts) p ((h+d)%4)=inverseGauge j false dp.val:=by
    rw [inverseGauge_factor _ _ dp.isLt];rfl
  have Hh:heading (mapOffset F fs ts) p h=inverseGauge j false hhf.val:=by
    rw [inverseGauge_factor _ _ hhf.isLt];rfl
  rw [Hd,Hh,full_rows,full_rows,events_cells,events_cells,List.map_map]
  apply List.map_congr_left
  intro e he
  simp only [Function.comp_apply]
  have hs:frameOf (fromFrames fs).rows[p]! = fs[p]!:=by rw [fastRow_at _ _ hp,frameOf_fastRow]
  have hh':frameOf (fromFrames ts).rows[mapIndex F fs ts p]! = compose (compose F fs[p]!) (dihedralFrame j false):=by
    rw [fastRow_at _ _ hpF.1,frameOf_fastRow];exact hpF.2.2
  rw [gauge_sweep_base F fs[p]! _ _ j false dp hhf hs hh' Hodd]
  have hmem: centerIndex (fromFrames fs).rows (baseTransform (fromFrames fs).rows[p]! ((h+d)%4) h e.center)∈
      (eventsAt (fullG fs).rows p ((h+d)%4) h).map Event.cell := by
    rw [full_rows,events_cells]
    exact List.mem_map.mpr ⟨e,he,rfl⟩
  obtain ⟨ev,hm,heq⟩:=List.mem_map.mp hmem
  obtain ⟨i,hi⟩:=pose_contact_present H hd hm
  rw [hi] at heq
  rw [←heq]
  have hc:=centerIndex_sound heq.symm
  rw [←hc.2,centerIndex_hash E.targetUnique]
  exact chart_index E hc.1

end HyperbolicBugma.GaugeManeuverSweep

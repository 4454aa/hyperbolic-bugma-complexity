import WideRouteLift
import PackedGoalSteps
import PackedWideAt
namespace HyperbolicBugma.ActualIndexedWideRoute
open HyperbolicBugma.Game HyperbolicBugma.Physical HyperbolicBugma.RoomTransport HyperbolicBugma.RoomSweep
open HyperbolicBugma.FullAtlasGeometry HyperbolicBugma.FullAtlasFootprint HyperbolicBugma.FullBallManeuvers
open HyperbolicBugma.HaloTransport HyperbolicBugma.BoardTransport HyperbolicBugma.StockBoardCore
open HyperbolicBugma.GlobalGeometry HyperbolicBugma.WideRouteLift HyperbolicBugma.PackedGoalSteps
open HyperbolicBugma.ActualCenterRoute HyperbolicBugma.MetricDiscretization HyperbolicBugma.ActualRouteFrames
open HyperbolicBugma.FramePorts HyperbolicBugma.AllCenters HyperbolicBugma.GramInverse
open HyperbolicBugma.LocalGeometry HyperbolicBugma.Periodic HyperbolicBugma.CoefficientBound
set_option maxHeartbeats 400000
attribute [local irreducible] fullG

theorem original_edge_indexed {fs:Array Frame} {p q:Nat} {u v:Vec}
    (hv:∀ F∈fs.toList,frameValid F)
    (hp:(fromFrames fs).index.get? u=some p) (hq:(fromFrames fs).index.get? v=some q)
    (H:originalEdge u v):
    ∃ d td,d<4∧step (fullG fs) p d=some (q,td):=by
  obtain ⟨ds,d,hu,hvv⟩:=H
  let F:=follow origin ds
  have Hf:frameValid F:=⟨(follow_frame_valid origin ds origin_gram origin_det).1,
    (follow_frame_valid origin ds origin_gram origin_det).2,(word_sheet ds).2⟩
  have hu':(fromFrames fs).index.get? F.c0=some p:=hu.symm ▸ hp
  have hv':(fromFrames fs).index.get? (nextFrame F d.val).c0=some q:=hvv.symm ▸ hq
  obtain ⟨port,td,hs⟩:=step_between Hf hu' hv' hv
  exact ⟨port,td,(full_step_semantics hs).2.1,hs⟩

theorem indexed_wide_route {fs:Array Frame} {stock:Nat→Option Entity} {e v:Nat}
    (hv:∀ F∈fs.toList,frameValid F)
    {u z:Vec} {xs:List Vec} (P:Route originalEdge u z xs)
    (H:∀ x∈xs,∃ p,(fromFrames fs).index.get? x=some p ∧
      WideAt fs p ∧ (∀ j,InBall fs p j→Vacant (fullG fs) stock e v j))
    {p q:Nat} (hp:(fromFrames fs).index.get? u=some p)
    (hq:(fromFrames fs).index.get? z=some q):
    WideRoute fs stock e v p q (xs.length-1):=by
  induction P generalizing p with
  | single u=>
    have he:p=q:=Option.some.inj (hp.symm.trans hq)
    subst q
    exact .nil _
  | @cons a b c xs he hr ih=>
    have hb: b∈xs:=by cases hr <;> simp
    obtain ⟨p',hidx,Hw,Hclear⟩:=H a (by simp)
    have hp':p'=p:=Option.some.inj (hidx.symm.trans hp)
    subst p'
    obtain ⟨r,hridx,_,_⟩:=H b (List.mem_cons_of_mem _ hb)
    have Hedge:=original_edge_indexed hv hp hridx he
    have ht:=ih (fun x hx=>H x (List.mem_cons_of_mem _ hx)) hridx hq
    have hlen:0<xs.length:=List.length_pos_of_mem hb
    have hlen':(a::xs).length-1=(xs.length-1)+1:=by simp;omega
    rw [hlen']
    exact .cons Hw Hclear Hedge ht

#print axioms indexed_wide_route
end HyperbolicBugma.ActualIndexedWideRoute

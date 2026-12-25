import WideHaloSeparation
import FullBallManeuvers
import ActualRouteFrames
namespace HyperbolicBugma.HaloFrameAtlas
open HyperbolicBugma.Physical HyperbolicBugma.Periodic HyperbolicBugma.RoomTransport
open HyperbolicBugma.RoomSweep HyperbolicBugma.GramInverse HyperbolicBugma.FramePorts
open HyperbolicBugma.AllCenters HyperbolicBugma.ActualRouteFrames HyperbolicBugma.LorentzCone
open HyperbolicBugma.ComputedEdges HyperbolicBugma.ActualArmTransport HyperbolicBugma.CoefficientBound
open HyperbolicBugma.CenterLattice HyperbolicBugma.WideHaloSeparation HyperbolicBugma.NearTransport
open HyperbolicBugma.FrameUniqueness HyperbolicBugma.BaseAlgebra
open HyperbolicBugma.FieldMetric HyperbolicBugma.ActualCenterRoute HyperbolicBugma.ActualRoomSeparation
set_option maxRecDepth 10000
set_option maxHeartbeats 0

theorem own_future {F : Frame} (h : frameValid F) : Future F.c0 :=
  center_future (of_decide_eq_true h.1).1 h.2.2

theorem frame_exists {v : Vec} (h : Future v) (hn : dot v v=Phi.one) :
    ∃ F,frameValid F ∧ F.c0=v := by
  obtain ⟨ds,he⟩:=actual_center hn h.1
  refine ⟨follow origin ds,⟨(follow_frame_valid origin ds origin_gram origin_det).1,
    (follow_frame_valid origin ds origin_gram origin_det).2,(word_sheet ds).2⟩,he⟩

theorem compose_valid {F G : Frame} (hF : frameValid F) (hG : frameValid G) :
    frameValid (compose F G) := by
  refine ⟨gram_compose F G hF.1 hG.1,?_,?_⟩
  · rw [det_mul,hF.2.1,hG.2.1]; decide
  · exact (shift_future F hF.1 hF.2.2 (own_future hG)).1

theorem move_edge (F : Frame) (hF : frameValid F) (d : Fin 4) :
    originalEdge F.c0 (nextFrame F d.val).c0 := by
  have he : ∀ d : Fin 4,computedAdj unitK (moveVec d.val unitK)=true := by native_decide
  have h:=shift_edge F hF.1 hF.2.2 (computedAdj_spec.mp (he d))
  simpa [nextFrame,shift_unit_center] using h

theorem follow_walk (F : Frame) (hF : frameValid F) (ds : List (Fin 4)) :
    Walk F.c0 (follow F ds).c0 ds.length := by
  induction ds generalizing F with
  | nil=>exact Walk.nil (own_future hF)
  | cons d ds ih=>
    have hN : frameValid (nextFrame F d.val) := by
      refine ⟨nextFrame_gram F d hF.1,nextFrame_det F d hF.2.1,?_⟩
      exact (originalEdge_close (move_edge F hF d)).2.1.1
    exact Walk.cons (move_edge F hF d) (ih _ hN)

def words : Nat→List (List (Fin 4))
  | 0=>[[]]
  | n+1=>[] :: (List.finRange 4).flatMap (fun d=>(words n).map (List.cons d))

theorem words_length {n : Nat} {ds : List (Fin 4)} (h : ds∈words n) : ds.length≤n := by
  induction n generalizing ds with
  | zero=>simp [words] at h; simp [h]
  | succ n ih=>
    simp only [words,List.mem_cons,List.mem_flatMap,List.mem_map] at h
    rcases h with rfl|⟨d,_,ws,hw,rfl⟩
    · simp
    · have hx:=ih hw; simp; omega

theorem ball_words_checked : ball3.all (fun H=>((words 3).map (follow origin)).contains H)=true := by native_decide

theorem ball_walk {F H : Frame} (hF : frameValid F) (hH : H∈ball3) :
    ∃ n≤3, Walk F.c0 (compose F H).c0 n := by
  obtain ⟨ds,hm,he⟩:=List.mem_map.mp (List.contains_iff_mem.mp (List.all_eq_true.mp ball_words_checked H hH))
  refine ⟨ds.length,words_length hm,?_⟩
  rw [←he,←follow_compose,show compose F origin=F from compose_unit_right F]
  exact follow_walk F hF ds

def haloFrames (F : Frame) := ball3.map (compose F)
theorem halo_frame_valid {F G : Frame} (hF : frameValid F) (hG : G∈haloFrames F) :
    frameValid G := by
  obtain ⟨H,hH,rfl⟩:=List.mem_map.mp hG
  obtain ⟨n,_,hw⟩:=ball_walk (F:=origin) (by exact ⟨origin_gram,origin_det,by decide⟩) hH
  have hh:=ball_gram hH
  apply compose_valid hF
  refine ⟨hh.1,hh.2,?_⟩
  have he : compose origin H=H:=compose_unit_left H
  rw [he] at hw
  exact (walk_close hw).2.1.1

theorem halo_walk {F G : Frame} (hF : frameValid F) (hG : G∈haloFrames F) :
    ∃ n≤3,Walk F.c0 G.c0 n := by
  obtain ⟨H,hH,rfl⟩:=List.mem_map.mp hG
  exact ball_walk hF hH

end HyperbolicBugma.HaloFrameAtlas

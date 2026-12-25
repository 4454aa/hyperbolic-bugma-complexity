import FramePortCore
namespace HyperbolicBugma.FramePorts
open HyperbolicBugma.CoefficientBound
open HyperbolicBugma.Physical HyperbolicBugma.FrameUniqueness HyperbolicBugma.RoomTransport HyperbolicBugma.AddressSearch
theorem resolved_word_frame (ds : List (Fin 4)) :
    (resolveFrame (follow origin ds).c0).isSome=true := by
  obtain ⟨hg,hd⟩ := follow_frame_valid origin ds origin_gram origin_det
  exact resolveFrame_exists (follow origin ds).c0 (follow origin ds) rfl hg hd

/-- Any resolved frame and any word-generated frame give identical
geometric neighbours up to one cyclic shift, so a canonical neighbour
based heading does not depend on path length. -/
theorem resolved_word_ports (ds : List (Fin 4)) (G : Frame)
    (h : resolveFrame (follow origin ds).c0=some G) :
    ∃ j : Fin 4, ∀ i : Fin 4,
      (nextFrame G i.val).c0=(nextFrame (follow origin ds) (shiftPort i j).val).c0 := by
  obtain ⟨hg,hd⟩ := follow_frame_valid origin ds origin_gram origin_det
  obtain ⟨j,hj⟩ := resolved_frame_equivalent (target:=(follow origin ds).c0) (F:=follow origin ds) (G:=G) rfl hg hd h
  refine ⟨j,fun i=>?_⟩
  rw [hj]
  exact neighboring_ports_rotate (follow origin ds) j i

end HyperbolicBugma.FramePorts

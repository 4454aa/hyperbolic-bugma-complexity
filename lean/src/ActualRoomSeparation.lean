import ActualRouteFrames
import FermiTemplateWindow

namespace HyperbolicBugma.ActualRoomSeparation
set_option maxRecDepth 10000
set_option maxHeartbeats 5000000
open HyperbolicBugma.Physical HyperbolicBugma.Periodic HyperbolicBugma.AddressCoefficients
open HyperbolicBugma.DistanceCoefficient HyperbolicBugma.ExactVoronoi HyperbolicBugma.QuadraticOrder
open HyperbolicBugma.CoefficientBound HyperbolicBugma.AllCenters HyperbolicBugma.FramePorts HyperbolicBugma.FrameUniqueness
open HyperbolicBugma.RoomTransport HyperbolicBugma.RoomSweep HyperbolicBugma.GramInverse
open HyperbolicBugma.FermiEdges HyperbolicBugma.FermiNearestRoute HyperbolicBugma.LorentzCone
open HyperbolicBugma.FermiFieldOrder HyperbolicBugma.FermiTemplateWindow HyperbolicBugma.FermiStrip
open HyperbolicBugma.ActualCenterRoute HyperbolicBugma.MetricDiscretization HyperbolicBugma.ActualRouteFrames
open HyperbolicBugma.ActualNearest

theorem valid_center_norm {F : Frame} (h : frameValid F) : dot F.c0 F.c0=Phi.one :=
  (of_decide_eq_true h.1).1

theorem valid_center_future {F : Frame} (h : frameValid F) : Future F.c0 :=
  center_future (valid_center_norm h) h.2.2

theorem shift_unit_center (F : Frame) : shift F unitK=F.c0 := by
  apply vec_ext <;> apply phi_ext <;> simp [shift,unitK,Vec.add,Vec.scale,Phi.add,Phi.mul,Phi.one,Phi.zero]

theorem inverse_unit_future (F : Frame) (hf : frameValid F) :
    Future (inverseShift F unitK) := by
  refine ⟨?_,?_⟩
  · change (dot F.c0 unitK).positive=true
    rw [dot_unit_right]
    exact hf.2.2
  · rw [inverse_preserves_dot F hf.1]
    decide

theorem shift_future (F : Frame) (hf : frameValid F) {v : Vec} (hv : Future v) :
    Future (shift F v) := by
  refine ⟨?_,?_⟩
  · rw [←dot_unit_right,dot_shift_inv F hf.1]
    exact future_product hv (inverse_unit_future F hf)
  · rw [dot_shift F _ _ hf.1]
    exact hv.2

theorem frame_neighbor_edge (F : Frame) (hf : frameValid F) (d : Fin 4) :
    originalEdge F.c0 (nextFrame F d.val).c0 := by
  let G:=nextFrame F d.val
  have hg:=nextFrame_gram F d hf.1
  have hn : dot G.c0 G.c0=Phi.one := (of_decide_eq_true hg).1
  have hn0 : dot (nextFrame origin d.val).c0 (nextFrame origin d.val).c0=Phi.one :=
    (of_decide_eq_true (nextFrame_gram origin d origin_gram)).1
  have hp0 : (nextFrame origin d.val).c0.k.positive=true := by
    have h : ∀ d : Fin 4,(nextFrame origin d.val).c0.k.positive=true := by decide
    exact h d
  have hh := shift_future F hf (center_future hn0 hp0)
  have hg1 : shift F (nextFrame origin d.val).c0=G.c0 := by
    change shift F (shift unitFrame (moveVec d.val unitK))=G.c0
    rw [shift_unit]
    rfl
  rw [hg1] at hh
  refine dot_originalEdge (valid_center_norm hf) hf.2.2 hn hh.1 ?_
  rw [←shift_unit_center F]
  change dot (shift F unitK) (shift F (moveVec d.val unitK))=phi
  rw [dot_shift F _ _ hf.1]
  have h : ∀ d : Fin 4,dot unitK (moveVec d.val unitK)=phi := by decide
  exact h d

theorem frame_neighbor_valid (F : Frame) (hf : frameValid F) (d : Fin 4) :
    frameValid (nextFrame F d.val) :=
  next_frame_valid hf (frame_neighbor_edge F hf d) rfl

theorem frame_neighbor_close (F : Frame) (hf : frameValid F) (d : Fin 4) :
    closeSq 2 F.c0 (nextFrame F d.val).c0 := by
  obtain ⟨hu,hup,hv,hvp,hd⟩:=originalEdge_data (frame_neighbor_edge F hf d)
  refine center_le_close (center_future hu hup) (center_future hv hvp) hu hv (by decide) ?_
  rw [hd]
  exact Or.inr (by decide)

theorem close_self (u : Vec) : closeSq 1 u u := by
  unfold closeSq
  rw [show Z (1*1)=Phi.one by decide,pone_mul]
  exact le_refl _

theorem room_word_valid (F : Frame) (hf : frameValid F) (ds : List (Fin 4)) :
    frameValid (follow F ds) := by
  induction ds generalizing F with
  | nil=>exact hf
  | cons d ds ih=>exact ih (nextFrame F d.val) (frame_neighbor_valid F hf d)

theorem room_word_close (F : Frame) (hf : frameValid F) (ds : List (Fin 4)) :
    closeSq ((4:Int)^ds.length) F.c0 (follow F ds).c0 := by
  induction ds generalizing F with
  | nil=>exact close_self _
  | cons d ds ih=>
    let G:=nextFrame F d.val
    have hg:=frame_neighbor_valid F hf d
    have hh:=ih G hg
    have hz:=valid_center_future (room_word_valid G hg ds)
    have hc:=close_triangle (valid_center_future hf) (valid_center_future hg) hz
      (frame_neighbor_close F hf d) hh
    change closeSq (4^(ds.length+1)) F.c0 (follow G ds).c0
    rw [Int.pow_succ,Int.mul_comm ((4:Int)^ds.length) 4]
    exact hc

theorem room3_close {F : Frame} (hf : frameValid F) {G : Frame} (hG : G∈roomFrames F 3) :
    frameValid G ∧ closeSq 64 F.c0 G.c0 := by
  obtain ⟨ds,hds,rfl⟩:=List.mem_map.mp hG
  -- roomWords 3 is a finite checked list of all words of length <=3.
  have hlen : ∀ ds∈roomWords 3,ds.length≤3 := by decide
  have hd:=hlen ds hds
  have hpow : (4:Int)^ds.length≤64 := by
    have hh : ∀ n : Fin 4,(4:Int)^n.val≤64 := by decide
    exact hh ⟨ds.length,by omega⟩
  have hp0 : (0:Int)≤4^ds.length := by
    have hh : ∀ n : Fin 4,(0:Int)≤4^n.val := by decide
    exact hh ⟨ds.length,by omega⟩
  have hg:=room_word_valid F hf ds
  exact ⟨hg,close_mono (valid_center_future hf) (valid_center_future hg) hp0 hpow (room_word_close F hf ds)⟩

/-- Opening the complete radius-three room around each actual route
    center preserves large exact inter-route sample separation. -/
theorem room3_separated {p q : Vec} (hp : Future p) (hq : Future q)
    {F G U V : Frame} (hF : frameValid F) (hG : frameValid G)
    (hUF : U∈roomFrames F 3) (hVG : V∈roomFrames G 3)
    (hFp : closeSq 192 F.c0 p) (hGq : closeSq 192 G.c0 q)
    (hfar : farSq (2^60) p q) : U.c0≠V.c0 ∧ ¬originalEdge U.c0 V.c0 := by
  obtain ⟨hU,hFU⟩:=room3_close hF hUF
  obtain ⟨hV,hGV⟩:=room3_close hG hVG
  have h1:=close_triangle hp (valid_center_future hF) (valid_center_future hU) (close_symm hFp) hFU
  have h2:=close_triangle (valid_center_future hV) (valid_center_future hG) hq (close_symm hGV) hGq
  have hUq : closeSq (2*64*192) V.c0 q := h2
  have h := fun (hUV : closeSq 2 U.c0 V.c0) => by
    have ha:=close_triangle hp (valid_center_future hU) (valid_center_future hV) h1 hUV
    have hb:=close_triangle hp (valid_center_future hV) hq ha hUq
    exact not_close_far hfar (close_mono hp hq (by decide : (0:Int)≤2*(2*(2*192*64)*2)*(2*64*192))
      (by decide : (2*(2*(2*192*64)*2)*(2*64*192):Int)≤2^60) hb)
  constructor
  · intro he
    have hc : closeSq 2 U.c0 V.c0 := by rw [he]; exact close_mono (valid_center_future hV) (valid_center_future hV) (by decide) (by decide) (close_self _)
    exact h hc
  · intro he
    obtain ⟨hu,hup,hv,hvp,hd⟩:=originalEdge_data he
    have hc : closeSq 2 U.c0 V.c0 := by
      apply center_le_close (center_future hu hup) (center_future hv hvp) hu hv (by decide)
      rw [hd]; exact Or.inr (by decide)
    exact h hc

end HyperbolicBugma.ActualRoomSeparation

import ActualCenterRoute
import FieldMetric

namespace HyperbolicBugma.ComputedEdges
open HyperbolicBugma.Physical HyperbolicBugma.Periodic HyperbolicBugma.LocalGeometry
open HyperbolicBugma.RoomTransport HyperbolicBugma.StraightFrames HyperbolicBugma.FramePorts
open HyperbolicBugma.AddressCoefficients HyperbolicBugma.CoefficientBound HyperbolicBugma.PhiUnits
open HyperbolicBugma.QuadraticOrder HyperbolicBugma.DistanceCoefficient
open HyperbolicBugma.ExactVoronoi HyperbolicBugma.CenterLattice HyperbolicBugma.GramInverse
open HyperbolicBugma.FrameUniqueness HyperbolicBugma.AllCenters HyperbolicBugma.CenteredBalls
open HyperbolicBugma.ActualCenterRoute HyperbolicBugma.ActualNearest
open HyperbolicBugma.PhiInequalities HyperbolicBugma.SampleMargins HyperbolicBugma.LorentzCone HyperbolicBugma.FieldMetric
open HyperbolicBugma.FieldSampleApprox

theorem nextFrame_dot : ∀ d : Fin 4,
    dot unitK (nextFrame origin d.val).c0=phi := by decide

theorem originalEdge_data {u v : Vec} (h : originalEdge u v) :
    dot u u=Phi.one ∧ u.k.positive=true ∧ dot v v=Phi.one ∧ v.k.positive=true ∧ dot u v=phi := by
  obtain ⟨ds,d,hds,hv⟩ := h
  have hu := word_sheet ds
  rw [hds] at hu
  have happ (G : Frame) (es : List (Fin 4)) :
      follow G (es++[d])=nextFrame (follow G es) d.val := by
    induction es generalizing G with
    | nil => rfl
    | cons e es ih => exact ih (nextFrame G e.val)
  obtain ⟨hvn,hvp⟩:=word_sheet (ds++[d])
  rw [happ,hv] at hvn hvp
  refine ⟨hu.1,hu.2,hvn,hvp,?_⟩
  let F:=follow origin ds
  have hg : gramValid F=true := (follow_frame_valid origin ds origin_gram origin_det).1
  have hs : shift F unitK=F.c0 := by
    apply vec_ext <;> apply phi_ext <;> simp [shift,unitK,Vec.add,Vec.scale,Phi.add,Phi.mul,Phi.one,Phi.zero]
  have hh:=dot_shift F unitK (moveVec d.val unitK) hg
  rw [hs] at hh
  change dot F.c0 (nextFrame F d.val).c0=dot unitK (moveVec d.val unitK) at hh
  have hd : dot unitK (moveVec d.val unitK)=phi := by
    have h : ∀ j : Fin 4, dot unitK (moveVec j.val unitK)=phi := by decide
    exact h d
  rwa [hds,hv,hd] at hh

theorem origin_neighbors_complete {v : Vec} (hv : dot v v=Phi.one) (hk : v.k=phi) :
    ∃ d : Fin 4, (nextFrame origin d.val).c0=v := by
  have hg:=gram_center v hv
  rw [hk] at hg
  have he : (sq phi).sub Phi.one=phi := by decide
  rw [he] at hg
  have h1 : phi.mul Phi.one=phi := by decide
  have hu:=phi_cancel (hg.trans h1.symm)
  rcases unit_pair v.x v.y hu with h|h|h|h
  · exact ⟨1,by change (nextFrame origin 1).c0=v; rw [east_c]; apply vec_ext <;> simp [nearEast,hk,h.1,h.2]⟩
  · exact ⟨3,by change (nextFrame origin 3).c0=v; rw [west_c]; apply vec_ext <;> simp [nearWest,hk,h.1,h.2]⟩
  · exact ⟨2,by change (nextFrame origin 2).c0=v; rw [south_c]; apply vec_ext <;> simp [nearSouth,hk,h.1,h.2]⟩
  · exact ⟨0,by change (nextFrame origin 0).c0=v; rw [north_c]; apply vec_ext <;> simp [nearNorth,hk,h.1,h.2]⟩

theorem dot_originalEdge {u v : Vec} (hun : dot u u=Phi.one) (hup : u.k.positive=true)
    (hvn : dot v v=Phi.one) (hvp : v.k.positive=true) (hd : dot u v=phi) : originalEdge u v := by
  obtain ⟨ds,hds⟩ := actual_center hun hup
  let F := follow origin ds
  let q := invWords ds v
  obtain ⟨hqn,_⟩:=inv_word_sheet ds v hvn hvp
  have hqtime : q.k=phi := by unfold q; rw [invWords_time,hds,hd]
  obtain ⟨d,hq⟩ := origin_neighbors_complete hqn hqtime
  refine ⟨ds,d,hds,?_⟩
  have hh := invWords_right ds v
  change shift F q=v at hh
  change (nextFrame origin d.val).c0=q at hq
  rw [←hq] at hh
  change shift F (shift unitFrame (moveVec d.val unitK))=v at hh
  rw [shift_unit] at hh
  exact hh

def computedAdj (u v : Vec) : Bool := decide (dot u u=Phi.one ∧ u.k.positive=true ∧
    dot v v=Phi.one ∧ v.k.positive=true ∧ dot u v=phi)

theorem computedAdj_spec {u v : Vec} : computedAdj u v=true ↔ originalEdge u v := by
  unfold computedAdj
  rw [decide_eq_true_eq]
  exact ⟨fun ⟨hn,hp,hn',hp',hd⟩=>dot_originalEdge hn hp hn' hp' hd,originalEdge_data⟩

theorem originalEdge_symm {u v : Vec} (h : originalEdge u v) : originalEdge v u := by
  obtain ⟨hu,hup,hv,hvp,hd⟩:=originalEdge_data h
  exact dot_originalEdge hv hvp hu hup (by rw [TailSeparation.dot_swap]; exact hd)

theorem originalEdge_close {u v : Vec} (h : originalEdge u v) :
    Future u ∧ Future v ∧ closeSq 2 u v := by
  obtain ⟨hu,hup,hv,hvp,hd⟩ := originalEdge_data h
  have h1 := center_future hu hup
  have h2 := center_future hv hvp
  refine ⟨h1,h2,center_le_close h1 h2 hu hv (by decide) ?_⟩
  rw [hd]
  exact Or.inr (by decide)

inductive Walk : Vec→Vec→Nat→Prop
  | nil {u} : Future u → Walk u u 0
  | cons {u v w n} : originalEdge u v → Walk v w n → Walk u w (n+1)

theorem walk_close {u v : Vec} {n : Nat} (h : Walk u v n) :
    Future u ∧ Future v ∧ closeSq (4^n) u v := by
  induction h with
  | @nil u hu =>
    refine ⟨hu,hu,?_⟩
    unfold closeSq
    simp only [Int.pow_zero,Int.mul_one]
    have he : Z 1=Phi.one := rfl
    rw [he,pone_mul]
    exact le_refl _
  | @cons u v w n he hpath ih =>
    obtain ⟨hu,hv,hclose⟩ := originalEdge_close he
    obtain ⟨_,hw,hwclose⟩ := ih
    refine ⟨hu,hw,?_⟩
    have hc:=close_triangle hu hv hw hclose hwclose
    have heq : (2*(2:Int)*(4^n))=4^(n+1) := by rw [Int.pow_succ]; omega
    rwa [heq] at hc

end HyperbolicBugma.ComputedEdges

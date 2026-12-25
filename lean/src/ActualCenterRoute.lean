import ActualBalls
import ActualNearest

namespace HyperbolicBugma.ActualCenterRoute
open HyperbolicBugma.Physical HyperbolicBugma.Periodic HyperbolicBugma.LocalGeometry
open HyperbolicBugma.RoomTransport HyperbolicBugma.StraightFrames HyperbolicBugma.FramePorts
open HyperbolicBugma.AddressCoefficients HyperbolicBugma.CoefficientBound
open HyperbolicBugma.QuadraticOrder HyperbolicBugma.DistanceCoefficient
open HyperbolicBugma.ExactVoronoi HyperbolicBugma.CenterLattice HyperbolicBugma.GramInverse
open HyperbolicBugma.FrameUniqueness HyperbolicBugma.AllCenters HyperbolicBugma.CenteredBalls
open HyperbolicBugma.FieldMin HyperbolicBugma.ActualNearest HyperbolicBugma.BoundedCenterSearch

def originalEdge (u v : Vec) : Prop :=
  ∃ ds : List (Fin 4), ∃ d : Fin 4,
    (follow origin ds).c0=u ∧ (nextFrame (follow origin ds) d.val).c0=v

noncomputable def originalAdj (u v : Vec) : Bool := by
  classical
  exact decide (originalEdge u v)

def toward (t a b : Vec) : Bool := ((dot t b).sub (dot t a)).positive

theorem toward_trans (t : Vec) {a b c : Vec} (h1 : toward t a b=true) (h2 : toward t b c=true) :
    toward t a c=true := by
  unfold toward at *
  have hh:=positive_add h2 h1
  rwa [sub_add_sub] at hh

theorem toward_irrefl (t a : Vec) : toward t a a=false := by
  unfold toward
  have he : (dot t a).sub (dot t a)=Phi.zero := by apply phi_ext <;> simp [Phi.sub,Phi.zero]
  rw [he]; decide

theorem actual_improving_edge {u t : Vec} (hu : dot u u=Phi.one) (hup : u.k.positive=true)
    (ht : dot t t=Phi.one) (htp : t.k.positive=true) (hne : u≠t) :
    ∃ v, dot v v=Phi.one ∧ v.k.positive=true ∧ originalAdj u v=true ∧ toward t v u=true := by
  obtain ⟨ds,hds⟩:=actual_center hu hup
  let F:=follow origin ds
  have hg : gramValid F=true := (follow_frame_valid origin ds origin_gram origin_det).1
  let q:= invWords ds t
  obtain ⟨hqn,hqp⟩:=inv_word_sheet ds t ht htp
  have hqne : q≠unitK := by
    intro he
    have hh:=invWords_right ds t
    change shift F q=t at hh
    rw [he] at hh
    have hs : shift F unitK=F.c0 := by
      apply vec_ext <;> apply phi_ext <;> simp [shift,unitK,Vec.add,Vec.scale,Phi.add,Phi.mul,Phi.one,Phi.zero]
    rw [hs] at hh
    exact hne (hds.symm.trans hh)
  obtain ⟨d,hd⟩:=improving_neighbor q hqn hqp hqne
  let v:=(nextFrame F d.val).c0
  have hvword : (follow origin (ds++[d])).c0=v := by
    unfold v F
    have happ (G : Frame) (es : List (Fin 4)) :
        follow G (es++[d])=nextFrame (follow G es) d.val := by
      induction es generalizing G with
      | nil => rfl
      | cons e es ih => exact ih (nextFrame G e.val)
    rw [happ]
  obtain ⟨hvn,hvp⟩:=word_sheet (ds++[d])
  rw [hvword] at hvn hvp
  refine ⟨v,hvn,hvp,?_,?_⟩
  
  · classical
    unfold originalAdj originalEdge
    exact decide_eq_true ⟨ds,d,hds,rfl⟩
  · unfold toward
    have hqtime : q.k=dot t u := by
      unfold q; rw [invWords_time,hds,TailSeparation.dot_swap]
    have hdot : dot (nextFrame origin d.val).c0 q=dot t v := by
      unfold q
      rw [invWords_eq,←dot_shift_inv F hg,TailSeparation.dot_swap]
      change dot t (shift F (compose unitFrame (boost d)).c0)=dot t v
      rw [compose_unit_left]
      rfl
    rwa [hqtime,hdot] at hd

theorem original_route_in_ball {u : Vec} {target : List (Fin 4)} {M : Nat}
    (hu : u∈ballAt target M) :
    ∃ n≤(2*bound M+1)^6,
      DescentRouting.Path (ballAt target M) originalAdj (toward (follow origin target).c0)
        u (follow origin target).c0 n := by
  let t:=(follow origin target).c0
  obtain ⟨ht,htp⟩:=word_sheet target
  have hs (a : Vec) (ha : a∈ballAt target M) (hne : a≠t) :
      ∃ b,b∈ballAt target M ∧ originalAdj a b=true ∧ toward t b a=true := by
    obtain ⟨han,hap,haM⟩:=ballAt_spec.mp ha
    obtain ⟨b,hbn,hbp,hadj,hcl⟩:=actual_improving_edge han hap ht htp hne
    refine ⟨b,ballAt_spec.mpr ⟨hbn,hbp,?_⟩,hadj,hcl⟩
    have hh := compare_trans (nn_sub_from_not_greater haM) (Or.inr hcl)
    have hf := nn_not_negative hh
    rwa [neg_sub_swap] at hf
  obtain ⟨n,hn,hpath⟩ := DescentRouting.finite_descent (ls:=ballAt target M)
    (adj:=originalAdj) (closer:=toward t) (target:=t)
    (toward_trans t) (toward_irrefl t) hs hu
  exact ⟨n,Nat.le_trans hn (ballAt_length target M),hpath⟩

end HyperbolicBugma.ActualCenterRoute

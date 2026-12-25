import CenteredTransport
import FieldMin
import GeneralTimelike

namespace HyperbolicBugma.ActualNearest
open HyperbolicBugma.Physical HyperbolicBugma.Periodic HyperbolicBugma.LocalGeometry
open HyperbolicBugma.RoomTransport HyperbolicBugma.StraightFrames HyperbolicBugma.FramePorts
open HyperbolicBugma.AddressCoefficients HyperbolicBugma.CoefficientBound
open HyperbolicBugma.QuadraticOrder HyperbolicBugma.DistanceCoefficient
open HyperbolicBugma.ExactVoronoi HyperbolicBugma.CenterLattice HyperbolicBugma.GramInverse
open HyperbolicBugma.FrameUniqueness HyperbolicBugma.AllCenters HyperbolicBugma.CenteredBalls
open HyperbolicBugma.FieldVoronoi HyperbolicBugma.FieldNearestBounds HyperbolicBugma.FieldMin
open HyperbolicBugma.GeneralTimelike HyperbolicBugma.BoundedCenterSearch

theorem inv_sample_sheet (ds : List (Fin 4)) (v : Vec) (hn : (dot v v).positive=true) (hp : v.k.positive=true) :
    dot (invWords ds v) (invWords ds v)=dot v v ∧ (invWords ds v).k.positive=true := by
  induction ds generalizing v with
  | nil => exact ⟨rfl,hp⟩
  | cons d ds ih =>
    obtain ⟨he,hp'⟩:=ih (reduce d v) (by rwa [reduce_norm]) (reduce_sample_pos d hn hp)
    exact ⟨he.trans (reduce_norm _ _),hp'⟩

def cutoff (p : Vec) : Nat := 4*pn ((sq p.k).add (sq p.k))+1

theorem cutoff_one (p : Vec) : unitK∈candidates (cutoff p) := by
  apply candidate_spec.mpr
  refine ⟨by decide,by decide,?_⟩
  change ((Phi.one).sub ⟨cutoff p,0⟩).positive=false
  unfold Phi.positive
  have he : 0≤(cutoff p:Int) := by omega
  have h1 : 1≤cutoff p := by unfold cutoff; omega
  simp [Phi.sub,Phi.one,show ¬0<2*(1-(cutoff p:Int)) by omega]

theorem cutoff_closer (p v : Vec) (hv : dot v v=Phi.one) (hk : v.k.positive=true)
    (hp : p.k.positive=true) (hn : NN ((dot p p).sub Phi.one))
    (hd : NN (p.k.sub (dot p v))) : v∈candidates (cutoff p) := by
  apply candidate_spec.mpr
  refine ⟨hv,hk,?_⟩
  have hclose := nearer_bound p v hv hk hp hn hd
  have ht := time_cutoff ((sq p.k).add (sq p.k))
  have hnn := compare_trans (nn_sub_from_not_greater ht) (nn_sub_from_not_greater hclose)
  have hfalse:=nn_not_negative hnn
  rwa [neg_sub_swap] at hfalse

theorem dot_unit_right (p : Vec) : dot p unitK=p.k := by
  apply phi_ext <;> simp [dot,unitK,Phi.zero,Phi.one,Phi.add,Phi.sub,Phi.mul]

theorem dot_shift_inv (F : Frame) (hg : gramValid F=true) (u p : Vec) :
    dot (shift F u) p=dot u (HyperbolicBugma.RoomSweep.inverseShift F p) := by
  have he:=dot_shift F u (HyperbolicBugma.RoomSweep.inverseShift F p) hg
  rwa [inverseShift_right F p hg] at he

theorem sample_nn_positive (p : Vec) (hn : NN ((dot p p).sub Phi.one)) :
    (dot p p).positive=true := by
  have h:=positive_add_weak (by decide : Phi.one.positive=true) hn
  have he : Phi.one.add ((dot p p).sub Phi.one)=dot p p := by
    apply phi_ext <;> simp [Phi.add,Phi.sub,Phi.one] <;> omega
  rwa [he] at h

/-- An arbitrary positive timelike original field point of homogeneous norm
    at least one has an actual nearby lattice center, with distance strictly
    below the neighbor distance and an explicit polynomial center cutoff.
    No continuous nearest-center postulate or circle-packing theorem. -/
theorem actual_nearest_center (p : Vec) (hp : p.k.positive=true)
    (hn : NN ((dot p p).sub Phi.one)) :
    ∃ v∈candidates (cutoff p), NN (p.k.sub (dot p v)) ∧
      (((sq phi).mul (dot p p)).sub (sq (dot p v))).positive=true := by
  obtain ⟨v,hv,hm⟩:=list_min (fun v=>dot p v) (candidates (cutoff p))
    (fun he=>by have hh:=cutoff_one p; rw [he] at hh; simp at hh)
  have hvo:=hm unitK (cutoff_one p)
  rw [dot_unit_right] at hvo
  obtain ⟨hvnorm,hvpos,_⟩:=candidate_spec.mp hv
  obtain ⟨ds,hds⟩:=actual_center hvnorm hvpos
  let F:=follow origin ds
  have hg : gramValid F=true := (follow_frame_valid origin ds origin_gram origin_det).1
  let q:=invWords ds p
  have hqnorm : dot q q=dot p p := (inv_sample_sheet ds p (sample_nn_positive p hn) hp).1
  have hqpos : q.k.positive=true := (inv_sample_sheet ds p (sample_nn_positive p hn) hp).2
  have hqtime : q.k=dot p v := by
    unfold q
    rw [invWords_time,hds,TailSeparation.dot_swap]
  have hlocal (d : Fin 4) : NN ((dot (nextFrame origin d.val).c0 q).sub q.k) := by
    let w:=(nextFrame F d.val).c0
    have hword : (follow origin (ds++[d])).c0=w := by
      -- Extension by a single move, without choosing any new frame.
      unfold w F
      have happ (G : Frame) (es : List (Fin 4)) :
          follow G (es++[d])=nextFrame (follow G es) d.val := by
        induction es generalizing G with
        | nil => rfl
        | cons e es ih =>
          exact ih (nextFrame G e.val)
      rw [happ]
    obtain ⟨hwn,hwp⟩:=word_sheet (ds++[d])
    rw [hword] at hwn hwp
    have hdot : dot (nextFrame origin d.val).c0 q=dot p w := by
      unfold q
      rw [invWords_eq,←dot_shift_inv F hg,TailSeparation.dot_swap]
      change dot p (shift F (compose unitFrame (boost d)).c0)=dot p w
      rw [compose_unit_left]
      rfl
    rw [hdot,hqtime]
    by_cases he : ((dot p v).sub (dot p w)).positive=true
    · have hnearest := compare_trans hvo (Or.inr he)
      have hw := cutoff_closer p w hwn hwp hp hn hnearest
      exact hm w hw
    · have hf : ((dot p v).sub (dot p w)).positive=false := by
        cases hh:((dot p v).sub (dot p w)).positive <;> simp_all
      exact nn_sub_from_not_greater hf
  have hx1:=hlocal 1
  have hx2:=hlocal 3
  have hy1:=hlocal 2
  have hy2:=hlocal 0
  change NN ((dot (nextFrame origin 1).c0 q).sub q.k) at hx1
  change NN ((dot (nextFrame origin 3).c0 q).sub q.k) at hx2
  change NN ((dot (nextFrame origin 2).c0 q).sub q.k) at hy1
  change NN ((dot (nextFrame origin 0).c0 q).sub q.k) at hy2
  rw [east_c,east_side] at hx1
  rw [west_c,west_side] at hx2
  rw [south_c,south_side] at hy1
  rw [north_c,north_side] at hy2
  have hrad:=generalized_voronoi_radius q hqpos hx1 hx2 hy1 hy2
  rw [hqnorm,hqtime] at hrad
  exact ⟨v,hv,hvo,hrad⟩

end HyperbolicBugma.ActualNearest

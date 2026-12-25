import FermiPositiveScaling
import FermiScaleMetric
import FermiTemplateSize
import ActualRouteFrames
import ActualRoomSeparation
import FieldVoronoi

namespace HyperbolicBugma.FermiAxisNearest
set_option maxRecDepth 10000
set_option maxHeartbeats 5000000
open HyperbolicBugma.Physical HyperbolicBugma.Periodic HyperbolicBugma.LocalGeometry HyperbolicBugma.AddressCoefficients
open HyperbolicBugma.DistanceCoefficient HyperbolicBugma.ExactVoronoi HyperbolicBugma.QuadraticOrder
open HyperbolicBugma.CoefficientBound HyperbolicBugma.AllCenters HyperbolicBugma.FramePorts HyperbolicBugma.FrameUniqueness
open HyperbolicBugma.RoomTransport HyperbolicBugma.RoomSweep HyperbolicBugma.GramInverse HyperbolicBugma.StraightFrames
open HyperbolicBugma.FermiEdges HyperbolicBugma.FermiNearestRoute HyperbolicBugma.LorentzCone
open HyperbolicBugma.FermiFieldOrder HyperbolicBugma.FermiTemplateWindow HyperbolicBugma.FermiStrip
open HyperbolicBugma.FermiTemplateSize HyperbolicBugma.FermiPositiveScaling HyperbolicBugma.FermiScaleMetric
open HyperbolicBugma.ActualNearest HyperbolicBugma.ComputableNearest HyperbolicBugma.CenteredBalls
open HyperbolicBugma.ActualRouteFrames HyperbolicBugma.ActualRoomSeparation HyperbolicBugma.FieldVoronoi

def eastFrame : Nat→Frame
  | 0=>origin
  | n+1=>compose (boost 1) (eastFrame n)

def eastCenter (n : Nat) : Vec := (eastFrame n).c0

theorem east_boost_action (v : Vec) : shift (boost 1) v=eastBoost v := by
  have h : boost 1=(⟨⟨phi,Phi.one,Phi.zero⟩,⟨phi,phi,Phi.zero⟩,unitY⟩ : Frame) := by decide
  rw [h]
  unfold shift eastBoost
  apply vec_ext <;> apply phi_ext <;> simp [Vec.add,Vec.scale,phi,Phi.mul,Phi.add,Phi.one,Phi.zero,unitY] <;> omega

theorem east_center_eq (n : Nat) : eastCenter n=xTranslate n unitK := by
  induction n with
  | zero=>rfl
  | succ n ih=>
    change shift (boost 1) (eastCenter n)=eastBoost (xTranslate n unitK)
    rw [east_boost_action,ih]

theorem east_frame_y (n : Nat) : (eastFrame n).c2=unitY := by
  induction n with
  | zero=>rfl
  | succ n ih=>
    change shift (boost 1) (eastFrame n).c2=unitY
    rw [ih,east_boost_action]
    decide

theorem east_frame_gram (n : Nat) : gramValid (eastFrame n)=true := by
  induction n with
  | zero=>exact origin_gram
  | succ n ih=>exact gram_compose _ _ (boost_gram 1) ih

theorem east_frame_det (n : Nat) : det (eastFrame n)=Phi.one := by
  induction n with
  | zero=>exact origin_det
  | succ n ih=>change det (compose (boost 1) (eastFrame n))=Phi.one; rw [det_mul,boost_det,ih]; decide

theorem east_frame_valid (n : Nat) : frameValid (eastFrame n) := by
  refine ⟨east_frame_gram n,east_frame_det n,?_⟩
  change (eastCenter n).k.positive=true
  rw [east_center_eq]
  exact (translate_future n unitK_future).1

theorem east_frame_succ (n : Nat) : nextFrame (eastFrame n) 1=eastFrame (n+1) := by
  induction n with
  | zero=>rfl
  | succ n ih=>
    change compose (compose (boost 1) (eastFrame n)) (boost 1)=compose (boost 1) (eastFrame (n+1))
    rw [compose_assoc]
    congr 1

theorem east_frame_west (n : Nat) :
    (nextFrame (eastFrame (n+1)) 3).c0=eastCenter n := by
  rw [←east_frame_succ n]
  exact next_back (eastFrame n) 1

theorem east_near_origin_far {K : Int} (hK : 0<K) (k : Nat) (hk : K<(2:Int)^k) :
    farSq K unitK (eastCenter (2*k)) := by
  rw [east_center_eq]
  exact translated_anchor_far k hK hk

theorem inverse_axis_y {q : Vec} (h : q.y=Phi.zero) (n : Nat) :
    (inverseShift (eastFrame n) q).y=Phi.zero := by
  change ((⟨1,-1⟩:Phi).mul (dot (eastFrame n).c2 q))=Phi.zero
  rw [east_frame_y]
  unfold dot unitY
  rw [h]
  simp only [FermiStrip.pmul_zero,pmul_comm Phi.zero,nn_add_zero,nn_zero_add]
  apply phi_ext <;> simp [Phi.mul,Phi.sub,Phi.zero]

theorem local_neighbor_dot (F : Frame) (hg : gramValid F=true) (q : Vec) (d : Fin 4) :
    dot (nextFrame origin d.val).c0 (inverseShift F q)=dot (nextFrame F d.val).c0 q := by
  rw [←dot_shift_inv F hg]
  change dot (shift F (shift unitFrame (moveVec d.val unitK))) q=_
  rw [shift_unit]
  rfl

theorem pow2_ge_succ (n : Nat) : (n:Int)+1≤(2:Int)^n := by
  induction n with
  | zero=>decide
  | succ n ih=>
    rw [Int.pow_succ]
    have h:=Int.mul_le_mul_of_nonneg_right ih (by decide : (0:Int)≤2)
    omega

/-- A finite, executable search for a forward-axis original center
    close to a homogeneous sample lying on that same half-axis.
    The outer search endpoint is rigorously outside the possible
    nearest-center interval; the local bisector tests then certify
    distance < the original tile neighbor distance. -/
theorem east_axis_nearest (q : Vec) (hq : Future q)
    (hNorm : NN ((dot q q).sub Phi.one))
    (hy : q.y=Phi.zero) (hx : NN q.x) :
    ∃ n : Nat,closeSq 2 q (eastCenter n) := by
  let C:=upper q.k
  have hC : 0<C:=upper_pos q.k
  let K : Int := 2*C*C
  have hK : 0<K := Int.mul_pos (Int.mul_pos (by decide) hC) hC
  let k : Nat := K.toNat+1
  have hk : K<(2:Int)^k := by
    have hh:=pow2_ge_succ k
    have hcast : (K.toNat:Int)=K := Int.toNat_of_nonneg (by omega)
    change ((K.toNat+1:Nat):Int)+1≤(2:Int)^k at hh
    omega
  let N:=2*k
  let f : Nat→Phi := fun i=>dot q (eastCenter i)
  have hsome : (minimum f (List.range (N+1))).isSome=true := by
    cases he:minimum f (List.range (N+1)) with
    | none=>
      have hnil:=(minimum_none f _).mp he
      have hh : 0∈List.range (N+1) := List.mem_range.mpr (by omega)
      rw [hnil] at hh
      simp at hh
    | some n=>rfl
  cases he:minimum f (List.range (N+1)) with
  | none=>simp [he] at hsome
  | some n=>
    obtain ⟨hnmem,hmin⟩:=minimum_spec f he
    have hnN : n≤N := by have h:=List.mem_range.mp hnmem; omega
    have h_origin : Le (dot q (eastCenter n)) q.k := by
      have h:=hmin 0 (List.mem_range.mpr (by omega))
      change Le (dot q (eastCenter n)) (dot q unitK) at h
      rwa [dot_unit_right] at h
    have hc1 : closeSq C unitK q := by
      have h0 : Le (dot unitK q) (Z C) := by rw [TailSeparation.dot_swap, dot_unit_right]; exact upper_spec q.k
      have hh:=le_sq h0 (Or.inr (future_product unitK_future hq)) (integer_nn _ (by omega))
      unfold closeSq
      rw [show dot unitK unitK=Phi.one by decide,pone_mul]
      rw [z_sq] at hh
      exact le_trans hh (by
        have hb:=le_mul_left (show Le Phi.one (dot q q) from hNorm) (integer_nn (C*C) (intSq_nonneg _))
        rwa [pmul_one] at hb)
    have hfn:=east_frame_valid n
    have hun:=valid_center_norm hfn
    have huF:=valid_center_future hfn
    have hc2 : closeSq C q (eastCenter n) := by
      unfold closeSq at *
      rw [TailSeparation.dot_swap] at hc1
      rw [show dot unitK unitK=Phi.one by decide,pone_mul] at hc1
      change dot (eastCenter n) (eastCenter n)=Phi.one at hun
      rw [hun,pmul_one]
      rw [dot_unit_right] at hc1
      exact le_trans (le_sq h_origin (Or.inr (future_product hq huF)) (Or.inr hq.1)) hc1
    have hnlt : n<N := by
      by_cases hnn : n=N
      · have hfar:=east_near_origin_far hK k hk
        have hclose:=close_triangle unitK_future hq huF hc1 hc2
        rw [hnn] at hclose
        exact False.elim (not_close_far hfar hclose)
      · omega
    let F:=eastFrame n
    let w:=inverseShift F q
    have hwNorm : dot w w=dot q q := inverse_preserves_dot F hfn.1 q q
    have hwk : w.k=dot q (eastCenter n) := by unfold w; change dot F.c0 q=_; rw [TailSeparation.dot_swap]; rfl
    have hwp : w.k.positive=true := by rw [hwk]; exact future_product hq huF
    have hwy : w.y=Phi.zero := inverse_axis_y hy n
    have heast : NN ((dot (nextFrame origin 1).c0 w).sub w.k) := by
      have h:=hmin (n+1) (List.mem_range.mpr (by omega))
      change NN ((dot q (eastCenter (n+1))).sub (dot q (eastCenter n))) at h
      change NN ((dot q (eastFrame (n+1)).c0).sub (dot q (eastCenter n))) at h
      rw [←east_frame_succ] at h
      change NN ((dot (nextFrame origin 1).c0 (inverseShift F q)).sub w.k)
      have hloc:=local_neighbor_dot F hfn.1 q 1
      change dot (nextFrame origin 1).c0 (inverseShift F q)=dot (nextFrame F 1).c0 q at hloc
      rw [hloc,hwk,TailSeparation.dot_swap (nextFrame F 1).c0 q]
      exact h
    have hwest : NN ((dot (nextFrame origin 3).c0 w).sub w.k) := by
      cases n with
      | zero=>
        have h0 : F=origin := rfl
        have hq' : w=q := by
          unfold w; rw [h0]
          have hh:=inverseShift_right origin q origin_gram
          change shift unitFrame (inverseShift origin q)=q at hh
          rwa [shift_unit] at hh
        rw [hq',west_c,west_side]
        exact nn_add (Or.inr (positive_mul (by decide) hq.1)) (nn_mul (Or.inr (by decide)) hx)
      | succ n=>
        have h:=hmin n (List.mem_range.mpr (by omega))
        change NN ((dot q (eastCenter n)).sub (dot q (eastCenter (n+1)))) at h
        change NN ((dot (nextFrame origin 3).c0 (inverseShift F q)).sub w.k)
        have hloc:=local_neighbor_dot F hfn.1 q 3
        change dot (nextFrame origin 3).c0 (inverseShift F q)=dot (nextFrame F 3).c0 q at hloc
        rw [hloc,hwk,TailSeparation.dot_swap (nextFrame F 3).c0 q]
        change NN ((dot q (nextFrame (eastFrame (n+1)) 3).c0).sub (dot q (eastCenter (n+1))))
        rwa [east_frame_west]
    rw [east_c,east_side] at heast
    rw [west_c,west_side] at hwest
    have hTp : (ExactVoronoi.T w).positive=true := positive_mul (by decide) hwp
    have hs : NN ((ExactVoronoi.T w).sub (phi.mul w.y)) := by
      rw [hwy,FermiStrip.pmul_zero]
      have hh : (ExactVoronoi.T w).sub Phi.zero=ExactVoronoi.T w := by apply phi_ext <;> simp [Phi.sub,Phi.zero]
      rw [hh]; exact Or.inr hTp
    have hnorth : NN ((ExactVoronoi.T w).add (phi.mul w.y)) := by
      rw [hwy,FermiStrip.pmul_zero,nn_add_zero]
      exact Or.inr hTp
    have hr := generalized_voronoi_radius w hwp heast hwest hs hnorth
    rw [hwNorm,hwk] at hr
    have hL : Le (AddressCoefficients.sq (dot q (eastCenter n))) ((AddressCoefficients.sq phi).mul (dot q q)) := Or.inr hr
    have hbound := le_mul_right (Or.inr (by decide) : Le (AddressCoefficients.sq phi) (Z (2*2))) (Or.inr hq.2)
    refine ⟨n,?_⟩
    unfold closeSq
    change dot (eastCenter n) (eastCenter n)=Phi.one at hun
    rw [hun,pmul_one]
    exact le_trans hL hbound

end HyperbolicBugma.FermiAxisNearest

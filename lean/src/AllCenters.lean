import CenterLattice

namespace HyperbolicBugma.AllCenters
open HyperbolicBugma.Physical HyperbolicBugma.Periodic HyperbolicBugma.LocalGeometry
open HyperbolicBugma.RoomTransport HyperbolicBugma.RoomSweep HyperbolicBugma.StraightFrames
open HyperbolicBugma.AddressCoefficients HyperbolicBugma.CoefficientBound
open HyperbolicBugma.QuadraticOrder HyperbolicBugma.DistanceCoefficient HyperbolicBugma.BoundedCenterSearch
open HyperbolicBugma.ExactVoronoi HyperbolicBugma.CenterLattice HyperbolicBugma.FramePorts HyperbolicBugma.GramInverse
open HyperbolicBugma.FrameUniqueness

theorem time_cutoff (p : Phi) : (p.sub ⟨4*pn p+1,0⟩).positive=false := by
  let M : Int := 4*(pn p:Int)+1
  let A : Int := 2*(p.a-M)+p.b
  let B : Int := p.b
  have ha : (p.a.natAbs:Int)≥p.a := by omega
  have hb : (p.b.natAbs:Int)≥p.b := by omega
  have hm : M=4*(p.a.natAbs:Int)+4*(p.b.natAbs:Int)+1 := by simp [M,pn]; omega
  have hA : A<0 := by unfold A; omega
  have hAB : 3*B≤ -A := by unfold A B; omega
  unfold Phi.positive
  have hA' : 2*(p.sub ⟨4*(pn p:Int)+1,0⟩).a+(p.sub ⟨4*(pn p:Int)+1,0⟩).b=A := by simp [A,M,Phi.sub]
  have hB' : (p.sub ⟨4*(pn p:Int)+1,0⟩).b=B := by simp [B,Phi.sub]
  rw [hA',hB']
  by_cases hb : 0<B
  · simp only [show ¬0≤A by omega,if_false,hb,if_true,decide_eq_false_iff_not]
    have hs:=Int.mul_self_le_mul_self (show 0≤3*B by omega) hAB
    rw [Int.neg_mul,Int.mul_neg,Int.neg_neg] at hs
    have h1 : (3*B)*(3*B)=9*(B*B) := by rw [show (9:Int)=3*3 by decide]; ac_rfl
    have h2 : 5*B*B=5*(B*B) := by ac_rfl
    rw [h1] at hs; rw [h2]
    have hz:=Int.mul_nonneg (show 0≤B by omega) (show 0≤B by omega)
    omega
  · simp [show ¬0≤A by omega,hb]

/-- The positive unit sheet of the original integral Lorentz form has
    no additional spurious centers: every such vector is a word center. -/
theorem actual_center {v : Vec} (hv : dot v v=Phi.one)
    (hp : v.k.positive=true) : ∃ ds : List (Fin 4),(follow origin ds).c0=v := by
  obtain ⟨ds,_,he⟩:=actual_center_with_word hv hp (M:=4*pn v.k+1) (time_cutoff _)
  exact ⟨ds,he⟩

theorem opposite_inverse : ∀ d : Fin 4, invFrame (boost d)=boost (opposite d) := by decide
theorem shift_boost_pos (d : Fin 4) {v : Vec} (hv : dot v v=Phi.one) (hp : v.k.positive=true) :
    (shift (boost d) v).k.positive=true := by
  have he : shift (boost d) v=reduce (opposite d) v := by
    unfold reduce
    rw [←invFrame_action,opposite_inverse,opposite_twice]
  rw [he]; exact reduce_positive _ hv hp

theorem shift_boost_norm (d : Fin 4) (v : Vec) :
    dot (shift (boost d) v) (shift (boost d) v)=dot v v :=
  dot_shift (boost d) v v (boost_gram d)

theorem word_sheet (ds : List (Fin 4)) : dot (follow origin ds).c0 (follow origin ds).c0=Phi.one ∧
    (follow origin ds).c0.k.positive=true := by
  induction ds with
  | nil => decide
  | cons d ds ih =>
    have ho : nextFrame origin d.val=boost d := by
      change compose unitFrame (boost d)=_
      exact compose_unit_left _
    have he : (follow origin (d::ds)).c0=shift (boost d) (follow origin ds).c0 := by
      change (follow (nextFrame origin d.val) ds).c0=_
      rw [ho,←compose_unit_right (boost d),follow_compose,compose_unit_right]
      rfl
    change dot (follow origin (d::ds)).c0 (follow origin (d::ds)).c0=Phi.one ∧ (follow origin (d::ds)).c0.k.positive=true
    rw [he,shift_boost_norm,ih.1]
    exact ⟨rfl,shift_boost_pos d ih.1 ih.2⟩

theorem center_iff_sheet {v : Vec} : (∃ ds : List (Fin 4),(follow origin ds).c0=v) ↔
    dot v v=Phi.one ∧ v.k.positive=true := by
  constructor
  · rintro ⟨ds,rfl⟩; exact word_sheet ds
  · rintro ⟨hn,hp⟩; exact actual_center hn hp

end HyperbolicBugma.AllCenters

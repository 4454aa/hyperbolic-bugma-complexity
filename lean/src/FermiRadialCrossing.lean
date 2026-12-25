import FermiShoulderMesh
namespace HyperbolicBugma.FermiRadialCrossing
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
open HyperbolicBugma.Physical HyperbolicBugma.Periodic HyperbolicBugma.AddressCoefficients
open HyperbolicBugma.DistanceCoefficient HyperbolicBugma.ExactVoronoi HyperbolicBugma.QuadraticOrder
open HyperbolicBugma.FermiFieldOrder HyperbolicBugma.FermiStrip HyperbolicBugma.LorentzCone
open HyperbolicBugma.FermiTemplateWindow HyperbolicBugma.FermiShoulderMesh

def farPredicate (C : Int) (a b : Vec) : Bool :=
  ((sq (dot a b)).sub ((Z (C*C)).mul ((dot a a).mul (dot b b)))).positive

theorem far_pred_true (C : Int) (a b : Vec) : farPredicate C a b=true ↔ farSq C a b := by
  rfl
theorem far_pred_false (C : Int) (a b : Vec) : farPredicate C a b=false ↔ closeSq C a b := by
  constructor
  · intro h
    exact nn_sub_from_not_greater h
  · intro h
    cases hF:farPredicate C a b
    · rfl
    · exact False.elim (not_close_far ((far_pred_true C a b).mp hF) h)

/-- First exit from an intrinsic ball of radius C along any actual
    small-step sample path. The exit radius is at most 2*C*S, also
    bounding the radius of every old prefix point without relying on
    monotonicity, and at least C. -/
theorem radial_crossing (a : Vec) (ha : Future a) (f : Nat→Vec)
    (N : Nat) {C S : Int}
    (h0 : closeSq C a (f 0)) (hN : farSq C a (f N))
    (hf : ∀ n,n≤N→Future (f n))
    (hstep : ∀ n,n<N→closeSq S (f n) (f (n+1))) :
    ∃ m, 0<m ∧ m≤N ∧ farSq C a (f m) ∧ closeSq (2*C*S) a (f m) ∧
      (∀ n,n<m→closeSq C a (f n)) :=
  by
    have hEnd : (fun n=>farPredicate C a (f n)) (0+N)=true := by
      change farPredicate C a (f (0+N))=true
      rw [Nat.zero_add]
      exact (far_pred_true C a (f N)).mpr hN
    obtain ⟨m,hm⟩:=firstTrue_exists (fun n=>farPredicate C a (f n)) 0 N hEnd
    obtain ⟨_,hle,hfar,hbefore⟩:=firstTrue_spec (fun n=>farPredicate C a (f n)) (i:=0) (n:=N) (k:=m) hm
    rw [Nat.zero_add] at hle
    have hm0 : 0<m := by
      by_cases hh : m=0
      · subst m
        exact False.elim (not_close_far ((far_pred_true C a (f 0)).mp hfar) h0)
      · omega
    have hpre : ∀ n,n<m→closeSq C a (f n) := fun n hn=>
      (far_pred_false C a (f n)).mp (hbefore n (by omega) hn)
    have hs : closeSq S (f (m-1)) (f m) := by
      have hh:=hstep (m-1) (by omega)
      rwa [show m-1+1=m by omega] at hh
    have hc : closeSq (2*C*S) a (f m) := close_triangle (K:=C) (L:=S) (b:=f (m-1)) ha (hf (m-1) (by omega)) (hf m (by omega))
      (hpre (m-1) (by omega)) hs
    exact ⟨m,hm0,by omega,(far_pred_true C a (f m)).mp hfar,hc,hpre⟩

end HyperbolicBugma.FermiRadialCrossing

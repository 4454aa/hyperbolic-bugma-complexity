import CoefficientBound

/-! Exact monotonicity of the planar straight ray: the north-axis boost
centre develops a strictly increasing phi coefficient of its time-like
coordinate. This is enough to exclude revisit, without any real geometry. -/
namespace HyperbolicBugma.StraightGrowth
open HyperbolicBugma.Physical HyperbolicBugma.RoomSweep
open HyperbolicBugma.RoomTransport HyperbolicBugma.LocalGeometry
open HyperbolicBugma.Periodic

def northInvariant (v : Vec) : Prop :=
  0≤v.k.a ∧ 0≤v.k.b ∧ v.y.a≤0 ∧ v.y.b≤0 ∧ (0<v.k.a ∨ v.y.a<0) ∧ (0<v.k.a ∨ 0<v.k.b)

theorem north_initial_invariant (n : Nat) : northInvariant (initial n) := by
  induction n with
  | zero => simp [northInvariant,initial,Phi.one,Phi.zero]
  | succ n ih =>
    obtain ⟨ha,hb,hc,hd,he,hf⟩ := ih
    unfold northInvariant
    simp only [initial,Phi.mul,Phi.sub,phi]
    simp
    omega

theorem north_increase (n : Nat) : (initial n).k.b < (initial (n+1)).k.b := by
  obtain ⟨ha,hb,hc,hd,he,hf⟩ := north_initial_invariant n
  simp only [initial,Phi.mul,Phi.sub,phi]
  simp
  omega

theorem north_strict (a b : Nat) (h : a<b) : (initial a).k.b < (initial b).k.b := by
  induction b with
  | zero => omega
  | succ b ih =>
    by_cases hb : a=b
    · subst a
      exact north_increase b
    · have hh := ih (by omega)
      exact Int.lt_trans hh (north_increase b)

theorem north_centers_injective {a b : Nat} (h : initial a=initial b) : a=b := by
  have hf := congrArg (fun v : Vec => v.k.b) h
  change (initial a).k.b=(initial b).k.b at hf
  by_cases hlt : a<b
  · have H := north_strict a b hlt
    omega
  · by_cases hgt : b<a
    · have H := north_strict b a hgt
      omega
    · omega

end HyperbolicBugma.StraightGrowth

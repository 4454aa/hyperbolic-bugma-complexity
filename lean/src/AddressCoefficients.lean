import CoefficientBound

/-! A bit-length bound for exact frames directly from centre coordinates,
without requiring a word-distance lemma. The trace of a square in
Z[phi] is a positive definite integral quadratic form. -/
namespace HyperbolicBugma.AddressCoefficients
open HyperbolicBugma.Physical HyperbolicBugma.Periodic HyperbolicBugma.CoefficientBound

def sq (x : Phi) := x.mul x
def tr (x : Phi) : Int := 2*x.a+x.b

theorem intSq_nonneg (x : Int) : 0≤x*x := by
  by_cases h : 0≤x
  · exact Int.mul_nonneg h h
  · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)

theorem trace_square (x : Phi) : tr (sq x)=x.a*x.a+(x.a+x.b)*(x.a+x.b)+2*(x.b*x.b) := by
  simp [tr,sq,Phi.mul,Int.mul_add,Int.add_mul,Int.mul_comm]
  omega

theorem trace_sq_nonneg (x : Phi) : 0≤tr (sq x) := by
  rw [trace_square]
  have ha := intSq_nonneg x.a
  have hb := intSq_nonneg x.b
  have hc := intSq_nonneg (x.a+x.b)
  omega

theorem natAbs_le_sq (x : Int) : (x.natAbs:Int)≤x*x := by
  have H := Int.natAbs_of_nonneg (intSq_nonneg x)
  rw [Int.natAbs_mul] at H
  have hx : x.natAbs≤x.natAbs*x.natAbs := by
    by_cases h : x.natAbs=0
    · simp [h]
    · have hh := Nat.mul_le_mul_left x.natAbs (show 1≤x.natAbs by omega)
      simpa using hh
  omega

theorem pn_le_trace_square (x : Phi) : (pn x:Int)≤tr (sq x) := by
  rw [trace_square]
  have ha := natAbs_le_sq x.a
  have hb := natAbs_le_sq x.b
  have hc := intSq_nonneg (x.a+x.b)
  have hd := intSq_nonneg x.b
  unfold pn
  omega

theorem trace_le_norm (x : Phi) : tr x≤2*(pn x:Int) := by
  have ha : x.a≤(x.a.natAbs:Int) := Int.le_natAbs
  have hb : x.b≤(x.b.natAbs:Int) := Int.le_natAbs
  unfold tr pn
  omega

theorem tr_add (x y : Phi) : tr (x.add y)=tr x+tr y := by
  simp [tr,Phi.add]; omega

theorem tr_sub (x y : Phi) : tr (x.sub y)=tr x-tr y := by
  simp [tr,Phi.sub]; omega

theorem pmul_left_comm (x y z : Phi) : x.mul (y.mul z)=y.mul (x.mul z) := by
  rw [←pmul_assoc,pmul_comm x y,pmul_assoc]
theorem psub_mul (x y z : Phi) : (x.sub y).mul z=(x.mul z).sub (y.mul z) := by
  rw [pmul_comm,pmul_sub,pmul_comm z x,pmul_comm z y]
theorem pone_mul (x : Phi) : Phi.one.mul x=x := by
  apply phi_ext <;> simp [Phi.one,Phi.mul]
theorem pmul_one (x : Phi) : x.mul Phi.one=x := by
  rw [pmul_comm,pone_mul]

theorem sq_mul (x y : Phi) : sq (x.mul y)=(sq x).mul (sq y) := by
  unfold sq
  simp only [pmul_assoc,pmul_left_comm,pmul_comm]

theorem normSum_mul (x y a b : Phi) :
    ((sq x).add (sq y)).mul ((sq a).add (sq b)) =
      (sq ((x.mul a).add (y.mul b))).add (sq ((x.mul b).sub (y.mul a))) := by
  unfold sq
  simp only [pmul_add,padd_mul,pmul_sub,psub_mul]
  simp only [pmul_assoc,pmul_left_comm,pmul_comm]
  apply phi_ext <;> simp only [Phi.add,Phi.sub] <;> omega

theorem scalar_scale_identity (c r s p : Phi) :
    (sq c).mul ((r.mul s).sub (sq p)) = ((c.mul r).mul (c.mul s)).sub (sq (c.mul p)) := by
  unfold sq
  simp only [pmul_sub,pmul_assoc,pmul_left_comm,pmul_comm]

theorem normSum_sub (x y : Phi) : (x.add y).sub x=y := by
  apply phi_ext <;> simp [Phi.add,Phi.sub] <;> omega

theorem final_identity (a b c : Phi) :
    (((sq a).sub Phi.one).mul ((sq b).add c)).sub (sq (a.mul b)) =
      (c.mul ((sq a).sub Phi.one)).sub (sq b) := by
  unfold sq
  simp only [pmul_add,padd_mul,pmul_sub,psub_mul,pmul_one,pone_mul]
  simp only [pmul_assoc,pmul_left_comm,pmul_comm]
  apply phi_ext <;> simp only [Phi.add,Phi.sub] <;> omega

theorem gram_center (u : Vec) (hu : dot u u=Phi.one) :
    phi.mul ((sq u.x).add (sq u.y))=(sq u.k).sub Phi.one := by
  unfold dot at hu
  have ha := congrArg Phi.a hu
  have hb := congrArg Phi.b hu
  apply phi_ext <;> simp [sq,Phi.mul,Phi.add,Phi.sub,Phi.one,phi] at * <;> omega

theorem gram_tangent (v : Vec) (hv : dot v v=⟨0,-1⟩) :
    phi.mul ((sq v.x).add (sq v.y))=(sq v.k).add phi := by
  unfold dot at hv
  have ha := congrArg Phi.a hv
  have hb := congrArg Phi.b hv
  apply phi_ext <;> simp [sq,Phi.mul,Phi.add,Phi.sub,phi] at * <;> omega

theorem gram_cross (u v : Vec) (h : dot u v=Phi.zero) :
    phi.mul ((u.x.mul v.x).add (u.y.mul v.y))=u.k.mul v.k := by
  unfold dot at h
  have ha := congrArg Phi.a h
  have hb := congrArg Phi.b h
  apply phi_ext <;> simp [Phi.mul,Phi.add,Phi.sub,Phi.zero,phi] at * <;> omega

/-- Exact algebraic version of the tangent bound; both embeddings are
handled together by the integral trace. -/
theorem tangent_identity (u v : Vec) (hu : dot u u=Phi.one)
    (hv : dot v v=⟨0,-1⟩) (h : dot u v=Phi.zero) :
    sq (phi.mul ((u.x.mul v.y).sub (u.y.mul v.x))) =
    (phi.mul ((sq u.k).sub Phi.one)).sub (sq v.k) := by
  rw [sq_mul,← normSum_sub (sq ((u.x.mul v.x).add (u.y.mul v.y))) (sq ((u.x.mul v.y).sub (u.y.mul v.x))),←normSum_mul]
  rw [scalar_scale_identity,gram_center u hu,gram_tangent v hv,gram_cross u v h,final_identity]

/-- Uniform bound on the integer coefficient magnitude of a tangent's first
coordinate. Only the centre's first coordinate is used. -/
def K (p : Nat) := 4*(2*p*p)+4
def T (p : Nat) := 4*(2*p*p)+4
def tangentBudget (p : Nat) := K p+4*T (K p)

theorem tangent_k_bound (u v : Vec) (hu : dot u u=Phi.one)
    (hv : dot v v=⟨0,-1⟩) (h : dot u v=Phi.zero) :
    pn v.k≤K (pn u.k) := by
  have Hi := congrArg tr (tangent_identity u v hu hv h)
  have hn := trace_sq_nonneg (phi.mul ((u.x.mul v.y).sub (u.y.mul v.x)))
  have ht := pn_le_trace_square v.k
  have hh := trace_le_norm (phi.mul ((sq u.k).sub Phi.one))
  rw [tr_sub] at Hi
  have hq := pn_mul phi ((sq u.k).sub Phi.one)
  have hs := pn_sub (sq u.k) Phi.one
  have hsq := pn_mul u.k u.k
  change pn (sq u.k)≤2*pn u.k*pn u.k at hsq
  have hp : pn phi=1 := by decide
  have ho : pn Phi.one=1 := by decide
  rw [hp] at hq
  rw [ho] at hs
  unfold K
  omega

theorem tangents_scaled (v : Vec) (hv : dot v v=⟨0,-1⟩) :
    (sq (phi.mul v.x)).add (sq (phi.mul v.y))=phi.mul ((sq v.k).add phi) := by
  rw [sq_mul,sq_mul,←pmul_add]
  change (phi.mul phi).mul ((sq v.x).add (sq v.y))=_
  rw [pmul_assoc,gram_tangent v hv]

theorem pn_unscale_phi (x : Phi) : pn x≤2*pn (phi.mul x) := by
  have h := Int.natAbs_sub_le (x.a+x.b) x.b
  have he : x.a+x.b-x.b=x.a := by omega
  rw [he] at h
  unfold pn Phi.mul phi
  simp
  omega

theorem tangent_xy_bound (v : Vec) (hv : dot v v=⟨0,-1⟩) (q : Nat)
    (hk : pn v.k≤q) : pn v.x≤2*T q ∧ pn v.y≤2*T q := by
  have hi := congrArg tr (tangents_scaled v hv)
  rw [tr_add] at hi
  have hx := pn_le_trace_square (phi.mul v.x)
  have hy := pn_le_trace_square (phi.mul v.y)
  have hxn := trace_sq_nonneg (phi.mul v.x)
  have hyn := trace_sq_nonneg (phi.mul v.y)
  have ht := trace_le_norm (phi.mul ((sq v.k).add phi))
  have hm := pn_mul phi ((sq v.k).add phi)
  have ha := pn_add (sq v.k) phi
  have hb := pn_mul v.k v.k
  change pn (sq v.k)≤2*pn v.k*pn v.k at hb
  have hp : pn phi=1 := by decide
  rw [hp] at hm ha
  have hs : 2*pn v.k*pn v.k≤2*q*q := by
    exact Nat.mul_le_mul (Nat.mul_le_mul_left 2 hk) hk
  have hxx := pn_unscale_phi v.x
  have hyy := pn_unscale_phi v.y
  unfold T
  omega

theorem tangent_bound (u v : Vec) (hu : dot u u=Phi.one)
    (hv : dot v v=⟨0,-1⟩) (h : dot u v=Phi.zero) :
    vn v≤tangentBudget (pn u.k) := by
  have hk := tangent_k_bound u v hu hv h
  obtain ⟨hx,hy⟩ := tangent_xy_bound v hv (K (pn u.k)) hk
  unfold vn tangentBudget
  omega

/-- Any exact Gram frame with given centre has a quartic coefficient
magnitude bound, hence its bit length is linear in the centre's bit length. -/
theorem frame_from_center_bound (F : Frame) (hg : gramValid F=true) :
    fn F≤vn F.c0+2*tangentBudget (pn F.c0.k) := by
  obtain ⟨h0,h1,h2,h01,h02,h12⟩ := of_decide_eq_true hg
  have hv := tangent_bound F.c0 F.c1 h0 h1 h01
  have hw := tangent_bound F.c0 F.c2 h0 h2 h02
  unfold fn
  omega

end HyperbolicBugma.AddressCoefficients

import FermiFieldOrder

namespace HyperbolicBugma.FermiStrip
set_option maxRecDepth 10000
set_option maxHeartbeats 5000000
open HyperbolicBugma.Physical HyperbolicBugma.Periodic HyperbolicBugma.AddressCoefficients
open HyperbolicBugma.DistanceCoefficient HyperbolicBugma.ExactVoronoi HyperbolicBugma.QuadraticOrder
open HyperbolicBugma.FermiFieldOrder HyperbolicBugma.LorentzCone
open HyperbolicBugma.RoomTransport

theorem pmul_zero (x : Phi) : x.mul Phi.zero=Phi.zero := by
  apply phi_ext <;> simp [Phi.mul,Phi.zero]
theorem padd_zero (x : Phi) : x.add Phi.zero=x := by
  apply phi_ext <;> simp [Phi.add,Phi.zero]

def farSq (K : Int) (a b : Vec) : Prop :=
  Lt ((Z (K*K)).mul ((dot a a).mul (dot b b))) (sq (dot a b))

/-- Homogeneous points on either coordinate geodesic. The common
    denominator is retained in the same exact quadratic field. -/
structure LinePoint where
  c : Phi
  s : Phi
  d : Phi
  dpos : d.positive=true
  cpos : c.positive=true
  norm : (sq c).sub (phi.mul (sq s))=sq d

def lineDot (a b : LinePoint) : Phi :=
  (a.c.mul b.c).sub (phi.mul (a.s.mul b.s))

def lineVec (a : LinePoint) : Vec := ⟨a.c,a.s,Phi.zero⟩

theorem line_norm (a : LinePoint) : dot (lineVec a) (lineVec a)=sq a.d := by
  unfold dot lineVec
  simp only [pmul_zero,padd_zero]
  exact a.norm

theorem line_future (a : LinePoint) : Future (lineVec a) := by
  refine ⟨a.cpos,?_⟩
  rw [line_norm]
  exact positive_mul a.dpos a.dpos

theorem line_dot_vec (a b : LinePoint) : dot (lineVec a) (lineVec b)=lineDot a b := by
  unfold dot lineVec lineDot
  simp only [pmul_zero,padd_zero]

theorem line_dot_pos (a b : LinePoint) : (lineDot a b).positive=true := by
  rw [←line_dot_vec]
  exact future_product (line_future a) (line_future b)

theorem sq_le_pos_imp {a b : Phi} (ha : a.positive=true) (hb : b.positive=true)
    (h : Le (sq a) (sq b)) : Le a b := by
  unfold Le
  rcases positive_trichotomy (b.sub a) with he|hp|hn
  · exact Or.inl he
  · exact Or.inr hp
  · exfalso
    rw [neg_sub_swap] at hn
    have hl := lt_sq hn hb (Or.inr ha)
    have hneg:=nn_not_negative h
    unfold Lt at hl
    rw [neg_sub_swap] at hneg
    simp_all

theorem line_c_ge_d (a : LinePoint) : Le a.d a.c := by
  apply sq_le_pos_imp a.dpos a.cpos
  unfold Le
  rw [←a.norm]
  have he : (sq a.c).sub ((sq a.c).sub (phi.mul (sq a.s)))=phi.mul (sq a.s) := by
    apply phi_ext <;> simp [Phi.sub] <;> omega
  rw [he]
  exact nn_mul (Or.inr (by decide)) (nn_square _)

theorem line_dot_square (a b : LinePoint) :
    (sq (lineDot a b)).sub (sq (a.d.mul b.d))=
      phi.mul (sq ((a.c.mul b.s).sub (a.s.mul b.c))) := by
  rw [sq_mul,←a.norm,←b.norm]
  unfold lineDot sq
  simp only [pmul_sub,psub_mul,pmul_assoc,pmul_left_comm,pmul_comm]
  apply phi_ext <;> simp [Phi.sub] <;> omega

theorem line_dot_ge_den (a b : LinePoint) : Le (a.d.mul b.d) (lineDot a b) := by
  apply sq_le_pos_imp (positive_mul a.dpos b.dpos) (line_dot_pos a b)
  unfold Le
  rw [line_dot_square]
  exact nn_mul (Or.inr (by decide)) (nn_square _)

/-- Exact Fermi coordinate map.  In ordinary Minkowski coordinates it
    is (cosh r cosh t, cosh r sinh t, sinh r).  Here square-root
    factors are absorbed by the native `phi` Lorentz form. -/
def fermi (t r : LinePoint) : Vec :=
  ⟨t.c.mul r.c,t.s.mul r.c,t.d.mul r.s⟩

def denom (t r : LinePoint) : Phi := t.d.mul r.d

theorem fermi_dot (t r t' r' : LinePoint) :
    dot (fermi t r) (fermi t' r')=
      ((t.d.mul t'.d).mul (lineDot r r')).add
      ((r.c.mul r'.c).mul ((lineDot t t').sub (t.d.mul t'.d))) := by
  unfold fermi dot lineDot
  simp only [pmul_sub,psub_mul,pmul_add,padd_mul,pmul_assoc,pmul_comm,pmul_left_comm]
  apply phi_ext <;> simp [Phi.sub,Phi.add] <;> omega

theorem fermi_norm (t r : LinePoint) : dot (fermi t r) (fermi t r)=sq (denom t r) := by
  rw [fermi_dot]
  have ht : lineDot t t=sq t.d := t.norm
  have hr : lineDot r r=sq r.d := r.norm
  rw [ht,hr]
  unfold denom sq
  rw [show (t.d.mul t.d).sub (t.d.mul t.d)=Phi.zero by
    apply phi_ext <;> simp [Phi.sub,Phi.zero],pmul_zero,padd_zero]
  simp only [pmul_assoc,pmul_left_comm,pmul_comm]

theorem fermi_future (t r : LinePoint) : Future (fermi t r) := by
  refine ⟨positive_mul t.cpos r.cpos,?_⟩
  rw [fermi_norm]
  exact positive_mul (positive_mul t.dpos r.dpos) (positive_mul t.dpos r.dpos)

/-- The field metric for separated Fermi coordinates dominates the
    corresponding one-dimensional hyperbolic metric in either
    direction. No continuous embedding or separation axiom is used. -/
theorem fermi_horizontal_lower (t r t' r' : LinePoint) :
    Le ((r.d.mul r'.d).mul (lineDot t t')) (dot (fermi t r) (fermi t' r')) := by
  rw [fermi_dot]
  have h1 := le_mul_left (line_dot_ge_den r r') (Or.inr (positive_mul t.dpos t'.dpos))
  have h2 := le_mul (line_c_ge_d r) (line_c_ge_d r') (Or.inr r'.dpos) (Or.inr r.cpos)
  have h3 := le_mul_right h2 (line_dot_ge_den t t')
  have h:=le_add h1 h3
  have he : ((t.d.mul t'.d).mul (r.d.mul r'.d)).add
      ((r.d.mul r'.d).mul ((lineDot t t').sub (t.d.mul t'.d)))=
      (r.d.mul r'.d).mul (lineDot t t') := by
    rw [pmul_sub]
    simp only [pmul_assoc,pmul_comm,pmul_left_comm]
    apply phi_ext <;> simp [Phi.sub,Phi.add] <;> omega
  rwa [he] at h

theorem fermi_vertical_lower (t r t' r' : LinePoint) :
    Le ((t.d.mul t'.d).mul (lineDot r r')) (dot (fermi t r) (fermi t' r')) := by
  rw [fermi_dot]
  unfold Le
  rw [normSum_sub]
  exact nn_mul (Or.inr (positive_mul r.cpos r'.cpos)) (line_dot_ge_den t t')

/-- Large coordinate distance in either direction yields a large
    normalized Lorentz separation of the two Fermi points. -/
theorem fermi_far_horizontal {K : Int} (hK : 0<K) (t r t' r' : LinePoint)
    (hfar : Lt ((Z K).mul (t.d.mul t'.d)) (lineDot t t')) :
    farSq K (fermi t r) (fermi t' r') := by
  have h1:=lt_mul_left hfar (positive_mul r.dpos r'.dpos)
  have h2:=lt_trans_le h1 (fermi_horizontal_lower t r t' r')
  have he : (r.d.mul r'.d).mul ((Z K).mul (t.d.mul t'.d))=
      (Z K).mul ((denom t r).mul (denom t' r')) := by
    unfold denom
    simp only [pmul_assoc,pmul_left_comm,pmul_comm]
  rw [he] at h2
  have hpos:=positive_mul (integer_pos K hK)
    (positive_mul (positive_mul t.dpos r.dpos) (positive_mul t'.dpos r'.dpos))
  have hsq := lt_sq h2 hpos (Or.inr (future_product (fermi_future t r) (fermi_future t' r')))
  unfold farSq
  rw [fermi_norm,fermi_norm,sq_mul,sq_mul,z_sq] at *
  exact hsq

theorem fermi_far_vertical {K : Int} (hK : 0<K) (t r t' r' : LinePoint)
    (hfar : Lt ((Z K).mul (r.d.mul r'.d)) (lineDot r r')) :
    farSq K (fermi t r) (fermi t' r') := by
  have h1:=lt_mul_left hfar (positive_mul t.dpos t'.dpos)
  have h2:=lt_trans_le h1 (fermi_vertical_lower t r t' r')
  have he : (t.d.mul t'.d).mul ((Z K).mul (r.d.mul r'.d))=
      (Z K).mul ((denom t r).mul (denom t' r')) := by
    unfold denom
    simp only [pmul_assoc,pmul_left_comm,pmul_comm]
  rw [he] at h2
  have hpos:=positive_mul (integer_pos K hK)
    (positive_mul (positive_mul t.dpos r.dpos) (positive_mul t'.dpos r'.dpos))
  have hsq := lt_sq h2 hpos (Or.inr (future_product (fermi_future t r) (fermi_future t' r')))
  unfold farSq
  rw [fermi_norm,fermi_norm,sq_mul,sq_mul,z_sq] at *
  exact hsq

end HyperbolicBugma.FermiStrip

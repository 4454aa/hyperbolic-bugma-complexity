import FermiIncident
import FermiNearestRoute

namespace HyperbolicBugma.FermiShoulder
set_option maxRecDepth 10000
set_option maxHeartbeats 5000000
open HyperbolicBugma.Physical HyperbolicBugma.Periodic HyperbolicBugma.AddressCoefficients
open HyperbolicBugma.DistanceCoefficient HyperbolicBugma.ExactVoronoi HyperbolicBugma.QuadraticOrder
open HyperbolicBugma.FermiFieldOrder HyperbolicBugma.FermiStrip HyperbolicBugma.LorentzCone
open HyperbolicBugma.FermiTemplateWindow HyperbolicBugma.FermiIncident HyperbolicBugma.FermiNearestRoute

def d (a b : Int) := a*a+b*b
def c (a b : Int) := b*b-a*a
def s (a b : Int) := 2*a*b

def spin (p : Vec) (a b : Int) : Vec :=
  ⟨(Z (d a b)).mul p.k,
   ((Z (c a b)).mul p.x).sub ((Z (s a b)).mul p.y),
   ((Z (s a b)).mul p.x).add ((Z (c a b)).mul p.y)⟩

theorem spin_den_pos (a b : Int) (hb : 0<b) : 0<d a b := by
  unfold d
  have h1:=Int.mul_pos hb hb
  have h2:=intSq_nonneg a
  omega

theorem spin_unit_circle (a b : Int) :
    (c a b)*(c a b)+(s a b)*(s a b)=(d a b)*(d a b) := by
  unfold c s d
  simp only [Int.mul_add,Int.add_mul,Int.mul_sub,Int.sub_mul,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]
  have h : a*(a*(b*(b*4)))=4*(a*(a*(b*b))) := by ac_rfl
  rw [show (2:Int)*2=4 by decide,h]
  omega

theorem spin_spatial_dot (p : Vec) (a a' b : Int) :
    ((spin p a b).x.mul (spin p a' b).x).add ((spin p a b).y.mul (spin p a' b).y)=
      (Z (c a b*c a' b+s a b*s a' b)).mul ((sq p.x).add (sq p.y)) := by
  unfold spin sq
  dsimp only
  rw [←z_add,←z_mul,←z_mul]
  simp only [pmul_add,padd_mul,pmul_sub,psub_mul,pmul_assoc,pmul_comm,pmul_left_comm]
  apply phi_ext <;> simp [Phi.add,Phi.sub] <;> omega

theorem spin_norm (p : Vec) (a b : Int) :
    dot (spin p a b) (spin p a b)=(Z ((d a b)*(d a b))).mul (dot p p) := by
  unfold dot
  rw [spin_spatial_dot,spin_unit_circle]
  change (((Z (d a b)).mul p.k).mul ((Z (d a b)).mul p.k)).sub _ = _
  rw [←z_mul]
  simp only [pmul_sub,pmul_assoc,pmul_comm,pmul_left_comm]
  rfl

theorem spin_future (p : Vec) (hp : Future p) (a b : Int) (hb : 0<b) : Future (spin p a b) := by
  refine ⟨positive_mul (integer_pos _ (spin_den_pos a b hb)) hp.1,?_⟩
  rw [spin_norm]
  exact positive_mul (integer_pos _ (Int.mul_pos (spin_den_pos a b hb) (spin_den_pos a b hb))) hp.2

theorem spin_start (p : Vec) (b : Int) :
    spin p 0 b=Vec.scale (Z (b*b)) p := by
  unfold spin d c s
  simp only [Int.zero_mul,Int.zero_add,Int.sub_zero,Int.mul_zero]
  unfold Vec.scale
  apply vec_ext
  · rfl
  · rw [show (Z 0)=Phi.zero by rfl,pmul_comm Phi.zero,FermiStrip.pmul_zero]
    apply phi_ext <;> simp [Phi.sub,Phi.zero]
  · change ((Z 0).mul p.x).add ((Z (b*b)).mul p.y)=(Z (b*b)).mul p.y
    rw [show (Z 0)=Phi.zero by rfl,pmul_comm Phi.zero,FermiStrip.pmul_zero,nn_zero_add]

theorem spin_quarter (p : Vec) (b : Int) :
    (spin p b b).y=(Z (2*b*b)).mul p.x := by
  unfold spin c s
  dsimp only
  rw [Int.sub_self,show Z 0=Phi.zero by rfl,pmul_comm Phi.zero,FermiStrip.pmul_zero,nn_add_zero]

theorem spin_consecutive_gap (a b : Int) :
    d a b*d (a+1) b-(c a b*c (a+1) b+s a b*s (a+1) b)=2*b*b := by
  unfold d c s
  simp only [Int.mul_add,Int.add_mul,Int.mul_sub,Int.sub_mul,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm,Int.mul_one,Int.one_mul]
  rw [show (2:Int)*2=4 by decide]
  have h1 : a*(a*(b*(b*4)))=4*(a*(a*(b*b))) := by ac_rfl
  have h2 : a*(b*(b*4))=4*(a*(b*b)) := by ac_rfl
  have h3 : b*(b*2)=2*(b*b) := by ac_rfl
  simp only [h1,h2,h3]
  rw [show a*(4*(a*(b*b)))=4*(a*(a*(b*b))) by ac_rfl]
  omega

theorem spin_dot_consecutive (p : Vec) (a b : Int) :
    dot (spin p a b) (spin p (a+1) b) =
      ((Z (d a b*d (a+1) b)).mul (dot p p)).add
      ((Z (2*b*b)).mul (phi.mul ((sq p.x).add (sq p.y)))) := by
  unfold dot
  rw [spin_spatial_dot]
  have h := spin_consecutive_gap a b
  have he : c a b*c (a+1) b+s a b*s (a+1) b=d a b*d (a+1) b-2*b*b := by omega
  rw [he,←z_sub]
  change (((Z (d a b)).mul p.k).mul ((Z (d (a+1) b)).mul p.k)).sub _ = _
  rw [←z_mul]
  unfold sq
  simp only [pmul_sub,psub_mul,pmul_add,padd_mul,pmul_assoc,pmul_comm,pmul_left_comm]
  apply phi_ext <;> simp [Phi.add,Phi.sub] <;> omega

/-- When the angular integer mesh is fine enough relative to the
    homogeneous radius, consecutive shoulder samples are uniformly
    close, independent of the scale of their integer coordinates. -/
theorem spin_consecutive_close (p : Vec) (hp : Future p) (a b : Int) (hb : 0<b)
    (hB : Le ((Z 2).mul (phi.mul ((sq p.x).add (sq p.y))))
      ((Z (b*b)).mul (dot p p))) :
    closeSq 2 (spin p a b) (spin p (a+1) b) := by
  let W:=d a b*d (a+1) b
  have hW : 0<W := Int.mul_pos (spin_den_pos a b hb) (spin_den_pos (a+1) b hb)
  have hn : (dot p p).positive=true := hp.2
  have hb0 : 0≤b*b := intSq_nonneg b
  have hpow : (b*b)*(b*b)≤W := by
    unfold W
    have h1 : b*b≤d a b := by unfold d; have :=intSq_nonneg a; omega
    have h2 : b*b≤d (a+1) b := by unfold d; have :=intSq_nonneg (a+1); omega
    exact Int.le_trans (Int.mul_le_mul_of_nonneg_right h1 hb0)
      (Int.mul_le_mul_of_nonneg_left h2 (by have:=spin_den_pos a b hb; omega : 0≤d a b))
  have h1:=le_mul_left hB (integer_nn _ hb0)
  have he : (Z (b*b)).mul ((Z 2).mul (phi.mul ((sq p.x).add (sq p.y))))=
      (Z (2*b*b)).mul (phi.mul ((sq p.x).add (sq p.y))) := by
    rw [←pmul_assoc,z_mul]
    congr 2 <;> ac_rfl
  have h1' : Le ((Z (2*b*b)).mul (phi.mul ((sq p.x).add (sq p.y))))
       ((Z ((b*b)*(b*b))).mul (dot p p)) := by
    have hh : (Z ((b*b)*(b*b))).mul (dot p p)=(Z (b*b)).mul ((Z (b*b)).mul (dot p p)) := by rw [←pmul_assoc,z_mul]
    rw [←he,hh]
    exact h1
  have h2:=le_mul_right (le_z hpow) (Or.inr hn)
  have h3:=le_trans h1' h2
  have h4 := le_add_left (c:=(Z W).mul (dot p p)) h3
  rw [←spin_dot_consecutive] at h4
  have hEq : ((Z W).mul (dot p p)).add ((Z W).mul (dot p p))=
      (Z (2*W)).mul (dot p p) := by
    rw [←padd_mul,z_add]
    congr 2
    omega
  rw [hEq] at h4
  have hP:=positive_mul (integer_pos _ (by omega : 0<2*W)) hn
  have hs:=le_sq h4 (Or.inr (future_product (spin_future p hp a b hb) (spin_future p hp (a+1) b hb))) (Or.inr hP)
  unfold closeSq
  rw [spin_norm,spin_norm,sq_mul,z_sq] at *
  have he' : (Z (2*W*(2*W))).mul (sq (dot p p))=
      (Z (2*2)).mul (((Z (d a b*d a b)).mul (dot p p)).mul ((Z (d (a+1) b*d (a+1) b)).mul (dot p p))) := by
    unfold W sq
    rw [show Z (2*(d a b*d (a+1) b)*(2*(d a b*d (a+1) b)))=
        (Z (2*2)).mul ((Z (d a b*d a b)).mul (Z (d (a+1) b*d (a+1) b))) by
      rw [z_mul,z_mul]
      congr 1
      ac_rfl]
    simp only [pmul_assoc,pmul_comm,pmul_left_comm]
  rwa [he'] at hs

/-- On the south-east shoulder before reaching the horizontal axis,
    the normalized horizontal transverse component cannot decrease. -/
theorem shoulder_x_monotone (p : Vec) (a b : Int)
    (ha : 0≤a) (hab : a≤b) (hb : 0<b)
    (hx : p.x.positive=true) (hy : NN (pneg p.y))
    (hvy : NN (pneg (spin p a b).y)) :
    Le ((Z (d a b)).mul p.x) (spin p a b).x := by
  let X := p.x
  let Y := pneg p.y
  have hc0 : 0≤c a b := by unfold c; have h:=Int.mul_self_le_mul_self ha hab; omega
  have hs0 : 0≤s a b := Int.mul_nonneg (Int.mul_nonneg (by decide) ha) (by omega)
  have hxy : Le ((Z (s a b)).mul X) ((Z (c a b)).mul Y) := by
    unfold Le X Y
    have he : pneg (spin p a b).y=
        ((Z (c a b)).mul (Phi.zero.sub p.y)).sub ((Z (s a b)).mul p.x) := by
      unfold spin pneg
      dsimp only
      rw [pmul_sub,FermiStrip.pmul_zero]
      apply phi_ext <;> simp [Phi.sub,Phi.add,Phi.zero] <;> omega
    rwa [he] at hvy
  have hC : c a b≤b*b := by unfold c; have :=intSq_nonneg a; omega
  have h1 := le_trans hxy (le_mul_right (le_z hC) hy)
  have he1 : (Z (s a b)).mul X=(Z b).mul ((Z (2*a)).mul X) := by
    unfold s
    rw [←pmul_assoc,z_mul,Int.mul_comm b]
  have he2 : (Z (b*b)).mul Y=(Z b).mul ((Z b).mul Y) := by rw [←pmul_assoc,z_mul]
  rw [he1,he2] at h1
  have h2:=le_cancel_left h1 (integer_pos b hb)
  have h3:=le_trans (le_mul_right (le_z (show a≤2*a by omega)) (Or.inr hx)) h2
  have h4:=le_mul_left h3 (integer_nn (2*a) (by omega))
  have he : (spin p a b).x.sub ((Z (d a b)).mul p.x)=
      ((Z (2*a)).mul ((Z b).mul Y)).sub ((Z (2*a)).mul ((Z a).mul X)) := by
    unfold spin d c s X Y pneg
    dsimp only
    apply phi_ext <;> simp [Phi.sub,Z,Phi.mul,Phi.zero,Int.mul_add,Int.add_mul,Int.mul_sub,Int.sub_mul,
      Int.mul_neg,Int.neg_mul,Int.neg_neg,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm] <;>
      simp only [show a*(a*(p.x.a*2))=2*(a*(a*p.x.a)) by ac_rfl,
        show a*(a*(p.x.b*2))=2*(a*(a*p.x.b)) by ac_rfl] <;> omega
  unfold Le at *
  rwa [he]

/-- The exact shoulder spin retains the old large transverse margin
    against the whole vertical geodesic, at all samples before the
    axis crossing. -/
theorem shoulder_vertical_far (p v : Vec) (hp : Future p) (hv : Future v)
    (a b : Int) (ha : 0≤a) (hab : a≤b) (hb : 0<b)
    (hx : p.x.positive=true) (hy : NN (pneg p.y)) (hvy : NN (pneg (spin p a b).y))
    (hvert : v.x=Phi.zero) {B : Int}
    (htrans : Lt ((Z (B*B)).mul (dot p p)) (phi.mul (sq p.x))) :
    farSq B (spin p a b) v := by
  have hmon:=shoulder_x_monotone p a b ha hab hb hx hy hvy
  have hd := integer_pos _ (spin_den_pos a b hb)
  have hpos := positive_mul hd hx
  have hpos' := lt_pos hpos hmon
  have hs:=le_sq hmon (Or.inr hpos) (Or.inr hpos')
  have hs':=le_mul_left hs (Or.inr (by decide : phi.positive=true))
  rw [sq_mul,z_sq] at hs'
  have hmul:=lt_mul_left htrans (positive_mul hd hd)
  rw [z_mul] at hmul
  simp only [pmul_assoc,pmul_comm,pmul_left_comm] at hmul hs'
  apply transverse_far (spin_future p hp a b hb) hv hvert
  rw [spin_norm]
  exact lt_trans_le (by simpa only [pmul_assoc,pmul_comm,pmul_left_comm] using hmul) hs'

end HyperbolicBugma.FermiShoulder

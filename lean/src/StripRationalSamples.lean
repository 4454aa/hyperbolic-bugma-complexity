import RationalHyperboloid

namespace HyperbolicBugma.StripRationalSamples
open HyperbolicBugma.Physical HyperbolicBugma.IdealDirections
open HyperbolicBugma.RationalHyperboloid HyperbolicBugma.BoxSeparation

/-- Uniform exact subdivision of rational straight chart segments.
    Every endpoint has the same positive denominator, so the interpolants
    remain in the quadratic-field homogeneous model already checked. -/
structure Segment where
  x0 : Int
  x1 : Int
  y0 : Int
  y1 : Int
  d : Int
  y0pos : 0<y0
  y1pos : 0<y1
  dpos : 0<d

def lin (a b n j : Int) : Int := (n-j)*a+j*b

theorem lin_lower {a b n j : Int} (ha : 1≤a) (hb : 1≤b)
    (hj : 0≤j) (hj' : j≤n) : n≤lin a b n j := by
  have h1 := Int.mul_le_mul_of_nonneg_left ha (show 0≤n-j by omega)
  have h2 := Int.mul_le_mul_of_nonneg_left hb hj
  simp only [Int.mul_one] at h1 h2
  unfold lin
  omega

theorem lin_delta (a b n j : Int) : lin a b n (j+1)-lin a b n j=b-a := by
  simp [lin,Int.sub_mul,Int.add_mul]
  omega

def sample (s : Segment) (n j : Int) (hn : 0<n) (hj : 0≤j) (hj' : j≤n) :
    RationalPoint :=
  ⟨lin s.x0 s.x1 n j,lin s.y0 s.y1 n j,n*s.d,
    by have h0:=s.y0pos; have h1:=s.y1pos; have h:=lin_lower (show 1≤s.y0 by omega) (show 1≤s.y1 by omega) hj hj'; omega,
    Int.mul_pos hn s.dpos⟩

def sampleCount (s : Segment) : Int :=
  (s.x1-s.x0).natAbs + ((s.y1-s.y0).natAbs:Int)+1

theorem count_pos (s : Segment) : 0<sampleCount s := by unfold sampleCount; omega

theorem diff_bound (x y : Int) {n : Int} (hn : (x.natAbs:Int)+(y.natAbs:Int)≤n) :
    x*x+y*y≤n*n := by
  have hx : 0≤(x.natAbs:Int) := by omega
  have hy : 0≤(y.natAbs:Int) := by omega
  have hx2 := Int.natAbs_of_nonneg (square_nonneg x)
  have hy2 := Int.natAbs_of_nonneg (square_nonneg y)
  rw [Int.natAbs_mul,Int.natCast_mul] at hx2 hy2
  have h1 := Int.mul_self_le_mul_self (show 0≤(x.natAbs:Int)+(y.natAbs:Int) by omega) hn
  have hm := Int.mul_nonneg hx hy
  rw [Int.add_mul,Int.mul_add,Int.mul_add,hx2,hy2] at h1
  rw [Int.mul_comm (y.natAbs:Int) (x.natAbs:Int)] at h1
  omega

theorem sample_delta_sq (s : Segment) {n j : Int} (hn : 0<n) (hj : 0≤j) (hj' : j+1≤n)
    (hcount : sampleCount s≤n) :
    let p:=sample s n j hn hj (by omega)
    let q:=sample s n (j+1) hn (by omega) hj'
    (p.x-q.x)*(p.x-q.x)+(p.y-q.y)*(p.y-q.y)≤p.y*q.y := by
  dsimp only [sample]
  have hx := lin_delta s.x0 s.x1 n j
  have hy := lin_delta s.y0 s.y1 n j
  have hx' : lin s.x0 s.x1 n j-lin s.x0 s.x1 n (j+1)=-(s.x1-s.x0) := by omega
  have hy' : lin s.y0 s.y1 n j-lin s.y0 s.y1 n (j+1)=-(s.y1-s.y0) := by omega
  rw [hx',hy',Int.neg_mul,Int.mul_neg,Int.neg_neg,Int.neg_mul,Int.mul_neg,Int.neg_neg]
  have hc : ((s.x1-s.x0).natAbs:Int)+((s.y1-s.y0).natAbs:Int)≤n := by
    unfold sampleCount at hcount
    omega
  have hdiff := diff_bound (s.x1-s.x0) (s.y1-s.y0) hc
  have hy0 := s.y0pos
  have hy1 := s.y1pos
  have h1 := lin_lower (show 1≤s.y0 by omega) (show 1≤s.y1 by omega) hj (show j≤n by omega)
  have h2 := lin_lower (show 1≤s.y0 by omega) (show 1≤s.y1 by omega) (show 0≤j+1 by omega) hj'
  have he1 := Int.mul_le_mul_of_nonneg_right h1 (show 0≤n by omega)
  have he2 := Int.mul_le_mul_of_nonneg_left h2 (show 0≤lin s.y0 s.y1 n j by omega)
  exact Int.le_trans hdiff (Int.le_trans he1 he2)

theorem equal_den_bound {p q : RationalPoint} (hd : p.d=q.d)
    (h : (p.x-q.x)*(p.x-q.x)+(p.y-q.y)*(p.y-q.y)≤p.y*q.y) :
    2*hnum p q≤3*hden p q := by
  have hd2:=square_nonneg p.d
  have hm:=Int.mul_le_mul_of_nonneg_right h hd2
  have h1 : p.x*q.d-q.x*p.d=(p.x-q.x)*p.d := by rw [← hd,Int.sub_mul]
  have h2 : p.y*q.d-q.y*p.d=(p.y-q.y)*p.d := by rw [← hd,Int.sub_mul]
  unfold hnum hden
  rw [h1,h2,←hd]
  rw [show ((p.x-q.x)*p.d)*((p.x-q.x)*p.d)=((p.x-q.x)*(p.x-q.x))*(p.d*p.d) by ac_rfl]
  rw [show ((p.y-q.y)*p.d)*((p.y-q.y)*p.d)=((p.y-q.y)*(p.y-q.y))*(p.d*p.d) by ac_rfl]
  rw [Int.add_mul] at hm
  have h3 : 2*p.y*q.y*p.d*p.d=2*((p.y*q.y)*(p.d*p.d)) := by ac_rfl
  rw [h3]
  omega

theorem positive_phi_margin {a b : Int} (hb : 0<b) (h : 2*a≤3*b) :
    (⟨-2*a,2*b⟩ : Phi).positive=true := by
  change (if 0≤ 2*(-2*a)+2*b then if 0≤2*b then decide (0<2*(-2*a)+2*b∨0<2*b)
    else decide (5*(2*b)*(2*b)<(2*(-2*a)+2*b)*(2*(-2*a)+2*b))
    else if 0<2*b then decide ((2*(-2*a)+2*b)*(2*(-2*a)+2*b)<5*(2*b)*(2*b)) else false)=true
  by_cases ha : 0≤2*(-2*a)+2*b
  · simp [ha,show 0≤2*b by omega,show 0<2*b by omega]
  · simp only [ha,if_false,show 0<2*b by omega,if_true,decide_eq_true_eq]
    have hle : -(2*(-2*a)+2*b)≤4*b := by omega
    have hsq := Int.mul_self_le_mul_self (show 0≤-(2*(-2*a)+2*b) by omega) hle
    rw [Int.neg_mul,Int.mul_neg,Int.neg_neg] at hsq
    have h4 : (4*b)*(4*b)=16*(b*b) := by rw [show (16:Int)=4*4 by decide]; ac_rfl
    have h5 : 5*(2*b)*(2*b)=20*(b*b) := by rw [show (20:Int)=5*2*2 by decide]; ac_rfl
    rw [h4] at hsq
    rw [h5]
    have hb2 := Int.mul_pos hb hb
    omega

/-- If a straight-chart sample pair is this close, the actual exact
    Lorentz comparison is strictly below cosh(t)=phi. -/
theorem close_lift {p q : RationalPoint} (h : 2*hnum p q≤3*hden p q) :
    (((Quad.ofPhi phi).mul (qi (weight p*weight q))).sub (qdot (lift p) (lift q))).sign=1 := by
  rw [lifted_dot,weight_product]
  have he : ((Quad.ofPhi phi).mul (qi (2*hden p q))).sub (qi (2*hnum p q)) =
      Quad.ofPhi (⟨-2*hnum p q,2*hden p q⟩ : Phi) := by
    simp [qi,Quad.ofPhi,Quad.mul,Quad.sub,Phi.mul,Phi.add,Phi.sub,Phi.zero,phi]
    omega
  rw [he]
  have hp := positive_phi_margin (hden_pos p q) h
  have hne : (⟨-2*hnum p q,2*hden p q⟩ : Phi) ≠ Phi.zero := by
    intro he
    have hh := congrArg Phi.b he
    simp [Phi.zero] at hh
    have hd:=hden_pos p q
    omega
  have hb : hden p q ≠ 0 := by have hh:=hden_pos p q; omega
  have hb2 : 2*hden p q≠0 := by omega
  simp [Quad.sign,Quad.ofPhi,signPhi,Phi.zero,hne,hp,hb,hb2]

theorem straight_sample_step (s : Segment) {n j : Int} (hn : 0<n) (hj : 0≤j) (hj' : j+1≤n)
    (hc : sampleCount s≤n) :
    let p:=sample s n j hn hj (by omega)
    let q:=sample s n (j+1) hn (by omega) hj'
    (((Quad.ofPhi phi).mul (qi (weight p*weight q))).sub (qdot (lift p) (lift q))).sign=1 := by
  dsimp only
  apply close_lift
  apply equal_den_bound (by rfl)
  exact sample_delta_sq s hn hj hj' hc

/-- Sample count after scaling/translation is not multiplied by the
    strip width.  Both endpoints have common positive affine parameters. -/
def placeSegment (s : Segment) (i M Q : Int) (hQ : 0<Q) : Segment :=
  ⟨i*M*s.d+Q*s.x0,i*M*s.d+Q*s.x1,Q*s.y0,Q*s.y1,s.d,
    Int.mul_pos hQ s.y0pos,Int.mul_pos hQ s.y1pos,s.dpos⟩

theorem placement_width_independent (s : Segment) (i M Q j : Int) (hQ : 0<Q) :
    sampleCount (placeSegment s i M Q hQ)=sampleCount (placeSegment s j M Q hQ) := by
  unfold sampleCount placeSegment
  dsimp only
  have h1 : i*M*s.d+Q*s.x1-(i*M*s.d+Q*s.x0)=Q*s.x1-Q*s.x0 := by omega
  have h2 : j*M*s.d+Q*s.x1-(j*M*s.d+Q*s.x0)=Q*s.x1-Q*s.x0 := by omega
  rw [h1,h2]

end HyperbolicBugma.StripRationalSamples

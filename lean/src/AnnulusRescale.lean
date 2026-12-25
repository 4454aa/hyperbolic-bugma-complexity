import AnnulusCanonicalStep
import FieldMetric
import SampleTransfer

namespace HyperbolicBugma.AnnulusRescale
open HyperbolicBugma.RationalDisk HyperbolicBugma.RationalHyperboloid
open HyperbolicBugma.AnnulusCanonicalStep HyperbolicBugma.AnnulusAngle
open HyperbolicBugma.CyclicChord HyperbolicBugma.QuarterChord
open HyperbolicBugma.Physical HyperbolicBugma.Periodic HyperbolicBugma.AddressCoefficients
open HyperbolicBugma.DistanceCoefficient HyperbolicBugma.QuadraticOrder HyperbolicBugma.ExactVoronoi
open HyperbolicBugma.PhiInequalities HyperbolicBugma.FieldSampleApprox HyperbolicBugma.SampleMargins
open HyperbolicBugma.FieldMetric HyperbolicBugma.LorentzCone

def CircleScaled (c : Int) (p r : CirclePoint) : Prop :=
  r.x=c*p.x ∧ r.y=c*p.y ∧ r.d=c*p.d

def DiskScaled (c : Int) (p r : DiskPoint) : Prop :=
  r.x=c*p.x ∧ r.y=c*p.y ∧ r.d=c*p.d

def ChartScaled (c : Int) (p r : RationalPoint) : Prop :=
  r.x=c*p.x ∧ r.y=c*p.y ∧ r.d=c*p.d

theorem firstQuadrant_scaled (a b c : Int) (hb : 0<b) (hc : 0<c) :
    CircleScaled (c*c) (firstQuadrant a b hb) (firstQuadrant (c*a) (c*b) (Int.mul_pos hc hb)) := by
  unfold CircleScaled firstQuadrant
  dsimp only
  constructor
  · rw [Int.mul_sub]
    congr 1 <;> ac_rfl
  · constructor
    · ac_rfl
    · rw [Int.mul_add]
      congr 1 <;> ac_rfl

theorem rotate_scaled {c : Int} {p r : CirclePoint} (h : CircleScaled c p r) (j : Nat) :
    CircleScaled c (rotate j p) (rotate j r) := by
  induction j with
  | zero=>exact h
  | succ j ih=>
    obtain ⟨hx,hy,hd⟩:=ih
    unfold CircleScaled
    change -(rotate j r).y=c*(-(rotate j p).y) ∧ (rotate j r).x=c*(rotate j p).x ∧
      (rotate j r).d=c*(rotate j p).d
    rw [hx,hy,hd,Int.mul_neg]
    simp

theorem angle_scaled (a b c : Int) (hb : 0<b) (hc : 0<c) :
    CircleScaled (c*c) (angle a b hb) (angle (c*a) (c*b) (Int.mul_pos hc hb)) := by
  have he := Int.ediv_add_emod a b
  obtain ⟨hr,hr'⟩:=rem_bounds a b hb
  have heq := (Int.ediv_emod_unique (a:=c*a) (b:=c*b) (r:=c*(a%b)) (q:=a/b)
    (Int.mul_pos hc hb)).mpr ⟨by
      rw [Int.mul_assoc,←Int.mul_add]
      congr 1; omega,
      Int.mul_nonneg (by omega) (by simpa [qrem] using hr),
      Int.mul_lt_mul_of_pos_left (by simpa [qrem] using hr') hc⟩
  have hq : qindex (c*a) (c*b)=qindex a b := by unfold qindex; rw [heq.1]
  have hr'' : qrem (c*a) (c*b)=c*qrem a b := heq.2
  unfold angle
  rw [hq,hr'']
  exact rotate_scaled (firstQuadrant_scaled _ _ c hb hc) _

theorem angle_period (a b k : Int) (hb : 0<b) :
    angle (a+4*b*k) b hb=angle a b hb := by
  have he:=Int.ediv_add_emod a b
  obtain ⟨hr,hr'⟩:=rem_bounds a b hb
  have heq := (Int.ediv_emod_unique (a:=a+4*b*k) (b:=b) (r:=a%b) (q:=a/b+4*k) hb).mpr
    ⟨by rw [Int.mul_add,show b*(4*k)=4*b*k by ac_rfl]; omega,
      by simpa [qrem] using hr,by simpa [qrem] using hr'⟩
  have hq : qindex (a+4*b*k) b=qindex a b := by
    unfold qindex
    rw [heq.1,Int.add_emod]
    have h : (4*k)%4=0 := by simp
    rw [h,Int.add_zero,Int.emod_emod]
  have hr'' : qrem (a+4*b*k) b=qrem a b := heq.2
  unfold angle
  rw [hq,hr'']

theorem radial_scaled {c : Int} {p r : CirclePoint} (h : CircleScaled c p r) (R : Int) (hR : 1≤R) :
    DiskScaled c (radial p R hR) (radial r R hR) := by
  obtain ⟨hx,hy,hd⟩:=h
  unfold DiskScaled radial
  dsimp only
  rw [hx,hy,hd]
  constructor
  · ac_rfl
  · constructor <;> ac_rfl

theorem cayley_scaled {c : Int} {p r : DiskPoint} (h : DiskScaled c p r) :
    ChartScaled (c*c) (cayley p) (cayley r) := by
  obtain ⟨hx,hy,hd⟩:=h
  unfold ChartScaled cayley gap cayleyD
  dsimp only
  rw [hx,hy,hd]
  constructor
  · ac_rfl
  · constructor
    · simp only [Int.mul_sub,Int.mul_assoc,Int.mul_left_comm,Int.mul_comm]
    · rw [←Int.mul_sub,Int.mul_add]
      congr 1 <;> ac_rfl

theorem pointAt_scaled (a b R c : Int) (hb : 0<b) (hR : 1≤R) (hc : 0<c) :
    ChartScaled ((c*c)*(c*c)) (pointAt a b R hb hR)
      (pointAt (c*a) (c*b) R (Int.mul_pos hc hb) hR) :=
  cayley_scaled (radial_scaled (angle_scaled a b c hb hc) R hR)

theorem pointAt_period (a b R k : Int) (hb : 0<b) (hR : 1≤R) :
    pointAt (a+4*b*k) b R hb hR=pointAt a b R hb hR := by
  unfold pointAt diskAt
  rw [angle_period a b k hb]

theorem hden_scaled_right {c : Int} {p r s : RationalPoint} (h : ChartScaled c r s) :
    hden p s=(c*c)*hden p r := by
  obtain ⟨hx,hy,hd⟩:=h
  unfold hden
  rw [hy,hd]
  ac_rfl

theorem hnum_scaled_right {c : Int} {p r s : RationalPoint} (h : ChartScaled c r s) :
    hnum p s=(c*c)*hnum p r := by
  obtain ⟨hx,hy,hd⟩:=h
  unfold hnum
  rw [hx,hy,hd]
  have h1 : p.x*(c*r.d)-(c*r.x)*p.d=c*(p.x*r.d-r.x*p.d) := by rw [Int.mul_sub]; congr 1 <;> ac_rfl
  have h2 : p.y*(c*r.d)-(c*r.y)*p.d=c*(p.y*r.d-r.y*p.d) := by rw [Int.mul_sub]; congr 1 <;> ac_rfl
  rw [h1,h2]
  simp only [Int.mul_add]
  congr 1
  · congr 1 <;> ac_rfl
  · ac_rfl

theorem chart_far_rescale_right {c B : Int} {p r s : RationalPoint} (hc : 0<c)
    (h : ChartScaled c r s) :
    B*hden p s<hnum p s ↔ B*hden p r<hnum p r := by
  rw [hden_scaled_right h,hnum_scaled_right h,
    show B*(c*c*hden p r)=c*c*(B*hden p r) by ac_rfl]
  constructor
  · exact fun he=>Int.lt_of_mul_lt_mul_left he (by have :=Int.mul_pos hc hc; omega)
  · exact fun he=>Int.mul_lt_mul_of_pos_left he (Int.mul_pos hc hc)

theorem chart_close_rescale_right {c : Int} {p r s : RationalPoint} (hc : 0<c)
    (h : ChartScaled c r s) : ChartClose p s ↔ ChartClose p r := by
  unfold ChartClose
  rw [hden_scaled_right h,hnum_scaled_right h,
    show 2*(c*c*hnum p r)=c*c*(2*hnum p r) by ac_rfl,
    show 4*(c*c*hden p r)=c*c*(4*hden p r) by ac_rfl]
  constructor
  · exact fun he=>Int.le_of_mul_le_mul_left he (Int.mul_pos hc hc)
  · exact fun he=>Int.mul_le_mul_of_nonneg_left he (by have :=Int.mul_pos hc hc; omega)

theorem fieldSample_scaled {c : Int} {p r : RationalPoint} (h : ChartScaled c p r) (n q : Int) :
    fieldSample r n q=Vec.scale (Z (c*c)) (fieldSample p n q) := by
  obtain ⟨hx,hy,hd⟩:=h
  have ht : time r=(c*c)*time p := by
    unfold time
    rw [hx,hy,hd,Int.mul_add,Int.mul_add]
    rw [show c*p.x*(c*p.x)=c*c*(p.x*p.x) by ac_rfl,
      show c*p.y*(c*p.y)=c*c*(p.y*p.y) by ac_rfl,
      show c*p.d*(c*p.d)=c*c*(p.d*p.d) by ac_rfl]
  have h1' : h1 r=(c*c)*h1 p := by unfold h1; rw [hx,hd]; ac_rfl
  have h2' : h2 r=(c*c)*h2 p := by
    unfold h2
    rw [hx,hy,hd,Int.mul_sub,Int.mul_add]
    congr 1
    · congr 1 <;> ac_rfl
    · ac_rfl
  unfold fieldSample
  rw [ht,h1',h2']
  apply vec_ext <;> apply phi_ext <;> simp [Vec.scale,Z,Phi.mul,Int.mul_comm,Int.mul_assoc,Int.mul_left_comm]

end HyperbolicBugma.AnnulusRescale

import AnnulusArithmetic
import TailData

namespace HyperbolicBugma.BoxSeparation
open HyperbolicBugma.Physical HyperbolicBugma.TailData

/-- Upper half-plane coordinates with a common denominator cleared.
    The quotient of these two integer expressions is exactly cosh(d). -/
structure Point where
  x : Int
  y : Int
  positive : 0<y

def denominator (p q : Point) : Int := 2*p.y*q.y
def numerator (p q : Point) : Int :=
  denominator p q+(p.x-q.x)*(p.x-q.x)+(p.y-q.y)*(p.y-q.y)

def FarAbove (B : Int) (p q : Point) : Prop :=
  B*denominator p q<numerator p q

theorem den_pos (p q : Point) : 0<denominator p q := by
  unfold denominator
  exact Int.mul_pos (Int.mul_pos (by decide) p.positive) q.positive

theorem square_nonneg (a : Int) : 0≤a*a := by
  by_cases h : 0≤a
  · exact Int.mul_nonneg h h
  · have hh := Int.mul_nonneg (show 0≤-a by omega) (show 0≤-a by omega)
    simpa only [Int.neg_mul,Int.mul_neg,Int.neg_neg] using hh

theorem square_mono {a b : Int} (ha : 0≤a) (hab : a≤b) : a*a≤b*b := by
  have h1 := Int.mul_le_mul_of_nonneg_right hab ha
  have h2 := Int.mul_le_mul_of_nonneg_left hab (show 0≤b by omega)
  exact Int.le_trans h1 h2

theorem far_symm {B : Int} {p q : Point} (h : FarAbove B p q) : FarAbove B q p := by
  unfold FarAbove denominator numerator at *
  have hx : (q.x-p.x)*(q.x-p.x)=(p.x-q.x)*(p.x-q.x) := by
    rw [show q.x-p.x=-(p.x-q.x) by omega,Int.neg_mul,Int.mul_neg,Int.neg_neg]
  have hy : (q.y-p.y)*(q.y-p.y)=(p.y-q.y)*(p.y-q.y) := by
    rw [show q.y-p.y=-(p.y-q.y) by omega,Int.neg_mul,Int.mul_neg,Int.neg_neg]
  have hd : 2*q.y*p.y=2*p.y*q.y := by ac_rfl
  unfold denominator at *
  rw [hd,hx,hy]
  exact h

/-- Exact polynomial identity for the distance lower bound imposed by
    an upper-half-plane height ratio. -/
theorem height_identity (K u v : Int) :
    K*((v-u)*(v-u)) - ((K-1)*(K-1))*(u*v) =
      (v-K*u)*(K*v-u) := by
  simp only [Int.mul_sub,Int.sub_mul,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm,Int.one_mul,Int.mul_one]
  omega

theorem height_far {B K : Int} {p q : Point}
    (hB : 1≤B) (hK : 4*B≤K) (hy : K*p.y≤q.y) :
    FarAbove B p q := by
  have hKp : 0<K := by omega
  have hp : 0≤p.y := Int.le_of_lt p.positive
  have hq : 0≤q.y := Int.le_of_lt q.positive
  have h1 : 0≤q.y-K*p.y := by omega
  have h2 : 0≤K*q.y-p.y := by
    have ha := Int.mul_le_mul_of_nonneg_right (show 1≤K by omega) hp
    have hb := Int.mul_le_mul_of_nonneg_right (show 1≤K by omega) hq
    simp only [Int.one_mul] at ha hb
    omega
  have hid := height_identity K p.y q.y
  have hprod := Int.mul_nonneg h1 h2
  have hl : 0≤K*(K-2-2*B) := Int.mul_nonneg (by omega) (by omega)
  have hsq : 2*B*K≤(K-1)*(K-1) := by
    simp only [Int.mul_sub,Int.sub_mul,Int.one_mul,Int.mul_one,Int.mul_assoc,
      Int.mul_comm,Int.mul_left_comm] at hl ⊢
    omega
  have hm := Int.mul_le_mul_of_nonneg_right hsq (Int.mul_nonneg hp hq)
  have hmul : K*((2*B*p.y)*q.y)≤K*((q.y-p.y)*(q.y-p.y)) := by
    have he : (2*B*K)*(p.y*q.y)=K*((2*B*p.y)*q.y) := by ac_rfl
    rw [he] at hm
    omega
  have hmul' : ((2*B*p.y)*q.y)*K≤((q.y-p.y)*(q.y-p.y))*K := by
    simpa only [Int.mul_comm K] using hmul
  have hdist := Int.le_of_mul_le_mul_right hmul' hKp
  have hd := den_pos p q
  have hx := square_nonneg (p.x-q.x)
  have hsq' : (q.y-p.y)*(q.y-p.y)=(p.y-q.y)*(p.y-q.y) := by
    rw [show q.y-p.y=-(p.y-q.y) by omega,Int.neg_mul,Int.mul_neg,Int.neg_neg]
  have he : 2*B*p.y*q.y=B*denominator p q := by unfold denominator; ac_rfl
  rw [he,hsq'] at hdist
  unfold FarAbove numerator
  omega

theorem horizontal_far {B K H : Int} {p q : Point}
    (hB : 1≤B) (hK : 2*B≤K) (hp : p.y≤H) (hq : q.y≤H)
    (hx : K*H≤q.x-p.x) : FarAbove B p q := by
  have hH : 0≤H := by have h:=p.positive; omega
  have hK0 : 0≤K := by omega
  have hK1 : 1≤K := by omega
  have h1 := square_mono (Int.mul_nonneg hK0 hH) hx
  have h2 : p.y*q.y≤H*H := by
    have hm := Int.mul_le_mul_of_nonneg_right hp (Int.le_of_lt q.positive)
    have hn := Int.mul_le_mul_of_nonneg_left hq hH
    exact Int.le_trans hm hn
  have h3 : 2*B≤K*K := by
    have hh := Int.mul_le_mul_of_nonneg_right hK1 hK0
    simp at hh
    omega
  have h4 := Int.mul_le_mul_of_nonneg_right h3 (Int.mul_nonneg hH hH)
  have h5 := Int.mul_le_mul_of_nonneg_left h2 (show 0≤2*B by omega)
  have he : K*K*(H*H)=(K*H)*(K*H) := by ac_rfl
  rw [he] at h4
  have hf : 2*B*(p.y*q.y)=B*denominator p q := by unfold denominator; ac_rfl
  rw [hf] at h5
  have hs : (q.x-p.x)*(q.x-p.x)=(p.x-q.x)*(p.x-q.x) := by
    rw [show q.x-p.x=-(p.x-q.x) by omega,Int.neg_mul,Int.mul_neg,Int.neg_neg]
  rw [hs] at h1
  have hy:=square_nonneg (p.y-q.y)
  have hden:=den_pos p q
  unfold FarAbove numerator
  omega

/-- Boxes and horizontal/vertical unit-grid wire segments. Their integer
    endpoint sets detect exactly which closed coordinate intervals meet. -/
inductive Item where
  | box (i j : Nat)
  | horizontal (i j : Nat)
  | vertical (i j : Nat)
  deriving DecidableEq, Repr

def colLo : Item→Nat
  | .box i _|.horizontal i _|.vertical i _=>i
def colHi : Item→Nat
  | .box i _|.vertical i _=>i
  | .horizontal i _=>i+1
def rowLo : Item→Nat
  | .box _ j|.horizontal _ j|.vertical _ j=>j
def rowHi : Item→Nat
  | .box _ j|.horizontal _ j=>j
  | .vertical _ j=>j+1

def endpoints : Item→List (Nat×Nat)
  | .box i j=>[(i,j)]
  | .horizontal i j=>[(i,j),(i+1,j)]
  | .vertical i j=>[(i,j),(i,j+1)]

theorem endpoint_iff (a : Item) (p : Nat×Nat) :
    p∈endpoints a ↔ colLo a≤p.1 ∧ p.1≤colHi a ∧ rowLo a≤p.2 ∧ p.2≤rowHi a := by
  cases a <;> cases p <;> simp [endpoints,colLo,colHi,rowLo,rowHi,Prod.mk.injEq] <;> omega

def incident (a b : Item) : Prop := ∃ p, p∈endpoints a ∧ p∈endpoints b

theorem separated_indices {a b : Item} (h : ¬incident a b) :
    colHi a<colLo b ∨ colHi b<colLo a ∨ rowHi a<rowLo b ∨ rowHi b<rowLo a := by
  by_cases h1 : colHi a<colLo b
  · exact Or.inl h1
  by_cases h2 : colHi b<colLo a
  · exact Or.inr (Or.inl h2)
  by_cases h3 : rowHi a<rowLo b
  · exact Or.inr (Or.inr (Or.inl h3))
  by_cases h4 : rowHi b<rowLo a
  · exact Or.inr (Or.inr (Or.inr h4))
  exfalso
  apply h
  let p := (max (colLo a) (colLo b),max (rowLo a) (rowLo b))
  have haC : colLo a≤colHi a := by cases a <;> simp [colLo,colHi]
  have hbC : colLo b≤colHi b := by cases b <;> simp [colLo,colHi]
  have haR : rowLo a≤rowHi a := by cases a <;> simp [rowLo,rowHi]
  have hbR : rowLo b≤rowHi b := by cases b <;> simp [rowLo,rowHi]
  exact ⟨p,(endpoint_iff a p).mpr (by dsimp [p]; omega),
    (endpoint_iff b p).mpr (by dsimp [p]; omega)⟩

/-- The bounding bands for the actual upper-half-plane boxes and
    the straight door-to-door connections. Y, H, and spacing correspond
    to Y, Q^h Y and M in the proof. -/
def Band (scale : Nat→Int) (Y H spacing : Int) (o : Item) (p : Point) : Prop :=
  scale (rowLo o)≤p.y*Y ∧ p.y≤scale (rowHi o)*Y ∧
    (colLo o : Int)*spacing-H≤p.x ∧ p.x≤(colHi o : Int)*spacing+H ∧ p.y≤H

theorem height_ratio {Y A B y y' : Int} (hY : 0<Y)
    (hscale : A*(Y*Y*Y*Y)≤B)
    (h1 : y≤A*Y) (h2 : B≤y'*Y) :
    (Y*Y)*y≤y' := by
  have hY0 := Int.le_of_lt hY
  have hY3 : 0≤Y*Y*Y := Int.mul_nonneg (Int.mul_nonneg hY0 hY0) hY0
  have h3 := Int.mul_le_mul_of_nonneg_right h1 hY3
  have he : (A*Y)*(Y*Y*Y)=A*(Y*Y*Y*Y) := by ac_rfl
  rw [he] at h3
  have h4 := Int.le_trans (Int.le_trans h3 hscale) h2
  have hf : y*(Y*Y*Y)=((Y*Y)*y)*Y := by ac_rfl
  rw [hf] at h4
  exact Int.le_of_mul_le_mul_right h4 hY

/-- Distinct nonincident boxes/edges are separated by the exact
    upper-half-plane hyperbolic distance comparison. -/
theorem nonincident_far {scale : Nat→Int} {Y H spacing B : Int}
    (hY : 0<Y) (hB : 1≤B) (hK : 4*B≤Y*Y) (hM : 0≤spacing)
    (hspace : (Y*Y)*H≤spacing-2*H)
    (hscale : ∀ i j, i<j→scale i*(Y*Y*Y*Y)≤scale j)
    {a b : Item} {p q : Point} (h : ¬incident a b)
    (ha : Band scale Y H spacing a p) (hb : Band scale Y H spacing b q) :
    FarAbove B p q := by
  rcases separated_indices h with hh|hh|hh|hh
  · have h' := AnnulusArithmetic.horizontal_bands
      (show (colHi a : Int)<(colLo b : Int) by omega) hM ha.2.2.2.1 hb.2.2.1
    exact horizontal_far hB (by omega) ha.2.2.2.2 hb.2.2.2.2 (Int.le_trans hspace h')
  · have h' := AnnulusArithmetic.horizontal_bands
      (show (colHi b : Int)<(colLo a : Int) by omega) hM hb.2.2.2.1 ha.2.2.1
    exact far_symm (horizontal_far hB (by omega) hb.2.2.2.2 ha.2.2.2.2 (Int.le_trans hspace h'))
  · exact height_far hB hK (height_ratio hY (hscale _ _ hh) ha.2.1 hb.1)
  · exact far_symm (height_far hB hK (height_ratio hY (hscale _ _ hh) hb.2.1 ha.1))

/-- A deliberately loose exact algebraic upper bound on cosh(40t),
    where cosh(t)=phi. The scale inequalities above may be proved with
    the integer B=2^80, avoiding transcendental approximations. -/
theorem cosh40_upper : ((⟨2^80,0⟩ : Phi).sub (coshPhi 40)).positive=true := by native_decide

end HyperbolicBugma.BoxSeparation

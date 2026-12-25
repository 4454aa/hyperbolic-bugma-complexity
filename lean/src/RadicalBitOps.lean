import AlgebraPayload
import GeometryBitBudget

/-! Binary magnitude bounds of scalar intermediates in the original
quadratic-radical comparisons, including the sign tests. The lists below
deliberately include both branches' temporaries. -/
namespace HyperbolicBugma.RadicalBitOps
open HyperbolicBugma.Physical HyperbolicBugma.RoomSweep
open HyperbolicBugma.CoefficientBound HyperbolicBugma.AlgebraPayload

def PBits (B : Nat) (x : Phi) : Prop := pn x≤2^B

theorem relax {A B : Nat} {x : Phi} (hab : A≤B) (h : PBits A x) : PBits B x :=
  Nat.le_trans h (Nat.pow_le_pow_right (by decide) hab)

theorem mulBits {A B : Nat} {x y : Phi} (hx : PBits A x) (hy : PBits B y) :
    PBits (A+B+1) (x.mul y) := by
  have hm := Nat.le_trans (pn_mul x y) (Nat.mul_le_mul (Nat.mul_le_mul_left 2 hx) hy)
  unfold PBits
  calc
    _ ≤ 2*2^A*2^B := hm
    _ = _ := by
      rw [Nat.mul_assoc,←Nat.pow_add,Nat.mul_comm]
      change 2^(A+B)*2^1=_
      rw [←Nat.pow_add]

theorem addBits {A B : Nat} {x y : Phi} (hx : PBits A x) (hy : PBits B y) :
    PBits (A+B+1) (x.add y) := by
  have hx' := relax (show A≤A+B by omega) hx
  have hy' := relax (show B≤A+B by omega) hy
  have H := pn_add x y
  unfold PBits at *
  rw [Nat.pow_succ]
  omega

theorem subBits {A B : Nat} {x y : Phi} (hx : PBits A x) (hy : PBits B y) :
    PBits (A+B+1) (x.sub y) := by
  have hx' := relax (show A≤A+B by omega) hx
  have hy' := relax (show B≤A+B by omega) hy
  have H := pn_sub x y
  unfold PBits at *
  rw [Nat.pow_succ]
  omega

theorem negBits {B : Nat} {x : Phi} (hx : PBits B x) : PBits B (neg x) := by
  simpa [PBits,pn_neg] using hx

theorem scaleBits {A B : Nat} {x : Phi} {s : Int} (hx : PBits A x) (hs : s.natAbs≤2^B) :
    PBits (A+B) (scale x s) := by
  unfold PBits
  rw [pn_scale,Nat.pow_add]
  exact Nat.mul_le_mul hx hs

theorem sqBits {B : Nat} {x : Phi} (hx : PBits B x) : PBits (2*B+1) (sq x) := by
  have H := mulBits hx hx
  change PBits (B+B+1) (sq x) at H
  simpa [show B+B=2*B by omega] using H

def allBits (B : Nat) (xs : List Phi) : Prop := ∀ x∈xs, PBits B x

theorem all_relax {A B : Nat} {xs : List Phi} (h : A≤B) (hx : allBits A xs) :
    allBits B xs := by intro x he; exact relax h (hx x he)

theorem all_append {B : Nat} {xs ys : List Phi} (hx : allBits B xs) (hy : allBits B ys) :
    allBits B (xs++ys) := by
  intro x h
  rcases List.mem_append.mp h with h|h
  · exact hx x h
  · exact hy x h

def radicalTemps (x y D : Phi) : List Phi :=
  [x,y,D,sq x,sq y,(sq y).mul D,(sq x).sub ((sq y).mul D)]

theorem radical_bits {B : Nat} {x y D : Phi} (hx : PBits B x) (hy : PBits B y) (hD : PBits B D) :
    allBits (5*B+4) (radicalTemps x y D) := by
  have hx2 := sqBits hx
  have hy2 := sqBits hy
  have hyD := mulBits hy2 hD
  have H := subBits hx2 hyD
  intro z hz
  simp [radicalTemps] at hz
  rcases hz with h|h|h|h|h|h|h <;> subst z
  · exact relax (by omega) hx
  · exact relax (by omega) hy
  · exact relax (by omega) hD
  · exact relax (by omega) hx2
  · exact relax (by omega) hy2
  · exact relax (by omega) hyD
  · exact relax (by omega) H

def twoRadTemps (x y D z E : Phi) : List Phi :=
  let W := ((sq x).add ((sq y).mul D)).sub ((sq z).mul E)
  let V := scale (x.mul y) 2
  radicalTemps x y D ++
  ([z,E,sq z,(sq z).mul E,(sq x).add ((sq y).mul D),x.mul y] ++
  radicalTemps W V D)

theorem twoRad_bits {B : Nat} {x y D z E : Phi}
    (hx : PBits B x) (hy : PBits B y) (hd : PBits B D)
    (hz : PBits B z) (he : PBits B E) :
    allBits (40*B+39) (twoRadTemps x y D z E) := by
  have hx2 := sqBits hx
  have hyD := mulBits (sqBits hy) hd
  have hzE := mulBits (sqBits hz) he
  have hsum := addBits hx2 hyD
  have hw := subBits hsum hzE
  have hxy := mulBits hx hy
  have hv := scaleBits (B:=1) hxy (by decide : (2:Int).natAbs≤2^1)
  have hw' : PBits (8*B+7) (((sq x).add ((sq y).mul D)).sub ((sq z).mul E)) := relax (by omega) hw
  have hv' : PBits (8*B+7) (scale (x.mul y) 2) := relax (by omega) hv
  have hd' := relax (show B≤8*B+7 by omega) hd
  unfold twoRadTemps
  apply all_append
  · exact all_relax (A:=5*B+4) (by omega) (radical_bits hx hy hd)
  · apply all_append
    · intro p hp
      simp at hp
      rcases hp with h|h|h|h|h|h <;> subst p
      · exact relax (by omega) hz
      · exact relax (by omega) he
      · exact relax (by omega) (sqBits hz)
      · exact relax (by omega) hzE
      · exact relax (by omega) hsum
      · exact relax (by omega) hxy
    · exact all_relax (A:=5*(8*B+7)+4) (by omega) (radical_bits hw' hv' hd')

def cmpTemps (a b : Root) : List Phi :=
  let X := (a.n.mul b.d).sub (b.n.mul a.d)
  let Y := scale b.d a.s
  let Z := scale a.d (-b.s)
  [a.n,b.n,a.d,b.d,a.D,b.D,a.n.mul b.d,b.n.mul a.d] ++ twoRadTemps X Y a.D Z b.D

theorem cmp_bits {B : Nat} {a b : Root} (ha : rootBound (2^B) a) (hb : rootBound (2^B) b) :
    allBits (160*B+159) (cmpTemps a b) := by
  obtain ⟨haN,haD,haQ,haS⟩ := ha
  obtain ⟨hbN,hbD,hbQ,hbS⟩ := hb
  have hx := subBits (mulBits (A:=B) (B:=B) haN hbD) (mulBits (A:=B) (B:=B) hbN haD)
  have hy := scaleBits (A:=B) (B:=0) (s:=a.s) hbD (by simpa using haS)
  have hbS' : (-b.s).natAbs≤1 := by simpa using hbS
  have hz := scaleBits (A:=B) (B:=0) (s:=-b.s) haD (by simpa using hbS')
  have hx' : PBits (4*B+3) ((a.n.mul b.d).sub (b.n.mul a.d)) := relax (by omega) hx
  have hy' : PBits (4*B+3) (scale b.d a.s) := relax (by omega) hy
  have hz' : PBits (4*B+3) (scale a.d (-b.s)) := relax (by omega) hz
  unfold cmpTemps
  apply all_append
  · intro p hp
    simp at hp
    rcases hp with h|h|h|h|h|h|h|h <;> subst p
    · exact relax (by omega) haN
    · exact relax (by omega) hbN
    · exact relax (by omega) haD
    · exact relax (by omega) hbD
    · exact relax (by omega) haQ
    · exact relax (by omega) hbQ
    · exact relax (by omega) (mulBits haN hbD)
    · exact relax (by omega) (mulBits hbN haD)
  · exact all_relax (A:=40*(4*B+3)+39) (by omega) (twoRad_bits hx' hy' (relax (A:=B) (by omega) haQ) hz' (relax (A:=B) (by omega) hbQ))

end HyperbolicBugma.RadicalBitOps

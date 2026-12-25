import RadicalBitOps

namespace HyperbolicBugma.EvalPayload
open HyperbolicBugma.Physical HyperbolicBugma.RoomSweep
open HyperbolicBugma.CoefficientBound HyperbolicBugma.AlgebraPayload HyperbolicBugma.RadicalBitOps

def IBits (B : Nat) (x : Int) : Prop := x.natAbs≤2^B

theorem iRelax {A B : Nat} {x : Int} (h : A≤B) (hx : IBits A x) : IBits B x :=
  Nat.le_trans hx (Nat.pow_le_pow_right (by decide) h)

theorem imul {A B : Nat} {x y : Int} (hx : IBits A x) (hy : IBits B y) :
    IBits (A+B) (x*y) := by
  unfold IBits
  rw [Int.natAbs_mul,Nat.pow_add]
  exact Nat.mul_le_mul hx hy

theorem iadd {A B : Nat} {x y : Int} (hx : IBits A x) (hy : IBits B y) :
    IBits (A+B+1) (x+y) := by
  have h1 := iRelax (show A≤A+B by omega) hx
  have h2 := iRelax (show B≤A+B by omega) hy
  have H := Int.natAbs_add_le x y
  unfold IBits at *
  rw [Nat.pow_succ]
  omega

theorem isub {A B : Nat} {x y : Int} (hx : IBits A x) (hy : IBits B y) :
    IBits (A+B+1) (x-y) := by
  have h1 := iRelax (show A≤A+B by omega) hx
  have h2 := iRelax (show B≤A+B by omega) hy
  have H := Int.natAbs_sub_le x y
  unfold IBits at *
  rw [Nat.pow_succ]
  omega

def signTemps (a : Phi) : List Int :=
  let x := 2*a.a+a.b
  let y := a.b
  [a.a,a.b,2*a.a,x,x*x,y*y,5*y*y,x*x-5*y*y]

theorem sign_bits {B : Nat} {a : Phi} (ha : PBits B a) :
    ∀ x∈signTemps a, IBits (6*B+8) x := by
  have hA : IBits B a.a := by unfold IBits; unfold PBits pn at ha; omega
  have hB : IBits B a.b := by unfold IBits; unfold PBits pn at ha; omega
  have h2 := imul (show IBits 1 2 by unfold IBits; decide) hA
  have hx := iadd h2 hB
  have hxx := imul hx hx
  have hyy := imul hB hB
  have h5 := imul (show IBits 3 5 by unfold IBits; decide) hB
  have hy5 := imul h5 hB
  have hv := isub hxx hy5
  intro v h
  simp [signTemps] at h
  rcases h with h|h|h|h|h|h|h|h <;> subst v
  · exact iRelax (by omega) hA
  · exact iRelax (by omega) hB
  · exact iRelax (by omega) h2
  · exact iRelax (by omega) hx
  · exact iRelax (by omega) hxx
  · exact iRelax (by omega) hyy
  · exact iRelax (by omega) hy5
  · exact iRelax (by omega) hv

def evalTemps (p : Poly) (r : Root) : List Phi :=
  let n := r.n; let d := r.d; let D := r.D; let s := r.s
  let X := (((p.a.mul ((sq n).add (if s=0 then Phi.zero else D))).add (p.b.mul (n.mul d))).add (p.c.mul (sq d)))
  let Y := scale ((scale (p.a.mul n) 2).add (p.b.mul d)) s
  [sq n,sq d,(sq n).add (if s=0 then Phi.zero else D),p.a.mul ((sq n).add (if s=0 then Phi.zero else D)),
    n.mul d,p.b.mul (n.mul d),p.c.mul (sq d),p.a.mul n,scale (p.a.mul n) 2,p.b.mul d,
    (scale (p.a.mul n) 2).add (p.b.mul d)] ++ radicalTemps X Y D

theorem eval_bits {B : Nat} {p : Poly} {r : Root}
    (hp : polyBound (2^B) p) (hr : rootBound (2^B) r) :
    allBits (50*B+49) (evalTemps p r) := by
  have ha : PBits B p.a := hp.1
  have hb : PBits B p.b := hp.2.1
  have hc : PBits B p.c := hp.2.2
  have hn : PBits B r.n := hr.1
  have hd : PBits B r.d := hr.2.1
  have hD : PBits B r.D := hr.2.2.1
  have hs : r.s.natAbs≤2^0 := hr.2.2.2
  have hD' : PBits B (if r.s=0 then Phi.zero else r.D) := by
    split
    · unfold PBits
      have he : pn Phi.zero=0 := by decide
      simp [he]
    · exact hD
  have h0 := addBits (sqBits hn) hD'
  have h1 := mulBits ha h0
  have h2 := mulBits hb (mulBits hn hd)
  have h3 := mulBits hc (sqBits hd)
  have hX := addBits (addBits h1 h2) h3
  have h4 := scaleBits (B:=1) (mulBits ha hn) (by decide : (2:Int).natAbs≤2^1)
  have h5 := mulBits hb hd
  have h6 := addBits h4 h5
  have hY := scaleBits h6 hs
  have hX' : PBits (10*B+9) (((p.a.mul ((sq r.n).add (if r.s=0 then Phi.zero else r.D))).add (p.b.mul (r.n.mul r.d))).add (p.c.mul (sq r.d))) :=
    relax (by omega) hX
  have hY' : PBits (10*B+9) (scale ((scale (p.a.mul r.n) 2).add (p.b.mul r.d)) r.s) := relax (by omega) hY
  have hD'' := relax (show B≤10*B+9 by omega) hD
  unfold evalTemps
  apply all_append
  · intro x hx
    simp at hx
    rcases hx with h|h|h|h|h|h|h|h|h|h|h <;> subst x
    · exact relax (by omega) (sqBits hn)
    · exact relax (by omega) (sqBits hd)
    · exact relax (by omega) h0
    · exact relax (by omega) h1
    · exact relax (by omega) (mulBits hn hd)
    · exact relax (by omega) h2
    · exact relax (by omega) h3
    · exact relax (by omega) (mulBits ha hn)
    · exact relax (by omega) h4
    · exact relax (by omega) h5
    · exact relax (by omega) h6
  · exact all_relax (A:=5*(10*B+9)+4) (by omega) (radical_bits hX' hY' hD'')

def afterTemps (p : Poly) (r : Root) : List Phi :=
  let X := (scale (p.a.mul r.n) 2).add (p.b.mul r.d)
  let Y := scale p.a (2*r.s)
  evalTemps p r ++ ([p.a.mul r.n,scale (p.a.mul r.n) 2,p.b.mul r.d,p.a] ++ radicalTemps X Y r.D)

theorem after_bits {B : Nat} {p : Poly} {r : Root}
    (hp : polyBound (2^B) p) (hr : rootBound (2^B) r) :
    allBits (50*B+49) (afterTemps p r) := by
  have ha : PBits B p.a := hp.1
  have hb : PBits B p.b := hp.2.1
  have hn : PBits B r.n := hr.1
  have hd : PBits B r.d := hr.2.1
  have hD : PBits B r.D := hr.2.2.1
  have hs : (2*r.s).natAbs≤2^1 := by
    rw [Int.natAbs_mul]
    change 2*r.s.natAbs≤2
    have H := hr.2.2.2
    omega
  have h1 := mulBits ha hn
  have h2 := scaleBits (B:=1) h1 (by decide : (2:Int).natAbs≤2^1)
  have h3 := mulBits hb hd
  have hX := addBits h2 h3
  have hY := scaleBits ha hs
  have hX' : PBits (10*B+9) ((scale (p.a.mul r.n) 2).add (p.b.mul r.d)) := relax (by omega) hX
  have hY' : PBits (10*B+9) (scale p.a (2*r.s)) := relax (by omega) hY
  have hD' := relax (show B≤10*B+9 by omega) hD
  unfold afterTemps
  apply all_append
  · exact eval_bits hp hr
  · apply all_append
    · intro x hx
      simp at hx
      rcases hx with h|h|h|h <;> subst x
      · exact relax (by omega) h1
      · exact relax (by omega) h2
      · exact relax (by omega) h3
      · exact relax (by omega) ha
    · exact all_relax (A:=5*(10*B+9)+4) (by omega) (radical_bits hX' hY' hD')

end HyperbolicBugma.EvalPayload

import TailGlue

namespace HyperbolicBugma.IdealDirections
open HyperbolicBugma.Physical HyperbolicBugma.LocalGeometry

/-- Integer coefficient model of Q(sqrt(phi)): a+b sqrt(phi),
    with a,b in Z[phi]. No floating point geometry is involved. -/
structure Quad where
  a : Phi
  b : Phi
  deriving DecidableEq, Repr

instance : Inhabited Quad := ⟨⟨Phi.zero,Phi.zero⟩⟩

def Quad.zero : Quad := ⟨Phi.zero,Phi.zero⟩
def Quad.add (p q : Quad) : Quad := ⟨p.a.add q.a,p.b.add q.b⟩
def Quad.sub (p q : Quad) : Quad := ⟨p.a.sub q.a,p.b.sub q.b⟩
def Quad.mul (p q : Quad) : Quad :=
  ⟨(p.a.mul q.a).add (phi.mul (p.b.mul q.b)),(p.a.mul q.b).add (p.b.mul q.a)⟩
def Quad.ofPhi (p : Phi) : Quad := ⟨p,Phi.zero⟩

def signPhi (a : Phi) : Int :=
  if a=Phi.zero then 0 else if a.positive then 1 else -1

/-- If the two terms have opposite signs, compare their squares in
    Z[phi]. This gives the exact nested-quadratic sign algorithm used
    by the original ideal-boundary certificate. -/
def Quad.sign (p : Quad) : Int :=
  let sa := signPhi p.a
  let sb := signPhi p.b
  if sa=0 then sb
  else if sb=0 || sa==sb then sa
  else sa*signPhi ((p.a.mul p.a).sub (phi.mul (p.b.mul p.b)))

structure QVec where
  k : Quad
  x : Quad
  y : Quad
  deriving DecidableEq, Repr, Inhabited

def qdot (u v : QVec) : Quad :=
  (u.k.mul v.k).sub ((Quad.ofPhi phi).mul ((u.x.mul v.x).add (u.y.mul v.y)))

def det (u v w : QVec) : Quad :=
  ((u.k.mul ((v.x.mul w.y).sub (v.y.mul w.x))).add
    (u.x.mul ((v.y.mul w.k).sub (v.k.mul w.y)))).add
    (u.y.mul ((v.k.mul w.x).sub (v.x.mul w.k)))

/-- v = p1 - (phi-sqrt(phi)) p0, where p0 and p1 are the
    first two actual cell centers of a template's outward tail. -/
def component (a b : Phi) : Quad := ⟨b.sub (phi.mul a),a⟩

def ideal (a b : Vec) : QVec :=
  ⟨component a.k b.k,component a.x b.x,component a.y b.y⟩

def directions (tails : List (List Frame)) : List QVec :=
  tails.map (fun fs=>ideal fs[0]!.c0 fs[1]!.c0)

def lockDirections : List QVec := directions HyperbolicBugma.TailGlue.actualLock
def crossDirections : List QVec := directions HyperbolicBugma.TailGlue.actualCross

def pairMargin (a b : QVec) : Quad :=
  ((Quad.ofPhi ⟨2^81,0⟩).mul (qdot a b)).sub (a.k.mul b.k)

def check (rays : List QVec) (clockwise : List Nat) : Bool :=
  rays.length==4 &&
  (rays.all fun v=>v.k.sign==1 && qdot v v==Quad.zero) &&
  ((List.range 4).all fun i=>
    (List.range i).all fun j=>(pairMargin rays[i]! rays[j]!).sign==1) &&
  ((List.range 4).all fun j=>
    (det rays[clockwise[j]!]!
      rays[clockwise[(j+1)%4]!]!
      rays[clockwise[(j+2)%4]!]!).sign==(-1))

/-- These exact integer-field calculations use the actual Lean template
    tails, rather than importing the output of the JavaScript certificate.
    They verify the future null values, all six margins and all four
    cyclic-order determinant signs. -/
theorem lock_checked : check lockDirections [0,1,2,3]=true := by native_decide
theorem cross_checked : check crossDirections [0,3,2,1]=true := by native_decide

theorem check_null {rays : List QVec} {cw : List Nat}
    (h : check rays cw=true) {v : QVec} (hv : v∈rays) :
    v.k.sign=1 ∧ qdot v v=Quad.zero := by
  simp only [check,Bool.and_eq_true,beq_iff_eq] at h
  have hh := List.all_eq_true.mp h.1.1.2 v hv
  simpa using hh

theorem check_pair {rays : List QVec} {cw : List Nat}
    (h : check rays cw=true) {i j : Nat} (hi : i<4) (hj : j<i) :
    (pairMargin rays[i]! rays[j]!).sign=1 := by
  simp only [check,Bool.and_eq_true,beq_iff_eq] at h
  have hi' := List.all_eq_true.mp h.1.2 i (List.mem_range.mpr hi)
  have hj' := List.all_eq_true.mp hi' j (List.mem_range.mpr hj)
  simpa using hj'

theorem check_order {rays : List QVec} {cw : List Nat}
    (h : check rays cw=true) {j : Nat} (hj : j<4) :
    (det rays[cw[j]!]! rays[cw[(j+1)%4]!]! rays[cw[(j+2)%4]!]!).sign=(-1) := by
  simp only [check,Bool.and_eq_true,beq_iff_eq] at h
  have hj' := List.all_eq_true.mp h.2 j (List.mem_range.mpr hj)
  simpa using hj'

end HyperbolicBugma.IdealDirections

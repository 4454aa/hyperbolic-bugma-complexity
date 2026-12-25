import GameRules

/-! Independent integer-algebra reconstruction of short contact intervals.
Root ordering uses only sign, multiplication, addition and exact integer tests. -/
namespace HyperbolicBugma.RoomSweep
open HyperbolicBugma.Physical HyperbolicBugma.LocalGeometry HyperbolicBugma.Game

def signInt (x : Int) : Int := if x>0 then 1 else if x<0 then -1 else 0

def sign (a : Phi) : Int :=
  let x := 2*a.a+a.b
  let y := a.b
  let sx := signInt x
  let sy := signInt y
  if sx=0 then sy else if sy=0 || sx==sy then sx else sx * signInt (x*x-5*y*y)

def neg (a : Phi) : Phi := ⟨-a.a,-a.b⟩
def scale (a : Phi) (n : Int) : Phi := ⟨a.a*n,a.b*n⟩
def sq (a : Phi) : Phi := a.mul a

def radical (x y D : Phi) : Int :=
  let a := sign x
  let b := if sign D=0 then 0 else sign y
  if a=0 then b else if b=0 || a==b then a else a * sign ((sq x).sub ((sq y).mul D))

def twoRad (x y D z E : Phi) : Int :=
  let a := radical x y D
  let b := if sign E=0 then 0 else sign z
  if a=0 then b else if b=0 || a==b then a
  else a * radical (((sq x).add ((sq y).mul D)).sub ((sq z).mul E)) (scale (x.mul y) 2) D

structure Root where
  n : Phi
  d : Phi
  D : Phi
  s : Int
  deriving DecidableEq, Repr, Inhabited

def rat (n d : Phi) : Root := if sign d<0 then ⟨neg n,neg d,Phi.zero,0⟩ else ⟨n,d,Phi.zero,0⟩
def cmp (a b : Root) : Int := twoRad ((a.n.mul b.d).sub (b.n.mul a.d)) (scale b.d a.s) a.D (scale a.d (-b.s)) b.D

def zeroRoot : Root := rat Phi.zero Phi.one
def endRoot : Root := rat ((⟨2,0⟩ : Phi).sub phi) Phi.one

structure Poly where
  a : Phi
  b : Phi
  c : Phi
  deriving DecidableEq, Repr

def roots (p : Poly) : List Root :=
  if sign p.a=0 then if sign p.b=0 then [] else [rat (neg p.c) p.b]
  else
    let a := if sign p.a<0 then neg p.a else p.a
    let b := if sign p.a<0 then neg p.b else p.b
    let c := if sign p.a<0 then neg p.c else p.c
    let D := (sq b).sub (scale (a.mul c) 4)
    let v := sign D
    if v<0 then [] else if v=0 then [rat (neg b) (scale a 2)]
    else [⟨neg b,scale a 2,D,-1⟩,⟨neg b,scale a 2,D,1⟩]

def evalAt (p : Poly) (r : Root) : Int :=
  let n := r.n; let d := r.d; let D := r.D; let s := r.s
  radical (((p.a.mul ((sq n).add (if s=0 then Phi.zero else D))).add (p.b.mul (n.mul d))).add (p.c.mul (sq d)))
    (scale ((scale (p.a.mul n) 2).add (p.b.mul d)) s) D

def after (p : Poly) (r : Root) : Int :=
  let v := evalAt p r
  if v != 0 then v else
    let d := radical ((scale (p.a.mul r.n) 2).add (p.b.mul r.d)) (scale p.a (2*r.s)) r.D
    if d != 0 then d else sign p.a

def inverseShift (F : Frame) (v : Vec) : Vec :=
  ⟨dot F.c0 v, (⟨1,-1⟩ : Phi).mul (dot F.c1 v), (⟨1,-1⟩ : Phi).mul (dot F.c2 v)⟩

/-- The canonical north-axis Lorentz boost powers applied to the origin.
B0 maps (K,X,Y) to (phi*K-phi*Y, X, -K+phi*Y). -/
def initial : Nat → Vec
  | 0 => ⟨Phi.one,Phi.zero,Phi.zero⟩
  | k+1 => let v := initial k; ⟨phi.mul (v.k.sub v.y),v.x,(phi.mul v.y).sub v.k⟩

def contactPolys (F : Frame) (k : Nat) : List Poly :=
  let v := initial k
  let a := v.k; let b := v.y
  let X0 : Vec := ⟨a.mul phi,Phi.zero,neg (b.mul phi)⟩
  let X1 : Vec := ⟨Phi.zero,scale a 2,Phi.zero⟩
  let X2 : Vec := ⟨a,Phi.zero,b⟩
  let Y0 := inverseShift F X0
  let Y1 := inverseShift F X1
  let Y2 := inverseShift F X2
  let K := (⟨2,0⟩ : Phi).sub phi
  let coefficient (i : Nat) (s : Int) (v : Vec) := (K.mul v.k).add (scale (if i=1 then v.x else v.y) s)
  [1,2].flatMap (fun i => ([-1,1] : List Int).map (fun s => ⟨coefficient i s Y0,coefficient i s Y1,coefficient i s Y2⟩))

def sortRoots (xs : List Root) : List Root :=
  let sorted := xs.mergeSort (fun a b => cmp a b ≤ 0)
  (sorted.foldl (fun (rev : List Root) r =>
    match rev with
    | [] => [r]
    | a::_ => if cmp a r=0 then rev else r::rev) []).reverse

def appendInterval (rev : List (Root × Root)) (a b : Root) : List (Root × Root) :=
  match rev with
  | [] => [(a,b)]
  | (x,y)::rest => if cmp a y≤0 then
      (x,if cmp b y>0 then b else y)::rest else (a,b)::rev

def exactContact (F : Frame) (k : Nat) : List (Root × Root) := Id.run do
  let ps := contactPolys F k
  let cuts := sortRoots ([zeroRoot,endRoot] ++ (ps.flatMap roots).filter (fun r => cmp r zeroRoot≥0 && cmp r endRoot≤0))
  let mut out : List (Root×Root) := []
  for i in [:cuts.length] do
    let r := cuts[i]!
    if ps.all (fun p => evalAt p r≥0) then out := appendInterval out r r
    if let some z := cuts[i+1]? then
      if ps.all (fun p => after p r≥0) then out := appendInterval out r z
  return out.reverse

structure CanonicalEvent where
  center : Vec
  start : Bool
  rank : Nat
  rankEnd : Nat
  deriving DecidableEq, Repr, Inhabited

def ranked (items : List (Vec × Root × Root)) : List CanonicalEvent :=
  let cuts := sortRoots (items.flatMap (fun (_,a,b) => [a,b]))
  items.map (fun (c,a,b) => ⟨c,cmp a zeroRoot=0,
    ((cuts.findIdx? (fun r => cmp r a=0)).getD cuts.length),
    ((cuts.findIdx? (fun r => cmp r b=0)).getD cuts.length)⟩)

def canonical (k : Nat) (frames : List Frame) : List CanonicalEvent :=
  ranked (frames.flatMap (fun f => (exactContact f k).map (fun (a,b) => (f.c0,a,b))))

def frameFromCenters (c e s : Vec) : Frame := ⟨c,Vec.sub e (Vec.scale phi c),Vec.sub s (Vec.scale phi c)⟩
def touched1 : List Frame := [frameFromCenters ⟨⟨0, 1⟩, ⟨0, 0⟩, ⟨-1, 0⟩⟩ ⟨⟨1, 1⟩, ⟨1, 0⟩, ⟨0, -1⟩⟩ ⟨⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩,
  frameFromCenters ⟨⟨1, 1⟩, ⟨1, 0⟩, ⟨0, -1⟩⟩ ⟨⟨2, 3⟩, ⟨0, 2⟩, ⟨-1, -2⟩⟩ ⟨⟨1, 1⟩, ⟨0, 1⟩, ⟨-1, 0⟩⟩,
  frameFromCenters ⟨⟨1, 1⟩, ⟨0, 1⟩, ⟨-1, 0⟩⟩ ⟨⟨1, 3⟩, ⟨1, 2⟩, ⟨0, -1⟩⟩ ⟨⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩⟩]
def border1 : List Frame := [frameFromCenters ⟨⟨1, 2⟩, ⟨0, 0⟩, ⟨0, -2⟩⟩ ⟨⟨2, 3⟩, ⟨1, 0⟩, ⟨-2, -2⟩⟩ ⟨⟨0, 1⟩, ⟨0, 0⟩, ⟨-1, 0⟩⟩,
  frameFromCenters ⟨⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩ ⟨⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩⟩ ⟨⟨0, 1⟩, ⟨0, 0⟩, ⟨1, 0⟩⟩,
  frameFromCenters ⟨⟨1, 1⟩, ⟨-1, 0⟩, ⟨0, -1⟩⟩ ⟨⟨0, 1⟩, ⟨0, 0⟩, ⟨-1, 0⟩⟩ ⟨⟨1, 1⟩, ⟨0, -1⟩, ⟨-1, 0⟩⟩,
  frameFromCenters ⟨⟨1, 3⟩, ⟨0, 1⟩, ⟨-1, -2⟩⟩ ⟨⟨4, 5⟩, ⟨1, 2⟩, ⟨-2, -4⟩⟩ ⟨⟨1, 1⟩, ⟨1, 0⟩, ⟨0, -1⟩⟩,
  frameFromCenters ⟨⟨2, 3⟩, ⟨0, 2⟩, ⟨-1, -2⟩⟩ ⟨⟨5, 9⟩, ⟨3, 4⟩, ⟨-4, -5⟩⟩ ⟨⟨3, 4⟩, ⟨2, 2⟩, ⟨-2, -2⟩⟩,
  frameFromCenters ⟨⟨2, 3⟩, ⟨1, 2⟩, ⟨0, -2⟩⟩ ⟨⟨3, 6⟩, ⟨2, 4⟩, ⟨-2, -2⟩⟩ ⟨⟨1, 1⟩, ⟨0, 1⟩, ⟨-1, 0⟩⟩,
  frameFromCenters ⟨⟨1, 3⟩, ⟨1, 2⟩, ⟨0, -1⟩⟩ ⟨⟨5, 7⟩, ⟨4, 5⟩, ⟨-1, -2⟩⟩ ⟨⟨2, 3⟩, ⟨2, 2⟩, ⟨-1, 0⟩⟩,
  frameFromCenters ⟨⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩⟩ ⟨⟨1, 2⟩, ⟨0, 2⟩, ⟨0, 0⟩⟩ ⟨⟨1, 1⟩, ⟨0, 1⟩, ⟨1, 0⟩⟩]
def events1 : List CanonicalEvent := [⟨⟨⟨0, 1⟩, ⟨0, 0⟩, ⟨-1, 0⟩⟩, true, 0, 1⟩,
  ⟨⟨⟨1, 1⟩, ⟨1, 0⟩, ⟨0, -1⟩⟩, false, 1, 2⟩,
  ⟨⟨⟨1, 1⟩, ⟨0, 1⟩, ⟨-1, 0⟩⟩, false, 2, 3⟩]
def touched2 : List Frame := [frameFromCenters ⟨⟨1, 2⟩, ⟨0, 0⟩, ⟨0, -2⟩⟩ ⟨⟨2, 3⟩, ⟨1, 0⟩, ⟨-2, -2⟩⟩ ⟨⟨0, 1⟩, ⟨0, 0⟩, ⟨-1, 0⟩⟩,
  frameFromCenters ⟨⟨2, 3⟩, ⟨1, 0⟩, ⟨-2, -2⟩⟩ ⟨⟨5, 8⟩, ⟨0, 2⟩, ⟨-4, -6⟩⟩ ⟨⟨1, 3⟩, ⟨0, 1⟩, ⟨-1, -2⟩⟩,
  frameFromCenters ⟨⟨1, 3⟩, ⟨0, 1⟩, ⟨-1, -2⟩⟩ ⟨⟨4, 5⟩, ⟨1, 2⟩, ⟨-2, -4⟩⟩ ⟨⟨1, 1⟩, ⟨1, 0⟩, ⟨0, -1⟩⟩,
  frameFromCenters ⟨⟨1, 1⟩, ⟨1, 0⟩, ⟨0, -1⟩⟩ ⟨⟨2, 3⟩, ⟨0, 2⟩, ⟨-1, -2⟩⟩ ⟨⟨1, 1⟩, ⟨0, 1⟩, ⟨-1, 0⟩⟩,
  frameFromCenters ⟨⟨2, 3⟩, ⟨0, 2⟩, ⟨-1, -2⟩⟩ ⟨⟨5, 9⟩, ⟨3, 4⟩, ⟨-4, -5⟩⟩ ⟨⟨3, 4⟩, ⟨2, 2⟩, ⟨-2, -2⟩⟩,
  frameFromCenters ⟨⟨3, 4⟩, ⟨2, 2⟩, ⟨-2, -2⟩⟩ ⟨⟨6, 11⟩, ⟨3, 6⟩, ⟨-4, -6⟩⟩ ⟨⟨6, 11⟩, ⟨4, 6⟩, ⟨-3, -6⟩⟩,
  frameFromCenters ⟨⟨2, 3⟩, ⟨1, 2⟩, ⟨0, -2⟩⟩ ⟨⟨3, 6⟩, ⟨2, 4⟩, ⟨-2, -2⟩⟩ ⟨⟨1, 1⟩, ⟨0, 1⟩, ⟨-1, 0⟩⟩]
def border2 : List Frame := [frameFromCenters ⟨⟨4, 5⟩, ⟨0, 0⟩, ⟨-3, -4⟩⟩ ⟨⟨5, 9⟩, ⟨1, 0⟩, ⟨-4, -7⟩⟩ ⟨⟨1, 2⟩, ⟨0, 0⟩, ⟨0, -2⟩⟩,
  frameFromCenters ⟨⟨0, 1⟩, ⟨0, 0⟩, ⟨-1, 0⟩⟩ ⟨⟨1, 1⟩, ⟨1, 0⟩, ⟨0, -1⟩⟩ ⟨⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩,
  frameFromCenters ⟨⟨2, 3⟩, ⟨-1, 0⟩, ⟨-2, -2⟩⟩ ⟨⟨1, 2⟩, ⟨0, 0⟩, ⟨0, -2⟩⟩ ⟨⟨1, 3⟩, ⟨0, -1⟩, ⟨-1, -2⟩⟩,
  frameFromCenters ⟨⟨5, 7⟩, ⟨0, 1⟩, ⟨-3, -6⟩⟩ ⟨⟨9, 15⟩, ⟨1, 2⟩, ⟨-8, -11⟩⟩ ⟨⟨2, 3⟩, ⟨1, 0⟩, ⟨-2, -2⟩⟩,
  frameFromCenters ⟨⟨5, 8⟩, ⟨0, 2⟩, ⟨-4, -6⟩⟩ ⟨⟨14, 23⟩, ⟨3, 4⟩, ⟨-10, -18⟩⟩ ⟨⟨6, 11⟩, ⟨2, 2⟩, ⟨-5, -8⟩⟩,
  frameFromCenters ⟨⟨5, 7⟩, ⟨1, 2⟩, ⟨-4, -5⟩⟩ ⟨⟨8, 13⟩, ⟨2, 4⟩, ⟨-5, -10⟩⟩ ⟨⟨1, 3⟩, ⟨0, 1⟩, ⟨-1, -2⟩⟩,
  frameFromCenters ⟨⟨4, 5⟩, ⟨1, 2⟩, ⟨-2, -4⟩⟩ ⟨⟨9, 15⟩, ⟨4, 5⟩, ⟨-7, -10⟩⟩ ⟨⟨3, 6⟩, ⟨2, 2⟩, ⟨-2, -4⟩⟩,
  frameFromCenters ⟨⟨1, 1⟩, ⟨0, 1⟩, ⟨-1, 0⟩⟩ ⟨⟨1, 3⟩, ⟨1, 2⟩, ⟨0, -1⟩⟩ ⟨⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩⟩,
  frameFromCenters ⟨⟨3, 6⟩, ⟨2, 2⟩, ⟨-2, -4⟩⟩ ⟨⟨8, 13⟩, ⟨3, 6⟩, ⟨-6, -8⟩⟩ ⟨⟨2, 3⟩, ⟨0, 2⟩, ⟨-1, -2⟩⟩,
  frameFromCenters ⟨⟨5, 9⟩, ⟨3, 4⟩, ⟨-4, -5⟩⟩ ⟨⟨16, 25⟩, ⟨8, 12⟩, ⟨-9, -16⟩⟩ ⟨⟨9, 13⟩, ⟨4, 7⟩, ⟨-5, -8⟩⟩,
  frameFromCenters ⟨⟨6, 11⟩, ⟨3, 6⟩, ⟨-4, -6⟩⟩ ⟨⟨19, 30⟩, ⟨10, 16⟩, ⟨-10, -18⟩⟩ ⟨⟨13, 21⟩, ⟨8, 11⟩, ⟨-7, -12⟩⟩,
  frameFromCenters ⟨⟨6, 11⟩, ⟨4, 6⟩, ⟨-3, -6⟩⟩ ⟨⟨13, 21⟩, ⟨7, 12⟩, ⟨-8, -11⟩⟩ ⟨⟨19, 30⟩, ⟨10, 18⟩, ⟨-10, -16⟩⟩,
  frameFromCenters ⟨⟨5, 9⟩, ⟨4, 5⟩, ⟨-3, -4⟩⟩ ⟨⟨9, 15⟩, ⟨5, 10⟩, ⟨-4, -7⟩⟩ ⟨⟨2, 3⟩, ⟨1, 2⟩, ⟨0, -2⟩⟩,
  frameFromCenters ⟨⟨3, 6⟩, ⟨2, 4⟩, ⟨-2, -2⟩⟩ ⟨⟨10, 15⟩, ⟨7, 10⟩, ⟨-4, -6⟩⟩ ⟨⟨4, 5⟩, ⟨2, 4⟩, ⟨-1, -2⟩⟩]
def events2 : List CanonicalEvent := [⟨⟨⟨1, 2⟩, ⟨0, 0⟩, ⟨0, -2⟩⟩, true, 0, 1⟩,
  ⟨⟨⟨2, 3⟩, ⟨1, 0⟩, ⟨-2, -2⟩⟩, false, 1, 2⟩,
  ⟨⟨⟨1, 3⟩, ⟨0, 1⟩, ⟨-1, -2⟩⟩, false, 2, 3⟩,
  ⟨⟨⟨1, 1⟩, ⟨1, 0⟩, ⟨0, -1⟩⟩, false, 3, 4⟩,
  ⟨⟨⟨2, 3⟩, ⟨0, 2⟩, ⟨-1, -2⟩⟩, false, 4, 5⟩,
  ⟨⟨⟨3, 4⟩, ⟨2, 2⟩, ⟨-2, -2⟩⟩, false, 5, 6⟩,
  ⟨⟨⟨2, 3⟩, ⟨1, 2⟩, ⟨0, -2⟩⟩, false, 6, 7⟩]

def sameEvents (a b : List CanonicalEvent) : Bool :=
  a.length==b.length && a.all (fun x => b.any (fun y => decide (x=y))) && b.all (fun x => a.any (fun y => decide (x=y)))

def checkCanonical (k : Nat) (frames border : List Frame) (events : List CanonicalEvent) : Bool :=
  (frames.all gramValid && border.all gramValid) &&
  frames.all (fun f => !(exactContact f k).isEmpty) &&
  border.all (fun f => (exactContact f k).isEmpty) &&
  sameEvents (canonical k frames) events

def neighborsOf (F : Frame) : List Vec :=
  let p := Vec.scale phi F.c0
  [Vec.sub p F.c2,p.add F.c1,p.add F.c2,Vec.sub p F.c1]

def closedBorder (frames border : List Frame) : Bool :=
  frames.all (fun F => (neighborsOf F).all (fun c => (frames++border).any (fun G => decide (G.c0=c))))

def templateValid (k : Nat) (f b : List Frame) (es : List CanonicalEvent) : Bool :=
  checkCanonical k f b es && closedBorder f b

theorem template1_verified : templateValid 1 touched1 border1 events1 = true := by native_decide
theorem template2_verified : templateValid 2 touched2 border2 events2 = true := by native_decide

def rotateOnce (v : Vec) : Vec := ⟨v.k,neg v.y,v.x⟩
def rotate : Nat → Vec → Vec
  | 0,v => v
  | n+1,v => rotate n (rotateOnce v)

def baseTransform (r : Row) (d h : Nat) (v : Vec) : Vec :=
  let v := if (h+4-d)%4=1 then {v with y := neg v.y} else v
  shift (frameOf r) (rotate ((d+3)%4) v)


end HyperbolicBugma.RoomSweep

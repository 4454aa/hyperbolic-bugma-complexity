import RoomSweep

/-! Finite one-heart transport check. The row frames and contact events are
reconstructed by integer arithmetic, not copied from the JavaScript results.
The saved stencil addresses identify the 288 finite environments to check. -/
namespace HyperbolicBugma.RoomTransport
set_option maxRecDepth 10000
set_option maxHeartbeats 5000000
open HyperbolicBugma.Physical HyperbolicBugma.LocalGeometry HyperbolicBugma.Game HyperbolicBugma.RoomSweep

instance : Inhabited Frame := ⟨⟨default,default,default⟩⟩
def unitK : Vec := ⟨Phi.one,Phi.zero,Phi.zero⟩
def unitX : Vec := ⟨Phi.zero,Phi.one,Phi.zero⟩
def unitY : Vec := ⟨Phi.zero,Phi.zero,Phi.one⟩
def origin : Frame := ⟨unitK,unitX,unitY⟩

def eastBoost (v : Vec) : Vec :=
  ⟨phi.mul (v.k.add v.x), v.k.add (phi.mul v.x), v.y⟩

def moveVec (d : Nat) (v : Vec) : Vec :=
  rotate ((d+3)%4) (eastBoost (rotate ((5-d)%4) v))

def nextFrame (F : Frame) (d : Nat) : Frame :=
  ⟨shift F (moveVec d unitK),shift F (moveVec d unitX),shift F (moveVec d unitY)⟩

def frameIndex (xs : List Frame) (c : Vec) : Option Nat :=
  xs.findIdx? (fun f => decide (f.c0=c))

def unionFrames (xs ys : List Frame) : List Frame :=
  ys.foldl (fun rs f => if (frameIndex rs f.c0).isSome then rs else rs++[f]) xs

def grow (xs : List Frame) : List Frame :=
  unionFrames xs (xs.flatMap (fun f => (List.range 4).map (nextFrame f)))

def ball (F : Frame) (n : Nat) : List Frame := (List.range n).foldl (fun xs _ => grow xs) [F]

def ball2 : List Frame := ball origin 2
def ball3 : List Frame := ball origin 3

def remote : Frame := (List.range 16).foldl (fun f _ => nextFrame f 2) origin
def remoteHeart : Frame := nextFrame remote 0

def getRow (xs : List Frame) (i : Nat) (f : Frame) : Row :=
  let as := neighborsOf f
  let links := as.map (frameIndex xs)
  let os := (List.range 4).map fun d =>
    match links[d]! with
    | none => 0
    | some j =>
      let back := ((neighborsOf xs[j]!).findIdx? (fun c => decide (c=f.c0))).getD 0
      (back+6-d)%4
  ⟨i,f.c0,as,links,os⟩

def rowsOf (xs : List Frame) : Array Row :=
  (xs.zipIdx.map (fun (f,i) => getRow xs i f)).toArray

structure Contact where
  e : CanonicalEvent
  center : Vec
  cell : Option Nat
  deriving DecidableEq, Repr

def eventsAt (rows : Array Row) (p port h : Nat) : List Event :=
  let cs : List Contact := (canonical 1 touched1).map fun e =>
    let center := baseTransform rows[p]! port h e.center
    ⟨e, center, centerIndex rows center⟩
  cs.map fun t =>
    let ip : Option Nat := do
      let cell ← t.cell
      if t.e.start || t.e.rankEnd≤t.e.rank then none else
      let prev := cs.filter (fun x => x.e.rankEnd == t.e.rank && x.e.rankEnd>x.e.rank && x.center  !=  t.center)
      match prev with
      | [v] => pure (((rows[cell]!.adjacent.findIdx? (fun r => r == v.center)).getD 0 +2)%4)
      | _ => none
    ⟨t.cell,ip,t.e.rank,t.e.rankEnd⟩

def geometryOf (fs : List Frame) : Geometry :=
  let rows := rowsOf (unionFrames fs [remote,remoteHeart])
  ⟨rows,fun p port h k => if k != 1 then none else some (eventsAt rows p port h)⟩

def fixture (g : Geometry) (p h : Nat) : Option State := do
  let (a,ah) ← step g p h
  let r ← centerIndex g.rows remote.c0
  let (v,vh) ← step g r 0
  let s : State := ⟨Array.replicate g.rows.size default,p,0⟩
  pure (write (write (write (write s p 1 h) a 103 ah) r 11 0) v 101 vh)

def poseStep (g : Geometry) (p h d : Nat) : Option (Nat × Nat) := do
  let port := (h+d)%4
  let (q, transported) ← step g p port
  let nh := (transported+4-d)%4
  let (a,_) ← step g p h
  let _ ← step g q nh
  if d%2=1 && ((eventsAt g.rows p port h).any (fun e =>
    match e.cell with
    | none => true
    | some i => i != a && i==q)) then none else some (q,nh)

def checkPose (g : Geometry) (s : State) (p h : Nat) : Bool :=
  match fixture g p h with
  | none => false
  | some t => decide (finish g s=t ∧ s=t)

structure Stencil where
  h : Nat
  d : Nat
  addresses : List Vec

def stencils : List Stencil := [
  ⟨0, 0, [⟨⟨0, 1⟩, ⟨0, 0⟩, ⟨-1, 0⟩⟩, ⟨⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨⟨1, 2⟩, ⟨0, 0⟩, ⟨0, -2⟩⟩, ⟨⟨4, 5⟩, ⟨0, 0⟩, ⟨-3, -4⟩⟩]⟩,
  ⟨0, 1, [⟨⟨0, 1⟩, ⟨0, 0⟩, ⟨-1, 0⟩⟩, ⟨⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩⟩, ⟨⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨⟨1, 1⟩, ⟨0, 1⟩, ⟨-1, 0⟩⟩, ⟨⟨1, 1⟩, ⟨1, 0⟩, ⟨0, -1⟩⟩, ⟨⟨1, 2⟩, ⟨0, 0⟩, ⟨0, -2⟩⟩, ⟨⟨2, 3⟩, ⟨1, 2⟩, ⟨0, -2⟩⟩]⟩,
  ⟨0, 2, [⟨⟨0, 1⟩, ⟨0, 0⟩, ⟨-1, 0⟩⟩, ⟨⟨0, 1⟩, ⟨0, 0⟩, ⟨1, 0⟩⟩, ⟨⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨⟨1, 2⟩, ⟨0, 0⟩, ⟨0, -2⟩⟩]⟩,
  ⟨0, 3, [⟨⟨0, 1⟩, ⟨-1, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 1⟩, ⟨0, 0⟩, ⟨-1, 0⟩⟩, ⟨⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨⟨1, 1⟩, ⟨-1, 0⟩, ⟨0, -1⟩⟩, ⟨⟨1, 1⟩, ⟨0, -1⟩, ⟨-1, 0⟩⟩, ⟨⟨1, 2⟩, ⟨0, 0⟩, ⟨0, -2⟩⟩, ⟨⟨2, 3⟩, ⟨-1, -2⟩, ⟨0, -2⟩⟩]⟩,
  ⟨1, 0, [⟨⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩⟩, ⟨⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨⟨1, 2⟩, ⟨0, 2⟩, ⟨0, 0⟩⟩, ⟨⟨4, 5⟩, ⟨3, 4⟩, ⟨0, 0⟩⟩]⟩,
  ⟨1, 1, [⟨⟨0, 1⟩, ⟨0, 0⟩, ⟨1, 0⟩⟩, ⟨⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩⟩, ⟨⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨⟨1, 1⟩, ⟨0, 1⟩, ⟨1, 0⟩⟩, ⟨⟨1, 1⟩, ⟨1, 0⟩, ⟨0, 1⟩⟩, ⟨⟨1, 2⟩, ⟨0, 2⟩, ⟨0, 0⟩⟩, ⟨⟨2, 3⟩, ⟨0, 2⟩, ⟨1, 2⟩⟩]⟩,
  ⟨1, 2, [⟨⟨0, 1⟩, ⟨-1, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩⟩, ⟨⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨⟨1, 2⟩, ⟨0, 2⟩, ⟨0, 0⟩⟩]⟩,
  ⟨1, 3, [⟨⟨0, 1⟩, ⟨0, 0⟩, ⟨-1, 0⟩⟩, ⟨⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩⟩, ⟨⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨⟨1, 1⟩, ⟨0, 1⟩, ⟨-1, 0⟩⟩, ⟨⟨1, 1⟩, ⟨1, 0⟩, ⟨0, -1⟩⟩, ⟨⟨1, 2⟩, ⟨0, 2⟩, ⟨0, 0⟩⟩, ⟨⟨2, 3⟩, ⟨0, 2⟩, ⟨-1, -2⟩⟩]⟩,
  ⟨2, 0, [⟨⟨0, 1⟩, ⟨0, 0⟩, ⟨1, 0⟩⟩, ⟨⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨⟨1, 2⟩, ⟨0, 0⟩, ⟨0, 2⟩⟩, ⟨⟨4, 5⟩, ⟨0, 0⟩, ⟨3, 4⟩⟩]⟩,
  ⟨2, 1, [⟨⟨0, 1⟩, ⟨-1, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 1⟩, ⟨0, 0⟩, ⟨1, 0⟩⟩, ⟨⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨⟨1, 1⟩, ⟨-1, 0⟩, ⟨0, 1⟩⟩, ⟨⟨1, 1⟩, ⟨0, -1⟩, ⟨1, 0⟩⟩, ⟨⟨1, 2⟩, ⟨0, 0⟩, ⟨0, 2⟩⟩, ⟨⟨2, 3⟩, ⟨-1, -2⟩, ⟨0, 2⟩⟩]⟩,
  ⟨2, 2, [⟨⟨0, 1⟩, ⟨0, 0⟩, ⟨-1, 0⟩⟩, ⟨⟨0, 1⟩, ⟨0, 0⟩, ⟨1, 0⟩⟩, ⟨⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨⟨1, 2⟩, ⟨0, 0⟩, ⟨0, 2⟩⟩]⟩,
  ⟨2, 3, [⟨⟨0, 1⟩, ⟨0, 0⟩, ⟨1, 0⟩⟩, ⟨⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩⟩, ⟨⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨⟨1, 1⟩, ⟨0, 1⟩, ⟨1, 0⟩⟩, ⟨⟨1, 1⟩, ⟨1, 0⟩, ⟨0, 1⟩⟩, ⟨⟨1, 2⟩, ⟨0, 0⟩, ⟨0, 2⟩⟩, ⟨⟨2, 3⟩, ⟨1, 2⟩, ⟨0, 2⟩⟩]⟩,
  ⟨3, 0, [⟨⟨0, 1⟩, ⟨-1, 0⟩, ⟨0, 0⟩⟩, ⟨⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨⟨1, 2⟩, ⟨0, -2⟩, ⟨0, 0⟩⟩, ⟨⟨4, 5⟩, ⟨-3, -4⟩, ⟨0, 0⟩⟩]⟩,
  ⟨3, 1, [⟨⟨0, 1⟩, ⟨-1, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 1⟩, ⟨0, 0⟩, ⟨-1, 0⟩⟩, ⟨⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨⟨1, 1⟩, ⟨-1, 0⟩, ⟨0, -1⟩⟩, ⟨⟨1, 1⟩, ⟨0, -1⟩, ⟨-1, 0⟩⟩, ⟨⟨1, 2⟩, ⟨0, -2⟩, ⟨0, 0⟩⟩, ⟨⟨2, 3⟩, ⟨0, -2⟩, ⟨-1, -2⟩⟩]⟩,
  ⟨3, 2, [⟨⟨0, 1⟩, ⟨-1, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩⟩, ⟨⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨⟨1, 2⟩, ⟨0, -2⟩, ⟨0, 0⟩⟩]⟩,
  ⟨3, 3, [⟨⟨0, 1⟩, ⟨-1, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 1⟩, ⟨0, 0⟩, ⟨1, 0⟩⟩, ⟨⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨⟨1, 1⟩, ⟨-1, 0⟩, ⟨0, 1⟩⟩, ⟨⟨1, 1⟩, ⟨0, -1⟩, ⟨1, 0⟩⟩, ⟨⟨1, 2⟩, ⟨0, -2⟩, ⟨0, 0⟩⟩, ⟨⟨2, 3⟩, ⟨0, -2⟩, ⟨1, 2⟩⟩]⟩
]

def framesFor (vs : List Vec) : List Frame :=
  vs.filterMap (fun v => ball3.find? (fun f => decide (f.c0=v)))

/-- Independently derive the support of the two initial and final scan
entries, the destination, and every exact sweep contact. -/
def supports (s : Stencil) : Option (List Vec) := do
  let g := geometryOf ball3
  let (a,ah) ← step g 0 s.h
  let (a2,_) ← step g a ah
  let port := (s.h+s.d)%4
  let (q,td) ← step g 0 port
  let h := (td+4-s.d)%4
  let (b,bh) ← step g q h
  let (b2,_) ← step g b bh
  let cs := if s.d%2=1 then
      (eventsAt g.rows 0 port s.h).filterMap Event.cell else []
  pure (([0,a,a2,q,b,b2]++cs).map (fun i => g.rows[i]!.center))

def checkSupport (s : Stencil) : Bool :=
  match supports s with
  | none => false
  | some cs => cs.all (fun c => s.addresses.any (fun a => decide (a=c))) &&
     s.addresses.all (fun c => cs.any (fun a => decide (a=c))) &&
     s.addresses.all (fun c => (frameIndex ball3 c).isSome)

def extra (s : Stencil) : List Vec :=
  let a := (neighborsOf origin)[s.h]!
  s.addresses.filter (fun c => c != origin.c0 && c != a)

def maskFrames (s : Stencil) (m : Nat) : List Frame :=
  framesFor ([origin.c0,(neighborsOf origin)[s.h]!] ++
    ((extra s).zipIdx.filter (fun (_,i) => m.testBit i)).map Prod.fst)

def goodMask (s : Stencil) (m : Nat) : Except String Bool := do
  let g := geometryOf (maskFrames s m)
  let p := 0
  let some initial := fixture g p s.h | throw "invalid fixture"
  let z ← transition g initial s.d
  match z, poseStep g p s.h s.d with
  | none, none => return false
  | some t, none => if t.status==2 then return false else throw "unexpected live pose"
  | some t, some (q,h) => if checkPose g t q h then return true else throw s!"wrong live pose, {repr t}"
  | none, some _ => throw "pose-step wrong"

def allMasks (s : Stencil) : Except String (List Bool) :=
  (List.range (2^(extra s).length)).mapM (goodMask s)

def checkStencil (s : Stencil) : Except String (Nat×Nat) := do
  let vs ← allMasks s
  for m in [:vs.length] do
    if vs[m]! then
      for i in [:(extra s).length] do
        if !vs[m ||| (1 <<< i)]! then throw "nonmonotone live mask"
  return (vs.length, (vs.filter id).length)

def checkAllStencils : Except String (Nat × Nat) := do
  let xs ← stencils.mapM checkStencil
  return (xs.foldl (fun a b => a+b.1) 0, xs.foldl (fun a b => a+b.2) 0)

def turnWord (k : Nat) : List Nat :=
  [[],[3,2,1,0,3],[1,2,3,0,1,1,2,3,0,1],[1,2,3,0,1]][k]!

def followPose (g : Geometry) (p h : Nat) (w : List Nat) : Except String (Nat×Nat) := do
  let some s := fixture g p h | throw "invalid start"
  let mut q := s
  for i in w do
    let some (p',h') := poseStep g q.player q.cells[q.player]!.h i | throw "pose blocked"
    let some t ← transition g q i | throw "transition blocked"
    if !checkPose g t p' h' then throw "bad pose"
    q := t
  return (q.player,q.cells[q.player]!.h)

def rotationCheck : Except String Nat := do
  let g := geometryOf ball2
  if !checkGeometry g.rows then throw "bad room geometry"
  let mut n := 0
  for h in [:4] do
    for k in [:4] do
      let (p,t) ← followPose g 0 h (turnWord k)
      if p != 0 || t != (h+k)%4 then throw "rotation incorrect"
      n := n+1
  return n

def adjacentCheck : Except String Nat := do
  let mut n := 0
  for d in [:4] do
    let g := geometryOf (unionFrames ball2 (ball (nextFrame origin d) 2))
    if !checkGeometry g.rows then throw "bad adjacent geometry"
    for h in [:4] do
      let move := (d+4-h)%4
      let (p',h') ← followPose g 0 h [move]
      if centerIndex g.rows (nextFrame origin d).c0  !=  some p' then throw "wrong endpoint"
      let (p,t) ← followPose g p' h' [(move+2)%4]
      if p != 0 || t != h then throw "nonreversible transfer"
      n := n+1
  return n

set_option maxRecDepth 10000 in
theorem support_verified : stencils.all checkSupport = true := by native_decide
theorem radius_two_size : ball2.length=17 := by native_decide
theorem radius_three_size : ball3.length=45 := by native_decide
theorem room_geometry_verified : checkGeometry (geometryOf ball3).rows=true := by native_decide

def maskCountTest (x : Except String (Nat × Nat)) : Bool := match x with
  | .ok (n,live) => n==288 && live==48
  | .error _ => false
theorem maskCountSound (x : Except String (Nat × Nat)) (h : maskCountTest x=true) : x=.ok (288,48) := by
  cases x with
  | error e => simp [maskCountTest] at h
  | ok n => obtain ⟨a,b⟩ := n
            have hn : a=288 ∧ b=48 := by simpa [maskCountTest] using h
            simp [hn.1,hn.2]

theorem masks_verified : maskCountTest checkAllStencils=true := by native_decide
theorem exact_mask_count : checkAllStencils = .ok (288,48) := maskCountSound _ masks_verified

def resultDefined (x : Except String Bool) : Bool := match x with
 | .ok _ => true | .error _ => false
theorem definedSound (x : Except String Bool) (h : resultDefined x=true) : ∃ b, x=.ok b := by
  cases x with
  | error e => simp [resultDefined] at h
  | ok b => exact ⟨b,rfl⟩

def roomCasesOk : Bool :=
  stencils.all (fun s =>
    (List.range (2^(extra s).length)).all (fun m =>
      resultDefined (goodMask s m)))

theorem all_masks_defined : roomCasesOk = true := by native_decide

theorem mask_is_defined {s : Stencil} (hs : s ∈ stencils) {m : Nat}
    (hm : m < 2^(extra s).length) : ∃ b, goodMask s m = .ok b := by
  have h := List.all_eq_true.mp (show roomCasesOk=true from all_masks_defined) s hs
  have hx := List.all_eq_true.mp h m (List.mem_range.mpr hm)
  exact definedSound _ hx

def countTest (x : Except String Nat) : Bool := match x with
  | .ok n => n==16 | .error _ => false

theorem countSound (x : Except String Nat) (h : countTest x=true) : x=.ok 16 := by
  cases x with
  | error msg => simp [countTest] at h
  | ok n => have hn : n=16 := by simpa [countTest] using h
            simp [hn]

theorem rotations_verified : countTest rotationCheck=true := by native_decide
theorem adjacent_verified : countTest adjacentCheck=true := by native_decide
theorem rotation_count : rotationCheck=.ok 16 := countSound _ rotations_verified
theorem adjacent_count : adjacentCheck=.ok 16 := countSound _ adjacent_verified
end HyperbolicBugma.RoomTransport

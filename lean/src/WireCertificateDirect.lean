import AtlasFrame
import WindowQueries
import SafeWireWordData
namespace HyperbolicBugma.GlobalTransport
open HyperbolicBugma.Physical HyperbolicBugma.LocalGeometry HyperbolicBugma.GlobalGeometry
open HyperbolicBugma.Periodic HyperbolicBugma.RoomTransport HyperbolicBugma.RoomSweep
set_option maxRecDepth 10000

/-- Computation-only form, deliberately independent of the much larger
proof layer. Its definitional equality to the geometric semantic
checker is used later to transport the native certificate. -/
def wordBase (A : Atlas) (p h : Nat) : Frame :=
  compose A.frames[p]! ⟨unitK,rotate (h%4) unitX,rotate (h%4) unitY⟩

def wordPoints (F : Frame) (d : Nat) : List Vec :=
  let Q:=nextFrame F d
  let B:=nextFrame Q 0
  [F.c0,(nextFrame F 0).c0,Q.c0,B.c0,(nextFrame B 0).c0]++
    (if d%2=1 then events1.map (fun e=>baseTransform (getRow [] 0 F) d 0 e.center) else [])

def wordAllowed (gi : Nat) (x : Vec) : Bool :=
  if gi==6 then decide (middleZone x) else windowQuery groups[gi]! x

def geometryActionClear (A : Atlas) (gi u d : Nat) : Bool :=
  decide (u<4*A.rows.size ∧ d<4) &&
    (queries A u).all (wordAllowed gi) &&
    (wordPoints (wordBase A (u/4) (u%4)) (d%4)).all
      (fun x=>wordAllowed gi x && !parkedCells.contains x &&
        x != goalCells[0]! && x != goalCells[1]!)


/-- Exact reference reconstruction without importing later theorem
modules. These are the same computational expressions as periodicAtlas. -/
def directGetFrames (T : Atlas) (xs : List Vec) : List Frame :=
  xs.filterMap fun x=>(T.index.get? x).map (fun i=>T.frames[i]!)

def directAFrames : List Frame := (templateAtlas.map (fun T=>directGetFrames T A)).getD []
def directMFrames : List Frame := (templateAtlas.map (fun T=>directGetFrames T M)).getD []
def directZFrames : List Frame := (templateAtlas.map fun T=>
  (directGetFrames T (Zbase.map (shift frame))).map (compose inverse)).getD []

def directTailFrames : Nat→List Frame
  | 0=>directMFrames++directZFrames
  | k+1=>directMFrames++(directTailFrames k).map (compose frame)

def directPeriodicFrames (n : Nat) : List Frame := directAFrames++directTailFrames (n-3)
def directPeriodicAtlas (n : Nat) : Atlas := fromFrames (directPeriodicFrames n).toArray

def directPorts (T : Atlas) : Option (Array Nat) := do
  let pairs ← (portCenters.zip portForwards).mapM (fun (a,b)=>posesOf T a b)
  if pairs.length != 32 then none else
  let ports := (pairs.flatMap (fun (a,b)=>[a,b])).toArray
  let _ ← T.index.get? goalCells[0]!
  let _ ← T.index.get? goalCells[1]!
  return ports

def directSafeStep (A : Atlas) (gi u d : Nat) : Option Nat :=
  if geometryActionClear A gi u d then fastStep A (u/4) (u%4) d else none

def directWordRun (A : Atlas) (gi : Nat) (u : Nat) : List Nat→Option Nat
  | []=>some u
  | d::ds=> do
    let v ← directSafeStep A gi u d
    directWordRun A gi v ds

def directWordCheck (A : Atlas) (P : Array Nat) (c : SafeWireWord) : Bool :=
  match ownerGroup c.src with
  | none=>false
  | some gi=>directWordRun A gi P[c.src]! c.dirs == some P[c.dst]!

def directWireCertificateChecked : Bool :=
  let A:=directPeriodicAtlas 4
  match directPorts A with
  | none=>false
  | some P=>safeWireWords.all (directWordCheck A P)

end HyperbolicBugma.GlobalTransport

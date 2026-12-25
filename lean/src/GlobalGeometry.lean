import PeriodicMap
import RoomTransport
namespace HyperbolicBugma.GlobalGeometry
open HyperbolicBugma.Physical HyperbolicBugma.LocalGeometry HyperbolicBugma.Game
open HyperbolicBugma.Periodic HyperbolicBugma.RoomTransport HyperbolicBugma.RoomSweep

instance : Hashable Phi := ⟨fun x=>mixHash (hash x.a) (hash x.b)⟩
instance : Hashable Vec := ⟨fun x=>mixHash (mixHash (hash x.k) (hash x.x)) (hash x.y)⟩

abbrev Index := Std.HashMap Vec Nat

def indexOf (xs : Array Vec) : Index :=
  xs.zipIdx.foldl (fun m (v,i)=>m.insert v i) (Std.HashMap.emptyWithCapacity xs.size)

structure Atlas where
  points : Array Vec
  index : Index
  frames : Array Frame
  rows : Array Row

/-- Rebuild each cell's exact ordered frame independently by walking across
the open-cell adjacency graph. A different path may rotate the frame;
the reciprocal-neighbor check below verifies both local charts. -/
def buildFrames (xs : Array Vec) (index : Index) : Option (Array Frame) := Id.run do
  let some root := index.get? origin.c0 | return none
  let mut frames : Array (Option Frame) := Array.replicate xs.size none
  frames := frames.set! root (some origin)
  let mut queue := #[root]
  let mut i := 0
  -- Each open vertex is appended no more than once.
  for _ in [:xs.size] do
    if i≥queue.size then break
    let p := queue[i]!
    i := i+1
    let some F := frames[p]! | return none
    for d in [:4] do
      let G := nextFrame F d
      if let some q := index.get? G.c0 then
        if frames[q]!.isNone then
          frames := frames.set! q (some G)
          queue := queue.push q
  if queue.size != xs.size then return none
  return some (frames.map (fun f=>f.getD origin))

def fastRow (fs : Array Frame) (ix : Index) (i : Nat) (F : Frame) : Row :=
  let ns := neighborsOf F
  let ls := ns.map (fun v=>ix.get? v)
  let os := (List.range 4).map fun d =>
      match ls[d]! with
      | none => 0
      | some q =>
        let back := ((neighborsOf fs[q]!).findIdx? (fun v=>v==F.c0)).getD 0
        (back+6-d)%4
  ⟨i,F.c0,ns,ls,os⟩

def buildAtlas (xs : Array Vec) : Option Atlas := do
  let ix := indexOf xs
  let fs ← buildFrames xs ix
  let rows := fs.zipIdx.map (fun (F,i)=>fastRow fs ix i F)
  return ⟨xs,ix,fs,rows⟩

def checkRow (T : Atlas) (i : Nat) : Bool :=
  let r := T.rows[i]!
  r.center==T.points[i]! && rowValid r &&
    (List.range 4).all (fun d=>
      let rn := r.links[d]!
      rn==T.index.get? r.adjacent[d]! &&
      match rn with
      | none=>true
      | some q =>
        let back := (r.orient[d]!+d+2)%4
        T.rows[q]!.adjacent[back]! == r.center &&
        T.rows[q]!.links[back]! == some i &&
        T.rows[q]!.orient[back]! == (d+2+4-back)%4)

def atlasAudit (T : Atlas) : Bool :=
  T.points.size==T.rows.size && T.points.size==T.frames.size &&
    (List.range T.points.size).all (fun i=>T.index.get? T.points[i]! == some i && checkRow T i)

-- An independently generated four-layer template, reusing only the exact
-- address list, not the neighbor graph from the JavaScript recorder.
def templateAtlas : Option Atlas := buildAtlas (periodicMap 4).toArray

def templateAtlasAudit : Bool :=
  match templateAtlas with
  | none=>false
  | some T=>atlasAudit T && T.rows.size==60524

set_option maxHeartbeats 0 in
theorem templateAtlas_checked : templateAtlasAudit=true := by native_decide

end HyperbolicBugma.GlobalGeometry

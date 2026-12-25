import SafeWireGeometryCompute
import SparseReferenceCheck
namespace HyperbolicBugma.GlobalTransport
open HyperbolicBugma.Physical HyperbolicBugma.LocalGeometry HyperbolicBugma.GlobalGeometry
open HyperbolicBugma.Periodic HyperbolicBugma.RoomTransport HyperbolicBugma.RoomSweep HyperbolicBugma.FastDistances
open HyperbolicBugma.GlobalTransport.Thin

def computeWorldFree (park : List Vec) (x : Vec) : Bool :=
  !park.contains x && x != goalCells[0]! && x != goalCells[1]!

def computeGoalFree (x : Vec) : Bool := x != goalCells[0]! && x != goalCells[1]!

def computeDirectionClass (T : Atlas) (park : List Vec) (F : Frame) (d : Nat) : Bool :=
  let A:=(nextFrame F 0).c0
  let Q:=nextFrame F d
  let B:=nextFrame Q 0
  let C:=(nextFrame B 0).c0
  if !((T.index.get? A).isSome && computeGoalFree F.c0 && computeGoalFree A) then true
  else if !(computeWorldFree park F.c0 && computeWorldFree park A) then false
  else if !(T.index.get? Q.c0).isSome then true
  else if Q.c0==goalCells[0]! then true
  else if d==0 then
    !(T.index.get? B.c0).isSome || B.c0==goalCells[0]! ||
      (computeWorldFree park B.c0 && (computeWorldFree park C || C==goalCells[0]!))
  else if !(T.index.get? B.c0).isSome then computeWorldFree park Q.c0
  else (wordPoints F d).all (computeWorldFree park)

def computeDirectionClassAt (T : Atlas) (park : List Vec) (u : Nat) (ds : List Nat) : Bool :=
  ds.all (fun d=>computeDirectionClass T park (wordBase T (u/4) (u%4)) (d%4))

def computeClosureOK (seen : Array Bool) (root : Nat) (next : Nat→List Nat) : Bool :=
  seen[root]! && (List.range seen.size).all (fun u=> !seen[u]! || (next u).all (fun v=>seen[v]!))

def computeAuditDirections (T : ThinNetwork) : Bool :=
  let seen:=sparseReachBool (sp T+2) (sp T) (quickNextUnion T)
  computeClosureOK seen (sp T) (quickNextUnion T) &&
  (List.range seen.size).all (fun u=>
    !seen[u]! || u≥sp T || T.cut[u/4]!.isSome || computeDirectionClassAt T.atlas parkedCells u [0,1,2,3]) &&
  (List.range T.ports.size).all (fun root=>
    computeDirectionClassAt T.atlas parkedCells T.ports[root]! [if root%2=0 then 2 else 0])

def computePeriodicDirectionsChecked : Bool :=
  match buildThin (periodicAtlas 4) with
  | none=>false
  | some T=>computeAuditDirections T

def computeExtendedQueries (A : Atlas) (u : Nat) (ds : List Nat) : List Vec :=
  ds.flatMap (fun d=>wordPoints (wordBase A (u/4) (u%4)) (d%4))

def computeExtendedAt (T : Network) (root gi : Nat) (ls : Table) (u : Nat) : Bool :=
  if !(present ls u) || u==win T then true
  else if u==special T then
    (computeExtendedQueries T.atlas T.ports[root]! [if root%2=0 then 2 else 0]).all (wordAllowed gi)
  else if T.cut[u/4]!.isSome then true
  else (computeExtendedQueries T.atlas u [0,1,2,3]).all (wordAllowed gi)

def computeExtendedRootCheck (T : Network) (root : Nat) (ls : Table) : Bool :=
  match ownerGroup root with
  | none=>false
  | some gi=>(List.range ls.size).all (computeExtendedAt T root gi ls)

def computeExtendedReferenceCheck (T : Network) : Bool :=
  (List.range 64).all (fun r=>computeExtendedRootCheck T r (table T r))

def computeExtendedPeriodicChecked : Bool :=
  match quickPeriodicReference with
  | none=>false
  | some T=>computeExtendedReferenceCheck T

end HyperbolicBugma.GlobalTransport

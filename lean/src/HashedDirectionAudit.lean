import FastDirectionAudit
import HashedWorldSafety
import FastWorldWire
namespace HyperbolicBugma.GlobalTransport
open HyperbolicBugma.Physical HyperbolicBugma.LocalGeometry HyperbolicBugma.GlobalGeometry
open HyperbolicBugma.Periodic HyperbolicBugma.RoomTransport HyperbolicBugma.RoomSweep
open HyperbolicBugma.GlobalTransport.Thin HyperbolicBugma.FastDistances
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

def hashFree (idx : Index) (x : Vec) : Bool :=
  !(idx.get? x).isSome && x != goalCells[0]! && x != goalCells[1]!

theorem hashFree_eq (park : List Vec) : hashFree (parkIndex park)=computeWorldFree park :=
  hashedWorldFree_eq park

def hashedDirectionClass (A : Atlas) (idx : Index) (u d : Nat) : Bool :=
  let F:=wordBase A (u/4) (u%4)
  let p:=(nextFrame F 0).c0
  let Q:=nextFrame F (d%4)
  let B:=nextFrame Q 0
  let C:=(nextFrame B 0).c0
  if !((A.index.get? p).isSome && computeGoalFree F.c0 && computeGoalFree p) then true
  else if !(hashFree idx F.c0 && hashFree idx p) then false
  else if !(A.index.get? Q.c0).isSome then true
  else if Q.c0==goalCells[0]! then true
  else if d%4==0 then
    !(A.index.get? B.c0).isSome || B.c0==goalCells[0]! ||
      (hashFree idx B.c0 && (hashFree idx C || C==goalCells[0]!))
  else if !(A.index.get? B.c0).isSome then hashFree idx Q.c0
  else (if u<4*A.rows.size then quickWordPoints A u d else wordPoints F (d%4)).all (hashFree idx)

theorem hashedDirectionClass_eq (A : Atlas) (park : List Vec) (u d : Nat) :
    hashedDirectionClass A (parkIndex park) u d=quickDirectionClass A park u d := by
  unfold hashedDirectionClass quickDirectionClass
  rw [hashFree_eq]

def hashedDirectionAudit (T : ThinNetwork) (C : ThinCache) : Bool :=
  let nx:=cachedUnionNext T C
  let seen:=sparseReachBool (sp T+2) (sp T) nx
  let idx:=parkIndex parkedCells
  computeClosureOK seen (sp T) nx &&
  (List.range seen.size).all (fun u=>
    !seen[u]! || u≥sp T || T.cut[u/4]!.isSome || [0,1,2,3].all (hashedDirectionClass T.atlas idx u)) &&
  (List.range T.ports.size).all (fun root=>
    [if root%2=0 then 2 else 0].all (hashedDirectionClass T.atlas idx T.ports[root]!))

theorem hashed_direction_audit_eq (T : ThinNetwork) (C : ThinCache) :
    hashedDirectionAudit T C=fastAuditDirections T C := by
  unfold hashedDirectionAudit fastAuditDirections
  simp only [show ∀ u,hashedDirectionClass T.atlas (parkIndex parkedCells) u=(quickDirectionClass T.atlas parkedCells u) from
    fun u=>funext (hashedDirectionClass_eq T.atlas parkedCells u)]

def hashedDirectionsChecked : Bool :=
  match buildThin (periodicAtlas 4) with
  | none=>false
  | some T=>hashedDirectionAudit T (thinBaseCache T)

theorem hashedDirections_eq : hashedDirectionsChecked=computePeriodicDirectionsChecked := by
  rw [←fastDirections_eq]
  unfold hashedDirectionsChecked fastDirectionsChecked
  cases h:buildThin (periodicAtlas 4) <;> simp [h,hashed_direction_audit_eq]

end HyperbolicBugma.GlobalTransport

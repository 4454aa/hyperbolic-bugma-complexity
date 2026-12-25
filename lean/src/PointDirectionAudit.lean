import HashedDirectionAudit
namespace HyperbolicBugma.GlobalTransport
open HyperbolicBugma.Physical HyperbolicBugma.LocalGeometry HyperbolicBugma.GlobalGeometry
open HyperbolicBugma.Periodic HyperbolicBugma.RoomTransport HyperbolicBugma.RoomSweep
open HyperbolicBugma.GlobalTransport.Thin HyperbolicBugma.FastDistances
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

/-- The first five precomputed action points are precisely p,a,q,b,c.
Read them once instead of rebuilding every giant frame and then
performing a second full footprint calculation. -/
def pointsDirectionClass (A : Atlas) (idx : Index) (u d : Nat) : Bool :=
  if u<4*A.rows.size then
    let xs:=quickWordPoints A u d
    let p:=xs[0]!
    let a:=xs[1]!
    let q:=xs[2]!
    let b:=xs[3]!
    let c:=xs[4]!
    if !((A.index.get? a).isSome && computeGoalFree p && computeGoalFree a) then true
    else if !(hashFree idx p && hashFree idx a) then false
    else if !(A.index.get? q).isSome then true
    else if q==goalCells[0]! then true
    else if d%4==0 then
      !(A.index.get? b).isSome || b==goalCells[0]! ||
        (hashFree idx b && (hashFree idx c || c==goalCells[0]!))
    else if !(A.index.get? b).isSome then hashFree idx q
    else xs.all (hashFree idx)
  else hashedDirectionClass A idx u d

theorem points_direction_class_eq (idx : Index) (u d : Nat) :
    pointsDirectionClass (directPeriodicAtlas 4) idx u d=hashedDirectionClass (directPeriodicAtlas 4) idx u d := by
  unfold pointsDirectionClass
  by_cases h:u<4*(directPeriodicAtlas 4).rows.size
  · simp only [h,if_true]
    unfold hashedDirectionClass
    dsimp only
    rw [quickWordPoints_eq (direct_frame_gram h)]
    simp only [h,if_true]
    unfold wordPoints
    simp
  · simp [h]

def pointDirectionAudit (T : ThinNetwork) (C : ThinCache) : Bool :=
  let nx:=cachedUnionNext T C
  let seen:=sparseReachBool (sp T+2) (sp T) nx
  let idx:=parkIndex parkedCells
  computeClosureOK seen (sp T) nx &&
  (List.range seen.size).all (fun u=>
    !seen[u]! || u≥sp T || T.cut[u/4]!.isSome || [0,1,2,3].all (pointsDirectionClass T.atlas idx u)) &&
  (List.range T.ports.size).all (fun root=>
    [if root%2=0 then 2 else 0].all (pointsDirectionClass T.atlas idx T.ports[root]!))

theorem point_direction_audit_eq {T : ThinNetwork} (h : T.atlas=directPeriodicAtlas 4) (C : ThinCache) :
    pointDirectionAudit T C=hashedDirectionAudit T C := by
  unfold pointDirectionAudit hashedDirectionAudit
  simp only [h,show ∀ u,pointsDirectionClass (directPeriodicAtlas 4) (parkIndex parkedCells) u=
      hashedDirectionClass (directPeriodicAtlas 4) (parkIndex parkedCells) u from
    fun u=>funext (points_direction_class_eq _ u)]

def pointDirectionsChecked : Bool :=
  match buildThin (periodicAtlas 4) with
  | none=>false
  | some T=>pointDirectionAudit T (thinBaseCache T)

theorem pointDirections_eq : pointDirectionsChecked=computePeriodicDirectionsChecked := by
  rw [←hashedDirections_eq]
  unfold pointDirectionsChecked hashedDirectionsChecked
  cases h:buildThin (periodicAtlas 4) with
  | none=>rfl
  | some T=>exact point_direction_audit_eq (by rw [directPeriodicAtlas_eq];exact buildThin_atlas h) _

end HyperbolicBugma.GlobalTransport

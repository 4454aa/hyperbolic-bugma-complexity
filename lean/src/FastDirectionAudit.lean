import FastGroupExtended
namespace HyperbolicBugma.GlobalTransport
open HyperbolicBugma.Physical HyperbolicBugma.LocalGeometry HyperbolicBugma.GlobalGeometry
open HyperbolicBugma.Periodic HyperbolicBugma.RoomTransport HyperbolicBugma.RoomSweep
open HyperbolicBugma.GlobalTransport.Thin HyperbolicBugma.FastDistances
set_option maxHeartbeats 1000000

def cachedUnionNext (T : ThinNetwork) (C : ThinCache) (u : Nat) : List Nat :=
  if u==sp T then (List.range T.ports.size).flatMap (fun root=>thinCachedNext T C root (sp T))
  else if u≥sp T || T.cut[u/4]!.isSome then [] else (thinCachedBase T C u).map Prod.snd

theorem cachedUnionNext_eq (T : ThinNetwork) : cachedUnionNext T (thinBaseCache T)=quickNextUnion T := by
  funext u
  unfold cachedUnionNext quickNextUnion
  by_cases he:u=sp T
  · simp only [he,beq_self_eq_true,if_true,thinCachedNext_eq]
    congr 1
    funext root
    simp [nextThin,quick_root_eq,rootFirst]
  · simp only [he,beq_iff_eq,if_false,thinCachedBase_eq,quick_base_eq]

def quickDirectionClass (A : Atlas) (park : List Vec) (u d : Nat) : Bool :=
  let F:=wordBase A (u/4) (u%4)
  let p:=(nextFrame F 0).c0
  let Q:=nextFrame F (d%4)
  let B:=nextFrame Q 0
  let C:=(nextFrame B 0).c0
  if !((A.index.get? p).isSome && computeGoalFree F.c0 && computeGoalFree p) then true
  else if !(computeWorldFree park F.c0 && computeWorldFree park p) then false
  else if !(A.index.get? Q.c0).isSome then true
  else if Q.c0==goalCells[0]! then true
  else if d%4==0 then
    !(A.index.get? B.c0).isSome || B.c0==goalCells[0]! ||
      (computeWorldFree park B.c0 && (computeWorldFree park C || C==goalCells[0]!))
  else if !(A.index.get? B.c0).isSome then computeWorldFree park Q.c0
  else (if u<4*A.rows.size then quickWordPoints A u d else wordPoints F (d%4)).all (computeWorldFree park)

theorem quickDirectionClass_eq (park : List Vec) (u d : Nat) :
    quickDirectionClass (directPeriodicAtlas 4) park u d=
      computeDirectionClass (directPeriodicAtlas 4) park (wordBase (directPeriodicAtlas 4) (u/4) (u%4)) (d%4) := by
  unfold quickDirectionClass computeDirectionClass
  dsimp only
  by_cases h:u<4*(directPeriodicAtlas 4).rows.size
  · simp only [h,if_true,quickWordPoints_eq (direct_frame_gram h)]
  · simp only [h,if_false]

def fastAuditDirections (T : ThinNetwork) (C : ThinCache) : Bool :=
  let nx:=cachedUnionNext T C
  let seen:=sparseReachBool (sp T+2) (sp T) nx
  computeClosureOK seen (sp T) nx &&
  (List.range seen.size).all (fun u=>
    !seen[u]! || u≥sp T || T.cut[u/4]!.isSome || [0,1,2,3].all (quickDirectionClass T.atlas parkedCells u)) &&
  (List.range T.ports.size).all (fun root=>
    [if root%2=0 then 2 else 0].all (quickDirectionClass T.atlas parkedCells T.ports[root]!))

theorem fastAuditDirections_eq {T : ThinNetwork} (h : T.atlas=directPeriodicAtlas 4) :
    fastAuditDirections T (thinBaseCache T)=computeAuditDirections T := by
  unfold fastAuditDirections computeAuditDirections computeDirectionClassAt
  simp only [cachedUnionNext_eq,h,show ∀ u,quickDirectionClass (directPeriodicAtlas 4) parkedCells u=(fun d=>computeDirectionClass (directPeriodicAtlas 4) parkedCells (wordBase (directPeriodicAtlas 4) (u/4) (u%4)) (d%4)) from fun u=>funext (quickDirectionClass_eq parkedCells u)]

def fastDirectionsChecked : Bool :=
  match buildThin (periodicAtlas 4) with
  | none=>false
  | some T=>fastAuditDirections T (thinBaseCache T)

theorem fastDirections_eq : fastDirectionsChecked=computePeriodicDirectionsChecked := by
  unfold fastDirectionsChecked computePeriodicDirectionsChecked
  cases h : buildThin (periodicAtlas 4) with
  | none=>rfl
  | some T=>exact fastAuditDirections_eq (by rw [directPeriodicAtlas_eq];exact buildThin_atlas h)
end HyperbolicBugma.GlobalTransport

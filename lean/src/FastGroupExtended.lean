import ThinSparseBase
import QuickWordCertificate
namespace HyperbolicBugma.GlobalTransport
open HyperbolicBugma.Physical HyperbolicBugma.GlobalGeometry HyperbolicBugma.FastDistances HyperbolicBugma.GlobalTransport.Thin HyperbolicBugma.Periodic
set_option maxHeartbeats 1000000

def quickExtendedQueries (A : Atlas) (u : Nat) (ds : List Nat) : List Vec :=
  if u<4*A.rows.size then ds.flatMap (quickWordPoints A u) else computeExtendedQueries A u ds

theorem quickExtendedQueries_eq (u : Nat) (ds : List Nat) :
    quickExtendedQueries (directPeriodicAtlas 4) u ds=computeExtendedQueries (directPeriodicAtlas 4) u ds := by
  unfold quickExtendedQueries
  by_cases h:u<4*(directPeriodicAtlas 4).rows.size
  · simp only [h,if_true,computeExtendedQueries]
    rw [show quickWordPoints (directPeriodicAtlas 4) u=(fun d=>wordPoints (wordBase (directPeriodicAtlas 4) (u/4) (u%4)) (d%4)) from funext (fun d=>quickWordPoints_eq (direct_frame_gram h))]
  · simp [h]

theorem buildThin_atlas {A : Atlas} {T : ThinNetwork} (h : buildThin A=some T) : T.atlas=A := by
  unfold buildThin at h
  cases hP : (portCenters.zip portForwards).mapM (fun (a,b)=>posesOf A a b) with
  | none=>simp [hP,bind,Option.bind] at h
  | some ps=>
    simp only [hP,bind,Option.bind] at h
    by_cases hp:ps.length=32
    · simp only [hp,bne_self_eq_false,Bool.false_eq_true,if_false] at h
      cases he : A.index.get? goalCells[0]! with
      | none=>rw [he] at h; contradiction
      | some e=>
        rw [he] at h
        simp only [Option.bind] at h
        cases hv : A.index.get? goalCells[1]! with
        | none=>rw [hv] at h; contradiction
        | some v=>
          rw [hv] at h
          simp only [Option.bind] at h
          exact (congrArg ThinNetwork.atlas (Option.some.inj h)).symm
    · simp [hp] at h

def fastGroupAudit (T : ThinNetwork) (C : ThinCache) (gi : Nat) : Bool :=
  let nx:=cachedGroupNext T C gi
  let seen:=sparseReachBool (sp T+2) (sp T) nx
  computeClosureOK seen (sp T) nx &&
  (List.range seen.size).all (fun u=> !seen[u]! || u≥sp T || T.cut[u/4]!.isSome ||
    (quickExtendedQueries T.atlas u [0,1,2,3]).all (wordAllowed gi)) &&
  (groupRoots T gi).all (fun r=>
    (quickExtendedQueries T.atlas T.ports[r]! [if r%2=0 then 2 else 0]).all (wordAllowed gi))

theorem fastGroupAudit_eq {T : ThinNetwork} (h : T.atlas=directPeriodicAtlas 4) (gi : Nat) :
    fastGroupAudit T (thinBaseCache T) gi=groupQueryAudit T gi := by
  unfold fastGroupAudit groupQueryAudit groupSeen
  simp only [cachedGroupNext_eq,h,quickExtendedQueries_eq]

def fastGroupExtendedChecked : Bool :=
  match buildThin (periodicAtlas 4) with
  | none=>false
  | some T=>let C:=thinBaseCache T;(List.range 13).all (fastGroupAudit T C)

theorem fastGroupExtended_eq : fastGroupExtendedChecked=groupExtendedChecked := by
  unfold fastGroupExtendedChecked groupExtendedChecked
  cases h:buildThin (periodicAtlas 4) with
  | none=>rfl
  | some T=>
    dsimp only
    have H : T.atlas=directPeriodicAtlas 4:=by rw [directPeriodicAtlas_eq];exact buildThin_atlas h
    rw [show fastGroupAudit T (thinBaseCache T)=groupQueryAudit T from funext (fastGroupAudit_eq H)]
end HyperbolicBugma.GlobalTransport

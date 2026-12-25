import WallNormGeometry
import DirectionalReadAudit
import AxialAudit
namespace HyperbolicBugma.WallPortNorm
open HyperbolicBugma.Game HyperbolicBugma.SweepFrame HyperbolicBugma.TransitionFrame
open HyperbolicBugma.GuardedScan HyperbolicBugma.GuardedPush HyperbolicBugma.ReadAudit
open HyperbolicBugma.OutsideTransition HyperbolicBugma.FinishFrame
open HyperbolicBugma.FirstReturn HyperbolicBugma.CrossingTheorems HyperbolicBugma.FastAudit

@[simp] theorem directionScanCheck_norm (D : Nat→Nat→Bool) (R : Nat→Bool) (g : Geometry) (s : State)
    (fuel p h : Nat) (c : Option Nat) :
    directionScanCheck D R (normGeometry g) s fuel p h c=directionScanCheck D R g s fuel p h c := by
  induction fuel generalizing p h c with
  | zero=>rfl
  | succ fuel ih=>simp [directionScanCheck,step_norm,ih]
@[simp] theorem directionTopScanCheck_norm (D : Nat→Nat→Bool) (R : Nat→Bool) (g : Geometry) (s : State) (p : Nat) :
    directionTopScanCheck D R (normGeometry g) s p=directionTopScanCheck D R g s p := by
  simp [directionTopScanCheck]
@[simp] theorem pushReadD_norm (D : Nat→Nat→Bool) (R : Nat→Bool) (g : Geometry) (s : State) (p : Option Nat)
    (fuel q d : Nat) : pushReadD D R (normGeometry g) s p fuel q d=pushReadD D R g s p fuel q d := by
  induction fuel generalizing q d with
  | zero=>rfl
  | succ fuel ih=>simp [pushReadD,step_norm,ih]
@[simp] theorem rayPrefixD_norm (D : Nat→Nat→Bool) (R : Nat→Bool) (g : Geometry)
    (fuel p h : Nat) : rayPrefixD D R (normGeometry g) fuel p h=rayPrefixD D R g fuel p h := by
  induction fuel generalizing p h with
  | zero=>rfl
  | succ fuel ih=>simp [rayPrefixD,step_norm,ih]
@[simp] theorem eventReadD_geom_norm (D : Nat→Nat→Bool) (R : Nat→Bool) (g : Geometry) (s : State) (p : Nat) (e : Event) :
    eventReadD D R (normGeometry g) s p e=eventReadD D R g s p e := by
  simp only [eventReadD,rows_norm,pushReadD_norm]
@[simp] theorem eventReadD_norm (D : Nat→Nat→Bool) (R : Nat→Bool) (g : Geometry) (s : State) (p : Nat) (e : Event) :
    eventReadD D R g s p (norm e)=eventReadD D R g s p e := by
  cases he : e.cell <;> simp [eventReadD,norm,he]
@[simp] theorem groupsReadD_geom_norm (D : Nat→Nat→Bool) (R : Nat→Bool) (g : Geometry) (p : Nat)
    (gs : List (List Event)) (r : SweepAcc) :
    groupsReadD D R (normGeometry g) p gs r=groupsReadD D R g p gs r := by
  induction gs generalizing r with
  | nil=>rfl
  | cons e es ih=>
    simp only [groupsReadD,sweepEntry_geom_norm,ih]
    rw [show eventReadD D R (normGeometry g) r.2.2.2 p=eventReadD D R g r.2.2.2 p from funext (eventReadD_geom_norm D R g r.2.2.2 p)]
theorem groupsReadD_norm (D : Nat→Nat→Bool) (R : Nat→Bool) (g : Geometry) (p : Nat)
    (gs : List (List Event)) (r : SweepAcc) :
    groupsReadD D R g p (normGroups gs) (normAcc r)=groupsReadD D R g p gs r := by
  induction gs generalizing r with
  | nil=>rfl
  | cons e es ih=>
    simp only [normGroups,List.map_cons,groupsReadD]
    rw [sweepEntry_norm]
    simp only [List.all_map,Function.comp_def,eventReadD_norm]
    cases he : sweepEntry g p e r with
    | done v=>rfl
    | yield v=>exact congrArg (fun x=>e.all (eventReadD D R g r.2.2.2 p) && x) (ih v)
@[simp] theorem completeReadD_geom_norm (D : Nat→Nat→Bool) (R : Nat→Bool) (g : Geometry)
    (a b bh id : Nat) (r : CarryAcc) (es : List Event) :
    completeReadD D R (normGeometry g) a b bh id r es=completeReadD D R g a b bh id r es := by
  simp only [completeReadD,groupsReadD_geom_norm,sweepApply_geom_norm,directionTopScanCheck_norm]
@[simp] theorem completeReadD_norm (D : Nat→Nat→Bool) (R : Nat→Bool) (g : Geometry)
    (a b bh id : Nat) (r : CarryAcc) (es : List Event) :
    completeReadD D R g a b bh id r (es.map norm)=completeReadD D R g a b bh id r es := by
  unfold completeReadD
  rw [eventGroups_norm,sweepApply_norm]
  rw [show (⟨none,[],[],r.snd⟩ : SweepAcc)=normAcc ⟨none,[],[],r.snd⟩ by rfl,groupsReadD_norm]
  rfl
@[simp] theorem entryReadD_geom_norm (D : Nat→Nat→Bool) (Q : Nat→Nat→Nat→Nat→Bool) (R : Nat→Bool)
    (g : Geometry) (p port h d k : Nat) (stack : List (Nat×Nat×Nat)) (targets : List (Nat×Nat)) (r : CarryAcc) :
    entryReadD D Q R (normGeometry g) p port h d k stack targets r=entryReadD D Q R g p port h d k stack targets r := by
  unfold entryReadD
  simp only [step_norm,completeReadD_geom_norm,sweep_norm]
  cases ht : targets[k]? with
  | none=>rfl
  | some v=>
    rcases v with ⟨b,bh⟩
    simp only [ht]
    cases hs : g.sweep p port h (k+1) <;> simp [hs]
@[simp] theorem carryReadD_geom_norm (D : Nat→Nat→Bool) (Q : Nat→Nat→Nat→Nat→Bool) (R : Nat→Bool)
    (g : Geometry) (p port h d : Nat) (stack : List (Nat×Nat×Nat)) (targets : List (Nat×Nat))
    (ks : List Nat) (r : CarryAcc) :
    carryReadD D Q R (normGeometry g) p port h d stack targets ks r=carryReadD D Q R g p port h d stack targets ks r := by
  induction ks generalizing r with
  | nil=>rfl
  | cons k ks ih=>simp [carryReadD,entryReadD_geom_norm,carryEntry_geom_norm,ih]
@[simp] theorem finishReadD_norm (D : Nat→Nat→Bool) (R : Nat→Bool) (g : Geometry) (s : State) :
    finishReadD D R (normGeometry g) s=finishReadD D R g s := by
  simp [finishReadD,finishCheck]
@[simp] theorem tailReadD_norm (D : Nat→Nat→Bool) (Q : Nat→Nat→Nat→Nat→Bool) (R : Nat→Bool) (g : Geometry)
    (p h q td d : Nat) (stack : List (Nat×Nat×Nat)) (s : State) :
    tailReadD D Q R (normGeometry g) p h q td d stack s=tailReadD D Q R g p h q td d stack s := by
  simp only [tailReadD,damage_norm,directionTopScanCheck_norm,finishReadD_norm,ray_norm,rows_norm,rayPrefixD_norm,carryReadD_geom_norm,carryLoop_geom_norm]
theorem actionReadsD_norm (D : Nat→Nat→Bool) (Q : Nat→Nat→Nat→Nat→Bool) (R : Nat→Bool)
    (g : Geometry) (s : State) (d : Nat) :
    actionReadsD D Q R (normGeometry g) s d=actionReadsD D Q R g s d := by
  simp only [actionReadsD,directionTopScanCheck_norm,step_norm,rows_norm,pushReadD_norm,beginPush_norm,scan_norm,tailReadD_norm]

end HyperbolicBugma.WallPortNorm

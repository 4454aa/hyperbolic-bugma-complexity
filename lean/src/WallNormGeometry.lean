import WallPortNorm
import MirrorTemplate
namespace HyperbolicBugma.WallPortNorm
open HyperbolicBugma.Game HyperbolicBugma.SweepFrame HyperbolicBugma.TransitionFrame
open HyperbolicBugma.MirrorTemplate

def normGeometry (g : Geometry) : Geometry := ⟨g.rows,fun p d h k=>(g.sweep p d h k).map (List.map norm)⟩
@[simp] theorem sweep_norm (g : Geometry) (p d h k : Nat) : (normGeometry g).sweep p d h k=(g.sweep p d h k).map (List.map norm) := rfl
@[simp] theorem rows_norm (g : Geometry) : (normGeometry g).rows=g.rows := rfl
@[simp] theorem step_norm (g : Geometry) (p d : Nat) : step (normGeometry g) p d=step g p d := rfl
theorem rayAux_norm (g : Geometry) (fuel p h : Nat) :
    rayAux (normGeometry g) fuel p h=rayAux g fuel p h := by
  induction fuel generalizing p h with
  | zero=>rfl
  | succ fuel ih=>
    simp only [rayAux,step_norm]
    cases hs : step g p h with
    | none=>rfl
    | some v=>rcases v with ⟨q,d⟩; simp [ih]
@[simp] theorem ray_norm (g : Geometry) (p h : Nat) : ray (normGeometry g) p h=ray g p h := by
  simp [ray,rayAux_norm]
@[simp] theorem scan_norm (g : Geometry) (s : State) (p : Nat) : scan (normGeometry g) s p=scan g s p := by
  simp [scan]
@[simp] theorem damage_norm (g : Geometry) (s : State) (p : Nat) : damage (normGeometry g) s p=damage g s p := by
  simp [damage]
@[simp] theorem finish_norm (g : Geometry) (s : State) : finish (normGeometry g) s=finish g s := by
  simp only [finish,scan_norm]
theorem pushPlanAux_norm (g : Geometry) (s : State) (p : Option Nat) (fuel q d : Nat) :
    pushPlanAux (normGeometry g) s p fuel q d=pushPlanAux g s p fuel q d := by
  induction fuel generalizing q d with
  | zero=>rfl
  | succ fuel ih=>simp [pushPlanAux,ih,step_norm]
@[simp] theorem pushPlan_norm (g : Geometry) (s : State) (q d : Nat) (p : Option Nat) :
    pushPlan (normGeometry g) s q d p=pushPlan g s q d p := by simp [pushPlan,pushPlanAux_norm]
theorem planEntry_geom_norm (g : Geometry) (s : State) (p : Nat) (e : Event) (a : Acc) :
    planEntry (normGeometry g) s p e a=planEntry g s p e a := by
  simp only [planEntry,pushPlan_norm]
theorem planLoop_geom_norm (g : Geometry) (s : State) (p : Nat) (es : List Event) (a : Acc) :
    planLoop (normGeometry g) s p es a=planLoop g s p es a := by
  induction es generalizing a with
  | nil=>rfl
  | cons e es ih=>
    simp only [planLoop,planEntry_geom_norm]
    cases he : planEntry g s p e a with
    | done b=>rfl
    | yield b=>exact ih b
@[simp] theorem groupPush_geom_norm (g : Geometry) (s : State) (es : List Event) (p : Nat) :
    groupPush (normGeometry g) s es p=groupPush g s es p := by
  rw [groupPush_planned,groupPush_planned]
  simp only [groupPlanned,planLoop_geom_norm]
theorem sweepEntry_geom_norm (g : Geometry) (a : Nat) (es : List Event) (r : SweepAcc) :
    sweepEntry (normGeometry g) a es r=sweepEntry g a es r := by
  simp only [sweepEntry,groupPush_geom_norm]
theorem sweepLoop_geom_norm (g : Geometry) (a : Nat) (gs : List (List Event)) (r : SweepAcc) :
    sweepLoop (normGeometry g) a gs r=sweepLoop g a gs r := by
  induction gs generalizing r with
  | nil=>rfl
  | cons e es ih=>
    simp only [sweepLoop,sweepEntry_geom_norm]
    cases he : sweepEntry g a e r with
    | done b=>rfl
    | yield b=>exact ih b
@[simp] theorem sweepApply_geom_norm (g : Geometry) (s : State) (a b : Nat) (es : List Event) :
    sweepApply (normGeometry g) s a b es=sweepApply g s a b es := by
  rw [sweepApply_planned,sweepApply_planned]
  simp only [sweepPlanned,sweepLoop_geom_norm]
@[simp] theorem carryComplete_geom_norm (g : Geometry) (stack : List (Nat×Nat×Nat))
    (k : Nat) (r : CarryAcc) (a b bh id : Nat) (es : List Event) :
    carryComplete (normGeometry g) stack k r a b bh id es=carryComplete g stack k r a b bh id es := by
  simp only [carryComplete,sweepApply_geom_norm,scan_norm]
@[simp] theorem carryEntry_geom_norm (g : Geometry) (p port h d : Nat)
    (stack : List (Nat×Nat×Nat)) (targets : List (Nat×Nat)) (k : Nat) (r : CarryAcc) :
    carryEntry (normGeometry g) p port h d stack targets k r=carryEntry g p port h d stack targets k r := by
  simp only [carryEntry,sweep_norm,step_norm,carryComplete_geom_norm]
  cases ht : targets[k]? with
  | none=>rfl
  | some v=>
    rcases v with ⟨b,bh⟩
    simp only [ht]
    split
    · rfl
    · by_cases hd : d=2
      · simp [hd]
      · simp only [hd,if_false]
        cases hs : g.sweep p port h (k+1) with
        | none=>rfl
        | some es=>simp [hs,carryComplete_norm]
@[simp] theorem carryLoop_geom_norm (g : Geometry) (p port h d : Nat)
    (stack : List (Nat×Nat×Nat)) (targets : List (Nat×Nat)) (ks : List Nat) (r : CarryAcc) :
    carryLoop (normGeometry g) p port h d stack targets ks r=carryLoop g p port h d stack targets ks r := by
  induction ks generalizing r with
  | nil=>rfl
  | cons k ks ih=>
    simp only [carryLoop,carryEntry_geom_norm]
    cases hs : carryEntry g p port h d stack targets k r with
    | error e=>rfl
    | ok z=>cases z with
      | done b=>rfl
      | yield b=>simp [hs,ih,bind,Except.bind]
@[simp] theorem afterPush_norm (g : Geometry) (p h q td d : Nat) (stack : List (Nat×Nat×Nat)) (s : State) :
    afterPush (normGeometry g) p h q td d stack s=afterPush g p h q td d stack s := by
  simp only [afterPush,damage_norm,finish_norm,ray_norm,carryLoop_geom_norm]
@[simp] theorem beginPush_norm (g : Geometry) (s : State) (q td : Nat) :
    beginPush (normGeometry g) s q td=beginPush g s q td := by simp [beginPush]
/-- All raw actions, including illegal and missing-table errors, are identical. -/
theorem transition_norm (g : Geometry) (s : State) (d : Nat) :
    transition (normGeometry g) s d=transition g s d := by
  rw [transition_mod,transition_mod]
  simp only [transitionMod,step_norm,beginPush_norm,scan_norm,afterPush_norm]

theorem mirrorEvent_norm (e : Event) : norm (mirrorEvent e)=mirrorEvent (norm e) := by
  cases h : e.cell <;> simp [norm,mirrorEvent,h]

theorem mirrorGeometry_norm (g : Geometry) :
    normGeometry (mirrorGeometry g)=mirrorGeometry (normGeometry g) := by
  unfold normGeometry mirrorGeometry
  congr 1
  funext p d h k
  dsimp only
  cases he : g.sweep p (HyperbolicBugma.MirrorPorts.mirrorAction d) (HyperbolicBugma.MirrorPorts.mirrorAction h) k with
  | none=>simp [he]
  | some es=>
    change some ((es.map mirrorEvent).map norm)=some ((es.map norm).map mirrorEvent)
    congr 1
    rw [List.map_map,List.map_map]
    apply List.map_congr_left
    intro e he
    exact mirrorEvent_norm e

end HyperbolicBugma.WallPortNorm

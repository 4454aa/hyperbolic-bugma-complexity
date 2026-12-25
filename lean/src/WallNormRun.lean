import WallNormAudit
import MirrorCompactDefs
namespace HyperbolicBugma.WallPortNorm
open HyperbolicBugma.Game HyperbolicBugma.FirstReturn HyperbolicBugma.CrossingTheorems
open HyperbolicBugma.ReadAudit HyperbolicBugma.FastAudit HyperbolicBugma.MirrorTemplate

@[simp] theorem action_norm (g : Geometry) (root : State) (rev : Bool) (v : Vertex) (d : Nat) :
    FirstReturn.action (normGeometry g) root rev v d=FirstReturn.action g root rev v d := by
  simp only [FirstReturn.action,transition_norm]
@[simp] theorem collect_norm (g : Geometry) (root : State) (rev : Bool) (v : Vertex) (ds : List Nat) (vs : List Vertex) :
    collect (normGeometry g) root rev v ds vs=collect g root rev v ds vs := by
  induction ds generalizing vs with
  | nil=>rfl
  | cons d ds ih=>simp [collect,action_norm,ih]
@[simp] theorem next_norm (g : Geometry) (root : State) (rev : Bool) (cut : State→Bool) :
    CrossingTheorems.next (normGeometry g) root rev cut=CrossingTheorems.next g root rev cut := by
  funext v
  simp [CrossingTheorems.next]
theorem run_norm_iff {g : Geometry} {root : State} {rev : Bool} {cut : State→Bool} {v : Vertex} {n : Nat} :
    Run (normGeometry g) root rev cut v n↔Run g root rev cut v n := by
  constructor
  · intro h
    induction h with
    | nil=>exact Run.nil
    | snoc _ hn hd hs he ht ih=>exact Run.snoc ih hn hd hs (by simpa [transition_norm] using he) ht
  · intro h
    induction h with
    | nil=>exact Run.nil
    | snoc _ hn hd hs he ht ih=>exact Run.snoc ih hn hd hs (by simpa [transition_norm] using he) ht
theorem vertexReadsD_norm (D : Nat→Nat→Bool) (Q : Nat→Nat→Nat→Nat→Bool) (R : Nat→Bool)
    (g : Geometry) (root : State) (rev : Bool) (cut : State→Bool) :
    vertexReadsD D Q R (normGeometry g) root rev cut=vertexReadsD D Q R g root rev cut := by
  funext v
  simp only [vertexReadsD,actionReadsD_norm]
theorem auditReadsD_norm (D : Nat→Nat→Bool) (Q : Nat→Nat→Nat→Nat→Bool) (R : Nat→Bool)
    (g : Geometry) (root : State) (rev : Bool) (cut : State→Bool) :
    auditReadsD D Q R (normGeometry g) root rev cut=auditReadsD D Q R g root rev cut := by
  simp only [auditReadsD,next_norm,vertexReadsD_norm]
@[simp] theorem axialEntryCheck_norm (g : Geometry) (d k : Nat) (stack : List (Nat×Nat×Nat)) (targets : List (Nat×Nat))
    (r : HyperbolicBugma.TransitionFrame.CarryAcc) :
    axialEntryCheck (normGeometry g) d k stack targets r=axialEntryCheck g d k stack targets r := by
  simp only [axialEntryCheck,step_norm]
@[simp] theorem axialLoopCheck_norm (g : Geometry) (p port h d : Nat) (stack : List (Nat×Nat×Nat)) (targets : List (Nat×Nat))
    (ks : List Nat) (r : HyperbolicBugma.TransitionFrame.CarryAcc) :
    axialLoopCheck (normGeometry g) p port h d stack targets ks r=axialLoopCheck g p port h d stack targets ks r := by
  induction ks generalizing r with
  | nil=>rfl
  | cons k ks ih=>simp [axialLoopCheck,axialEntryCheck_norm,carryEntry_geom_norm,ih]
@[simp] theorem axialTailCheck_norm (g : Geometry) (p h q td d : Nat) (stack : List (Nat×Nat×Nat)) (s : State) :
    axialTailCheck (normGeometry g) p h q td d stack s=axialTailCheck g p h q td d stack s := by
  simp only [axialTailCheck,ray_norm,axialLoopCheck_norm]
theorem axialActionCheck_norm (g : Geometry) (s : State) (d : Nat) :
    axialActionCheck (normGeometry g) s d=axialActionCheck g s d := by
  simp only [axialActionCheck,step_norm,beginPush_norm,scan_norm,axialTailCheck_norm]
theorem axialVertexCheck_norm (g : Geometry) (root : State) (rev : Bool) (cut : State→Bool) :
    axialVertexCheck (normGeometry g) root rev cut=axialVertexCheck g root rev cut := by
  funext v
  simp only [axialVertexCheck,axialActionCheck_norm]
theorem axialAudit_norm (g : Geometry) (root : State) (rev : Bool) (cut : State→Bool) :
    axialAudit (normGeometry g) root rev cut=axialAudit g root rev cut := by
  simp only [axialAudit,next_norm,axialVertexCheck_norm]
end HyperbolicBugma.WallPortNorm

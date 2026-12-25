import TimerActionLift
import WireActualLift
import GoalAttackAll
namespace HyperbolicBugma.GlobalTransport
open HyperbolicBugma.Game HyperbolicBugma.LockCheck HyperbolicBugma.LocalGeometry
open HyperbolicBugma.Physical HyperbolicBugma.Periodic HyperbolicBugma.GlobalGeometry
open HyperbolicBugma.ReadAudit HyperbolicBugma.CellList HyperbolicBugma.CarrierActions
open HyperbolicBugma.HaloTransport HyperbolicBugma.RoomTransport HyperbolicBugma.Segments
open HyperbolicBugma.RecursivePhysical HyperbolicBugma.FastDistances HyperbolicBugma.MacroTransport
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

/-- Safety is imposed on the chosen action footprint, not all four
directions. A neighbouring blocked direction is harmless. -/
inductive ActionPosePath (g : Geometry) (stock : Nat→Option Entity) (e v : Nat) :
    (Nat×Nat)→(Nat×Nat)→Nat→Prop where
  | nil (u : Nat×Nat) : ActionPosePath g stock e v u u 0
  | cons {p h q nh : Nat} {w : Nat×Nat} {d k : Nat}
      (hc : ∀ j∈actionFootprint g p h d,clearRegion g stock e v j)
      (hd : d<4) (hp : poseStep g p h d=some (q,nh))
      (tail : ActionPosePath g stock e v (q,nh) w k) :
      ActionPosePath g stock e v (p,h) w (k+1)

theorem timerBoard_action_path {n e eh v vh k : Nat}
    {get : Nat→Seed} (hg : StockValid n get) (hG : GoalLabels n e eh v vh)
    (L : StepLaws (timerInitialGeometry n))
    {u w : Nat×Nat}
    (P : ActionPosePath (timerInitialGeometry n)
      (inventoryAt (fixedObjects n get (goalObjects e eh v vh))) e v u w k)
    {a ah : Nat}
    (hf : CarryFree (fixedObjects n get (goalObjects e eh v vh)) u.1 a)
    (C : Carrier (timerInitialGeometry n)
      (timerBoard n get u.1 (timerCarry u.1 u.2 a ah) (goalObjects e eh v vh)) u.1 u.2 a ah) :
    ∃ b bh,
      Segments.Path (actualAction (timerInitialGeometry n))
        (timerBoard n get u.1 (timerCarry u.1 u.2 a ah) (goalObjects e eh v vh))
        (timerBoard n get w.1 (timerCarry w.1 w.2 b bh) (goalObjects e eh v vh)) k ∧
      Carrier (timerInitialGeometry n)
        (timerBoard n get w.1 (timerCarry w.1 w.2 b bh) (goalObjects e eh v vh)) w.1 w.2 b bh ∧
      CarryFree (fixedObjects n get (goalObjects e eh v vh)) w.1 b := by
  induction P generalizing a ah with
  | nil=>exact ⟨a,ah,Segments.Path.nil _,C,hf⟩
  | @cons p h q nh w d k hc hd hp tail ih=>
    obtain ⟨b,bh,ht,hB,hbf⟩:=timerBoard_action_lift hg hG hf C L hd hc hp
    obtain ⟨c,ch,hP,hC,hcf⟩:=ih hbf hB
    exact ⟨c,ch,Segments.Path.cons ⟨d,hd,ht⟩ hP,hC,hcf⟩

/-- Only one verified action word is needed per abstract wire; no
universal quantification over relaxed shortest paths is necessary. -/
def ActionWireWitness (n : Nat) (U : Network) : Prop :=
  ∀ (d : TimerCutData n) (l p q c : Nat),
    d.clean→d.rev=false→l<n→(p,q,c)∈wires (l+1==n)→d.abs.port=8*l+portCode p→
    ∃ a h m,h<4 ∧ m≤2*c ∧ U.ports[2*(8*l+portCode q)]! =4*a+h ∧
      ActionPosePath (timerInitialGeometry n)
        (inventoryAt (fixedObjects n d.get d.goal)) d.e d.v
        (compactIndex n d.l d.b d.c.p,compactHeading n d.l d.b d.c.p d.c.h) (a,h) m

end HyperbolicBugma.GlobalTransport

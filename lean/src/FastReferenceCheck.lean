import QuickTransport
import ReferenceCache
namespace HyperbolicBugma.GlobalTransport.Thin
open HyperbolicBugma.GlobalTransport HyperbolicBugma.GlobalGeometry HyperbolicBugma.FastDistances HyperbolicBugma.Periodic
set_option maxHeartbeats 1000000

/-- Precompute the exact relaxed graph once, using cached origin contact
templates instead of repeatedly applying two geometric transforms. -/
def quickBaseArray (A : Atlas) (go : Nat) : Array (List (Nat×Nat)) :=
  (Array.range (4*A.rows.size)).map (fun i=>quickMoveChoices A go (i/4) (i%4) (4*A.rows.size+1))

theorem quickBaseArray_eq (A : Atlas) (go : Nat) : quickBaseArray A go=baseArray A go := by
  unfold quickBaseArray baseArray
  have he : (fun i : Nat=>quickMoveChoices A go (i/4) (i%4) (4*A.rows.size+1)) =
      (fun i : Nat=>moveChoices A go (i/4) (i%4) (4*A.rows.size+1)) := by
    funext i
    exact quick_move_eq A go (i/4) (i%4) (4*A.rows.size+1) (by omega)
  rw [he]

def quickThick (T : ThinNetwork) : Network :=
  ⟨T.atlas,T.ports,T.cut,T.goals,quickBaseArray T.atlas T.goals.1⟩

theorem quickThick_eq (T : ThinNetwork) : quickThick T=thick T := by
  unfold quickThick thick
  rw [quickBaseArray_eq]

def quickPeriodicReference : Option Network :=
  (buildThin (periodicAtlas 4)).map quickThick

theorem quickPeriodicReference_eq : quickPeriodicReference=periodicReference := by
  unfold quickPeriodicReference periodicReference
  rw [buildNetwork_thin]
  have he : quickThick=thick:=funext quickThick_eq
  rw [he]

def fastReferenceChecked : Bool :=
  match quickPeriodicReference with
  | none=>false
  | some T=>cachedCheckReference T

theorem fastReferenceChecked_eq : fastReferenceChecked=periodicReferenceChecked := by
  unfold fastReferenceChecked
  rw [quickPeriodicReference_eq]
  exact cachedPeriodicReference_eq
end HyperbolicBugma.GlobalTransport.Thin

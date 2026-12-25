import GaugeContactCore
import MirrorTemplate
namespace HyperbolicBugma.GlobalGeometry
open HyperbolicBugma.Game HyperbolicBugma.MirrorPorts HyperbolicBugma.MirrorTemplate
open HyperbolicBugma.PushFrame HyperbolicBugma.SweepFrame HyperbolicBugma.RoomTransport

def rotationOffset (j : Fin 4) (rev : Bool) : Nat :=
  if rev then j.val else (4-j.val)%4

def normalizedHeading (rev : Bool) (h : Nat) : Nat := if rev then mirrorHeading h else h

theorem inverseGauge_factor (j : Fin 4) (rev : Bool) {h : Nat} (hh : h<4) :
    inverseGauge j rev h=(normalizedHeading rev h+rotationOffset j rev)%4 := by
  cases rev <;> simp [inverseGauge,normalizedHeading,rotationOffset,mirrorHeading,hh,mirrorAction] <;> omega

theorem normalizedHeading_lt (rev : Bool) {h : Nat} (hh : h<4) :
    normalizedHeading rev h<4 := by
  cases rev <;> simp [normalizedHeading,mirrorHeading,hh,mirrorAction_lt,hh]

theorem normalizedHeading_involution (rev : Bool) (h : Nat) :
    normalizedHeading rev (normalizedHeading rev h)=h := by
  cases rev <;> simp [normalizedHeading,mirrorHeading_involutive]

def normalizeEvent (rev : Bool) (e : Event) := if rev then mirrorEvent e else e

theorem contactEvent_port_bounds (rows : Array HyperbolicBugma.LocalGeometry.Row) (cs : List Contact) (c : Contact) :
    (∀ d,(contactEvent rows cs c).port=some d→d<4) ∧
    ((contactEvent rows cs c).cell.isNone=true→(contactEvent rows cs c).port=none) := by
  unfold contactEvent
  dsimp only
  cases hc : c.cell with
  | none=>simp [hc,bind,Option.bind]
  | some q=>
    simp only [hc,bind,Option.bind,Option.isNone_some,Bool.false_eq_true]
    split
    · simp
    · cases hp : predecessors cs c with
      | nil=>simp
      | cons v vs=>cases vs <;> simp [Pure.pure] <;> omega

theorem gaugeEvent_factor (f : Nat→Nat) (j : Nat→Fin 4) (rev : Bool) (e : Event)
    (hport : ∀ d,e.port=some d→d<4)
    (hn : e.cell.isNone=true→e.port=none) :
    gaugeEvent f (fun p h=>inverseGauge (j p) rev h) e =
      mapEvent f (fun p=>rotationOffset (j p) rev) (normalizeEvent rev e) := by
  cases he : e.cell with
  | none=>
    have hp:=hn (by simp [he])
    cases rev <;> simp [gaugeEvent,mapEvent,normalizeEvent,mirrorEvent,he,hp]
  | some p=>
    cases hp : e.port with
    | none=>cases rev <;> simp [gaugeEvent,mapEvent,normalizeEvent,mirrorEvent,he,hp]
    | some d=>
      have hd:=hport d hp
      cases rev <;> simp [gaugeEvent,mapEvent,normalizeEvent,mirrorEvent,he,hp,heading] <;> exact inverseGauge_factor _ _ hd

end HyperbolicBugma.GlobalGeometry

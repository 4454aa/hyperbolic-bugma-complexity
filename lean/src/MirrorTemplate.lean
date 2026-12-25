import FastAudit
import MirrorPorts
import RoomSweep
namespace HyperbolicBugma.MirrorTemplate
open HyperbolicBugma.Game HyperbolicBugma.Physical HyperbolicBugma.LocalGeometry
open HyperbolicBugma.RoomSweep HyperbolicBugma.MirrorPorts

/-- For arbitrary malformed heading values, leave out-of-range numbers
unchanged. The reflection is a total involution; actual valid headings
are reflected by 1↔3, 0 and 2 fixed. -/
def mirrorHeading (h : Nat) : Nat := if h<4 then mirrorAction h else h

theorem mirrorHeading_valid {h : Nat} (hh : h<4) : mirrorHeading h=mirrorAction h := by simp [mirrorHeading,hh]
theorem mirrorHeading_involutive (h : Nat) : mirrorHeading (mirrorHeading h)=h := by
  by_cases hh : h<4
  · rw [mirrorHeading_valid hh,mirrorHeading_valid (mirrorAction_lt h)]
    exact mirrorAction_involutive hh
  · simp [mirrorHeading,hh]

def mirrorEntity (a : Entity) : Entity := ⟨a.id,mirrorHeading a.h⟩
def mirrorState (s : State) : State := ⟨s.cells.map mirrorEntity,s.player,s.status⟩

theorem mirrorEntity_involutive (a : Entity) : mirrorEntity (mirrorEntity a)=a := by
  cases a with
  | mk id h=>simp [mirrorEntity,mirrorHeading_involutive]

theorem mirrorState_involutive (s : State) : mirrorState (mirrorState s)=s := by
  unfold mirrorState
  rw [Array.map_map]
  have hm : (mirrorEntity ∘ mirrorEntity)=id := by
    funext x
    exact mirrorEntity_involutive x
  rw [hm,Array.map_id]

def mirrorVertex (v : Option State) := v.map mirrorState

theorem mirrorVertex_involutive (v : Option State) : mirrorVertex (mirrorVertex v)=v := by
  cases v <;> simp [mirrorVertex,mirrorState_involutive]

theorem mirrorVertex_inj {v w : Option State} (h : mirrorVertex v=mirrorVertex w) : v=w := by
  have hh:=congrArg mirrorVertex h
  simpa [mirrorVertex_involutive] using hh

def mirrorVec (v : Vec) : Vec := ⟨v.k,neg v.x,v.y⟩

def mirrorFrame (F : Frame) : Frame :=
  ⟨mirrorVec F.c0,Vec.scale ⟨-1,0⟩ (mirrorVec F.c1),mirrorVec F.c2⟩

/-- Local north/south retain labels 0/2 under the reflecting chart;
east and west exchange labels. The transformed local frame is positive
again because the first spatial basis vector is negated. -/
def reorder (α : Type) [Inhabited α] (xs : List α) : List α := [xs[0]!,xs[3]!,xs[2]!,xs[1]!]

def mirrorRow (r : Row) : Row :=
  ⟨r.id,mirrorVec r.center,(reorder Vec r.adjacent).map mirrorVec,
    reorder (Option Nat) r.links,(reorder Nat r.orient).map mirrorHeading⟩

def mirrorEvent (ev : Event) : Event :=
  ⟨ev.cell,ev.port.map mirrorHeading,ev.rank,ev.rankEnd⟩

/-- A second real template for the reflected lock. This geometry
    uses the exact same production transition definition; it is
    not defined by transporting the answers of that transition. -/
def mirrorGeometry (g : Geometry) : Geometry :=
  ⟨g.rows.map mirrorRow,fun p port h k=>
    (g.sweep p (mirrorAction port) (mirrorAction h) k).map (List.map mirrorEvent)⟩

def mirrorResult (x : Except String (Option State)) : Except String (Option State) :=
  match x with
  | .error e=>.error e
  | .ok v=>.ok (mirrorVertex v)

theorem mirrorResult_involutive (x : Except String (Option State)) :
    mirrorResult (mirrorResult x)=x := by cases x <;> simp [mirrorResult,mirrorVertex_involutive]

end HyperbolicBugma.MirrorTemplate

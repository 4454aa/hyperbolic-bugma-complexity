import FermiEdges
import FermiTemplateSize

namespace HyperbolicBugma.FermiVerticalRoute
set_option maxRecDepth 10000
set_option maxHeartbeats 5000000
open HyperbolicBugma.Physical HyperbolicBugma.Periodic HyperbolicBugma.AddressCoefficients
open HyperbolicBugma.DistanceCoefficient HyperbolicBugma.ExactVoronoi HyperbolicBugma.QuadraticOrder
open HyperbolicBugma.FermiFieldOrder HyperbolicBugma.FermiStrip HyperbolicBugma.LorentzCone
open HyperbolicBugma.FermiAdvance HyperbolicBugma.FermiTemplateWindow HyperbolicBugma.FermiNearestRoute
open HyperbolicBugma.FermiEdges HyperbolicBugma.RoomTransport
open HyperbolicBugma.ActualCenterRoute HyperbolicBugma.MetricDiscretization

def axis (i : Nat) : LinePoint := advanceN i axisOrigin

theorem axis_d (i : Nat) : (axis i).d=Phi.one := by unfold axis; rw [advanceN_d]; rfl

def anchor (i j : Nat) : Vec := fermi (axis i) (axis j)

theorem anchor_actual (i j : Nat) : dot (anchor i j) (anchor i j)=Phi.one ∧ Future (anchor i j) := by
  refine ⟨?_,fermi_future _ _⟩
  unfold anchor
  rw [fermi_norm]
  unfold denom
  rw [axis_d,axis_d]
  decide

theorem line_one_step_dot (a : LinePoint) : lineDot a (advance a)=phi.mul (sq a.d) := by
  rw [←a.norm]
  unfold lineDot advance sq
  dsimp only
  apply phi_ext <;> simp [Phi.mul,Phi.add,Phi.sub,phi,
    Int.mul_add,Int.add_mul,Int.mul_sub,Int.sub_mul,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm] <;> omega

theorem line_axis_dot (i : Nat) : lineDot (axis i) (axis (i+1))=phi := by
  unfold axis
  rw [advanceN,line_one_step_dot,advanceN_d]
  decide

theorem vertical_edge (i j : Nat) : originalEdge (anchor i j) (anchor i (j+1)) := by
  obtain ⟨hn,hF⟩:=anchor_actual i j
  obtain ⟨hn',hF'⟩:=anchor_actual i (j+1)
  apply dot_originalEdge hn hF.1 hn' hF'.1
  unfold anchor
  rw [fermi_dot,line_axis_dot]
  have ht : lineDot (axis i) (axis i)=sq (axis i).d := (axis i).norm
  rw [ht,axis_d]
  rw [show sq Phi.one=Phi.one by decide,pmul_one,pone_mul]
  have he : Phi.one.sub Phi.one=Phi.zero := by decide
  rw [he,pmul_zero,padd_zero]

def verticalList (i : Nat) : Nat→Nat→List Vec
  | j,0=>[anchor i j]
  | j,n+1=>anchor i j::verticalList i (j+1) n

theorem vertical_length (i j n : Nat) : (verticalList i j n).length=n+1 := by
  induction n generalizing j with
  | zero=>rfl
  | succ n ih=>simp [verticalList,ih,Nat.add_comm]

theorem vertical_route (i j n : Nat) :
    Route originalEdge (anchor i j) (anchor i (j+n)) (verticalList i j n) := by
  induction n generalizing j with
  | zero=>exact Route.single _
  | succ n ih=>
    have h:=ih (j+1)
    rw [show j+1+n=j+(n+1) by omega] at h
    exact Route.cons (vertical_edge i j) h

theorem anchor_translate (i j : Nat) : anchor i j=xTranslate i (anchor 0 j) := by
  induction i with
  | zero=>rfl
  | succ i ih=>
    change fermi (advance (axis i)) (axis j)=eastBoost (xTranslate i (anchor 0 j))
    rw [fermi_advance_x]
    change eastBoost (anchor i j)=eastBoost (xTranslate i (anchor 0 j))
    rw [ih]

/-- A whole vertical segment of the exact Fermi lattice is already a
    genuine original-lattice path, not just a chart tube. -/
theorem vertical_template (i j n : Nat) :
    verticalList i j n=(verticalList 0 j n).map (xTranslate i) := by
  induction n generalizing j with
  | zero=>
    change [anchor i j]=[xTranslate i (anchor 0 j)]
    rw [anchor_translate i j]
  | succ n ih=>
    change anchor i j::verticalList i (j+1) n=
      xTranslate i (anchor 0 j)::((verticalList 0 (j+1) n).map (xTranslate i))
    rw [anchor_translate i j,ih]

end HyperbolicBugma.FermiVerticalRoute

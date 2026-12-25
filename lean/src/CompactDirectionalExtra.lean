import CompactDirectionalDefs
import CompactWallData
namespace HyperbolicBugma.ReadAudit
open HyperbolicBugma.Game HyperbolicBugma.Physical HyperbolicBugma.LocalGeometry
open HyperbolicBugma.RoomSweep HyperbolicBugma.RoomTransport
open HyperbolicBugma.GlobalTransport HyperbolicBugma.GuardGeometry
open HyperbolicBugma.LockCheck

def compactExtraQuerySet := centersSet (compactCore++compactWalls++compactExtraWalls)
def compactExtraQueryB (v : Vec) : Bool := compactExtraQuerySet.contains v

def compactDExtra (p d : Nat) : Bool :=
  p<lockRows.size && d<4 && compactExtraQueryB lockRows[p]!.adjacent[d]!

def compactSweepQExtra (p port h k : Nat) : Bool :=
  p<lockRows.size && port<4 && h<4 &&
  if k==1 then
    (canonical 1 touched1).all (fun e=>compactExtraQueryB (baseTransform lockRows[p]! port h e.center))
  else if k==2 then
    (canonical 2 touched2).all (fun e=>compactExtraQueryB (baseTransform lockRows[p]! port h e.center))
  else false

theorem compactExtraQueryB_correct (v : Vec) :
    compactExtraQueryB v=true ↔ (v∈compactCore ∨ v∈compactWalls) ∨ v∈compactExtraWalls := by
  simp only [compactExtraQueryB,compactExtraQuerySet,centersSet_contains,List.contains_iff_mem,List.mem_append]

theorem compactDExtra_sound {p d : Nat} (h : compactDExtra p d=true) :
    p<lockRows.size ∧ d<4 ∧
    ((lockRows[p]!.adjacent[d]!∈compactCore ∨ lockRows[p]!.adjacent[d]!∈compactWalls) ∨ lockRows[p]!.adjacent[d]!∈compactExtraWalls) := by
  simp only [compactDExtra,Bool.and_eq_true,decide_eq_true_eq] at h
  exact ⟨h.1.1,h.1.2,(compactExtraQueryB_correct _).mp h.2⟩

theorem compactSweepQExtra_sound1 {p port h : Nat} (hc : compactSweepQExtra p port h 1=true) :
    ∀ e∈canonical 1 touched1,
      (baseTransform lockRows[p]! port h e.center∈compactCore ∨ baseTransform lockRows[p]! port h e.center∈compactWalls) ∨
      baseTransform lockRows[p]! port h e.center∈compactExtraWalls := by
  simp only [compactSweepQExtra,Bool.and_eq_true,decide_eq_true_eq,beq_self_eq_true,if_true] at hc
  exact fun e he=>(compactExtraQueryB_correct _).mp (List.all_eq_true.mp hc.2 e he)

theorem compactSweepQExtra_sound2 {p port h : Nat} (hc : compactSweepQExtra p port h 2=true) :
    ∀ e∈canonical 2 touched2,
      (baseTransform lockRows[p]! port h e.center∈compactCore ∨ baseTransform lockRows[p]! port h e.center∈compactWalls) ∨
      baseTransform lockRows[p]! port h e.center∈compactExtraWalls := by
  simp only [compactSweepQExtra,Bool.and_eq_true,decide_eq_true_eq,show (2==1)=false by decide,
    Bool.false_eq_true,if_false,beq_self_eq_true,if_true] at hc
  exact fun e he=>(compactExtraQueryB_correct _).mp (List.all_eq_true.mp hc.2 e he)

end HyperbolicBugma.ReadAudit

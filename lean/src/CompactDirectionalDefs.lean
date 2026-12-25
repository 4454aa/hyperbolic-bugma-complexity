import DirectionalReadAudit
import CompactReadAudit
import LockPlacement
import GuardMembership
namespace HyperbolicBugma.ReadAudit
open HyperbolicBugma.Game HyperbolicBugma.Physical HyperbolicBugma.LocalGeometry
open HyperbolicBugma.RoomSweep HyperbolicBugma.RoomTransport
open HyperbolicBugma.GlobalTransport HyperbolicBugma.GuardGeometry
open HyperbolicBugma.LockCheck

def compactQuerySet := centersSet (compactCore++compactWalls)
def compactQueryB (v : Vec) : Bool := compactQuerySet.contains v

/-- Exact old guard: all directions looked up against the 255 open
    core and the 331 walls certified by the original placement. -/
def compactD (p d : Nat) : Bool :=
  p<lockRows.size && d<4 && compactQueryB lockRows[p]!.adjacent[d]!

def compactDPlus (p d : Nat) : Bool :=
  p<lockRows.size && d<4 && !([(238,2),(244,3),(250,3),(256,0)] : List (Nat×Nat)).contains (p,d)

def compactSweepQ (p port h k : Nat) : Bool :=
  p<lockRows.size && port<4 && h<4 &&
  if k==1 then
    (canonical 1 touched1).all (fun e=>compactQueryB (baseTransform lockRows[p]! port h e.center))
  else if k==2 then
    (canonical 2 touched2).all (fun e=>compactQueryB (baseTransform lockRows[p]! port h e.center))
  else false

theorem compactQueryB_correct (v : Vec) :
    compactQueryB v=true ↔ v∈compactCore ∨ v∈compactWalls := by
  simp only [compactQueryB,compactQuerySet,centersSet_contains,List.contains_iff_mem,List.mem_append]

theorem compactD_sound {p d : Nat} (h : compactD p d=true) :
    p<lockRows.size ∧ d<4 ∧
    (lockRows[p]!.adjacent[d]!∈compactCore ∨ lockRows[p]!.adjacent[d]!∈compactWalls) := by
  simp only [compactD,Bool.and_eq_true,decide_eq_true_eq] at h
  exact ⟨h.1.1,h.1.2,(compactQueryB_correct _).mp h.2⟩

theorem compactSweepQ_sound1 {p port h : Nat} (hc : compactSweepQ p port h 1=true) :
    ∀ e∈canonical 1 touched1,
      baseTransform lockRows[p]! port h e.center∈compactCore ∨
      baseTransform lockRows[p]! port h e.center∈compactWalls := by
  simp only [compactSweepQ,Bool.and_eq_true,decide_eq_true_eq,beq_self_eq_true,if_true] at hc
  exact fun e he=>(compactQueryB_correct _).mp (List.all_eq_true.mp hc.2 e he)

theorem compactSweepQ_sound2 {p port h : Nat} (hc : compactSweepQ p port h 2=true) :
    ∀ e∈canonical 2 touched2,
      baseTransform lockRows[p]! port h e.center∈compactCore ∨
      baseTransform lockRows[p]! port h e.center∈compactWalls := by
  simp only [compactSweepQ,Bool.and_eq_true,decide_eq_true_eq,show (2==1)=false by decide,
    Bool.false_eq_true,if_false,beq_self_eq_true,if_true] at hc
  exact fun e he=>(compactQueryB_correct _).mp (List.all_eq_true.mp hc.2 e he)

def compactDRead (D : Nat→Nat→Bool) (Q : Nat→Nat→Nat→Nat→Bool) (r : Seed) (rev : Bool) : Bool :=
  let g:=compactGeometry
  match if rev then reverseSeed g r else some r.state with
  | none=>false
  | some root=>auditReadsD D Q compactR g root rev compactCut

end HyperbolicBugma.ReadAudit

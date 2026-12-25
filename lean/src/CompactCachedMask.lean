import CompactDirectionalExtra
import EmptyFastBridge
namespace HyperbolicBugma.ReadAudit
open HyperbolicBugma.Game HyperbolicBugma.Physical HyperbolicBugma.LocalGeometry
open HyperbolicBugma.RoomSweep HyperbolicBugma.RoomTransport HyperbolicBugma.GlobalTransport
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

theorem canonicalTwo_eq : canonical 2 touched2=events2 := by native_decide

def sweepQFast (query : Vec→Bool) (p port h k : Nat) : Bool :=
  p<lockRows.size && port<4 && h<4 &&
  if k==1 then events1.all (fun e=>query (baseTransform lockRows[p]! port h e.center))
  else if k==2 then events2.all (fun e=>query (baseTransform lockRows[p]! port h e.center))
  else false

theorem compactSweepQ_fast : compactSweepQ=sweepQFast compactQueryB := by
  funext p d h k
  simp only [compactSweepQ,sweepQFast,HyperbolicBugma.EmptyFastBridge.contacts_canonical,canonicalTwo_eq]

theorem compactSweepQExtra_fast : compactSweepQExtra=sweepQFast compactExtraQueryB := by
  funext p d h k
  simp only [compactSweepQExtra,sweepQFast,HyperbolicBugma.EmptyFastBridge.contacts_canonical,canonicalTwo_eq]

abbrev QTable := Array (Array (Array (Array Bool)))
def makeQTable (query : Vec→Bool) : QTable :=
  Array.ofFn (fun p : Fin lockRows.size=>
    Array.ofFn (fun d : Fin 4=>
      Array.ofFn (fun h : Fin 4=>
        Array.ofFn (fun k : Fin 2=>sweepQFast query p.val d.val h.val (k.val+1)))))

def strictQTable := makeQTable compactQueryB
def extraQTable := makeQTable compactExtraQueryB

def lookupQ (table : QTable) (p d h k : Nat) : Bool :=
  if p<lockRows.size && d<4 && h<4 && (k==1 || k==2) then table[p]![d]![h]![k-1]! else false

theorem lookupQ_correct (query : Vec→Bool) (p d h k : Nat) :
    lookupQ (makeQTable query) p d h k=sweepQFast query p d h k := by
  unfold lookupQ
  by_cases hp : p<lockRows.size
  · by_cases hd : d<4
    · by_cases hh : h<4
      · by_cases hk : k=1
        · subst k
          simp [hp,hd,hh,makeQTable,sweepQFast,getElem!_pos]
        · by_cases hk' : k=2
          · subst k
            simp [hp,hd,hh,makeQTable,sweepQFast,getElem!_pos]
          · simp [hp,hd,hh,hk,hk',sweepQFast]
      · simp [hp,hd,hh,sweepQFast]
    · simp [hp,hd,sweepQFast]
  · simp [hp,sweepQFast]

def compactQCached := lookupQ strictQTable
def compactQExtraCached := lookupQ extraQTable

theorem compactQCached_eq : compactQCached=compactSweepQ := by
  funext p d h k
  rw [compactSweepQ_fast]
  exact lookupQ_correct _ _ _ _ _
theorem compactQExtraCached_eq : compactQExtraCached=compactSweepQExtra := by
  funext p d h k
  rw [compactSweepQExtra_fast]
  exact lookupQ_correct _ _ _ _ _
end HyperbolicBugma.ReadAudit

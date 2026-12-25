import TimerGeometryCore
import CompactGaugeFast
import PeriodicStock
import CompactStockHearts
import GoalIsolation
namespace HyperbolicBugma.GlobalTransport
open HyperbolicBugma.Game HyperbolicBugma.LockCheck HyperbolicBugma.LocalGeometry
open HyperbolicBugma.Physical HyperbolicBugma.Periodic HyperbolicBugma.GlobalGeometry HyperbolicBugma.RoomSweep
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
attribute [local irreducible] lockRows

/-- The actual paired.js recipe places clean stock (b,t,atPort)=(1,0,1)
on the first lock of every layer and (0,1,1) on the second. -/
def initialCompactSeed (b : Nat) : Seed := if b==0 then clean[9]! else clean[5]!
theorem initial_seed_checked : (List.range 2).all (fun b=>
    let r:=initialCompactSeed b
    seeds.contains r && clean.contains r &&
      r.atPort==1 && r.b==(if b==0 then 1 else 0) &&
      r.t==(if b==0 then 0 else 1))=true := by native_decide

theorem initial_seed_mem {b : Nat} (hb : b<2) : initialCompactSeed b∈seeds := by
  have h:=List.all_eq_true.mp initial_seed_checked b (List.mem_range.mpr hb)
  simp only [Bool.and_eq_true] at h
  exact List.contains_iff_mem.mp h.1.1.1.1

def placedStock (n l b : Nat) (r : Seed) : List (Nat×Nat×Nat) :=
  (LongLock.oldStock r).entities.map (fun (q,id,h)=>
    (compactIndex n l b q,id,compactHeading n l b q h))
def initialPlacedStock (n : Nat) : List (Nat×Nat×Nat) :=
  (List.range (2*n)).flatMap (fun i=>placedStock n (i/2) (i%2) (initialCompactSeed (i%2)))

theorem placed_stock_heart {n l b : Nat} {r : Seed} (hr : r∈seeds)
    {v id h : Nat} (hx : (v,id,h)∈placedStock n l b r) : heart id=true ∧ h<4 := by
  obtain ⟨⟨q,j,k⟩,hm,he⟩:=List.mem_map.mp hx
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl,rfl,rfl⟩:=he
  exact ⟨(compact_stock_heart hr hm).1,inverseGauge_lt _ _ _⟩

theorem initial_placed_hearts {n v id h : Nat} (hx : (v,id,h)∈initialPlacedStock n) :
    heart id=true ∧ h<4 := by
  obtain ⟨i,hi,hm⟩:=List.mem_flatMap.mp hx
  exact placed_stock_heart (initial_seed_mem (by omega : i%2<2)) hm

/-- This is the literal ordered state-object data of the paired
construction, up to the proved exact per-cell heading gauge, and not
an abstract bit-stock state. The start object numbers are from cut 1. -/
def initialCarrierObjects (n : Nat) : List (Nat×Nat×Nat) :=
  [(compactIndex n 0 0 240,1,compactHeading n 0 0 240 1),
    (compactIndex n 0 0 241,103,compactHeading n 0 0 241 1)]


def initialGoalObjects (n : Nat) : Option (List (Nat×Nat×Nat)) := do
  let T:=periodicAtlas n
  let (a,_) ← posesOf T goalCells[0]! goalCells[1]!
  let (v,vh) ← step (timerInitialGeometry n) (a/4) (a%4)
  return [(a/4,11,a%4),(v,101,vh)]

def initialTimerObjects (n : Nat) : Option (List (Nat×Nat×Nat)) := do
  let gs ← initialGoalObjects n
  return initialCarrierObjects n++initialPlacedStock n++gs

def initialTimerState (n : Nat) : Option State := do
  let objects ← initialTimerObjects n
  return objects.foldl (fun s (p,id,h)=>write s p id h)
    ⟨Array.replicate (periodicAtlas n).rows.size default,compactIndex n 0 0 240,0⟩

end HyperbolicBugma.GlobalTransport

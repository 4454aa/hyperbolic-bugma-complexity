import StockLabels
import TimerSentinel
import CutSlots
import ReplantInventory
namespace HyperbolicBugma.GlobalTransport
open HyperbolicBugma.Game HyperbolicBugma.LockCheck HyperbolicBugma.LocalGeometry
open HyperbolicBugma.Physical HyperbolicBugma.Periodic HyperbolicBugma.GlobalGeometry
open HyperbolicBugma.ReadAudit HyperbolicBugma.MirrorTemplate HyperbolicBugma.DamageFrame
open HyperbolicBugma.RemoteSettlement HyperbolicBugma.CellList
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

/-- A live cut state carries concrete seed representatives, not merely
the two logical bits of each dormant lock. -/
structure TimerCutData (n : Nat) where
  get : Nat→Seed
  l : Nat
  b : Nat
  j : Nat
  rev : Bool
  root : Game.State
  c : CompactCarrier
  e : Nat
  eh : Nat
  v : Nat
  vh : Nat
  hvalid : StockValid n get
  hl : l<n
  hb : b<2
  hj : j<4
  hport : (get (2*l+b)).atPort=j
  hroot : compactTwinRoot (get (2*l+b)) rev=some root
  hc : compactCarrierOf root=some c
  hgoal : GoalLabels n e eh v vh

def TimerCutData.seed {n : Nat} (d : TimerCutData n) := d.get (2*d.l+d.b)
def TimerCutData.goal {n : Nat} (d : TimerCutData n) := goalObjects d.e d.eh d.v d.vh
def TimerCutData.phys {n : Nat} (d : TimerCutData n) : Game.State :=
  timerBoard n d.get (compactIndex n d.l d.b d.c.p) (mapObjects n d.l d.b d.c.objects) d.goal
def TimerCutData.abs {n : Nat} (d : TimerCutData n) : RecursivePhysical.State n :=
  logicalBoard n d.get d.l d.b d.j
def TimerCutData.clean {n : Nat} (d : TimerCutData n) : Prop :=
  ∀ i<2*n,d.get i∈LockCheck.clean

theorem TimerCutData.seed_mem {n : Nat} (d : TimerCutData n) : d.seed∈seeds :=
  d.hvalid _ (by have := d.hl;have := d.hb;omega)

theorem TimerCutData.carrier_regions {n : Nat} (d : TimerCutData n) :
    compactR d.c.p=true ∧ compactR d.c.v=true := by
  obtain ⟨c,hc,_,_,_,_,_,hp,hv,_,_,_,_,_⟩:=carrier_stock_sound d.seed_mem d.hroot
  have he : c=d.c := Option.some.inj (hc.symm.trans d.hc)
  subst c
  exact ⟨hp,hv⟩

theorem TimerCutData.related {n : Nat} (hn : 3≤n) (d : TimerCutData n) :
    related (fun q=>compactR q=true) (compactIndex n d.l d.b) (compactOff n d.l d.b)
      (normalizedRoot d.b d.root) d.phys :=
  timerBoard_root_related hn d.hl d.hb d.hvalid rfl d.hroot d.hc
    (fun o ho q hq=>goal_region_absent hn d.hl d.hb d.hgoal hq o ho)

theorem TimerCutData.sentinel {n : Nat} (d : TimerCutData n) :
    Sentinel (timerInitialGeometry n) d.phys d.e d.eh d.v d.vh :=
  timerBoard_sentinel d.hvalid (mapped_carrier_no_enemy n d.l d.b d.c) d.hgoal

theorem TimerCutData.goalOutside {n : Nat} (hn : 3≤n) (d : TimerCutData n) :
    ¬imageRegion compactR (compactIndex n d.l d.b) d.e ∧
    ¬imageRegion compactR (compactIndex n d.l d.b) d.v :=
  HyperbolicBugma.GlobalTransport.goalOutside hn d.hl d.hb d.hgoal

theorem TimerCutData.carrier_cut {n : Nat} (d : TimerCutData n) :
    d.c.p=cuts[d.j]!.p := by
  obtain ⟨c,hc,_,_,_,hp,_,_,_,_,_,_,_,_⟩:=carrier_stock_sound d.seed_mem d.hroot
  have he : c=d.c := Option.some.inj (hc.symm.trans d.hc)
  subst c
  simpa [TimerCutData.seed,d.hport] using hp

theorem TimerCutData.player_port {n : Nat} (d : TimerCutData n) :
    d.phys.player=compactIndex n d.l d.b cuts[d.j]!.p := by
  unfold TimerCutData.phys
  rw [timerBoard_player,d.carrier_cut]

theorem TimerCutData.player_center {n : Nat} (hn : 3≤n) (d : TimerCutData n) :
    (pFrames n)[d.phys.player]!.c0=portPoint false d.l (4*d.b+d.j) := by
  rw [d.player_port]
  exact (compact_cut_centers hn d.hl d.hb d.hj).1

theorem initialSeed_atPort : (initialCompactSeed 0).atPort=1 := by native_decide
theorem initialCutCarrier_eq : normalCutCarrier 1=⟨240,1,241,1⟩ := by native_decide

def initCutData (n : Nat) (hn : 3≤n) (e eh v vh : Nat)
    (hgoal : GoalLabels n e eh v vh) : TimerCutData n where
  get := fun i=>initialCompactSeed (i%2)
  l := 0
  b := 0
  j := 1
  rev := false
  root := (initialCompactSeed 0).state
  c := normalCutCarrier 1
  e := e
  eh := eh
  v := v
  vh := vh
  hvalid := fun _ _=>initial_seed_mem (by omega)
  hl := by omega
  hb := by decide
  hj := by decide
  hport := initialSeed_atPort
  hroot := rfl
  hc := by rw [←initialSeed_atPort];exact compact_normal_carrier (initial_seed_mem (by decide : 0<2))
  hgoal := hgoal

theorem initCutData_exact {n : Nat} (hn : 3≤n) {e eh v vh : Nat}
    (hgoal : GoalLabels n e eh v vh)
    (h : initialGoalObjects n=some (goalObjects e eh v vh)) :
    initialTimerState n=some (initCutData n hn e eh v vh hgoal).phys := by
  rw [goal_seed_is_initial h]
  congr 1

theorem initCutData_clean {n : Nat} (hn : 3≤n) {e eh v vh : Nat} (hgoal : GoalLabels n e eh v vh) :
    (initCutData n hn e eh v vh hgoal).clean := by
  intro i hi
  have hmem : i%2<2:=by omega
  have h:=List.all_eq_true.mp initial_seed_checked (i%2) (List.mem_range.mpr hmem)
  simp only [Bool.and_eq_true] at h
  exact List.contains_iff_mem.mp h.1.1.1.2

theorem initCutData_abs {n : Nat} (hn : 3≤n) {e eh v vh : Nat} (hgoal : GoalLabels n e eh v vh) :
    (initCutData n hn e eh v vh hgoal).abs=RecursivePhysical.left n :=
  logical_initial n

theorem timer_initial_cut {n : Nat} (hn : 3≤n) :
    ∃ d : TimerCutData n,initialTimerState n=some d.phys ∧
      d.abs=RecursivePhysical.left n ∧ d.clean := by
  obtain ⟨e,eh,v,vh,hgoal,h⟩:=initial_goal_labels n
  let d:=initCutData n hn e eh v vh hgoal
  exact ⟨d,initCutData_exact hn hgoal h,initCutData_abs hn hgoal,initCutData_clean hn hgoal⟩

end HyperbolicBugma.GlobalTransport

import GoalInitialDisjoint
import CellList
import RemoteSettlement
import PeriodicCutCore
namespace HyperbolicBugma.GlobalTransport
open HyperbolicBugma.Game HyperbolicBugma.Physical HyperbolicBugma.LocalGeometry
open HyperbolicBugma.RoomTransport HyperbolicBugma.RoomSweep HyperbolicBugma.GlobalGeometry
open HyperbolicBugma.Periodic HyperbolicBugma.ReadAudit HyperbolicBugma.LockCheck
open HyperbolicBugma.CellList HyperbolicBugma.RemoteSettlement
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000
attribute [local irreducible] compactIndex compactFrames pFrames lockFrame initialPlacedStock

def seedHero (n : Nat) := compactIndex n 0 0 240
def seedHeart (n : Nat) := compactIndex n 0 0 241
def seedHeroHeading (n : Nat) := compactHeading n 0 0 240 1
def seedHeartHeading (n : Nat) := compactHeading n 0 0 241 1

def goalSeedList (n e eh v vh : Nat) : List Object :=
  initialCarrierObjects n++initialPlacedStock n++[(e,11,eh),(v,101,vh)]

def goalSeedState (n e eh v vh : Nat) : State :=
  (goalSeedList n e eh v vh).foldl install
    ⟨Array.replicate (periodicAtlas n).rows.size default,seedHero n,0⟩

theorem goal_seed_is_initial {n e eh v vh : Nat}
    (h : initialGoalObjects n=some [(e,11,eh),(v,101,vh)]) :
    initialTimerState n=some (goalSeedState n e eh v vh) := by
  unfold initialTimerState initialTimerObjects goalSeedState goalSeedList
  simp only [h,bind,Option.bind,Pure.pure]
  rfl

theorem seed_state_size (n e eh v vh : Nat) :
    (goalSeedState n e eh v vh).cells.size=(pFrames n).size := by
  unfold goalSeedState
  rw [fold_install_size,Array.size_replicate,periodic_rows_size]

theorem seed_state_player (n e eh v vh : Nat) :
    (goalSeedState n e eh v vh).player=seedHero n := by
  unfold goalSeedState;rw [fold_install_player]
theorem seed_state_status (n e eh v vh : Nat) :
    (goalSeedState n e eh v vh).status=0 := by
  unfold goalSeedState;rw [fold_install_status]

theorem seed_state_read {n e eh v vh q : Nat} (hq : q<(pFrames n).size) :
    (goalSeedState n e eh v vh).cells[q]! =objectCell (goalSeedList n e eh v vh) q := by
  unfold goalSeedState
  exact initial_read _ _ _ _ (by rwa [periodic_rows_size])

theorem seed_goal_enemy_read {n e eh v vh : Nat} (he : e<(pFrames n).size)
    (hev : e≠v) :
    (goalSeedState n e eh v vh).cells[e]! =⟨11,eh⟩ := by
  rw [seed_state_read he]
  simp [goalSeedList,objectCell,List.foldl_append,readObj,objEntity,Ne.symm hev]

theorem seed_goal_support_read {n e eh v vh : Nat} (hv : v<(pFrames n).size) :
    (goalSeedState n e eh v vh).cells[v]! =⟨101,vh⟩ := by
  rw [seed_state_read hv]
  simp [goalSeedList,objectCell,List.foldl_append,readObj,objEntity]

theorem readObj_preserves_noEnemy {q : Nat} {a : Entity} (ha : enemy a.id=false)
    (xs : List Object) (hq : ∀ o∈xs,o.1=q→enemy o.2.1=false) :
    enemy (xs.foldl (readObj q) a).id=false := by
  induction xs generalizing a with
  | nil=>exact ha
  | cons o os ih=>
    rw [List.foldl_cons]
    apply ih _ (fun v hv=>hq v (List.mem_cons_of_mem _ hv))
    unfold readObj
    split
    · rename_i he
      exact hq o (by simp) he
    · exact ha

theorem seed_no_other_enemy {n e eh v vh q : Nat} (hq : q<(pFrames n).size) (hne : q≠e) :
    enemy (goalSeedState n e eh v vh).cells[q]!.id=false := by
  rw [seed_state_read hq]
  unfold objectCell
  apply readObj_preserves_noEnemy (by decide)
  intro o hm ho
  unfold goalSeedList at hm
  rcases List.mem_append.mp hm with hm|hm
  · rcases List.mem_append.mp hm with hm|hm
    · simp only [initialCarrierObjects,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hm
      rcases hm with rfl|rfl <;> rfl
    · rcases o with ⟨p,id,h⟩
      exact heart_not_enemy (initial_placed_hearts hm).1
  · simp only [List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hm
    rcases hm with rfl|rfl
    · exact False.elim (hne ho.symm)
    · rfl

theorem goal_seed_sentinel {n e eh v vh : Nat}
    (he : e<(pFrames n).size) (hv : v<(pFrames n).size) (hev : e≠v)
    (hstep : step (timerInitialGeometry n) e eh=some (v,vh)) :
    Sentinel (timerInitialGeometry n) (goalSeedState n e eh v vh) e eh v vh := by
  refine ⟨?_,by rwa [seed_state_size],by rwa [seed_state_size],hev,
    seed_goal_enemy_read he hev,seed_goal_support_read hv,hstep,?_⟩
  · change 0<(periodicAtlas n).rows.size
    rw [periodic_rows_size];omega
  · intro q hq hqE
    by_cases heq : q=e
    · exact heq
    · have hqB : q<(pFrames n).size := by rwa [seed_state_size] at hq
      rw [seed_no_other_enemy hqB heq] at hqE
      contradiction

/-- All depths have their literal initialized board and exactly one
live enemy with its true 101 support; no assumption on other hearts. -/
theorem initial_timer_sentinel (n : Nat) :
    ∃ s e eh v vh,initialTimerState n=some s ∧
      s.player=seedHero n ∧ s.status=0 ∧ s.cells.size=(pFrames n).size ∧
      Sentinel (timerInitialGeometry n) s e eh v vh := by
  obtain ⟨e,eh,v,vh,he,hv,_,_,heC,hvC,hstep,hGoal⟩:=goal_initial_exact n
  let s:=goalSeedState n e eh v vh
  exact ⟨s,e,eh,v,vh,goal_seed_is_initial hGoal,
    seed_state_player _ _ _ _ _,seed_state_status _ _ _ _ _,seed_state_size _ _ _ _ _,
    goal_seed_sentinel he hv (goal_slot_distinct heC hvC) hstep⟩

end HyperbolicBugma.GlobalTransport

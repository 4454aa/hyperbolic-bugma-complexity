import TimerBoardUpdate
import GoalInitialState
namespace HyperbolicBugma.GlobalTransport
open HyperbolicBugma.Game HyperbolicBugma.LockCheck HyperbolicBugma.LocalGeometry
open HyperbolicBugma.Physical HyperbolicBugma.GlobalGeometry HyperbolicBugma.Periodic
open HyperbolicBugma.RemoteSettlement HyperbolicBugma.CellList HyperbolicBugma.ReadAudit
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000
attribute [local irreducible] compactIndex compactFrames lockRows seeds clean cuts

def goalObjects (e eh v vh : Nat) : List Object := [(e,11,eh),(v,101,vh)]
def GoalLabels (n e eh v vh : Nat) : Prop :=
    e<(pFrames n).size ∧ v<(pFrames n).size ∧ eh<4 ∧ vh<4 ∧
    (pFrames n)[e]!.c0=goalCells[0]! ∧ (pFrames n)[v]!.c0=goalCells[1]! ∧
    step (timerInitialGeometry n) e eh=some (v,vh)

theorem initial_goal_labels (n : Nat) : ∃ e eh v vh,
    GoalLabels n e eh v vh ∧ initialGoalObjects n=some (goalObjects e eh v vh) := by
  obtain ⟨e,eh,v,vh,he,hv,hh,hh',heC,hvC,hstep,ho⟩:=goal_initial_exact n
  exact ⟨e,eh,v,vh,⟨he,hv,hh,hh',heC,hvC,hstep⟩,ho⟩

theorem goal_region_absent {n l b q e eh v vh : Nat}
    (hn : 3≤n) (hl : l<n) (hb : b<2) (hgoal : GoalLabels n e eh v vh)
    (hq : compactR q=true) :
    ∀ o∈goalObjects e eh v vh,o.1≠compactIndex n l b q := by
  have hd:=compact_goal_slot_disjoint hn hl hb (compactR_slot hq) hgoal.2.2.2.2.1 hgoal.2.2.2.2.2.1
  intro o ho
  simp only [goalObjects,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at ho
  rcases ho with rfl|rfl
  · exact hd.1.symm
  · exact hd.2.symm

theorem goalOutside {n l b e eh v vh : Nat}
    (hn : 3≤n) (hl : l<n) (hb : b<2) (hgoal : GoalLabels n e eh v vh) :
    ¬imageRegion compactR (compactIndex n l b) e ∧ ¬imageRegion compactR (compactIndex n l b) v := by
  constructor
  · rintro ⟨q,hq,he⟩
    exact goal_region_absent hn hl hb hgoal hq (e,11,eh) (by simp [goalObjects]) he.symm
  · rintro ⟨q,hq,he⟩
    exact goal_region_absent hn hl hb hgoal hq (v,101,vh) (by simp [goalObjects]) he.symm

theorem stockList_no_enemy {n : Nat} {get : Nat→Seed} (hg : StockValid n get)
    {o : Object} (ho : o∈stockList n get) : enemy o.2.1=false := by
  obtain ⟨i,hi,hm⟩:=List.mem_flatMap.mp ho
  rcases o with ⟨q,id,h⟩
  exact heart_not_enemy (placed_stock_heart (hg i (List.mem_range.mp hi)) hm).1

theorem timerBoard_goal_enemy {n p e eh v vh : Nat} {get : Nat→Seed} {carry : List Object}
    (he : e<(periodicAtlas n).rows.size) (hne : e≠v) :
    (timerBoard n get p carry (goalObjects e eh v vh)).cells[e]! =⟨11,eh⟩ := by
  unfold timerBoard
  rw [initial_read _ _ _ _ he]
  simp [objectCell,goalObjects,List.foldl_append,readObj,objEntity,Ne.symm hne]

theorem timerBoard_goal_support {n p e eh v vh : Nat} {get : Nat→Seed} {carry : List Object}
    (hv : v<(periodicAtlas n).rows.size) :
    (timerBoard n get p carry (goalObjects e eh v vh)).cells[v]! =⟨101,vh⟩ := by
  unfold timerBoard
  rw [initial_read _ _ _ _ hv]
  simp [objectCell,goalObjects,List.foldl_append,readObj,objEntity]

theorem timerBoard_other_no_enemy {n p e eh v vh q : Nat} {get : Nat→Seed} {carry : List Object}
    (hg : StockValid n get) (hc : ∀ o∈carry,enemy o.2.1=false)
    (hq : q<(periodicAtlas n).rows.size) (hne : q≠e) :
    enemy (timerBoard n get p carry (goalObjects e eh v vh)).cells[q]!.id=false := by
  unfold timerBoard
  rw [initial_read _ _ _ _ hq]
  unfold objectCell
  apply readObj_preserves_noEnemy (by decide)
  intro o hm ho
  rcases List.mem_append.mp hm with hm|hm
  · rcases List.mem_append.mp hm with hm|hm
    · exact hc o hm
    · exact stockList_no_enemy hg hm
  · simp only [goalObjects,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hm
    rcases hm with rfl|rfl
    · exact False.elim (hne ho.symm)
    · rfl

theorem timerBoard_sentinel {n p e eh v vh : Nat} {get : Nat→Seed} {carry : List Object}
    (hg : StockValid n get) (hc : ∀ o∈carry,enemy o.2.1=false)
    (hgoal : GoalLabels n e eh v vh) :
    Sentinel (timerInitialGeometry n) (timerBoard n get p carry (goalObjects e eh v vh)) e eh v vh := by
  obtain ⟨he,hv,hh,hh',heC,hvC,hstep⟩:=hgoal
  have he' : e<(periodicAtlas n).rows.size := by rwa [periodic_rows_size]
  have hv' : v<(periodicAtlas n).rows.size := by rwa [periodic_rows_size]
  have hne:=goal_slot_distinct heC hvC
  refine ⟨?_,by rwa [timerBoard_size],by rwa [timerBoard_size],hne,
    timerBoard_goal_enemy he' hne,timerBoard_goal_support hv',hstep,?_⟩
  · change 0<(periodicAtlas n).rows.size; omega
  · intro q hq hE
    by_cases heq:q=e
    · exact heq
    · rw [timerBoard_size] at hq
      rw [timerBoard_other_no_enemy hg hc hq heq] at hE
      contradiction

theorem mapped_carrier_no_enemy (n l b : Nat) (c : CompactCarrier) :
    ∀ o∈mapObjects n l b c.objects,enemy o.2.1=false := by
  intro o ho
  obtain ⟨q,hq,rfl⟩:=List.mem_map.mp ho
  simp only [CompactCarrier.objects,List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl|rfl <;> rfl

end HyperbolicBugma.GlobalTransport

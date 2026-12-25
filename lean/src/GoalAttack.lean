import CarrierActions
import RemoteSettlement
import EmptyScanLocal

namespace HyperbolicBugma.GoalAttack
open HyperbolicBugma.Game HyperbolicBugma.TransitionFrame HyperbolicBugma.RawCarrier
open HyperbolicBugma.CarrierActions HyperbolicBugma.RemoteSettlement HyperbolicBugma.WriteFrame

theorem clear_outside_total {s : State} {q j : Nat} (hn : q≠j) :
    (clear s q).cells[j]! = s.cells[j]! := by
  by_cases hj : j<s.cells.size
  · exact write_outside hj hn
  · have hj' : (clear s q).cells.size≤j := by rw [clear_size];omega
    rw [Array.getElem!_eq_getD,Array.getElem!_eq_getD,
      Array.getD_eq_getD_getElem?,Array.getD_eq_getD_getElem?,
      Array.getElem?_eq_none hj',Array.getElem?_eq_none (by omega : s.cells.size≤j)]

theorem clear_id_zero {s : State} {q : Nat} : (clear s q).cells[q]!.id=0 := by
  by_cases hq : q<s.cells.size
  · rw [clear,write_read hq];simp
  · have hq' : (clear s q).cells.size≤q := by rw [clear_size];omega
    rw [Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,Array.getElem?_eq_none hq']
    rfl

/-- Erasing an object never converts an already stopped scan into a
longer chain. This includes the case where the erased cell was its
first rejected board read. -/
theorem nil_scan_clear {s : State} {q : Nat} {xs : List (Nat×Nat)} {c : Option Nat}
    (h : scanAux s xs c=[]) : scanAux (clear s q) xs c=[] := by
  cases xs with
  | nil=>rfl
  | cons z zs=>
    rcases z with ⟨a,ah⟩
    by_cases he : q=a
    · subst q
      simp [scanAux,clear_id_zero,heart]
    · exact EmptyScanLocal.stopped_scan_invariant s (clear s q) _ c h (by
          intro x hx
          simp at hx
          subst x
          exact (clear_outside_total he).symm)

/-- Clearing any cell other than a player and its sole 103 heart
preserves the entire single-heart scan. -/
theorem scan103_clear {g : Geometry} {s : State} {p h a ah q : Nat}
    (hf : 0<g.rows.size)
    (hp : s.cells[p]!.id=1) (hh : s.cells[p]!.h=h)
    (ha : s.cells[a]!.id=103) (hah : s.cells[a]!.h=ah)
    (ht : step g p h=some (a,ah)) (hs : scan g s p=[(a,ah,103)])
    (hqp : q≠p) (hqa : q≠a) :
    scan g (clear s q) p=[(a,ah,103)] := by
  obtain ⟨rest,hr⟩:=ray_head_of_step hf ht
  have htail : scanAux s rest (some 10)=[] := by
    simpa [scan,hp,hh,hr,scanAux,ha,hah,heart] using hs
  have hnil := nil_scan_clear (q:=q) htail
  have hp' := clear_outside_total (s:=s) hqp
  have ha' := clear_outside_total (s:=s) hqa
  simp [scan,hp',ha',hp,hh,hr,scanAux,ha,hah,heart,hnil]

theorem damage101_enemy {g : Geometry} {s : State} {e eh v vh : Nat}
    (G : Sentinel g s e eh v vh) (hep : e≠s.player) :
    damage g s e=clear (clear s v) e := by
  simp [damage,sentinel_scan G,hep]

theorem damage103_player {g : Geometry} {s : State} {p a ah : Nat}
    (hs : scan g s p=[(a,ah,103)]) : damage g s p=write s a 102 ah := by
  simp [damage,hs]

def clearedGoal (s : State) (e v : Nat) : State := clear (clear s v) e
def attackedState (s : State) (e v a ah : Nat) : State := write (clearedGoal s e v) a 102 ah

theorem clearedGoal_outside {s : State} {e v j : Nat} (he : e≠j) (hv : v≠j) :
    (clearedGoal s e v).cells[j]! =s.cells[j]! := by
  unfold clearedGoal
  rw [clear_outside_total he,clear_outside_total hv]

theorem clearedGoal_noEnemy {g : Geometry} {s : State} {e eh v vh : Nat}
    (G : Sentinel g s e eh v vh) :
    ∀ j<(clearedGoal s e v).cells.size,enemy (clearedGoal s e v).cells[j]!.id=false := by
  intro j hj
  have h0 : j<s.cells.size := by simpa [clearedGoal,clear_size] using hj
  by_cases he : j=e
  · subst j; simp [clearedGoal,clear_id_zero,enemy]
  · by_cases hv : j=v
    · subst j
      unfold clearedGoal
      rw [clear_outside_total (Ne.symm he),clear_id_zero]
      rfl
    · rw [clearedGoal_outside (Ne.symm he) (Ne.symm hv)]
      by_cases he' : enemy s.cells[j]!.id=true
      · exact False.elim (he (G.uniqueEnemy j h0 he'))
      · cases hb : enemy s.cells[j]!.id <;> simp_all

theorem attackedState_noEnemy {g : Geometry} {s : State} {e eh v vh a ah : Nat}
    (G : Sentinel g s e eh v vh) :
    ∀ j<(attackedState s e v a ah).cells.size,enemy (attackedState s e v a ah).cells[j]!.id=false := by
  intro j hj
  have h0 : j<(clearedGoal s e v).cells.size := by simpa [attackedState,write_size] using hj
  unfold attackedState
  rw [write_read h0]
  by_cases hja : a=j
  · simp [hja,enemy]
  · simp [hja,clearedGoal_noEnemy G j h0]

theorem goal_attack_raw {g : Geometry} {s : State} {p h a ah e eh v vh d td : Nat}
    (C : Carrier g s p h a ah) (G : Sentinel g s e eh v vh)
    (hd : d<4) (hstep : step g p ((h+d)%4)=some (e,td))
    (hep : e≠p) (hvp : v≠p) (hea : e≠a) (hva : v≠a) :
    rawTransition g s d=.ok (some (attackedState s e v a ah)) := by
  have hp : s.cells[p]!.id=1 := by rw [C.hero]
  have hh : s.cells[p]!.h=h := by rw [C.hero]
  have ha:=carrier_heart_id C
  have hah:=carrier_heart_heading C
  have hs1 := scan103_clear G.sizePos hp hh ha hah C.stepAhead C.scanOne hvp hva
  have he1 := clear_outside_total (s:=s) hvp
  have ha1 := clear_outside_total (s:=s) hva
  have hs2 : scan g (clearedGoal s e v) p=[(a,ah,103)] :=
    scan103_clear G.sizePos (by rw [he1,hp]) (by rw [he1,hh])
      (by rw [ha1,ha]) (by rw [ha1,hah]) C.stepAhead hs1 hep hea
  have hEP : e≠s.player := by rw [C.player]; exact hep
  unfold rawTransition
  rw [C.player,hh,C.status,hstep]
  simp only [bne_self_eq_false,show ¬d≥4 by omega,decide_false,Bool.false_or,Bool.false_eq_true,if_false]
  simp only [beginPush,G.enemyCell,show heart 11=false by decide,Bool.false_eq_true,if_false]
  unfold rawAfterPush
  rw [G.enemyCell]
  change (if enemy 11 then _ else _) = _
  simp only [show enemy 11=true by decide,if_true,beq_self_eq_true]
  rw [damage101_enemy G hEP]
  change Except.ok (some (damage g (clearedGoal s e v) p))=_
  rw [damage103_player hs2]
  rfl

theorem goal_attack_win {g : Geometry} {s : State} {p h a ah e eh v vh d td : Nat}
    (C : Carrier g s p h a ah) (G : Sentinel g s e eh v vh)
    (hd : d<4) (hstep : step g p ((h+d)%4)=some (e,td))
    (hep : e≠p) (hvp : v≠p) (hea : e≠a) (hva : v≠a) :
    transition g s d=.ok (some {attackedState s e v a ah with status:=1}) := by
  rw [transition_raw,goal_attack_raw C G hd hstep hep hvp hea hva]
  let t:=attackedState s e v a ah
  have hpl : t.player=p := C.player
  have hpB : p<(clearedGoal s e v).cells.size := by simpa [clearedGoal,clear_size] using C.pBound
  have haB : a<(clearedGoal s e v).cells.size := by simpa [clearedGoal,clear_size] using C.aBound
  have hpCell : t.cells[p]! =⟨1,h⟩ := by
    unfold t attackedState
    rw [write_outside hpB (Ne.symm C.distinct),clearedGoal_outside hep hvp,C.hero]
  have haCell : t.cells[a]! =⟨102,ah⟩ := by
    unfold t attackedState
    rw [write_read haB]
    simp
  obtain ⟨rest,hr⟩:=ray_head_of_step G.sizePos C.stepAhead
  have hscan : scan g t p=[(a,ah,102)] := by simp [scan,hpCell,hr,haCell,scanAux,heart]
  change Except.ok (some (finish g t))=_
  rw [no_enemy_win (attackedState_noEnemy G) (by rw [hpl,hpCell]) (by rw [hpl,hscan];rfl)]

/-- Terminal attack writes exactly the old enemy, its supporting 101
heart, and the player's 103 heart. Every other dormant inventory cell
is byte-for-byte unchanged. -/
theorem goal_attack_outside {s : State} {e v a ah j : Nat}
    (hj : j<s.cells.size) (he : e≠j) (hv : v≠j) (ha : a≠j) :
    (attackedState s e v a ah).cells[j]! =s.cells[j]! := by
  have hj' : j<(clearedGoal s e v).cells.size := by simpa [clearedGoal,clear_size] using hj
  unfold attackedState
  rw [write_outside hj' ha,clearedGoal_outside he hv]

end HyperbolicBugma.GoalAttack

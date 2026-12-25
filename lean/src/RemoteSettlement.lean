import FinishFrame
import EmptyScanLocal
namespace HyperbolicBugma.RemoteSettlement
open HyperbolicBugma.Game HyperbolicBugma.FinishFrame HyperbolicBugma.WriteFrame

theorem ray_head_of_step {g : Geometry} {p h q hd : Nat} (hf : 0<g.rows.size)
    (hs : step g p h=some (q,hd)) :
    ∃ rest,ray g p h=(q,hd)::rest := by
  cases hn : g.rows.size with
  | zero=>omega
  | succ n=>
    exact ⟨rayAux g n q hd,by simp [ray,hn,rayAux,hs]⟩

/-- A 101 support ends the scan immediately: no distant parked object
    can extend or affect the enemy's health. -/
theorem single101_scan {g : Geometry} {s : State} {e h v vh : Nat}
    (hf : 0<g.rows.size) (he : s.cells[e]!.id=11) (hh : s.cells[e]!.h=h)
    (hs : step g e h=some (v,vh))
    (hv : s.cells[v]!.id=101) (hvh : s.cells[v]!.h=vh) :
    scan g s e=[(v,vh,101)] := by
  obtain ⟨xs,hx⟩ := ray_head_of_step hf hs
  simp [scan,he,hh,hx,scanAux,hv,hvh,heart,enemy]

structure Sentinel (g : Geometry) (s : State) (e eh v vh : Nat) : Prop where
  sizePos : 0<g.rows.size
  enemyBound : e<s.cells.size
  heartBound : v<s.cells.size
  distinct : e≠v
  enemyCell : s.cells[e]! = ⟨11,eh⟩
  supportCell : s.cells[v]! = ⟨101,vh⟩
  stepSupport : step g e eh=some (v,vh)
  uniqueEnemy : ∀ q<s.cells.size, enemy s.cells[q]!.id=true → q=e

theorem sentinel_scan {g : Geometry} {s : State} {e eh v vh : Nat}
    (h : Sentinel g s e eh v vh) : scan g s e=[(v,vh,101)] :=
  single101_scan h.sizePos (by rw [h.enemyCell]) (by rw [h.enemyCell])
    h.stepSupport (by rw [h.supportCell]) (by rw [h.supportCell])

theorem indices_mem {s : State} {q : Nat} : q∈allIndices s ↔ q<s.cells.size := by
  simp [allIndices,List.mem_range']

theorem sentinel_supported {g : Geometry} {s : State} {e eh v vh : Nat}
    (h : Sentinel g s e eh v vh) : allSupported g s (allIndices s) := by
  intro q hq he
  have hqe := h.uniqueEnemy q (indices_mem.mp hq) he
  subst q
  rw [sentinel_scan h]
  rfl

theorem sentinel_live {g : Geometry} {s : State} {e eh v vh : Nat}
    (h : Sentinel g s e eh v vh) (hp : s.cells[s.player]!.id=1)
    (hs : (scan g s s.player).isEmpty=false) : finish g s=s :=
  live_sentinel g s (sentinel_supported h) (indices_mem.mpr h.enemyBound)
    (by rw [h.enemyCell]; rfl) hp hs

theorem sentinel_dead {g : Geometry} {s : State} {e eh v vh : Nat}
    (h : Sentinel g s e eh v vh) (hp : s.cells[s.player]!.id=1)
    (hs : (scan g s s.player).isEmpty=true) :
    finish g s={clear s s.player with status:=2} := by
  rw [finish_supported g s (sentinel_supported h)]
  simp [hp,hs]

theorem no_enemy_supported {g : Geometry} {s : State}
    (he : ∀ q<s.cells.size,enemy s.cells[q]!.id=false) : allSupported g s (allIndices s) := by
  intro q hq h
  rw [he q (indices_mem.mp hq)] at h
  contradiction

theorem no_enemy_win {g : Geometry} {s : State}
    (he : ∀ q<s.cells.size, enemy s.cells[q]!.id=false)
    (hp : s.cells[s.player]!.id=1) (hs : (scan g s s.player).isEmpty=false) :
    finish g s={s with status:=1} := by
  rw [finish_supported g s (no_enemy_supported he)]
  have hnil : (allIndices s).filter (fun q=>enemy s.cells[q]!.id)=[] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro q hq
    obtain ⟨hm,heq⟩ := List.mem_filter.mp hq
    rw [he q (indices_mem.mp hm)] at heq
    contradiction
  simp [hp,hs,hnil]

/-- Every action that writes only player/heart cells distinct from the
two sentinel cells preserves the solitary live enemy, even if an
arbitrary collection of parked heart objects occupies the other cells. -/
theorem sentinel_write_not_enemy {g : Geometry} {s : State} {e eh v vh q id hd : Nat}
    (h : Sentinel g s e eh v vh) (hq : q≠e) (hv : q≠v) (hi : enemy id=false) :
    Sentinel g (write s q id hd) e eh v vh := by
  refine ⟨h.sizePos,by rw [write_size];exact h.enemyBound,by rw [write_size];exact h.heartBound,
    h.distinct,?_,?_,h.stepSupport,?_⟩
  · rw [write_outside h.enemyBound hq,h.enemyCell]
  · rw [write_outside h.heartBound hv,h.supportCell]
  · intro j hj he
    have hj' : j<s.cells.size := by simpa [write_size] using hj
    by_cases hqj : q=j
    · rw [write_read hj',hqj] at he
      simp [hi] at he
    · rw [write_outside hj' hqj] at he
      exact h.uniqueEnemy j hj' he

theorem sentinel_clear {g : Geometry} {s : State} {e eh v vh q : Nat}
    (h : Sentinel g s e eh v vh) (hq : q≠e) (hv : q≠v) :
    Sentinel g (clear s q) e eh v vh :=
  sentinel_write_not_enemy h hq hv (by decide)

theorem sentinel_player_change {g : Geometry} {s : State} {e eh v vh q : Nat}
    (h : Sentinel g s e eh v vh) :
    Sentinel g {s with player:=q} e eh v vh :=
  ⟨h.sizePos,h.enemyBound,h.heartBound,h.distinct,h.enemyCell,h.supportCell,h.stepSupport,h.uniqueEnemy⟩

end HyperbolicBugma.RemoteSettlement

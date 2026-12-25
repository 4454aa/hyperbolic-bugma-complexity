import CutBoardData
import TimerEndToEnd
namespace HyperbolicBugma.GlobalTransport
open HyperbolicBugma.LockCheck HyperbolicBugma.Game HyperbolicBugma.ReadAudit
open HyperbolicBugma.LockTheorems HyperbolicBugma.FirstReturn
open HyperbolicBugma.MirrorTemplate HyperbolicBugma.FrameRuns HyperbolicBugma.DamageFrame
open HyperbolicBugma.CrossingTheorems HyperbolicBugma.RecursivePhysical HyperbolicBugma.Segments
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

theorem seed_atPort_lt {r : Seed} (hr : r∈seeds) : r.atPort<4 := by
  obtain ⟨_,_,hj,_,_,_,_,_,_,_,_,_,_,_⟩:=carrier_stock_sound hr (rfl : compactTwinRoot r false=some r.state)
  exact hj

def TimerCutData.returned {n : Nat} (d : TimerCutData n) (r : Seed) (hr : r∈seeds) : TimerCutData n where
  get:=stockUpdate d.get (2*d.l+d.b) r
  l:=d.l
  b:=d.b
  j:=r.atPort
  rev:=false
  root:=r.state
  c:=normalCutCarrier r.atPort
  e:=d.e
  eh:=d.eh
  v:=d.v
  vh:=d.vh
  hvalid:=stockUpdate_valid d.hvalid hr
  hl:=d.hl
  hb:=d.hb
  hj:=seed_atPort_lt hr
  hport:=by simp [stockUpdate]
  hroot:=by simp [stockUpdate,compactTwinRoot]
  hc:=compact_normal_carrier hr
  hgoal:=d.hgoal

theorem TimerCutData.returned_clean {n : Nat} {d : TimerCutData n}
    (hc : d.clean) {r : Seed} (hr : r∈LockCheck.clean) :
    (d.returned r (clean_seed_mem hr)).clean := by
  intro i hi
  by_cases h:i=2*d.l+d.b
  · simp [TimerCutData.returned,stockUpdate,h,hr]
  · simpa [TimerCutData.returned,stockUpdate,h] using hc i hi

theorem TimerCutData.root_forward {n : Nat} (d : TimerCutData n) (h : d.rev=false) :
    d.root=d.seed.state := by
  have hh:=d.hroot
  simp [h,compactTwinRoot,TimerCutData.seed] at hh ⊢
  exact hh.symm

theorem TimerCutData.returned_exact {n : Nat} (hn : 3≤n) (d : TimerCutData n)
    {r : Seed} (hr : r∈seeds) {t : Game.State}
    (hm : moduleRel compactR (compactIndex n d.l d.b) (compactOff n d.l d.b)
      d.phys (normalizedRoot d.b r.state) t) :
    t=(d.returned r hr).phys := by
  have hslots:=cut_slots (seed_atPort_lt hr)
  have hregions:=d.carrier_regions
  apply timerBoard_return_update hn d.hl d.hb d.hvalid hr hregions.1 hregions.2 hslots.1 hslots.2.1
  · exact (rfl : compactTwinRoot r false=some r.state)
  · exact compact_normal_carrier hr
  · intro o ho q hq
    exact goal_region_absent hn d.hl d.hb d.hgoal hq o ho
  · exact hm

/-- The actual global first-return end point is exactly the updated
    concrete inventory, and each return projects either to a zero walk
    or to a legal abstract lock edge with sharp certificate weight. -/
theorem timer_forward_return {n : Nat} (hn : 3≤n) (d : TimerCutData n) (hrev : d.rev=false)
    {s t : Game.State} {k j : Nat}
    (h : CrossingTheorems.Run compactGeometry d.root false compactCut (some s) k)
    (hj : cutIndex s=some j)
    (hm : moduleRel compactR (compactIndex n d.l d.b) (compactOff n d.l d.b)
      d.phys (normalizedRoot d.b s) t) :
    ∃ D : TimerCutData n,t=D.phys ∧
      ∃ m,WPath (@RecursivePhysical.Edge n) d.abs D.abs m ∧ m≤k := by
  rw [d.root_forward hrev] at h
  obtain ⟨r,hr,hrmem,_,hmin⟩:=compact_run_forward d.seed_mem h hj
  have hl:=returnSeed_logic hj hr
  let D:=d.returned r hrmem
  have hst : r.state=s := hl.1
  have hglob : t=D.phys := d.returned_exact hn hrmem (by rw [hst];exact hm)
  refine ⟨D,hglob,?_⟩
  by_cases hsame:j=d.seed.atPort
  · have hlabel : seedLock r=seedLock d.seed := by
      rcases hl.2.2 with hs|hs
      · simp [seedLock,hs.2.1,hs.2.2]
      · exact False.elim (hs.1 hsame)
    have habs : D.abs=d.abs := by
      unfold D TimerCutData.returned TimerCutData.abs logicalBoard
      simp only [hl.2.1,hsame,TimerCutData.seed,d.hport]
      rw [stock_labels_update_same hlabel]
    exact ⟨0,by rw [habs];exact WPath.nil _,by omega⟩
  · have hlogical:=seed_label_move d.seed_mem hj hr hsame
    have hcost:=hmin hsame
    have hport' : r.atPort=j:=hl.2.1
    have hcross := hlogical.2.2.1
    rw [show d.seed.atPort=d.j from d.hport] at hcross
    have hedge:=abstract_lock_edge (get:=d.get) (r:=r) d.hl d.hb d.hj (seed_atPort_lt hrmem) hcross
    have habs : RecursivePhysical.Edge d.abs D.abs (seedCost d.seed) := by
      simpa [D,TimerCutData.returned,TimerCutData.abs,TimerCutData.seed,seedCost,d.hport] using hedge
    exact ⟨seedCost d.seed,by simpa using WPath.cons habs (WPath.nil _),by rw [←hlogical.2.2.2];exact hcost.2⟩

theorem timer_reverse_return {n : Nat} (hn : 3≤n) (d : TimerCutData n) (hrev : d.rev=true)
    {s t : Game.State} {k j : Nat}
    (h : CrossingTheorems.Run compactGeometry d.root true compactCut (some s) k)
    (hj : cutIndex s=some j)
    (hm : moduleRel compactR (compactIndex n d.l d.b) (compactOff n d.l d.b)
      d.phys (normalizedRoot d.b s) t) : t=d.phys := by
  have hseed:compactTwinRoot d.seed true=some d.root := by rw [←hrev];exact d.hroot
  have he:=compact_run_reverse d.seed_mem hseed h hj
  rw [he] at hm
  exact moduleRel_unique hm ⟨d.related hn,HyperbolicBugma.OutsideBasic.refl _ _⟩

end HyperbolicBugma.GlobalTransport

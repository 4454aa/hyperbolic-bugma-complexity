import NormFirstReturn
import LockTheorems
import SeedObjects
import MacroTransport
namespace HyperbolicBugma.GlobalTransport
open HyperbolicBugma.Game HyperbolicBugma.LockCheck HyperbolicBugma.LocalGeometry
open HyperbolicBugma.ReadAudit HyperbolicBugma.MirrorTemplate HyperbolicBugma.CrossingTheorems
open HyperbolicBugma.FirstReturn HyperbolicBugma.LockTheorems HyperbolicBugma.WallPortNorm
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000
attribute [local irreducible] compactGeometry lockRows seeds clean cuts

theorem compact_parse_some : (parseSweeps sweepText).isSome=true := by native_decide
theorem compact_table_exists : ∃ table,parseSweeps sweepText=some table ∧ compactGeometry=geometry table := by
  obtain ⟨table,ht⟩:=Option.isSome_iff_exists.mp compact_parse_some
  exact ⟨table,ht,by simp [compactGeometry,ht]⟩

theorem compact_run_input {g : Geometry} {root : Game.State} {rev : Bool} {w : Option Game.State} {k : Nat}
    (h : CrossingTheorems.Run g root rev compactCut w k) : InputRun g root rev w k := by
  induction h with
  | nil=>exact InputRun.nil
  | snoc _ hn hd hs he ht ih=>exact InputRun.snoc ih hn hd hs he ht

theorem compact_input_run {g : Geometry} {root : Game.State} {rev : Bool} {w : Option Game.State} {k : Nat}
    (h : InputRun g root rev w k) : CrossingTheorems.Run g root rev compactCut w k := by
  induction h with
  | nil=>exact CrossingTheorems.Run.nil
  | snoc _ hn hd hs he ht ih=>exact CrossingTheorems.Run.snoc ih hn hd hs he ht

theorem compact_run_forward {r : Seed} (hr : r∈seeds) {s : Game.State} {k j : Nat}
    (h : CrossingTheorems.Run compactGeometry r.state false compactCut (some s) k) (hj : cutIndex s=some j) :
    ∃ t,returnSeed r s=some t ∧ t∈seeds ∧
      (∀ a,a<4→∃ st,replant s j a=some st ∧ (⟨t.b,t.t,a,st⟩:Seed)∈seeds) ∧
      (j≠r.atPort→expectedMinima[slot r]!≠1000000 ∧ expectedMinima[slot r]!≤k) := by
  obtain ⟨table,ht,hg⟩:=compact_table_exists
  rw [hg] at h
  obtain ⟨t,he,hm,hplant,hmin⟩:=narrow_lock_input_forward ht hr (compact_run_input h) hj
  exact ⟨t,he,(containsSeed_iff t).mp hm,fun a ha=>by
    obtain ⟨st,hs,hc⟩:=hplant a ha
    exact ⟨st,hs,(containsSeed_iff _).mp hc⟩,hmin⟩

theorem compact_run_reverse {r : Seed} (hr : r∈seeds) {root s : Game.State} {k j : Nat}
    (hseed : compactTwinRoot r true=some root)
    (h : CrossingTheorems.Run compactGeometry root true compactCut (some s) k) (hj : cutIndex s=some j) :
    s=root := by
  obtain ⟨table,ht,hg⟩:=compact_table_exists
  rw [hg] at h
  have hroot : reverseSeed (geometry table) r=some root := by
    simpa [compactTwinRoot,hg] using hseed
  exact narrow_lock_input_reverse ht hr hroot (compact_run_input h) hj

theorem compact_run_clean {r : Seed} (hr : r∈clean) (hmin : expectedMinima[slot r]!≠1000000) :
    ∃ s t,returnSeed r s=some t ∧ t.atPort≠r.atPort ∧ t∈clean ∧
      CrossingTheorems.Run compactGeometry r.state false compactCut (some s) expectedMinima[slot r]! := by
  obtain ⟨table,ht,hg⟩:=compact_table_exists
  obtain ⟨s,t,he,hp,hc,hw⟩:=narrow_lock_input_witness ht hr hmin
  rw [hg]
  exact ⟨s,t,he,hp,hc,compact_input_run hw⟩

theorem compact_normal_run_forward {r : Seed} (hr : r∈seeds) {s : Game.State} {k j : Nat}
    (h : CrossingTheorems.Run (normGeometry compactGeometry) r.state false compactCut (some s) k) (hj : cutIndex s=some j) :
    ∃ t,returnSeed r s=some t ∧ t∈seeds ∧
      (∀ a,a<4→∃ st,replant s j a=some st ∧ (⟨t.b,t.t,a,st⟩:Seed)∈seeds) ∧
      (j≠r.atPort→expectedMinima[slot r]!≠1000000 ∧ expectedMinima[slot r]!≤k) :=
  compact_run_forward hr (run_norm_iff.mp h) hj

def seedLock (r : Seed) : Lock := ⟨r.b==1,r.t==1⟩
def seedAllowed (r : Seed) : Bool :=
  (r.atPort/2 == (if r.atPort%2=0 then r.b else r.t)) &&
  (r.atPort%2==0 || r.b==1)
def seedFlip (r : Seed) : Lock :=
  ⟨(if r.atPort%2=0 then 1-r.b else r.b)==1,
   (if r.atPort%2=1 then 1-r.t else r.t)==1⟩
def seedCost (r : Seed) : Nat := if r.atPort%2==0 then 94 else 98

def seedLogicCheck (r : Seed) : Bool :=
  if seedAllowed r then
    decide ((seedLock r).cross (MacroTransport.decodePort r.atPort)=
      some (MacroTransport.decodePort (r.atPort ^^^ 2),seedFlip r)) &&
    expectedMinima[slot r]! == seedCost r
  else expectedMinima[slot r]! == 1000000

theorem seed_logic_checked : seeds.all seedLogicCheck=true := by native_decide
theorem seed_label_move {r t : Seed} {s : Game.State} {j : Nat} (hr : r∈seeds)
    (hc : cutIndex s=some j) (he : returnSeed r s=some t) (hne : j≠r.atPort) :
    t.state=s ∧ t.atPort=j ∧
    (seedLock r).cross (MacroTransport.decodePort r.atPort)=some (MacroTransport.decodePort t.atPort,seedLock t) ∧
    expectedMinima[slot r]! = seedCost r := by
  obtain ⟨hs,hj,hlogic⟩:=returnSeed_logic hc he
  rcases hlogic with h|h
  · exact False.elim (hne h.1)
  · obtain ⟨_,hport,hbit,htarget,hb,ht⟩:=h
    have ha : seedAllowed r=true := by
      unfold seedAllowed
      simp only [hbit,beq_self_eq_true,Bool.true_and,Bool.or_eq_true,beq_iff_eq]
      by_cases h0:r.atPort%2=0
      · exact Or.inl h0
      · exact Or.inr (htarget (by omega))
    have hchk:=List.all_eq_true.mp seed_logic_checked r hr
    simp only [seedLogicCheck,ha,if_true,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at hchk
    have hflip : seedLock t=seedFlip r := by simp [seedLock,seedFlip,hb,ht]
    exact ⟨hs,hj,by rw [hj,hport,hflip];exact hchk.1,hchk.2⟩

end HyperbolicBugma.GlobalTransport

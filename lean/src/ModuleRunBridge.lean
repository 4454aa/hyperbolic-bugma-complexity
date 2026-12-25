import RealFirstCompose
import CrossingTheorems

namespace HyperbolicBugma.ModuleRunBridge
open HyperbolicBugma.Game HyperbolicBugma.RealFirstCompose
open HyperbolicBugma.CrossingTransport HyperbolicBugma.CrossingTheorems HyperbolicBugma.FirstReturn

theorem to_run {g : Geometry} {root : State} {rev : Bool} {cut : State→Bool}
    {v : Option State} {n : Nat} (h : ModuleRun g root rev cut v n) :
    Run g root rev cut v n := by
  induction h with
  | nil=>exact Run.nil
  | snoc _ hc hd hs he ht ih=>exact Run.snoc ih hc hd hs he ht

theorem from_run {g : Geometry} {root : State} {rev : Bool} {cut : State→Bool}
    {v : Option State} {n : Nat} (h : Run g root rev cut v n) :
    ModuleRun g root rev cut v n := by
  induction h with
  | nil=>exact ModuleRun.nil
  | snoc _ hc hd hs he ht ih=>exact ModuleRun.snoc ih hc hd hs he ht

/-- The original verified crossing closure proves every permitted
nonterminal actual action is nonwinning. No need to import the separate
compact-lock timer certificates. -/
theorem crossing_no_win {i : Nat} (hi:i<4) {rev : Bool} {root : State}
    (hinit:initial i rev=some root) {v:Vertex} {n d : Nat}
    (run:Run crossingGeometry root rev isCut v n) (hcut:v.any isCut=false)
    (hd:d<4) (hskip:(v.isNone && d==(if rev then 0 else 2))=false)
    {t:State} (ht:transition crossingGeometry (v.getD root) d=.ok (some t)) :
    t.status≠1 := by
  obtain ⟨ls,hroot,hc,_,_,_⟩:=verified_cert hi hinit
  have w:=run_to_walk hc hroot run
  obtain ⟨vs,hvs⟩:=reachable_next_ok hc hroot w
  unfold next at hvs
  simp [hcut] at hvs
  have hd':d∈([0,1,2,3]:List Nat):=by simp;omega
  obtain ⟨xs,hxs⟩:=collect_success hvs hd'
  rcases action_no_win hxs hskip ht with h|h <;> omega

end HyperbolicBugma.ModuleRunBridge

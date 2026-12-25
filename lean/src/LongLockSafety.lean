import LongLockProof
namespace HyperbolicBugma.LongLock
open HyperbolicBugma.Game HyperbolicBugma.FirstReturn
set_option maxRecDepth 10000
set_option maxHeartbeats 5000000
attribute [local irreducible] longGeometry longRows inventory cutIndexLong beyond rootState
theorem root_exists {r : Stock} (hr : r∈inventory) {i : Nat} (hi : i<4) (rev : Bool) :
    ∃ root, rootState r i rev=some root := by
  have h := audit_at hr hi rev
  cases he : rootState r i rev with
  | none => unfold fastAuditOK at h; rw [he] at h; contradiction
  | some root => exact ⟨root,rfl⟩

theorem long_lock_confined {r : Stock} (hr : r∈inventory) {i : Nat} (hi : i<4)
    {rev : Bool} {root s : State} (hs : rootState r i rev=some root) {n : Nat}
    (run : CrossingTheorems.Run longGeometry root rev isCut (some s) n) :
    beyond s=false := by
  obtain ⟨ls,hroot,hc,_,ht,_⟩ := audited_root hr hi hs
  have hroot' : lookup ls none=some ⟨none,0,none⟩ := of_decide_eq_true hroot
  obtain ⟨a,ha,_⟩ := walk_bound hc (CrossingTheorems.run_to_walk hc hroot run) hroot'
  obtain ⟨hm,hv⟩ := lookup_mem ha
  have h := List.all_eq_true.mp ht a hm
  simp only [terminalOK,hv,Bool.and_eq_true] at h
  have hb := h.1
  cases he : beyond s <;> simp [he] at hb ⊢

theorem long_lock_safe_actions {r : Stock} (hr : r∈inventory) {i : Nat} (hi : i<4)
    {rev : Bool} {root : State} (hs : rootState r i rev=some root)
    {v : Vertex} {n d : Nat} (run : CrossingTheorems.Run longGeometry root rev isCut v n)
    (hcut : v.any isCut=false) (hd : d<4)
    (hskip : (v.isNone && d == (if rev then 0 else 2))=false) :
    ∃ q, transition longGeometry (v.getD root) d=.ok q ∧
      ∀ t, q=some t → t.status=0 ∨ t.status=2 := by
  obtain ⟨ls,hroot,hc,_,_,_⟩ := audited_root hr hi hs
  have w := CrossingTheorems.run_to_walk hc hroot run
  obtain ⟨vs,hvs⟩ := reachable_next_ok hc hroot w
  unfold CrossingTheorems.next at hvs
  simp [hcut] at hvs
  have hd' : d ∈ ([0,1,2,3]:List Nat) := by simp; omega
  obtain ⟨xs,hxs⟩ := collect_success hvs hd'
  cases hq : transition longGeometry (v.getD root) d with
  | error e =>
    simp [action,hskip,hq,bind,Except.bind,Pure.pure,Except.pure] at hxs
  | ok q =>
    refine ⟨q,rfl,?_⟩
    intro t ht
    cases ht
    exact action_no_win hxs hskip hq

end HyperbolicBugma.LongLock

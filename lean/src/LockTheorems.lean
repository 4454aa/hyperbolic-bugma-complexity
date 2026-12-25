import InputSemantics
import FirstReturn

namespace HyperbolicBugma.LockTheorems
open HyperbolicBugma.Game HyperbolicBugma.LockCheck HyperbolicBugma.FirstReturn

theorem seed_audited {table : Array (Option (List Event))}
    (ht : parseSweeps sweepText = some table) {r : Seed} (hr : r ∈ seeds) :
    auditSeed (geometry table) r false = .ok true ∧
    auditSeed (geometry table) r true = .ok true := by
  have H := first_return_certificates
  unfold audit at H
  rw [ht] at H
  have h := List.all_eq_true.mp H r hr
  cases h1 : auditSeed (geometry table) r false <;>
    cases h2 : auditSeed (geometry table) r true <;> simp [h1,h2] at h ⊢
  all_goals split at h <;> simp_all

theorem seed_forward_cert {g : Geometry} {r : Seed}
    (h : auditSeed g r false = .ok true) :
    ∃ ls, certified g r r.state false ls = true := by
  unfold auditSeed at h
  simp at h
  cases hg : generate (outgoing g r.state false) with
  | error e => simp [hg,Functor.map,Except.map] at h
  | ok ls => exact ⟨ls,by simpa [hg,Functor.map,Except.map] using h⟩

theorem seed_reverse_cert {g : Geometry} {r : Seed} {root : State}
    (h : auditSeed g r true = .ok true) (hr : reverseSeed g r = some root) :
    ∃ ls, certified g r root true ls = true := by
  unfold auditSeed at h
  simp [hr] at h
  cases hg : generate (outgoing g root true) with
  | error e => simp [hg,Functor.map,Except.map] at h
  | ok ls => exact ⟨ls,by simpa [hg,Functor.map,Except.map] using h⟩

/-- For every one of the 64 inventories, and for a run of arbitrary length
    in the narrow-lock first-return graph, all returns are legal and every
    crossing costs at least the stated minimum. This is not a bounded run claim. -/
theorem narrow_lock_forward {table : Array (Option (List Event))}
    (ht : parseSweeps sweepText = some table) {r : Seed} (hr : r ∈ seeds)
    {s : State} {n j : Nat}
    (w : Walk (outgoing (geometry table) r.state false) none (some s) n)
    (hj : cutIndex s = some j) :
    ∃ t, returnSeed r s = some t ∧ containsSeed t = true ∧
      (∀ k, k<4 → ∃ st, replant s j k = some st ∧ containsSeed ⟨t.b,t.t,k,st⟩ = true) ∧
      (j ≠ r.atPort → expectedMinima[slot r]! ≠ 1000000 ∧ expectedMinima[slot r]! ≤ n) := by
  obtain ⟨ls,h⟩ := seed_forward_cert (seed_audited ht hr).1
  exact forward_inventory h w hj

theorem narrow_lock_reverse {table : Array (Option (List Event))}
    (ht : parseSweeps sweepText = some table) {r : Seed} (hr : r ∈ seeds)
    {root s : State} {n j : Nat} (hroot : reverseSeed (geometry table) r = some root)
    (w : Walk (outgoing (geometry table) root true) none (some s) n)
    (hj : cutIndex s = some j) : s=root := by
  obtain ⟨ls,h⟩ := seed_reverse_cert (seed_audited ht hr).2 hroot
  exact reverse_inventory h w hj

theorem narrow_lock_witness {table : Array (Option (List Event))}
    (ht : parseSweeps sweepText = some table) {r : Seed} (hr : r ∈ clean)
    (hf : expectedMinima[slot r]! ≠ 1000000) :
    ∃ s t, returnSeed r s = some t ∧ t.atPort ≠ r.atPort ∧ t ∈ clean ∧
      Walk (outgoing (geometry table) r.state false) none (some s) expectedMinima[slot r]! := by
  have H := clean_crossing_certificates
  unfold cleanAudit at H
  rw [ht] at H
  exact checked_cross_witness hf (List.all_eq_true.mp H r hr)



theorem narrow_lock_input_forward {table : Array (Option (List Event))}
    (ht : parseSweeps sweepText = some table) {r : Seed} (hr : r ∈ seeds)
    {s : State} {n j : Nat}
    (w : InputRun (geometry table) r.state false (some s) n)
    (hj : cutIndex s = some j) :
    ∃ t, returnSeed r s = some t ∧ containsSeed t = true ∧
      (∀ k, k<4 → ∃ st, replant s j k = some st ∧ containsSeed ⟨t.b,t.t,k,st⟩ = true) ∧
      (j ≠ r.atPort → expectedMinima[slot r]! ≠ 1000000 ∧ expectedMinima[slot r]! ≤ n) := by
  obtain ⟨ls,h⟩ := seed_forward_cert (seed_audited ht hr).1
  exact forward_inventory h (input_to_walk h w) hj

theorem narrow_lock_input_reverse {table : Array (Option (List Event))}
    (ht : parseSweeps sweepText = some table) {r : Seed} (hr : r ∈ seeds)
    {root s : State} {n j : Nat} (hroot : reverseSeed (geometry table) r = some root)
    (w : InputRun (geometry table) root true (some s) n)
    (hj : cutIndex s = some j) : s=root := by
  obtain ⟨ls,h⟩ := seed_reverse_cert (seed_audited ht hr).2 hroot
  exact reverse_inventory h (input_to_walk h w) hj

theorem narrow_lock_input_witness {table : Array (Option (List Event))}
    (ht : parseSweeps sweepText = some table) {r : Seed} (hr : r ∈ clean)
    (hf : expectedMinima[slot r]! ≠ 1000000) :
    ∃ s t, returnSeed r s = some t ∧ t.atPort ≠ r.atPort ∧ t ∈ clean ∧
      InputRun (geometry table) r.state false (some s) expectedMinima[slot r]! := by
  obtain ⟨s,t,h1,h2,h3,w⟩ := narrow_lock_witness ht hr hf
  exact ⟨s,t,h1,h2,h3,walk_to_input w⟩



theorem containsSeed_iff (s : Seed) : containsSeed s = true ↔ s ∈ seeds := by
  unfold containsSeed
  constructor
  · intro h
    obtain ⟨a,ha,he⟩ := List.any_eq_true.mp h
    have he' : a=s := of_decide_eq_true he
    simpa [he'] using ha
  · intro h
    exact List.any_eq_true.mpr ⟨s,h,by simp⟩

/-- The exact logical effect of a successfully checked physical first return. -/
theorem returnSeed_logic {r t : Seed} {s : State} {j : Nat}
    (hc : cutIndex s = some j) (h : returnSeed r s = some t) :
    t.state=s ∧ t.atPort=j ∧
    ((j=r.atPort ∧ t.b=r.b ∧ t.t=r.t) ∨
      (j≠r.atPort ∧ j=(r.atPort ^^^ 2) ∧
       r.atPort/2 = (if r.atPort%2=0 then r.b else r.t) ∧
       (r.atPort%2=1 → r.b=1) ∧
       t.b=(if r.atPort%2=0 then 1-r.b else r.b) ∧
       t.t=(if r.atPort%2=1 then 1-r.t else r.t))) := by
  by_cases he : j=r.atPort
  · simp [returnSeed,hc,he,bind,Option.bind] at h
    subst t
    simp [he]
  · simp [returnSeed,hc,he,bind,Option.bind] at h
    obtain ⟨⟨⟨h1,h2⟩,h3⟩,ht⟩ := h
    subst t
    exact ⟨rfl,rfl,Or.inr ⟨he,h1,h2,h3,rfl,rfl⟩⟩

end HyperbolicBugma.LockTheorems

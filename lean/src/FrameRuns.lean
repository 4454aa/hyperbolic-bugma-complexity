import TransitionBridge
import CrossingTheorems

namespace HyperbolicBugma.FrameRuns
open HyperbolicBugma.Game HyperbolicBugma.CrossingTheorems
open HyperbolicBugma.TransitionFrame HyperbolicBugma.WriteFrame HyperbolicBugma.DamageFrame

/-- Relation on the distinguished root (none) and later states (some).
The root marker is not confused with returning to the root cell. -/
def VRel (rel : State→State→Prop) : Option State→Option State→Prop
  | none,none => True
  | some a,some b => rel a b
  | _,_ => False

def RRel (rel : State→State→Prop) :
    Except String (Option State)→Except String (Option State)→Prop
  | .error e,.error f => e=f
  | .ok a,.ok b => VRel rel a b
  | _,_ => False

theorem getD_rel {rel : State→State→Prop} {a b : Option State} {ra rb : State}
    (hr : rel ra rb) (h : VRel rel a b) : rel (a.getD ra) (b.getD rb) := by
  cases a <;> cases b <;> first | exact hr | exact h | exact False.elim h

theorem isNone_rel {rel : State→State→Prop} {a b : Option State}
    (h : VRel rel a b) : a.isNone=b.isNone := by
  cases a <;> cases b <;> first | rfl | exact False.elim h

theorem any_rel {rel : State→State→Prop} {a b : Option State}
    {c d : State→Bool} (h : VRel rel a b)
    (hc : ∀ x y, rel x y→c x=d y) : a.any c=b.any d := by
  cases a <;> cases b <;> first | rfl | exact False.elim h | exact hc _ _ h

theorem result_left {rel : State→State→Prop} {a b : Except String (Option State)}
    {s : State} (h : RRel rel a b) (ha : a=.ok (some s)) :
    ∃ t, b=.ok (some t) ∧ rel s t := by
  subst a
  cases b with
  | error _ => exact False.elim h
  | ok b =>
    cases b with
    | none => exact False.elim h
    | some t => exact ⟨t,rfl,h⟩

theorem result_right {rel : State→State→Prop} {a b : Except String (Option State)}
    {t : State} (h : RRel rel a b) (hb : b=.ok (some t)) :
    ∃ s, a=.ok (some s) ∧ rel s t := by
  subst b
  cases a with
  | error _ => exact False.elim h
  | ok a =>
    cases a with
    | none => exact False.elim h
    | some s => exact ⟨s,rfl,h⟩

/-- A local action bridge only for states reached inside a module.
This is substantially weaker than assuming first-return simulation:
only one real transition is compared, and the local run so far is
available for invoking its independently checked confinement certificate. -/
def Bridge (g G : Geometry) (root Root : State) (rev : Bool)
    (cut Cut : State→Bool) (rel : State→State→Prop) : Prop :=
  ∀ {v V n d}, Run g root rev cut v n → VRel rel v V →
    v.any cut=false → d<4 →
    (v.isNone && d==(if rev then 0 else 2))=false →
    RRel rel (transition g (v.getD root) d) (transition G (V.getD Root) d)

/-- Reflect an arbitrary-length actual first-return trace. This proof
does not enumerate global paths or assume the local traversal succeeds. -/
theorem reflect_run {g G : Geometry} {root Root : State} {rev : Bool}
    {cut Cut : State→Bool} {rel : State→State→Prop}
    (hcut : ∀ s t, rel s t→cut s=Cut t)
    (hstatus : ∀ s t, rel s t→s.status=t.status)
    (hb : Bridge g G root Root rev cut Cut rel)
    {V : Option State} {n : Nat} (r : Run G Root rev Cut V n) :
    ∃ v, Run g root rev cut v n ∧ VRel rel v V := by
  induction r with
  | nil => exact ⟨none,Run.nil,trivial⟩
  | @snoc V n d t r hcu hd hskip ht hstat ih =>
    obtain ⟨v,rv,hr⟩ := ih
    have hc : v.any cut=false := (any_rel hr hcut).trans hcu
    have hs : (v.isNone && d==(if rev then 0 else 2))=false := by
      rw [isNone_rel hr]; exact hskip
    obtain ⟨s,htr,hrel⟩ := result_right (hb rv hr hc hd hs) ht
    have hst : s.status=0 := (hstatus s t hrel).trans hstat
    exact ⟨some s,Run.snoc rv hc hd hs htr hst,hrel⟩

/-- Lift a certified local trace into a larger map using the same action
sequence; the relation may also include unchanged remote inventories. -/
theorem lift_run {g G : Geometry} {root Root : State} {rev : Bool}
    {cut Cut : State→Bool} {rel : State→State→Prop}
    (hcut : ∀ s t, rel s t→cut s=Cut t)
    (hstatus : ∀ s t, rel s t→s.status=t.status)
    (hb : Bridge g G root Root rev cut Cut rel)
    {v : Option State} {n : Nat} (r : Run g root rev cut v n) :
    ∃ V, Run G Root rev Cut V n ∧ VRel rel v V := by
  induction r with
  | nil => exact ⟨none,Run.nil,trivial⟩
  | @snoc v n d s r hcu hd hskip ht hstat ih =>
    obtain ⟨V,rV,hr⟩ := ih
    have hc : V.any Cut=false := (any_rel hr hcut).symm.trans hcu
    have hs : (V.isNone && d==(if rev then 0 else 2))=false := by
      rw [← isNone_rel hr]; exact hskip
    obtain ⟨t,htr,hrel⟩ := result_left (hb r hr hcu hd hskip) ht
    have hst : t.status=0 := (hstatus s t hrel).symm.trans hstat
    exact ⟨some t,Run.snoc rV hc hd hs htr hst,hrel⟩

theorem reflect_some {g G : Geometry} {root Root : State} {rev : Bool}
    {cut Cut : State→Bool} {rel : State→State→Prop}
    (hcut : ∀ s t, rel s t→cut s=Cut t)
    (hstatus : ∀ s t, rel s t→s.status=t.status)
    (hb : Bridge g G root Root rev cut Cut rel)
    {t : State} {n : Nat} (r : Run G Root rev Cut (some t) n) :
    ∃ s, Run g root rev cut (some s) n ∧ rel s t := by
  obtain ⟨v,hr,hrel⟩ := reflect_run hcut hstatus hb r
  cases v with
  | none => exact False.elim hrel
  | some s => exact ⟨s,hr,hrel⟩

theorem lift_some {g G : Geometry} {root Root : State} {rev : Bool}
    {cut Cut : State→Bool} {rel : State→State→Prop}
    (hcut : ∀ s t, rel s t→cut s=Cut t)
    (hstatus : ∀ s t, rel s t→s.status=t.status)
    (hb : Bridge g G root Root rev cut Cut rel)
    {s : State} {n : Nat} (r : Run g root rev cut (some s) n) :
    ∃ t, Run G Root rev Cut (some t) n ∧ rel s t := by
  obtain ⟨v,hr,hrel⟩ := lift_run hcut hstatus hb r
  cases v with
  | none => exact False.elim hrel
  | some t => exact ⟨t,hr,hrel⟩

/-- The existing complete raw-input local-frame theorem is exactly a
one-action RRel comparison for the recognized local board relation. -/
theorem frame_result {R : Nat→Prop} {f off : Nat→Nat}
    {a b : Except String (Option State)}
    (h : transitionResultRel R f off a b) : RRel (related R f off) a b := by
  cases a with
  | error _ => cases b <;> exact h
  | ok a =>
    cases b with
    | error _ => cases a <;> exact h
    | ok b => cases a <;> cases b <;> exact h

theorem frame_status {R : Nat→Prop} {f off : Nat→Nat}
    {a b : State} (h : related R f off a b) : a.status=b.status :=
  h.2.2.symm

end HyperbolicBugma.FrameRuns

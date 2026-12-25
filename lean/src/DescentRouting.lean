import FiniteRouting

namespace HyperbolicBugma.DescentRouting

variable {V : Type}

theorem filter_strict_count {ls : List V} {p q : V→Bool}
    (hsub : ∀ v, p v=true→q v=true)
    {w : V} (hw : w∈ls) (hp : p w=false) (hq : q w=true) :
    (ls.filter p).length < (ls.filter q).length := by
  have weak (xs : List V) : (xs.filter p).length≤(xs.filter q).length := by
    induction xs with
    | nil => simp
    | cons a as ih =>
      by_cases h1 : p a=true
      · have h2:=hsub a h1
        simp [List.filter_cons,h1,h2]
        omega
      · cases h2 : q a <;> simp [List.filter_cons,h1,h2] <;> omega
  induction ls with
  | nil => simp at hw
  | cons a as ih =>
    rcases List.mem_cons.mp hw with rfl|hw
    · have h := weak as
      simp [List.filter_cons,hp,hq]
      omega
    · have h := ih hw
      by_cases h1 : p a=true
      · have h2:=hsub a h1
        simp [List.filter_cons,h1,h2]
        omega
      · cases h2 : q a <;> simp [List.filter_cons,h1,h2] <;> omega

def rank (ls : List V) (closer : V→V→Bool) (v : V) : Nat :=
  (ls.filter (fun u=>closer u v)).length

theorem rank_decreases {ls : List V} {closer : V→V→Bool}
    (trans : ∀ {a b c}, closer a b=true→closer b c=true→closer a c=true)
    (irrefl : ∀ a, closer a a=false)
    {u v : V} (hu : u∈ls) (hc : closer u v=true) :
    rank ls closer u < rank ls closer v :=
  filter_strict_count (fun z hz=>trans hz hc) hu (irrefl u) hc

inductive Path (ls : List V) (adj closer : V→V→Bool) :
    V→V→Nat→Prop where
  | done {v} : v∈ls → Path ls adj closer v v 0
  | cons {u v w n} : u∈ls → adj u v=true → closer v u=true →
      Path ls adj closer v w n → Path ls adj closer u w (n+1)

/-- Given finite candidate cell centers and a strict local descent toward
    the selected target center, the distance-decreasing path exists, and
    its length is no greater than the finite rank. No global bound on a
    continuous metric or numerical tolerance is assumed. -/
theorem descent_exists {ls : List V} {adj closer : V→V→Bool} {target : V}
    [DecidableEq V]
    (trans : ∀ {a b c}, closer a b=true→closer b c=true→closer a c=true)
    (irrefl : ∀ a, closer a a=false)
    (step : ∀ v, v∈ls→v≠target→
      ∃ u, u∈ls ∧ adj v u=true ∧ closer u v=true)
    (k : Nat) (v : V) (hv : v∈ls) (hr : rank ls closer v≤k) :
    ∃ n, n≤k ∧ Path ls adj closer v target n := by
  induction k generalizing v with
  | zero =>
    by_cases he : v=target
    · subst v; exact ⟨0,by omega,Path.done hv⟩
    · obtain ⟨u,hu,ha,hc⟩ := step v hv he
      have h := rank_decreases (ls:=ls) (closer:=closer) (fun hab hbc=>trans hab hbc) irrefl hu hc
      omega
  | succ k ih =>
    by_cases he : v=target
    · subst v; exact ⟨0,by omega,Path.done hv⟩
    · obtain ⟨u,hu,ha,hc⟩ := step v hv he
      have h := rank_decreases (ls:=ls) (closer:=closer) (fun hab hbc=>trans hab hbc) irrefl hu hc
      obtain ⟨n,hn,hpath⟩ := ih u hu (by omega)
      exact ⟨n+1,by omega,Path.cons hv ha hc hpath⟩

theorem finite_descent {ls : List V} {adj closer : V→V→Bool} {target v : V}
    [DecidableEq V]
    (trans : ∀ {a b c}, closer a b=true→closer b c=true→closer a c=true)
    (irrefl : ∀ a, closer a a=false)
    (step : ∀ v, v∈ls→v≠target→
      ∃ u, u∈ls ∧ adj v u=true ∧ closer u v=true)
    (hv : v∈ls) :
    ∃ n, n≤ls.length ∧ Path ls adj closer v target n := by
  apply descent_exists (ls:=ls) (adj:=adj) (closer:=closer) (target:=target) (fun hab hbc=>trans hab hbc) irrefl step ls.length v hv
  exact List.length_filter_le _ _

/-- The finite candidate-list descent supplies a bounded path to the
    exhaustive routing algorithm. -/
theorem path_to_enumeration {ls : List V} {adj closer : V→V→Bool}
    {v target : V} {n : Nat} (h : Path ls adj closer v target n) :
    ∃ xs, FiniteRouting.Path ls adj v xs ∧ xs.length=n+1 ∧
      xs.getLast?=some target := by
  induction h with
  | done hv => exact ⟨[_],FiniteRouting.Path.nil hv,by simp,by simp⟩
  | @cons u v w n hu ha hc hp ih =>
    obtain ⟨xs,hxs,hlen,hlast⟩ := ih
    refine ⟨u::xs,FiniteRouting.Path.cons hu ha hxs,by simp [hlen],?_⟩
    cases xs with
    | nil => simp at hlast
    | cons x xs => simpa using hlast

end HyperbolicBugma.DescentRouting

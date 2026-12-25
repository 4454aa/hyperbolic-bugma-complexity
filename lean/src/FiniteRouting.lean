import Std

namespace HyperbolicBugma.FiniteRouting

variable {V : Type}

inductive Path (vertices : List V) (adj : V→V→Bool) : V→List V→Prop where
  | nil {s} : s∈vertices → Path vertices adj s [s]
  | cons {s t xs} : s∈vertices → adj s t=true →
      Path vertices adj t xs → Path vertices adj s (s::xs)

def walks (vertices : List V) (adj : V→V→Bool) : Nat→V→List (List V)
  | 0,s => [[s]]
  | k+1,s => [s] :: vertices.flatMap fun t=>
      if adj s t then (walks vertices adj k t).map (s::·) else []

theorem path_start {vertices : List V} {adj : V→V→Bool} {s : V} {xs : List V}
    (h : Path vertices adj s xs) : s∈vertices := by cases h <;> assumption

theorem path_nonempty {vertices : List V} {adj : V→V→Bool} {s : V} {xs : List V}
    (h : Path vertices adj s xs) : 0<xs.length := by cases h <;> simp

theorem walks_complete {vertices : List V} {adj : V→V→Bool} {s : V} {xs : List V}
    (h : Path vertices adj s xs) (k : Nat) (hk : xs.length≤k+1) :
    xs∈walks vertices adj k s := by
  induction h generalizing k with
  | @nil s hs =>
    cases k <;> simp [walks]
  | @cons s t xs hs ha hp ih =>
    cases k with
    | zero =>
      have hn:=path_nonempty hp
      change xs.length+1≤1 at hk
      omega
    | succ k =>
      simp only [walks,List.mem_cons]
      right
      apply List.mem_flatMap.mpr
      refine ⟨t,path_start hp,?_⟩
      simp only [ha,if_true]
      exact List.mem_map.mpr ⟨xs,ih k (by simp at hk; omega),rfl⟩

theorem walks_sound {vertices : List V} {adj : V→V→Bool} {s : V} {xs : List V}
    (hs : s∈vertices) {k : Nat} (h : xs∈walks vertices adj k s) :
    Path vertices adj s xs ∧ xs.length≤k+1 := by
  induction k generalizing s xs with
  | zero =>
    simp [walks] at h
    subst xs
    exact ⟨Path.nil hs,by simp⟩
  | succ k ih =>
    simp only [walks,List.mem_cons] at h
    rcases h with h|h
    · subst xs
      exact ⟨Path.nil hs,by simp⟩
    · obtain ⟨t,ht,hx⟩ := List.mem_flatMap.mp h
      by_cases he : adj s t=true
      · simp only [he,if_true] at hx
        obtain ⟨ys,hys,rfl⟩ := List.mem_map.mp hx
        obtain ⟨hp,hlen⟩ := ih ht hys
        exact ⟨Path.cons hs he hp,by simp; omega⟩
      · simp [he] at hx

/-- A list of permitted paths for each of the four actual annular arms.
    The finite Cartesian enumeration preserves the full sets of choices,
    rather than independently picking paths which might then interfere. -/
def tuples {A : Type} : List (List A)→List (List A)
  | [] => [[]]
  | a::as => a.flatMap (fun v=>(tuples as).map (v::·))

inductive Pick {A : Type} : List (List A)→List A→Prop where
  | nil : Pick [] []
  | cons {choices : List A} {rest : List (List A)} {v : A} {vs : List A} :
      v∈choices→Pick rest vs→Pick (choices::rest) (v::vs)

theorem tuples_correct {A : Type} {choices : List (List A)} {xs : List A} :
    xs∈tuples choices ↔ Pick choices xs := by
  induction choices generalizing xs with
  | nil => simp [tuples]; constructor <;> intro h
           · subst xs; exact Pick.nil
           · cases h; rfl
  | cons a as ih =>
    constructor
    · intro h
      obtain ⟨v,hv,hm⟩ := List.mem_flatMap.mp h
      obtain ⟨ys,hy,rfl⟩ := List.mem_map.mp hm
      exact Pick.cons hv (ih.mp hy)
    · intro h
      cases h with
      | cons hv hp =>
        exact List.mem_flatMap.mpr ⟨_,hv,List.mem_map.mpr ⟨_,ih.mpr hp,rfl⟩⟩

def choose {A : Type} (ok : A→Bool) : List A→Option A
  | [] => none
  | a::as => if ok a then some a else choose ok as

theorem choose_complete {A : Type} {ok : A→Bool} {ls : List A} {v : A}
    (hv : v∈ls) (h : ok v=true) :
    ∃ w, choose ok ls=some w ∧ w∈ls ∧ ok w=true := by
  induction ls with
  | nil => simp at hv
  | cons a as ih =>
    by_cases ha : ok a=true
    · exact ⟨a,by simp [choose,ha],by simp,ha⟩
    · rcases List.mem_cons.mp hv with rfl|hv
      · contradiction
      · obtain ⟨w,hw,hm,ho⟩ := ih hv
        exact ⟨w,by simp [choose,ha,hw],by simp [hm],ho⟩

/-- Once the discretized paths supplied by the geometric argument are
    in a uniformly bounded path search space, simultaneous isolated
    routing can be found by a terminating exact finite search. -/
theorem choose_paths {A : Type} {choices : List (List A)} {xs : List A}
    {ok : List A→Bool} (h : Pick choices xs) (ho : ok xs=true) :
    ∃ ys, choose ok (tuples choices)=some ys ∧ Pick choices ys ∧ ok ys=true := by
  obtain ⟨ys,hy,hm,hok⟩ := choose_complete (tuples_correct.mpr h) ho
  exact ⟨ys,hy,tuples_correct.mp hm,hok⟩

end HyperbolicBugma.FiniteRouting

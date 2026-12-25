import ConjugateBounds
import AddressEnumerate

namespace HyperbolicBugma.BoundedCenterSearch
open HyperbolicBugma.Physical HyperbolicBugma.CoefficientBound HyperbolicBugma.AddressEnumerate
open HyperbolicBugma.DistanceCoefficient

/-- Explicit six-counter enumeration with polynomial numeric bound.
    It is not an enumeration of an exponentially long direction word. -/
def ints (B : Nat) : List Int := (List.range (2*B+1)).map (signed B)

def phis (B : Nat) : List Phi :=
  (ints B).flatMap (fun a => (ints B).map fun b=> ⟨a,b⟩)

def vectors (B : Nat) : List Vec :=
  (phis B).flatMap (fun k=>(phis B).flatMap (fun x=>(phis B).map fun y=>⟨k,x,y⟩))

theorem ints_mem {B : Nat} {a : Int} (h : a.natAbs≤B) : a∈ints B := by
  obtain ⟨i,hi,h'⟩:=signed_cover B a h
  exact List.mem_map.mpr ⟨i,List.mem_range.mpr hi,h'⟩

theorem phis_mem {B : Nat} {p : Phi} (h : pn p≤B) : p∈phis B := by
  have ha : p.a.natAbs≤B := by unfold pn at h; omega
  have hb : p.b.natAbs≤B := by unfold pn at h; omega
  unfold phis
  exact List.mem_flatMap.mpr ⟨p.a,ints_mem ha,List.mem_map.mpr ⟨p.b,ints_mem hb,by cases p; rfl⟩⟩

theorem vectors_mem {B : Nat} {p : Vec} (h : vn p≤B) : p∈vectors B := by
  have hk : pn p.k≤B := by unfold vn at h; omega
  have hx : pn p.x≤B := by unfold vn at h; omega
  have hy : pn p.y≤B := by unfold vn at h; omega
  unfold vectors
  exact List.mem_flatMap.mpr ⟨p.k,phis_mem hk,List.mem_flatMap.mpr
     ⟨p.x,phis_mem hx,List.mem_map.mpr ⟨p.y,phis_mem hy,by cases p; rfl⟩⟩⟩

theorem flatMap_length_const {A C : Type} (ls : List A) (f : A→List C) (K : Nat)
    (h : ∀ a, (f a).length=K) : (ls.flatMap f).length=ls.length*K := by
  induction ls with
  | nil => simp
  | cons a ls ih =>
    simp [List.flatMap_cons,h a,ih,Nat.add_mul,Nat.add_comm]

theorem ints_length (B : Nat) : (ints B).length=2*B+1 := by simp [ints]

theorem phis_length (B : Nat) : (phis B).length=(2*B+1)^2 := by
  unfold phis
  rw [flatMap_length_const (K:=2*B+1) _ _ (by intro a; simp [ints_length]),ints_length]
  simp [Nat.pow_succ]

theorem vectors_length (B : Nat) : (vectors B).length=(2*B+1)^6 := by
  unfold vectors
  rw [flatMap_length_const (K:=(2*B+1)^4) _ _]
  · rw [phis_length,←Nat.pow_add]
  · intro k
    rw [flatMap_length_const (K:=(2*B+1)^2) _ _ (by intro x; simp [phis_length]),phis_length,←Nat.pow_add]

def bound (M : Nat) := 100*(M+2)*(M+2)
def admissible (M : Nat) (v : Vec) : Bool :=
    decide (dot v v=Phi.one) && v.k.positive && !(v.k.sub ⟨M,0⟩).positive

def candidates (M : Nat) : List Vec := (vectors (bound M)).filter (admissible M)

/-- Exact completeness of the candidate list for *every* positive
    unit Lorentz vector with bounded positive time coordinate.
    In particular the list includes every true regular tiling center in
    that radius; no unverified "approximately closest" assumption. -/
theorem candidate_spec {M : Nat} {v : Vec} :
    v∈candidates M ↔ dot v v=Phi.one ∧ v.k.positive=true ∧ (v.k.sub ⟨M,0⟩).positive=false := by
  unfold candidates
  simp only [List.mem_filter,admissible,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true]
  constructor
  · rintro ⟨_,⟨h1,h2⟩,h3⟩
    exact ⟨h1,h2,by cases he:(v.k.sub ⟨M,0⟩).positive <;> simp_all⟩
  · rintro ⟨h1,h2,h3⟩
    exact ⟨vectors_mem (center_radius_coeff h1 h2 h3),⟨h1,h2⟩,by simp [h3]⟩

theorem candidate_length (M : Nat) :
    (candidates M).length≤(2*bound M+1)^6 := by
  unfold candidates
  rw [←vectors_length]
  exact List.length_filter_le _ _

/-- Radius-three finite metric-ball candidate budget, expressed solely
    through the integer coordinate arithmetic; the inessential constant
    is huge, but independent of the selected center or network size. -/
theorem radius_three_budget : (candidates 16).length≤(2*bound 16+1)^6 :=
  candidate_length 16

end HyperbolicBugma.BoundedCenterSearch

import AnnulusCanonicalStep
import DyadicAnnulus
import MetricDiscretization

namespace HyperbolicBugma.AnnulusStageList
set_option maxRecDepth 10000
set_option maxHeartbeats 5000000
open HyperbolicBugma.AnnulusCanonicalStep HyperbolicBugma.DyadicAnnulus
open HyperbolicBugma.RationalHyperboloid HyperbolicBugma.MetricDiscretization
open HyperbolicBugma.AnnulusArithmetic

/-- An explicit list, including both endpoints, for successive integral parameters. -/
def steps {A : Type} (f : Nat→A) : Nat→Nat→List A
  | 0,i => [f i]
  | n+1,i => f i::steps f n (i+1)

theorem steps_length {A : Type} (f : Nat→A) (n i : Nat) :
    (steps f n i).length=n+1 := by
  induction n generalizing i with
  | zero=>rfl
  | succ n ih=>simp [steps,ih,Nat.add_comm]

theorem steps_member {A : Type} (f : Nat→A) (n i : Nat) {p : A}
    (h : p∈steps f n i) : ∃ j, i≤j ∧ j≤i+n ∧ p=f j := by
  induction n generalizing i with
  | zero=>
    simp [steps] at h
    exact ⟨i,by omega,by omega,h⟩
  | succ n ih=>
    simp only [steps,List.mem_cons] at h
    rcases h with he|he
    · exact ⟨i,by omega,by omega,he⟩
    · obtain ⟨j,hj,hjn,hp⟩:=ih (i+1) he
      exact ⟨j,by omega,by omega,hp⟩

theorem steps_route {A : Type} {E : A→A→Prop} (f : Nat→A) (n i : Nat)
    (h : ∀ j,i≤j→j<i+n→E (f j) (f (j+1))) :
    Route E (f i) (f (i+n)) (steps f n i) := by
  induction n generalizing i with
  | zero=>simpa [steps] using Route.single (edge:=E) (f i)
  | succ n ih=>
    have hh := ih (i+1) (fun j hj hjn=>h j (by omega) (by omega))
    have he : i+1+n=i+(n+1) := by omega
    rw [he] at hh
    exact Route.cons (h i (by omega) (by omega)) hh

/-- Splice two route lists at their common endpoint, keeping that endpoint
    once. This is the executable version of route_append's witness. -/
def splice {A : Type} : List A→List A→List A
  | [],ys=>ys
  | [_],ys=>ys
  | a::b::xs,ys=>a::splice (b::xs) ys

theorem route_nonempty {A : Type} {E : A→A→Prop} {a b : A} {xs : List A}
    (r : Route E a b xs) : xs≠[] := by cases r <;> simp

theorem splice_cons {A : Type} {a : A} {xs ys : List A} (h : xs≠[]) :
    splice (a::xs) ys=a::splice xs ys := by
  cases xs with
  | nil=>contradiction
  | cons b xs=>rfl

theorem splice_route {A : Type} {E : A→A→Prop} {a b c : A} {xs ys : List A}
    (r : Route E a b xs) (s : Route E b c ys) :
    Route E a c (splice xs ys) ∧
    (splice xs ys).length+1=xs.length+ys.length ∧
    ∀ z∈splice xs ys,z∈xs∨z∈ys := by
  induction r with
  | single a=>exact ⟨s,by simp [splice]; omega,fun z hz=>Or.inr hz⟩
  | @cons a b c' xs h r ih=>
    have hnon:=route_nonempty r
    obtain ⟨hr,hlen,hm⟩:=ih s
    rw [splice_cons hnon]
    refine ⟨Route.cons h hr,by simp; omega,?_⟩
    intro z hz
    rcases List.mem_cons.mp hz with he|he
    · exact Or.inl (by simp [he])
    · rcases hm z he with hx|hy
      · exact Or.inl (List.mem_cons_of_mem _ hx)
      · exact Or.inr hy

def angParam (a c : Int) (i : Nat) : Int :=
  if a≤c then a+i else a-i

theorem angParam_start (a c : Int) : angParam a c 0=a := by simp [angParam]

theorem angParam_end (a c : Int) : angParam a c (c-a).natAbs=c := by
  unfold angParam
  by_cases h : a≤c
  · rw [if_pos h,Int.natAbs_of_nonneg (by omega : 0≤c-a)]; omega
  · rw [if_neg h]
    have he : (c-a).natAbs=(a-c).natAbs := by rw [show c-a=-(a-c) by omega,Int.natAbs_neg]
    rw [he,Int.natAbs_of_nonneg (by omega : 0≤a-c)]
    omega

theorem angParam_between (a c : Int) {i : Nat} (hi : i≤(c-a).natAbs) :
    (a≤angParam a c i ∧ angParam a c i≤c)∨(c≤angParam a c i ∧ angParam a c i≤a) := by
  unfold angParam
  by_cases h : a≤c
  · rw [if_pos h]
    have hh : (i:Int)≤c-a := by have he:=Int.natAbs_of_nonneg (by omega : 0≤c-a); omega
    exact Or.inl (by omega)
  · rw [if_neg h]
    have he : (c-a).natAbs=(a-c).natAbs := by rw [show c-a=-(a-c) by omega,Int.natAbs_neg]
    rw [he] at hi
    have hh : (i:Int)≤a-c := by have he:=Int.natAbs_of_nonneg (by omega : 0≤a-c); omega
    exact Or.inr (by omega)

def angularList (a c b R : Int) (hb : 0<b) (hR : 1≤R) : List RationalPoint :=
  steps (fun i=>pointAt (angParam a c i) b R hb hR) (c-a).natAbs 0

theorem angularList_route (a c b R : Int) (hb : 0<b) (hR : 1≤R) (hRb : R≤b) :
    Route ChartClose (pointAt a b R hb hR) (pointAt c b R hb hR)
      (angularList a c b R hb hR) := by
  have h:=steps_route (E:=ChartClose) (fun i=>pointAt (angParam a c i) b R hb hR)
    (c-a).natAbs 0 (by
      intro j _ _
      dsimp only
      unfold angParam
      by_cases he : a≤c
      · rw [if_pos he,if_pos he]
        have h' : a+(↑(j+1):Int)=a+(j:Int)+1 := by omega
        rw [h']
        exact canonical_angular_step _ _ _ hb hR hRb
      · rw [if_neg he,if_neg he]
        have h' : a-(↑j:Int)=(a-(↑(j+1):Int))+1 := by omega
        rw [h']
        exact chartClose_symm (canonical_angular_step _ _ _ hb hR hRb))
  dsimp only at h
  rw [Nat.zero_add,angParam_start,angParam_end] at h
  exact h

theorem angularList_member {a c b R : Int} {hb : 0<b} {hR : 1≤R} {p : RationalPoint}
    (h : p∈angularList a c b R hb hR) :
    ∃ x : Int,p=pointAt x b R hb hR ∧ ((a≤x∧x≤c)∨(c≤x∧x≤a)) := by
  obtain ⟨j,_,hj,he⟩:=steps_member _ _ _ h
  exact ⟨angParam a c j,he,angParam_between a c (by omega)⟩

def radialList (a b R S : Int) (hb : 0<b) (hR : 1≤R) : List RationalPoint :=
  steps (fun i=>pointAt a b (R+(i:Int)) hb (by omega)) (S-R).natAbs 0

theorem radialList_route (a b R S : Int) (hb : 0<b) (hR : 1≤R) (hRS : R≤S) :
    Route ChartClose (pointAt a b R hb hR) (pointAt a b S hb (by omega))
      (radialList a b R S hb hR) := by
  have h:=steps_route (E:=ChartClose) (fun i=>pointAt a b (R+(i:Int)) hb (by omega))
    (S-R).natAbs 0 (by
      intro j _ _
      dsimp only
      have h' : R+(↑(j+1):Int)=R+(j:Int)+1 := by omega
      simpa only [h'] using (canonical_radial_step a b (R+(j:Int)) hb (by omega)))
  dsimp only at h
  rw [Nat.zero_add] at h
  have he : R+(((S-R).natAbs:Nat):Int)=S := by rw [Int.natAbs_of_nonneg (by omega : 0≤S-R)]; omega
  simpa only [Int.ofNat_zero,Int.add_zero,he] using h

theorem radialList_member {a b R S : Int} {hb : 0<b} {hR : 1≤R} (hRS : R≤S)
    {p : RationalPoint} (h : p∈radialList a b R S hb hR) :
    ∃ r : Int,∃ hr : 1≤r,p=pointAt a b r hb hr ∧ R≤r∧r≤S := by
  obtain ⟨j,_,hj,he⟩:=steps_member _ _ _ h
  have h' : (j:Int)≤S-R := by
    have he:=Int.natAbs_of_nonneg (show 0≤S-R by omega)
    omega
  exact ⟨R+j,by omega,he,by omega,by omega⟩


end HyperbolicBugma.AnnulusStageList

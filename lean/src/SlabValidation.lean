import SlabData
namespace HyperbolicBugma.Periodic
open HyperbolicBugma.Physical

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

abbrev key := slabKey
abbrev less := slabLess

theorem less_trans {a b c : Vec} (h1 : less a b) (h2 : less b c) : less a c :=
  List.lex_trans Int.lt_trans h1 h2

theorem less_ne {a b : Vec} (h : less a b) : a≠b := by
  intro ha; subst b
  exact List.lex_irrefl (fun x : Int=>Int.lt_irrefl x) (key a) h

def checkSorted : List Vec → Bool
  | [] => true
  | [_] => true
  | a::b::xs => decide (less a b) && checkSorted (b::xs)

theorem sorted_pairwise : ∀ {xs : List Vec}, checkSorted xs=true → xs.Pairwise less
  | [],_ => .nil
  | [a],_ => by simp
  | a::b::xs,h => by
    have h' : decide (less a b)=true ∧ checkSorted (b::xs)=true := by
      simpa only [checkSorted,Bool.and_eq_true] using h
    have hr : less a b := of_decide_eq_true h'.1
    have htail := sorted_pairwise h'.2
    apply List.pairwise_cons.mpr
    refine ⟨?_,htail⟩
    intro x hx
    rcases List.mem_cons.mp hx with h|h
    · simpa [h] using hr
    · exact less_trans hr ((List.pairwise_cons.mp htail).1 x h)

theorem sorted_nodup {xs : List Vec} (h : checkSorted xs=true) : xs.Nodup :=
  (sorted_pairwise h).imp less_ne

def validA (p : Vec) : Bool := decide (nonpos (forward seam0.v p))
def validM (p : Vec) : Bool :=
  decide (strictPos (B p 0) ∧ nonneg (D p 0) ∧ coeffLE (D p 0) (D p 1) ∧ nonpos (forward seam1.v p))
def validZ (p : Vec) : Bool :=
  decide (strictPos (B p 0) ∧ nonneg (D p 0) ∧ coeffLE (D p 0) (D p 1) ∧ strictPos (forward seam1.v p))

theorem slab_counts : A.length=6152 ∧ M.length=18171 ∧ Mprime.length=18171 ∧ Zbase.length=18030 := by native_decide
theorem slab_sorted : checkSorted A=true ∧ checkSorted M=true ∧ checkSorted Mprime=true ∧ checkSorted Zbase=true := by native_decide
theorem slab_signs : A.all validA=true ∧ M.all validM=true ∧ Zbase.all validZ=true := by native_decide

/-- Middle block is exactly the image of the previous block under the
verified period. Sorting compares all six exact integer coefficients. -/
theorem middle_copy : (M.map (shift frame)).mergeSort (fun a b=>decide (less a b))=Mprime := rfl

theorem A_ok {p : Vec} (h : p∈A) : nonpos (forward seam0.v p) :=
  of_decide_eq_true (List.all_eq_true.mp slab_signs.1 p h)
theorem M_ok {p : Vec} (h : p∈M) :
    strictPos (B p 0) ∧ nonneg (D p 0) ∧ coeffLE (D p 0) (D p 1) ∧ nonpos (forward seam1.v p) :=
  of_decide_eq_true (List.all_eq_true.mp slab_signs.2.1 p h)
theorem Z_ok {p : Vec} (h : p∈Zbase) :
    strictPos (B p 0) ∧ nonneg (D p 0) ∧ coeffLE (D p 0) (D p 1) ∧ strictPos (forward seam1.v p) :=
  of_decide_eq_true (List.all_eq_true.mp slab_signs.2.2 p h)

end HyperbolicBugma.Periodic

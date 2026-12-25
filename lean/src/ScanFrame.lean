import GameRules

namespace HyperbolicBugma.ScanFrame
open HyperbolicBugma.Game

/-- The actual scan tests precisely these local values before consuming
    another ray entry. -/
def accepted (a : Entity) (h : Nat) (color : Option Nat) : Bool :=
  !(!heart a.id || a.h != h || (color.isSome && color != some (a.id/10)))
def continues (a : Entity) : Bool := a.id==131 || a.id%10==3

theorem scanAux_unfold (s : State) (q h : Nat) (xs : List (Nat×Nat)) (color : Option Nat) :
    scanAux s ((q,h)::xs) color =
    if accepted s.cells[q]! h color then
      (q,h,s.cells[q]!.id)::(if continues s.cells[q]! then
      scanAux s xs (some (s.cells[q]!.id/10)) else [])
    else [] := by
  by_cases hbad : (!heart s.cells[q]!.id || s.cells[q]!.h != h || (color.isSome && color != some (s.cells[q]!.id/10)))=true
  · simp only [scanAux,accepted,continues,hbad,if_true,Bool.not_true,if_false,Bool.false_eq_true]
  · have hfalse : (!heart s.cells[q]!.id || s.cells[q]!.h != h || (color.isSome && color != some (s.cells[q]!.id/10)))=false := by
      cases hh : (!heart s.cells[q]!.id || s.cells[q]!.h != h || (color.isSome && color != some (s.cells[q]!.id/10))) <;> simp_all
    simp only [scanAux,accepted,continues,hfalse,if_false,Bool.not_false,if_true,Bool.false_eq_true]

/-- A ray prefix is sufficient as soon as a consumed entry stopped the
    scan. This is different from truncating a continuing train of hearts. -/
def terminated (s : State) : List (Nat×Nat) → Option Nat → Bool
  | [],_ => false
  | (q,h)::xs,color =>
    if !accepted s.cells[q]! h color || !continues s.cells[q]! then true
    else terminated s xs (some (s.cells[q]!.id/10))

theorem scan_prefix {s : State} {xs : List (Nat×Nat)} {color : Option Nat}
    (ht : terminated s xs color=true) (ys : List (Nat×Nat)) :
    scanAux s (xs++ys) color=scanAux s xs color := by
  induction xs generalizing color with
  | nil => simp [terminated] at ht
  | cons p ps ih =>
    rcases p with ⟨q,h⟩
    simp only [List.cons_append,scanAux_unfold]
    by_cases ha : accepted s.cells[q]! h color=true
    · by_cases hb : continues s.cells[q]! = true
      · have hb' : continues s.cells[q]! = true := by
          cases hh : continues s.cells[q]! <;> simp_all
        simp [ha,hb']
        exact ih (by simpa [terminated,ha,hb'] using ht)
      · have hb' : continues s.cells[q]! = false := by
          cases hh : continues s.cells[q]! <;> simp_all
        simp [ha,hb']
    · have ha' : accepted s.cells[q]! h color=false := by
        cases hh : accepted s.cells[q]! h color <;> simp_all
      simp [ha']

def relabelRay (f : Nat → Nat) (rot : Nat → Nat → Nat) (xs : List (Nat×Nat)) : List (Nat×Nat) :=
  xs.map (fun (q,h) => (f q,rot q h))
def relabelHearts (f : Nat → Nat) (rot : Nat → Nat → Nat) (xs : List (Nat×Nat×Nat)) : List (Nat×Nat×Nat) :=
  xs.map (fun (q,h,id) => (f q,rot q h,id))

/-- State correspondence is required only for ray entries actually supplied.
    Matching IDs and whether the local heart points along the ray suffice;
    unused cells need not be equal or even exist on both boards. -/
def matchCells (s t : State) (f : Nat → Nat) (rot : Nat → Nat → Nat)
    (xs : List (Nat×Nat)) : Prop :=
  ∀ q h, (q,h)∈xs →
    t.cells[f q]!.id=s.cells[q]!.id ∧
    (t.cells[f q]!.h=rot q h ↔ s.cells[q]!.h=h)

theorem scan_relabel {s t : State} {f : Nat → Nat} {rot : Nat → Nat → Nat}
    {xs : List (Nat×Nat)} (hm : matchCells s t f rot xs) (color : Option Nat) :
    scanAux t (relabelRay f rot xs) color =
    relabelHearts f rot (scanAux s xs color) := by
  induction xs generalizing color with
  | nil => rfl
  | cons p ps ih =>
    rcases p with ⟨q,h⟩
    obtain ⟨hid,hh⟩ := hm q h (by simp)
    have hm' : matchCells s t f rot ps := by
      intro q h hmem
      exact hm q h (by simp [hmem])
    have ha : accepted t.cells[f q]! (rot q h) color = accepted s.cells[q]! h color := by
      by_cases hq : s.cells[q]!.h=h
      · have htq := hh.mpr hq
        simp [accepted,hid,hq,htq]
      · have htq : t.cells[f q]!.h ≠ rot q h := by
          intro he; exact hq (hh.mp he)
        have hq' : (s.cells[q]!.h != h)=true := bne_iff_ne.mpr hq
        have htq' : (t.cells[f q]!.h != rot q h)=true := bne_iff_ne.mpr htq
        simp only [accepted,hid,hq',htq',Bool.or_true,Bool.true_or,Bool.not_true]
    have hb : continues t.cells[f q]! = continues s.cells[q]! := by simp [continues,hid]
    simp only [relabelRay,List.map_cons,scanAux_unfold,ha,hb,hid]
    split
    · simp only [relabelHearts,List.map_cons]
      split
      · simpa [relabelRay,relabelHearts] using ih hm' (some (s.cells[q]!.id/10))
      · rfl
    · rfl

theorem terminated_relabel {s t : State} {f : Nat → Nat} {rot : Nat → Nat → Nat}
    {xs : List (Nat×Nat)} (hm : matchCells s t f rot xs) (color : Option Nat) :
    terminated t (relabelRay f rot xs) color=terminated s xs color := by
  induction xs generalizing color with
  | nil => rfl
  | cons p ps ih =>
    rcases p with ⟨q,h⟩
    obtain ⟨hid,hh⟩ := hm q h (by simp)
    have hm' : matchCells s t f rot ps := by
      intro q h hmem
      exact hm q h (by simp [hmem])
    have ha : accepted t.cells[f q]! (rot q h) color = accepted s.cells[q]! h color := by
      by_cases hq : s.cells[q]!.h=h
      · have htq := hh.mpr hq
        simp [accepted,hid,hq,htq]
      · have htq : t.cells[f q]!.h ≠ rot q h := by
          intro he; exact hq (hh.mp he)
        have hq' : (s.cells[q]!.h != h)=true := bne_iff_ne.mpr hq
        have htq' : (t.cells[f q]!.h != rot q h)=true := bne_iff_ne.mpr htq
        simp only [accepted,hid,hq',htq',Bool.or_true,Bool.true_or,Bool.not_true]
    have hb : continues t.cells[f q]! = continues s.cells[q]! := by simp [continues,hid]
    simp only [relabelRay,List.map_cons,terminated,ha,hb,hid]
    split
    · rfl
    · exact ih hm' _

/-- The consumed part of a ray may be embedded into a longer ray of a larger
    map, and the whole support-heart scan still agrees under relabeling. -/
theorem scan_frame {s t : State} {f : Nat → Nat} {rot : Nat → Nat → Nat}
    {xs : List (Nat×Nat)} (hm : matchCells s t f rot xs) {color : Option Nat}
    (ht : terminated s xs color=true) (oldTail newTail : List (Nat×Nat)) :
    scanAux t (relabelRay f rot xs ++ newTail) color =
      relabelHearts f rot (scanAux s (xs++oldTail) color) := by
  have ht' : terminated t (relabelRay f rot xs) color=true := by
    rw [terminated_relabel hm color,ht]
  rw [scan_prefix ht',scan_prefix ht,scan_relabel hm]

end HyperbolicBugma.ScanFrame

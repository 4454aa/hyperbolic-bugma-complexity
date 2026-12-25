import StateBound
import SpaceBound

/-! Byte-free, mixed-radix storage for the complete stable state. The 24
nonempty entity kinds and their orientations use exactly 96 slots.
The existing StableState structure also records player, theme, invincible
and terminal bits. -/
namespace HyperbolicBugma.FullState
open HyperbolicBugma

abbrev Cell := Fin 97
abbrev Kind := Fin 24
abbrev Facing := Fin 4
abbrev State (n : Nat) := StableState n

def ids : Vector Nat 24 :=
  ⟨#[1,101,102,103,111,112,113,121,122,123,131,11,12,13,14,16,17,18,21,22,23,24,25,26], rfl⟩

def kindId (k : Kind) : Nat := ids[k]
def kindOf (x : Nat) : Option Kind :=
  ((List.finRange 24).find? (fun k => kindId k=x))

def kindOfKTest : Bool :=
  (List.finRange 24).all (fun k => kindOf (kindId k)=some k)
theorem kindOfKTest_true : kindOfKTest=true := by decide
theorem kindOfKindId : ∀ k : Kind, kindOf (kindId k)=some k := by decide

def empty : Cell := 0

def pack (k : Kind) (h : Facing) : Cell :=
  ⟨1 + 4*k.val + h.val,by
    have hk := k.isLt
    have hh := h.isLt
    omega⟩

def decode (c : Cell) : Option (Kind × Facing) :=
  if c.val=0 then none else
    some (⟨(c.val-1)/4,by have hc:=c.isLt; omega⟩,
      ⟨(c.val-1)%4, Nat.mod_lt _ (by decide)⟩)

def decodeRepack : Cell → Cell := fun c =>
  match decode c with | none => empty | some (k,h) => pack k h

theorem decode_repack : ∀ c : Cell, decodeRepack c=c := by decide

theorem pack_decode (k : Kind) (h : Facing) : decode (pack k h) = some (k,h) := by
  have H : ∀ (i : Kind) (j : Facing), decode (pack i j) = some (i,j) := by decide
  exact H k h

def cellId (c : Cell) : Nat := match decode c with
  | none => 0 | some (k,_) => kindId k

def cellHeading (c : Cell) : Facing := match decode c with
  | none => 0 | some (_,h) => h

def fromId (x : Nat) (h : Facing) : Option Cell :=
  if x=0 then some empty else
  (kindOf x).map (fun k => pack k h)

/-- Only the finite types encoded by the original JS schema are representable. -/
def heart (x : Nat) : Bool := x==131 || (101≤x && x≤103) || (111≤x && x≤113) || (121≤x && x≤123)
def enemy (x : Nat) : Bool := (11≤x && x≤14) || x==16 || x==17 || x==18 || (21≤x && x≤26)
def validId (x : Nat) : Bool := x==0 || x==1 || heart x || enemy x

theorem packed_kind_is_legal : ∀ k : Kind, validId (kindId k)=true := by decide
theorem cellId_is_legal (c : Cell) : validId (cellId c)=true := by
  unfold cellId
  cases h : decode c with
  | none => rfl
  | some y => exact packed_kind_is_legal y.1

def boardGet : {n : Nat} → Board n → Nat → Cell
  | _, .nil, _ => empty
  | _, .cons c _, 0 => c
  | _, .cons _ t, i+1 => boardGet t i

def boardSet : {n : Nat} → Board n → Nat → Cell → Board n
  | _, .nil, _, _ => .nil
  | _, .cons _ t, 0, c => .cons c t
  | _, .cons a t, i+1, c => .cons a (boardSet t i c)

def blank : (n : Nat) → Board n
  | 0 => .nil
  | n+1 => .cons empty (blank n)

theorem boardGetSet_same {n : Nat} (b : Board n) (i : Nat) (hi : i<n) (c : Cell) :
    boardGet (boardSet b i c) i=c := by
  induction b generalizing i with
  | nil => omega
  | cons a t ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih i (by omega)

theorem boardGetSet_other {n : Nat} (b : Board n) {i j : Nat} (h : i≠j) (c : Cell) :
    boardGet (boardSet b i c) j=boardGet b j := by
  induction b generalizing i j with
  | nil => rfl
  | cons a t ih =>
    cases i <;> cases j
    · contradiction
    · rfl
    · rfl
    · apply ih
      omega

def get {n : Nat} (s : State n) (q : Fin n) : Cell := boardGet s.board q.val
def idAt {n : Nat} (s : State n) (q : Fin n) : Nat := cellId (get s q)
def heading {n : Nat} (s : State n) (q : Fin n) : Facing := cellHeading (get s q)

def writeCell {n : Nat} (s : State n) (q : Fin n) (c : Cell) : State n :=
  {s with board := boardSet s.board q.val c}

def writeId {n : Nat} (s : State n) (q : Fin n) (x : Nat) (h : Facing := 0) : State n :=
  writeCell s q ((fromId x h).getD empty)

def clear {n : Nat} (s : State n) (q : Fin n) : State n := writeCell s q empty

theorem get_writeCell_same {n : Nat} (s : State n) (q : Fin n) (c : Cell) :
    get (writeCell s q c) q=c := boardGetSet_same _ _ q.isLt _

theorem get_writeCell_other {n : Nat} (s : State n) {q p : Fin n} (hq : q≠p) (c : Cell) :
    get (writeCell s q c) p=get s p := boardGetSet_other _ (fun h => hq (Fin.ext h)) _

def face (x : Nat) : Facing := ⟨x%4,Nat.mod_lt _ (by decide)⟩

/- Explicit inverse of the state code used by the search. -/
def pairDecode {m n : Nat} (z : Fin (m*n)) : Fin m × Fin n :=
  have hm : 0<m := by
    have hz := z.isLt
    by_cases he : m=0
    · simp [he] at hz
    · omega
  ⟨⟨z.val%m,Nat.mod_lt _ hm⟩,⟨z.val/m,by
    apply (Nat.div_lt_iff_lt_mul hm).2
    simpa [Nat.mul_comm] using z.isLt⟩⟩

theorem pairDecode_encode {m n : Nat} (u : Fin m) (v : Fin n) :
    pairDecode (pairCode u v)=(u,v) := by
  have hm : 0<m := Nat.zero_lt_of_lt u.isLt
  apply Prod.ext
  · apply Fin.ext
    change (u.val+m*v.val)%m=u.val
    simp [Nat.mod_eq_of_lt u.isLt]
  · apply Fin.ext
    change (u.val+m*v.val)/m=v.val
    simp [Nat.add_mul_div_left _ _ hm,Nat.div_eq_of_lt u.isLt]

theorem pairCode_decode {m n : Nat} (z : Fin (m*n)) :
    pairCode (pairDecode z).1 (pairDecode z).2=z := by
  apply Fin.ext
  change z.val%m + m*(z.val/m)=z.val
  exact Nat.mod_add_div _ _

def boardDecode : {n : Nat} → Fin (97^n) → Board n
  | 0, _ => .nil
  | n+1, z =>
    let q := pairDecode (Fin.cast (Nat.pow_succ 97 n) z)
    .cons q.2 (boardDecode q.1)

theorem boardDecode_encode {n : Nat} (b : Board n) : boardDecode (boardCode b)=b := by
  induction b with
  | nil => rfl
  | @cons n c t ih =>
    simp only [boardCode,boardDecode]
    have h : Fin.cast (Nat.pow_succ 97 n) (Fin.cast (Nat.pow_succ 97 n).symm (pairCode (boardCode t) c)) = pairCode (boardCode t) c := by
      apply Fin.ext; rfl
    rw [h,pairDecode_encode,ih]

def stableDecode {n : Nat} (z : Fin (stateBound n)) : State n :=
  let p₁ := pairDecode z
  let p₂ := pairDecode p₁.1
  let p₃ := pairDecode p₂.1
  let p₄ := pairDecode p₃.1
  ⟨boardDecode p₁.2,p₂.2,p₄.1,p₄.2,p₃.2⟩

theorem stableDecode_encode {n : Nat} (s : State n) : stableDecode (stableCode s)=s := by
  cases s
  simp [stableDecode,stableCode,pairDecode_encode,boardDecode_encode]

theorem state_finite_bound {n : Nat} (R : State n → State n → Prop)
    {s t : State n} {xs : List (State n)} (p : HyperbolicBugma.Path R s t xs) :
    ∃ ys, HyperbolicBugma.Path R s t ys ∧ ys.Nodup ∧ ys.length-1<42*n*97^n :=
  finite_run_bound p

end HyperbolicBugma.FullState

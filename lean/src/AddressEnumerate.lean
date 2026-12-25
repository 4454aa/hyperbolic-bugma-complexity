import AddressCoefficients

/-! Enumerate exact Gram frames using only a fixed number of bounded counters.
The numerical magnitude may be exponential in the address's bit length;
the number of simultaneously stored counters is constant. -/
namespace HyperbolicBugma.AddressEnumerate
set_option maxHeartbeats 50000
open HyperbolicBugma.Physical HyperbolicBugma.CoefficientBound HyperbolicBugma.AddressCoefficients

def findNat {α : Type} (p : Nat → Option α) : Nat→Option α
  | 0 => none
  | m+1 => match p m with
    | some x => some x
    | none => findNat p m

theorem findNat_sound {α : Type} {p : Nat→Option α} {n : Nat} {x : α}
    (h : findNat p n=some x) : ∃ i<n, p i=some x := by
  induction n with
  | zero => simp [findNat] at h
  | succ n ih =>
    unfold findNat at h
    cases hp : p n with
    | none =>
      simp only [hp] at h
      obtain ⟨i,hi,he⟩ := ih h
      exact ⟨i,by omega,he⟩
    | some y =>
      simp only [hp,Option.some.injEq] at h
      exact ⟨n,by omega,h▸hp⟩

theorem findNat_complete {α : Type} {p : Nat→Option α} {n i : Nat} {x : α}
    (hi : i<n) (h : p i=some x) : (findNat p n).isSome=true := by
  induction n with
  | zero => omega
  | succ n ih =>
    unfold findNat
    cases hp : p n with
    | some y => rfl
    | none =>
      by_cases he : i=n
      · simp [he,hp] at h
      · exact ih (by omega)

def signed (B i : Nat) : Int := (i:Int)-(B:Int)

theorem signed_range (B i : Nat) (hi : i<2*B+1) : (signed B i).natAbs≤B := by
  unfold signed
  omega

theorem signed_cover (B : Nat) (x : Int) (h : x.natAbs≤B) :
    ∃ i<2*B+1, signed B i=x := by
  let i := (x+(B:Int)).toNat
  have hx := Int.le_natAbs (a:=x)
  have hy := Int.le_natAbs (a:= -x)
  rw [Int.natAbs_neg] at hy
  have hi : 0≤x+(B:Int) := by omega
  have hz := Int.toNat_of_nonneg hi
  exact ⟨i,by unfold i; omega, by unfold signed i; omega⟩

def findInt {α : Type} (B : Nat) (p : Int→Option α) : Option α :=
  findNat (fun i => p (signed B i)) (2*B+1)

theorem findInt_sound {α : Type} {p : Int→Option α} {B : Nat} {x : α}
    (h : findInt B p=some x) : ∃ i : Int, i.natAbs≤B ∧ p i=some x := by
  unfold findInt at h
  obtain ⟨i,hi,he⟩ := findNat_sound (p:=fun i=>p (signed B i)) (n:=2*B+1) h
  exact ⟨signed B i,signed_range B i hi,he⟩

theorem findInt_complete {α : Type} {p : Int→Option α} {B : Nat} {x : α} {i : Int}
    (hi : i.natAbs≤B) (h : p i=some x) : (findInt B p).isSome=true := by
  obtain ⟨j,hj,he⟩ := signed_cover B i hi
  unfold findInt
  exact findNat_complete (p:=fun i=>p (signed B i)) (n:=2*B+1) (x:=x) hj (by simp [he,h])

def findPhi {α : Type} (B : Nat) (p : Phi→Option α) : Option α :=
  findInt B fun a => findInt B fun b => p ⟨a,b⟩

theorem findPhi_sound {α : Type} {p : Phi→Option α} {B : Nat} {x : α}
    (h : findPhi B p=some x) : ∃ i : Phi, p i=some x := by
  unfold findPhi at h
  obtain ⟨a,_,ha⟩ := findInt_sound (p:=fun a=>findInt B (fun b=>p ⟨a,b⟩)) (B:=B) h
  obtain ⟨b,_,hb⟩ := findInt_sound (p:=fun b=>p ⟨a,b⟩) (B:=B) ha
  exact ⟨⟨a,b⟩,hb⟩

theorem findPhi_complete {α : Type} {p : Phi→Option α} {B : Nat} {x : α} {i : Phi}
    (hi : pn i≤B) (h : p i=some x) : (findPhi B p).isSome=true := by
  have ha : i.a.natAbs≤B := by unfold pn at hi; omega
  have hb : i.b.natAbs≤B := by unfold pn at hi; omega
  have hh : (findInt B (fun b=>p ⟨i.a,b⟩)).isSome=true :=
    findInt_complete (p:=fun b=>p ⟨i.a,b⟩) hb h
  cases he : findInt B (fun b=>p ⟨i.a,b⟩) with
  | none => simp [he] at hh
  | some v =>
    unfold findPhi
    exact findInt_complete (p:=fun a=>findInt B (fun b=>p ⟨a,b⟩)) ha he

def findVec {α : Type} (B : Nat) (p : Vec→Option α) : Option α :=
  findPhi B fun k => findPhi B fun x => findPhi B fun y => p ⟨k,x,y⟩

theorem findVec_sound {α : Type} {p : Vec→Option α} {B : Nat} {x : α}
    (h : findVec B p=some x) : ∃ v : Vec, p v=some x := by
  unfold findVec at h
  obtain ⟨k,hk⟩ := findPhi_sound (p:=fun k=>findPhi B (fun x=>findPhi B (fun y=>p ⟨k,x,y⟩))) (B:=B) h
  obtain ⟨a,ha⟩ := findPhi_sound (p:=fun x=>findPhi B (fun y=>p ⟨k,x,y⟩)) (B:=B) hk
  obtain ⟨b,hb⟩ := findPhi_sound (p:=fun y=>p ⟨k,a,y⟩) (B:=B) ha
  exact ⟨⟨k,a,b⟩,hb⟩

theorem findVec_complete {α : Type} {p : Vec→Option α} {B : Nat} {x : α} {v : Vec}
    (hv : vn v≤B) (h : p v=some x) : (findVec B p).isSome=true := by
  have hk : pn v.k≤B := by unfold vn at hv; omega
  have hx : pn v.x≤B := by unfold vn at hv; omega
  have hy : pn v.y≤B := by unfold vn at hv; omega
  have hh := findPhi_complete (p:=fun y=>p ⟨v.k,v.x,y⟩) hy h
  cases he : findPhi B (fun y=>p ⟨v.k,v.x,y⟩) with
  | none => simp [he] at hh
  | some z =>
    have hh' := findPhi_complete (p:=fun x=>findPhi B (fun y=>p ⟨v.k,x,y⟩)) hx he
    cases he' : findPhi B (fun x=>findPhi B (fun y=>p ⟨v.k,x,y⟩)) with
    | none => simp [he'] at hh'
    | some z' =>
      unfold findVec
      exact findPhi_complete (p:=fun k=>findPhi B (fun x=>findPhi B (fun y=>p ⟨k,x,y⟩))) hk he'

def enumerate (target : Vec) (extra : Frame→Bool) : Option Frame :=
  let B := tangentBudget (pn target.k)
  findVec B fun v => findVec B fun w =>
    let f : Frame := ⟨target,v,w⟩
    if gramValid f && extra f then some f else none

theorem enumerate_sound {target : Vec} {extra : Frame→Bool} {F : Frame}
    (h : enumerate target extra=some F) :
    F.c0=target ∧ gramValid F=true ∧ extra F=true := by
  unfold enumerate at h
  dsimp only at h
  let B := tangentBudget (pn target.k)
  let p := fun (v w : Vec) => if gramValid ⟨target,v,w⟩ && extra ⟨target,v,w⟩ then some (⟨target,v,w⟩ : Frame) else none
  change findVec B (fun v=>findVec B (p v))=some F at h
  obtain ⟨v,hv⟩ := findVec_sound (p:=fun v=>findVec B (p v)) (B:=B) h
  obtain ⟨w,hw⟩ := findVec_sound (p:=p v) (B:=B) hv
  unfold p at hw
  split at hw
  · rename_i he
    have H : (⟨target,v,w⟩ : Frame)=F := Option.some.inj hw
    subst F
    exact ⟨rfl,(by simp at he; exact he.1),(by simp at he; exact he.2)⟩
  · contradiction

theorem enumerate_complete (target : Vec) (extra : Frame→Bool) (F : Frame)
    (ht : F.c0=target) (hg : gramValid F=true) (he : extra F=true) :
    (enumerate target extra).isSome=true := by
  cases F with
  | mk u v w =>
    change u=target at ht
    subst u
    have ⟨h0,h1,h2,h01,h02,_⟩ := of_decide_eq_true hg
    have hv := tangent_bound target v h0 h1 h01
    have hw := tangent_bound target w h0 h2 h02
    let p := fun (v w : Vec) => if gramValid ⟨target,v,w⟩ && extra ⟨target,v,w⟩ then some (⟨target,v,w⟩ : Frame) else none
    have hp : p v w=some ⟨target,v,w⟩ := by simp [p,hg,he]
    have hh := findVec_complete (p:=p v) hw hp
    cases hy : findVec (tangentBudget (pn target.k)) (p v) with
    | none => simp [hy] at hh
    | some z =>
      unfold enumerate
      change (findVec (tangentBudget (pn target.k)) (fun v=>findVec (tangentBudget (pn target.k)) (p v))).isSome=true
      exact findVec_complete (p:=fun v=>findVec (tangentBudget (pn target.k)) (p v)) hv hy

theorem enumerate_exists_iff (target : Vec) (extra : Frame→Bool) :
    (enumerate target extra).isSome=true ↔
    ∃ F : Frame, F.c0=target ∧ gramValid F=true ∧ extra F=true := by
  constructor
  · intro h
    cases he : enumerate target extra with
    | none => simp [he] at h
    | some F => exact ⟨F,enumerate_sound he⟩
  · rintro ⟨F,ht,hg,he⟩
    exact enumerate_complete target extra F ht hg he

end HyperbolicBugma.AddressEnumerate

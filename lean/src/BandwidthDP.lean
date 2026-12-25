import BandwidthWindow
namespace HyperbolicBugma.BandwidthDP
open HyperbolicBugma.BandwidthWindow HyperbolicBugma.RouteContraction

/-- The two data maintained by the fixed-width prefix search. A candidate
predecessor chain (not the entire prefix permutation) is stored separately. -/
structure WindowState (V : Type) where
  window : List V
  placed : V→Bool

def key {V : Type} (nb : V→List V) (s : WindowState V) : List V×List Bool :=
  (s.window,signature s.window nb s.placed)

def stateClosed {V : Type} (adj : V→V→Prop) (s : WindowState V) : Prop :=
  Closed adj s.window s.placed

theorem key_injective_on_closed {V : Type} {adj : V→V→Prop} {nb : V→List V}
    (sym : ∀ {u v},adj u v→adj v u) (hnb : ∀ u v,adj u v→v∈nb u)
    (conn : ∀ u v,Reach adj u v) {a b : WindowState V}
    (ha : stateClosed adj a) (hb : stateClosed adj b) (hne : a.window≠[])
    (h : key nb a=key nb b) : a=b := by
  rcases a with ⟨wa,pa⟩
  rcases b with ⟨wb,pb⟩
  have he := Prod.mk.inj h
  change wa=wb ∧ signature wa nb pa=signature wb nb pb at he
  obtain ⟨rfl,hsig⟩:=he
  have hc : ∀ u,∃ z,z∈wa ∧ Reach adj u z := by
    intro u
    cases wa with
    | nil=>contradiction
    | cons z zs=>exact ⟨z,by simp,conn u z⟩
  have hp:=signature_determines_placed sym hnb hc ha hb hsig
  change pa=pb at hp
  subst pb
  rfl

/-- List of all exact-length words over an explicit finite alphabet. -/
def words {A : Type} (alphabet : List A) : Nat→List (List A)
  | 0=>[[]]
  | k+1=>alphabet.flatMap (fun x=>(words alphabet k).map (List.cons x))

theorem words_complete {A : Type} {alphabet : List A} {xs : List A} {k : Nat}
    (hl : xs.length=k) (hm : ∀ x∈xs,x∈alphabet) : xs∈words alphabet k := by
  induction xs generalizing k with
  | nil=>
    have h0:k=0:=by simpa using hl.symm
    subst k
    simp [words]
  | cons x xs ih=>
    cases k with
    | zero=>simp at hl
    | succ k=>
      have ht:xs.length=k:=by simpa using hl
      have htail:=ih ht (fun y hy=>hm y (by simp [hy]))
      exact List.mem_flatMap.mpr ⟨x,hm x (by simp),List.mem_map.mpr ⟨xs,htail,rfl⟩⟩

theorem flatmap_length_const {A B : Type} (xs : List A) (f : A→List B) (k : Nat)
    (h : ∀ a,(f a).length=k) : (xs.flatMap f).length=xs.length*k := by
  induction xs with
  | nil=>simp
  | cons x xs ih=>simp [List.flatMap_cons,h,ih,Nat.add_mul,Nat.add_comm]

theorem words_length {A : Type} (alphabet : List A) (k : Nat) :
    (words alphabet k).length=alphabet.length^k := by
  induction k with
  | zero=>simp [words]
  | succ k ih=>
    unfold words
    rw [flatmap_length_const _ _ (alphabet.length^k) (by intro x;simp [ih])]
    simp [Nat.pow_succ,Nat.mul_comm]

def pad {A : Type} (default : A) (k : Nat) (xs : List A) : List A :=
  xs++List.replicate (k-xs.length) default

theorem pad_length {A : Type} {default : A} {xs : List A} {k : Nat}
    (h : xs.length≤k) : (pad default k xs).length=k := by simp [pad];omega

theorem pad_take {A : Type} (default : A) (k : Nat) (xs : List A) :
    (pad default k xs).take xs.length=xs := by simp [pad,List.take_append_of_le_length]

def encodeWindow {N : Nat} (w : Nat) (xs : List (Fin N)) : List (Option (Fin N)) :=
  pad none w (xs.map some)

theorem filterMap_some {A : Type} (xs : List A) :
    (xs.map some).filterMap id=xs := by induction xs <;> simp_all

theorem decodeWindow {N : Nat} (w : Nat) (xs : List (Fin N)) :
    (encodeWindow w xs).filterMap id=xs := by
  unfold encodeWindow pad
  simp only [List.filterMap_append,filterMap_some]
  have h : (List.replicate (w-(xs.map some).length) (none : Option (Fin N))).filterMap id=[] := by
    induction (w-(xs.map some).length) with
    | zero=>rfl
    | succ k ih=>simp [List.replicate_succ,ih]
  rw [h,List.append_nil]

def code {N : Nat} (nb : Fin N→List (Fin N)) (w : Nat) (s : WindowState (Fin N)) :
    List (Option (Fin N))×List Bool :=
  (encodeWindow w s.window,pad false (2*w*w) (signature s.window nb s.placed))

def codeUniverse (N w : Nat) : List (List (Option (Fin N))×List Bool) :=
  (words (none::(List.finRange N).map some) w).flatMap (fun a=>
    (words [false,true] (2*w*w)).map (fun b=>(a,b)))

theorem codeUniverse_length (N w : Nat) :
    (codeUniverse N w).length=(N+1)^w*2^(2*w*w) := by
  unfold codeUniverse
  rw [flatmap_length_const _ _ (2^(2*w*w)) (by intro x;simp [words_length]),words_length]
  simp [Nat.add_comm]

theorem finRange_mem {N : Nat} (v : Fin N) : v∈List.finRange N := by
  have h : v.val<(List.finRange N).length:=by simpa using v.isLt
  have he : (List.finRange N)[v.val]=v:=by rw [List.getElem_finRange h];apply Fin.ext;rfl
  rw [←he]
  exact List.getElem_mem h

theorem code_mem {N w : Nat} {nb : Fin N→List (Fin N)} {s : WindowState (Fin N)}
    (hw : s.window.length≤w) (hd : ∀ v,(nb v).length≤2*w) :
    code nb w s∈codeUniverse N w := by
  have hsig:=signature_length s.window nb s.placed w hw hd
  have ha : encodeWindow w s.window∈words (none::(List.finRange N).map some) w := by
    apply words_complete
    · apply pad_length;simpa
    · intro x hx
      simp only [encodeWindow,pad,List.mem_append] at hx
      rcases hx with hx|hx
      · obtain ⟨v,_,rfl⟩:=List.mem_map.mp hx
        exact List.mem_cons.mpr (Or.inr (List.mem_map.mpr ⟨v,finRange_mem v,rfl⟩))
      · have he:x=none:=List.eq_of_mem_replicate hx
        simp [he]
  have hb : pad false (2*w*w) (signature s.window nb s.placed)∈words [false,true] (2*w*w) := by
    apply words_complete (pad_length hsig)
    intro x _;cases x <;> simp
  exact List.mem_flatMap.mpr ⟨_,ha,List.mem_map.mpr ⟨_,hb,rfl⟩⟩

theorem code_injective_on_closed {N w : Nat} {adj : Fin N→Fin N→Prop}
    {nb : Fin N→List (Fin N)} (sym : ∀ {u v},adj u v→adj v u)
    (hnb : ∀ u v,adj u v→v∈nb u) (conn : ∀ u v,Reach adj u v)
    {a b : WindowState (Fin N)} (ha : stateClosed adj a) (hb : stateClosed adj b)
    (hne : a.window≠[]) (he : code nb w a=code nb w b) : a=b := by
  have H:=Prod.mk.inj he
  change encodeWindow w a.window=encodeWindow w b.window ∧
    pad false (2*w*w) (signature a.window nb a.placed)=
      pad false (2*w*w) (signature b.window nb b.placed) at H
  have hwin : a.window=b.window:=by
    have h:=congrArg (fun xs=>List.filterMap id xs) H.1
    simpa only [decodeWindow] using h
  have hlen : (signature a.window nb a.placed).length=(signature b.window nb b.placed).length:=by
    simp [signature,hwin]
  have hsig : signature a.window nb a.placed=signature b.window nb b.placed:=by
    have h:=congrArg (fun xs=>List.take (signature a.window nb a.placed).length xs) H.2
    change List.take (signature a.window nb a.placed).length
      (pad false (2*w*w) (signature a.window nb a.placed))=
      List.take (signature a.window nb a.placed).length
      (pad false (2*w*w) (signature b.window nb b.placed)) at h
    rw [pad_take,hlen,pad_take] at h
    exact h
  exact key_injective_on_closed sym hnb conn ha hb hne (Prod.ext hwin hsig)

end HyperbolicBugma.BandwidthDP

import RouteContraction
import StripLayout
import BandwidthBlocks
namespace HyperbolicBugma.GadgetSource
open HyperbolicBugma.StripLayout HyperbolicBugma.RouteContraction


/-- The precise two-tunnel gadget used in the cited source theorem.
The first and third ports are the control tunnel, the second and
fourth are its dependent tunnel. States have exactly two bits. -/
abbrev Bits := Fin 2 × Fin 2
def bitsValue (a : Bits) : Nat×Nat := (a.1.val,a.2.val)
def opposite (f : Fin 4) : Fin 4 := ⟨(f.val+2)%4,Nat.mod_lt _ (by decide)⟩
def allowed (a : Nat×Nat) (i : Nat) : Prop :=
  i/2=(if i%2=0 then a.1 else a.2) ∧ (i%2=1→a.1=1)
def flip (a : Nat×Nat) (i : Nat) : Nat×Nat :=
  (if i%2=0 then 1-a.1 else a.1,if i%2=1 then 1-a.2 else a.2)
def update {A : Type} (a : Nat→A) (i : Nat) (r : A) : Nat→A :=
  fun j=>if j=i then r else a j
structure LogicalState where
  pos : Port
  labels : Nat→Nat×Nat
inductive Ideal (locked : Nat→Prop) (wire : Port→Port→Prop) : LogicalState→LogicalState→Prop where
  | travel (p q : Port) (bs : Nat→Nat×Nat) : wire p q→Ideal locked wire ⟨p,bs⟩ ⟨q,bs⟩
  | cross (p : Port) (bs : Nat→Nat×Nat) : locked p.block→allowed (bs p.block) p.side.val→
    Ideal locked wire ⟨p,bs⟩ ⟨⟨p.block,opposite p.side⟩,update bs p.block (flip (bs p.block) p.side.val)⟩
def bitFlip (x : Fin 2) : Fin 2 := ⟨1-x.val,by omega⟩
def enabled (a : Bits) (i : Fin 4) : Bool :=
  (i.val/2 == (if i.val%2=0 then a.1.val else a.2.val)) &&
  (i.val%2==0 || a.1.val==1)
def changeBits (a : Bits) (i : Fin 4) : Bits :=
  if i.val%2=0 then (bitFlip a.1,a.2) else (a.1,bitFlip a.2)
def lockMove (a : Bits) (i : Fin 4) : Option (Fin 4×Bits) :=
  if enabled a i then some (opposite i,changeBits a i) else none

theorem enabled_iff (a : Bits) (i : Fin 4) :
    enabled a i=true ↔ allowed (bitsValue a) i.val := by
  simp [enabled,allowed,bitsValue]
  omega

theorem changeBits_eq (a : Bits) (i : Fin 4) :
    bitsValue (changeBits a i)=flip (bitsValue a) i.val := by
  by_cases h : i.val%2=0
  · simp [changeBits,h,bitsValue,flip,bitFlip] <;> omega
  · have h1 : i.val%2=1 := by omega
    simp [changeBits,h,h1,bitsValue,flip,bitFlip]

theorem bitsValue_inj {a b : Bits} (h : bitsValue a=bitsValue b) : a=b := by
  apply Prod.ext <;> apply Fin.ext
  · exact congrArg Prod.fst h
  · exact congrArg Prod.snd h

theorem lockMove_spec (a : Bits) (i j : Fin 4) (b : Bits) :
    lockMove a i=some (j,b) ↔
      allowed (bitsValue a) i.val ∧ j=opposite i ∧
      bitsValue b=flip (bitsValue a) i.val := by
  by_cases h : enabled a i=true
  · have ha := (enabled_iff a i).mp h
    unfold lockMove
    rw [if_pos h]
    constructor
    · intro he
      have hh:=Option.some.inj he
      have hj : opposite i=j:=congrArg Prod.fst hh
      have hb : changeBits a i=b:=congrArg Prod.snd hh
      exact ⟨ha,hj.symm,by rw [←hb,changeBits_eq]⟩
    · rintro ⟨_,hj,hb⟩
      have hb' : b=changeBits a i := bitsValue_inj (hb.trans (changeBits_eq a i).symm)
      rw [hj,hb']
  · have hn : ¬allowed (bitsValue a) i.val := fun hh=>h ((enabled_iff a i).mpr hh)
    have hf : enabled a i=false := by cases h' : enabled a i <;> simp_all
    simp [lockMove,hf,hn]

/-- Deterministic is built into Option; reversibility and the fixed-tunnel
condition are checked exhaustively on the actual finite transition table. -/
theorem lock_reversible_table : ∀ (a b c d : Fin 2) (i j : Fin 4),
    lockMove (a,b) i=some (j,(c,d))→lockMove (c,d) j=some (i,(a,b)) := by decide
theorem lock_reversible (a b : Bits) (i j : Fin 4) :
    lockMove a i=some (j,b)→lockMove b j=some (i,a) :=
  lock_reversible_table a.1 a.2 b.1 b.2 i j

theorem lock_fixed_tunnel_table : ∀ (a b c d : Fin 2) (i j : Fin 4),
    lockMove (a,b) i=some (j,(c,d))→j.val=i.val^^^2 := by decide
theorem lock_fixed_tunnel (a b : Bits) (i j : Fin 4) :
    lockMove a i=some (j,b)→j.val=i.val^^^2 :=
  lock_fixed_tunnel_table a.1 a.2 b.1 b.2 i j

theorem lock_interacting :
    lockMove ((0:Fin 2),(0:Fin 2)) (0:Fin 4)=some ((2:Fin 4),((1:Fin 2),(0:Fin 2))) ∧
    lockMove ((0:Fin 2),(0:Fin 2)) (1:Fin 4)=none ∧
    lockMove ((1:Fin 2),(0:Fin 2)) (1:Fin 4)=some ((3:Fin 4),((1:Fin 2),(1:Fin 2))) := by decide

inductive Device where
  | lock (a : Bits)
  | branch
  deriving DecidableEq,Repr,Inhabited

/-- Matching edges are explicit, with at most one incident edge per
location; branches have exactly the three locations 0,1,2.
There are no implicit all-device paths or arbitrary-degree gadgets. -/
structure Instance where
  devices : Array Device
  matching : List (Port×Port)
  start : Port
  goal : Port

def isLock (S : Instance) (i : Nat) : Prop :=
  ∃ a,S.devices[i]?=some (.lock a)
def isBranch (S : Instance) (i : Nat) : Prop :=
  S.devices[i]?=some .branch
def validPort (S : Instance) (p : Port) : Prop :=
  isLock S p.block ∨ isBranch S p.block ∧ p.side.val<3
def matched (S : Instance) (p q : Port) : Prop :=
  (p,q)∈S.matching ∨ (q,p)∈S.matching
def branchEdge (S : Instance) (p q : Port) : Prop :=
  isBranch S p.block ∧ p.block=q.block ∧ p.side.val<3 ∧ q.side.val<3

/-- The source is a partial matching, not a general connection graph.
Unmatched locations are legitimate. Start and goal may coincide. -/
structure Valid (S : Instance) : Prop where
  start : validPort S S.start
  goal : validPort S S.goal
  matching_valid : ∀ {p q},matched S p q→validPort S p ∧ validPort S q ∧ p≠q
  matching_unique : ∀ {p q r},matched S p q→matched S p r→q=r

def wire (S : Instance) (p q : Port) : Prop :=
  matched S p q ∨ branchEdge S p q

def getLabel (S : Instance) (i : Nat) : Nat×Nat :=
  match S.devices[i]? with
  | some (.lock a)=>bitsValue a
  | _=> (0,0)
def initial (S : Instance) : LogicalState := ⟨S.start,getLabel S⟩

/-- Exactly the source problem of MIT Gadgets Group et al., SAND 2025:
matching and three-way branches freely traversable, and only the
specified reversible interacting lock updates its own local state. -/
def sourceStep (S : Instance) : LogicalState→LogicalState→Prop :=
  Ideal (isLock S) (wire S)
def solvable (S : Instance) : Prop :=
  ∃ t, t.pos=S.goal ∧ Reach (sourceStep S) (initial S) t

theorem matched_symm {S : Instance} {p q : Port} (h : matched S p q) : matched S q p :=
  h.elim Or.inr Or.inl
theorem branch_valid {S : Instance} {p q : Port} (h : branchEdge S p q) :
    validPort S p ∧ validPort S q := by
  exact ⟨Or.inr ⟨h.1,h.2.2.1⟩,Or.inr ⟨h.2.1 ▸ h.1,h.2.2.2⟩⟩
theorem wire_valid {S : Instance} (hS : Valid S) {p q : Port} (h : wire S p q) :
    validPort S p ∧ validPort S q := by
  rcases h with hm|hb
  · exact ⟨(hS.matching_valid hm).1,(hS.matching_valid hm).2.1⟩
  · exact branch_valid hb

theorem valid_block {S : Instance} {p : Port} (h : validPort S p) :
    p.block<S.devices.size := by
  have ho : (S.devices[p.block]?).isSome=true := by
    rcases h with ⟨a,ha⟩|⟨hb,_⟩
    · simp [ha]
    · simp [isBranch] at hb
      simp [hb]
  apply Classical.byContradiction
  intro hn
  have he : S.devices[p.block]?=none := Array.getElem?_eq_none (by omega)
  simp [he] at ho

def goodLabels (a : Nat→Nat×Nat) : Prop := ∀ i,(a i).1<2 ∧ (a i).2<2
def validState (S : Instance) (a : LogicalState) := validPort S a.pos ∧ goodLabels a.labels

theorem initial_valid {S : Instance} (hS : Valid S) : validState S (initial S) := by
  refine ⟨hS.start,?_⟩
  intro i
  change (getLabel S i).1<2 ∧ (getLabel S i).2<2
  unfold getLabel
  cases h : S.devices[i]? with
  | none=>simp [h]
  | some d=>cases d with
    | branch=>simp [h]
    | lock a=>simpa [h,bitsValue] using And.intro a.1.isLt a.2.isLt

theorem update_good {a : Nat→Nat×Nat} (h : goodLabels a) (i : Nat) (j : Nat) :
    goodLabels (update a i (flip (a i) j)) := by
  intro u
  by_cases he:u=i
  · subst u
    have ha:=h i
    simp [update,flip]
    constructor <;> split <;> omega
  · simpa [update,he] using h u

theorem one_source_valid {S : Instance} (hS : Valid S) {s t : LogicalState}
    (hs : validState S s) (h : sourceStep S s t) : validState S t := by
  cases h with
  | travel p q a hq=>exact ⟨(wire_valid hS hq).2,hs.2⟩
  | cross p a hlock ha=>
    exact ⟨Or.inl hlock,update_good hs.2 p.block p.side.val⟩

theorem source_valid {S : Instance} (hS : Valid S) {t : LogicalState}
    (h : Reach (sourceStep S) (initial S) t) : validState S t := by
  induction h with
  | refl=>exact initial_valid hS
  | snoc _ hs ih=>exact one_source_valid hS ih hs

/-- The structure graph includes each individual device's whole clique
and the matching, not only those transitions currently enabled. -/
def structural (S : Instance) (p q : Port) : Prop :=
  validPort S p ∧ validPort S q ∧ p≠q ∧ (p.block=q.block ∨ matched S p q)

/-- An order certificate has concrete vertex positions; injectivity and
edge spans are imposed only on actual device locations. The external
bounded-bandwidth theorem provides a fixed bound w independent of size. -/
structure Bandwidth (S : Instance) (w : Nat) where
  rank : Port→Nat
  bounded : ∀ p,validPort S p→rank p<4*S.devices.size
  injective : ∀ {p q},validPort S p→validPort S q→rank p=rank q→p=q
  span : ∀ {p q},structural S p q→rank p≤rank q+w ∧ rank q≤rank p+w

end HyperbolicBugma.GadgetSource

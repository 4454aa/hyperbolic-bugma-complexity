import PackedStripSemantics
namespace HyperbolicBugma.StripStockCore
open HyperbolicBugma.GadgetSource HyperbolicBugma.PrivateHubExpansion HyperbolicBugma.HubPacking
open HyperbolicBugma.PackedWireList HyperbolicBugma.PackedStripSemantics
open HyperbolicBugma.StripLayout HyperbolicBugma.StripRoutes HyperbolicBugma.RouteContraction
/-- Interface for the independently checked finite physical stock automaton.
The concrete long-lock certificate discharges every field.  Keeping the
interface explicit allows the whole strip composition to be checked
without recomputing that expensive native certificate. -/
structure LockContract (Stock : Type) where
  stockLabel : Stock→Nat×Nat
  inventory : List Stock
  cleanInventory : List Stock
  visitsLock : Stock→Nat→Nat→Stock→Prop
  clean_is_inventory : ∀ {r},r∈cleanInventory→r∈inventory
  visit_sound : ∀ {r t : Stock} {i j},r∈inventory→i<4→visitsLock r i j t→
    t∈inventory ∧
      ((j=i ∧ stockLabel t=stockLabel r)∨
       (j=i^^^2 ∧ allowed (stockLabel r) i ∧ stockLabel t=flip (stockLabel r) i))
  visit_complete : ∀ {r : Stock} {i},i<4→r∈cleanInventory→allowed (stockLabel r) i→
    ∃ t,t∈cleanInventory∧stockLabel t=flip (stockLabel r) i∧visitsLock r i (i^^^2) t
  clean_label_exists : ∀ (a : Nat×Nat),a.1<2∧a.2<2→
    ∃ r,r∈cleanInventory∧stockLabel r=a

variable {Stock : Type} (K : LockContract Stock)

structure Config (Stock : Type) where
  pos : Node
  inventory : Nat→Stock

def project (s : Config Stock) : Node×(Nat→Nat×Nat) := (s.pos,fun i=>K.stockLabel (s.inventory i))
def well (s : Config Stock) : Prop := ∀ i,s.inventory i∈K.inventory
def clean (s : Config Stock) : Prop := ∀ i,s.inventory i∈K.cleanInventory

theorem clean_well {s : Config Stock} (h : clean K s) : well K s :=
  fun i=>K.clean_is_inventory (h i)

def loc {S : Instance} {w : Nat} (B : Bandwidth S w) (p : Socket) : Node :=
  .terminal (socketPort B p)

def changeStock (s : Nat→Stock) (i : Nat) (r : Stock) := GadgetSource.update s i r

/-- Wire motion and intra-room motion do not modify any inventory. A true
long-lock visit can change one stock, including dirty same-port returns.
The node is the actual routed strip terminal for that source lock. -/
inductive PhysicalStep (K : LockContract Stock) {S : Instance} {w : Nat} (B : Bandwidth S w) : Config Stock→Config Stock→Prop where
  | wire (i : PackedWire B) (a b : Node) (st : Nat→Stock) :
    Move i.val a b→PhysicalStep K B ⟨a,st⟩ ⟨b,st⟩
  | hub (p : Port) (u v : Fin 4) (st : Nat→Stock) :
    validPort S p→PhysicalStep K B ⟨loc B (.hub p u),st⟩ ⟨loc B (.hub p v),st⟩
  | branch (p q : Port) (st : Nat→Stock) :
    branchEdge S p q→PhysicalStep K B ⟨loc B (.device p),st⟩ ⟨loc B (.device q),st⟩
  | enter (p : Port) (j : Fin 4) (r : Stock) (st : Nat→Stock) :
    isLock S p.block→K.visitsLock (st p.block) p.side.val j.val r→
    PhysicalStep K B ⟨loc B (.device p),st⟩
      ⟨loc B (.device ⟨p.block,j⟩),changeStock st p.block r⟩

theorem label_update (s : Nat→Stock) (i : Nat) (r : Stock) :
    (fun j=>K.stockLabel (changeStock s i r j))=GadgetSource.update (fun j=>K.stockLabel (s j)) i (K.stockLabel r) := by
  funext j
  by_cases he:j=i <;> simp [changeStock,GadgetSource.update,he]

theorem label_same (s : Nat→Stock) {i : Nat} {r : Stock} (h : K.stockLabel r=K.stockLabel (s i)) :
    (fun j=>K.stockLabel (changeStock s i r j))=(fun j=>K.stockLabel (s j)) := by
  funext j
  by_cases he:j=i
  · subst j; simp [changeStock,GadgetSource.update,h]
  · simp [changeStock,GadgetSource.update,he]

theorem update_well {s : Nat→Stock} {i : Nat} {r : Stock}
    (hs : ∀ j,s j∈K.inventory) (hr : r∈K.inventory) :
    ∀ j,changeStock s i r j∈K.inventory := by
  intro j
  by_cases he:j=i <;> simp [changeStock,GadgetSource.update,he,hs,hr]

theorem update_clean {s : Nat→Stock} {i : Nat} {r : Stock}
    (hs : ∀ j,s j∈K.cleanInventory) (hr : r∈K.cleanInventory) :
    ∀ j,changeStock s i r j∈K.cleanInventory := by
  intro j
  by_cases he:j=i <;> simp [changeStock,GadgetSource.update,he,hs,hr]

theorem opposite_code : ∀ i : Fin 4,(opposite i).val=i.val^^^2 := by decide

private theorem local_edge {S : Instance} {w : Nat} (hS : Valid S) (B : Bandwidth S w)
    {a b : ExpandedState} (h : LocalStep S a b) :
    PackedActual hS B (stripState B a) (stripState B b) :=
  ActualStep.device (show deviceRel B (pack B a) (pack B b) from ⟨a,b,h,rfl,rfl⟩)

/-- Every real first-return stock transition projects to the strip graph,
including physically changed inventory at returns to the same socket.
There is no assumption of monotone damage or clean stock in soundness. -/
theorem physical_step_sound {S : Instance} {w : Nat} (hS : Valid S) (B : Bandwidth S w)
    {s t : Config Stock} (hs : well K s) (h : PhysicalStep K B s t) :
    well K t∧Reach (PackedActual hS B) (project K s) (project K t) := by
  cases h with
  | wire i a b st hw=>
    exact ⟨hs,Reach.snoc (Reach.refl _) (ActualStep.wire i _ hw)⟩
  | hub p u v st hp=>
    exact ⟨hs,Reach.snoc (Reach.refl _) (local_edge hS B (LocalStep.hub p u v _ hp))⟩
  | branch p q st hb=>
    exact ⟨hs,Reach.snoc (Reach.refl _) (local_edge hS B (LocalStep.branch p q _ hb))⟩
  | enter p j r st hl hv=>
    obtain ⟨hr,hlogic⟩:=K.visit_sound (hs p.block) p.side.isLt hv
    refine ⟨update_well K hs hr,?_⟩
    rcases hlogic with ⟨hj,hlabel⟩|⟨hj,hallow,hlabel⟩
    · have hj' : j=p.side:=Fin.ext hj
      subst j
      unfold project
      rw [label_same K st hlabel]
      cases p
      exact Reach.refl _
    · have hj' : j=opposite p.side:=Fin.ext (hj.trans (opposite_code p.side).symm)
      subst j
      unfold project
      rw [label_update,hlabel]
      exact Reach.snoc (Reach.refl _) (local_edge hS B (LocalStep.lock p _ hl hallow))

theorem physical_sound {S : Instance} {w : Nat} (hS : Valid S) (B : Bandwidth S w)
    {s t : Config Stock} (hs : well K s) (h : Reach (PhysicalStep K B) s t) :
    well K t∧Reach (PackedActual hS B) (project K s) (project K t) := by
  induction h with
  | refl=>exact ⟨hs,Reach.refl _⟩
  | snoc _ he ih=>
    obtain ⟨ht,hr⟩:=physical_step_sound K hS B ih.1 he
    exact ⟨ht,reach_trans ih.2 hr⟩

/-- A logical local device edge lifts using the fixed finite clean-stock
witness, not the product of all inventories or any reachability oracle. -/
theorem local_lift {S : Instance} {w : Nat} (B : Bandwidth S w)
    {a b : ExpandedState} (h : LocalStep S a b) {s : Config Stock}
    (hc : clean K s) (he : project K s=stripState B a) :
    ∃ t,clean K t∧project K t=stripState B b∧PhysicalStep K B s t := by
  rcases s with ⟨n,st⟩
  have hn := congrArg Prod.fst he
  have hl := congrArg Prod.snd he
  change n=loc B a.pos at hn
  change (fun i=>K.stockLabel (st i))=a.labels at hl
  subst n
  cases h with
  | hub p u v bs hp=>
    exact ⟨⟨loc B (.hub p v),st⟩,hc,by simp [project,stripState,loc,hl],
      PhysicalStep.hub p u v st hp⟩
  | branch p q bs hb=>
    exact ⟨⟨loc B (.device q),st⟩,hc,by simp [project,stripState,loc,hl],
      PhysicalStep.branch p q st hb⟩
  | lock p bs hlock hallow=>
    have hlabel : K.stockLabel (st p.block)=bs p.block := congrFun hl p.block
    have hallow' : GadgetSource.allowed (K.stockLabel (st p.block)) p.side.val := by
      rw [hlabel]
      exact hallow
    obtain ⟨r,hr,hnew,hvisit⟩:=K.visit_complete p.side.isLt (hc p.block) hallow'
    let q : Port:=⟨p.block,opposite p.side⟩
    refine ⟨⟨loc B (.device q),changeStock st p.block r⟩,update_clean K hc hr,?_,?_⟩
    · unfold project stripState loc q
      rw [label_update,hnew,hlabel,hl]
    · exact PhysicalStep.enter p (opposite p.side) r st hlock (by rwa [opposite_code])

theorem packed_action_lift {S : Instance} {w : Nat} (hS : Valid S) (B : Bandwidth S w)
    {x y : Node×(Nat→Nat×Nat)} (h : PackedActual hS B x y)
    {s : Config Stock} (hc : clean K s) (he : project K s=x) :
    ∃ t,clean K t∧project K t=y∧PhysicalStep K B s t := by
  cases h with
  | device hd=>
    obtain ⟨a,b,hl,ha,hb⟩:=hd
    have he' : project K s=stripState B a := by
      rw [he,←ha]
      rfl
    obtain ⟨t,hct,hp,ht⟩:=local_lift K B hl hc he'
    refine ⟨t,hct,?_,ht⟩
    rw [hp,←hb]
    rfl
  | @wire i v u bs hw=>
    rcases s with ⟨n,st⟩
    have hn : n=v := congrArg Prod.fst he
    have hl : (fun i=>K.stockLabel (st i))=bs := congrArg Prod.snd he
    subst n
    exact ⟨⟨u,st⟩,hc,by simp [project,hl],PhysicalStep.wire i v u st hw⟩

theorem physical_lift {S : Instance} {w : Nat} (hS : Valid S) (B : Bandwidth S w)
    {x y : Node×(Nat→Nat×Nat)} (h : Reach (PackedActual hS B) x y)
    {s : Config Stock} (hc : clean K s) (he : project K s=x) :
    ∃ t,clean K t∧project K t=y∧Reach (PhysicalStep K B) s t := by
  induction h with
  | refl=>exact ⟨s,hc,he,Reach.refl _⟩
  | snoc _ ht ih=>
    obtain ⟨u,hu,hp,hr⟩:=ih
    obtain ⟨t,hct,hp',hh⟩:=packed_action_lift K hS B ht hu hp
    exact ⟨t,hct,hp',Reach.snoc hr hh⟩

variable [Inhabited Stock]

/-- Finite concrete initialization via lookup of one of the already
verified clean stock pictures for each logical two-bit state. -/

def stockFor (a : Nat×Nat) : Stock :=
  (K.cleanInventory.find? (fun r=>K.stockLabel r==a)).getD default

theorem stockFor_valid {a : Nat×Nat} (h : a.1<2∧a.2<2) :
    stockFor K a∈K.cleanInventory∧K.stockLabel (stockFor K a)=a := by
  obtain ⟨r,hr,he⟩:=K.clean_label_exists a h
  have hsome : (K.cleanInventory.find? (fun r=>K.stockLabel r==a)).isSome=true :=
    List.find?_isSome.mpr ⟨r,hr,by simp [he]⟩
  obtain ⟨q,hq⟩:=Option.isSome_iff_exists.mp hsome
  unfold stockFor
  rw [hq]
  change q∈K.cleanInventory ∧ K.stockLabel q=a
  have hh : (K.stockLabel q==a)=true := List.find?_some (p:=fun r=>K.stockLabel r==a) hq
  exact ⟨List.mem_of_find?_eq_some hq,beq_iff_eq.mp hh⟩

def initialPhysical {S : Instance} {w : Nat} (B : Bandwidth S w) : Config Stock :=
  ⟨loc B .start,fun i=>stockFor K (getLabel S i)⟩

theorem initial_clean {S : Instance} {w : Nat} (hS : Valid S) (B : Bandwidth S w) :
    clean K (initialPhysical K B) := fun i=>(stockFor_valid K ((initial_valid hS).2 i)).1

theorem initial_project {S : Instance} {w : Nat} (hS : Valid S) (B : Bandwidth S w) :
    project K (initialPhysical K B)=stripState B (initialExpanded S) := by
  apply Prod.ext
  · rfl
  · funext i
    exact (stockFor_valid K ((initial_valid hS).2 i)).2

def physicalSolvable {S : Instance} {w : Nat} (B : Bandwidth S w) : Prop :=
  ∃ t,t.pos=loc B .goal∧Reach (PhysicalStep K B) (initialPhysical K B) t

/-- The actual routed strip plus every certified physical K.inventory
transition is equivalent to the original source problem. -/
theorem physical_source_iff {S : Instance} {w : Nat} (hS : Valid S) (B : Bandwidth S w) :
    physicalSolvable K B ↔ solvable S := by
  rw [←strip_source_iff hS B]
  constructor
  · rintro ⟨t,ht,hreach⟩
    have hp:=(physical_sound K hS B (clean_well K (initial_clean K hS B)) hreach).2
    rw [initial_project K hS B] at hp
    refine ⟨fun i=>K.stockLabel (t.inventory i),?_⟩
    unfold project at hp
    rw [ht] at hp
    exact hp
  · rintro ⟨bs,hreach⟩
    obtain ⟨t,ht,hp,hr⟩:=physical_lift K hS B hreach (initial_clean K hS B) (initial_project K hS B)
    exact ⟨t,congrArg Prod.fst hp,hr⟩

end HyperbolicBugma.StripStockCore

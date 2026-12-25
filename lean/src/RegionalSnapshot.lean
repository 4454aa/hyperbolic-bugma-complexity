import CellList
import OutsideBasic
import DamageFrame

namespace HyperbolicBugma.RegionalSnapshot
open HyperbolicBugma.Game HyperbolicBugma.CellList HyperbolicBugma.WriteFrame
open HyperbolicBugma.OutsideBasic

/-- An inverse map gives a canonical partition of the physical cells into
localized regions and the fixed remaining board. Membership is exact,
not a chosen witness that could conceal a cell belonging to two rooms. -/
structure Layout where
  size : Nat
  localRegion : Nat→Nat→Bool
  address : Nat→Nat→Nat
  owner : Nat→Option (Nat×Nat)
  owner_sound : ∀ {q i p},owner q=some (i,p)→q<size ∧
    localRegion i p=true ∧ address i p=q
  owner_complete : ∀ {i p},localRegion i p=true→owner (address i p)=some (i,p)

def InRegion (L : Layout) (i q : Nat) : Prop :=
  ∃ p,L.localRegion i p=true ∧ L.address i p=q

theorem owner_region {L : Layout} {i q : Nat} :
    InRegion L i q ↔ ∃ p,L.owner q=some (i,p) := by
  constructor
  · rintro ⟨p,hp,he⟩
    exact ⟨p,he ▸ L.owner_complete hp⟩
  · rintro ⟨p,hp⟩
    have hh:=L.owner_sound hp
    exact ⟨p,hh.2.1,hh.2.2⟩

theorem distinct_regions {L : Layout} {i j p q : Nat}
    (hp : L.localRegion i p=true) (hq : L.localRegion j q=true)
    (he : L.address i p=L.address j q) : i=j ∧ p=q := by
  have ha:=L.owner_complete hp
  have hb:=L.owner_complete hq
  rw [he,hb] at ha
  exact ⟨(congrArg Prod.fst (Option.some.inj ha)).symm,
    (congrArg Prod.snd (Option.some.inj ha)).symm⟩

def update (a : Nat→α) (i : Nat) (v : α) : Nat→α :=
  fun j=>if j=i then v else a j

def expected (L : Layout) (background : Nat→Entity) (payload : Nat→Nat→Entity)
    (q : Nat) : Entity :=
  match L.owner q with
  | none=>background q
  | some (i,p)=>payload i p

/-- The complete board, including all stock and remote sentinel cells,
is described by one payload per region plus a fixed background. -/
def Snapshot (L : Layout) (background : Nat→Entity) (payload : Nat→Nat→Entity)
    (player : Nat) (s : State) : Prop :=
  s.cells.size=L.size ∧ s.player=player ∧ s.status=0 ∧
    ∀ q,q<L.size→s.cells[q]! = expected L background payload q

/-- Replacing a single actual protected region changes precisely its
payload. This theorem consumes the exact local cell equation and
the independently verified frame condition on every remote cell. -/
theorem snapshot_update {L : Layout} {background : Nat→Entity} {payload : Nat→Nat→Entity}
    {i player player' : Nat} {newPayload : Nat→Entity} {s t : State}
    (hs : Snapshot L background payload player s)
    (hout : Outside (InRegion L i) s t) (hp : t.player=player')
    (hlive : t.status=0)
    (hin : ∀ p,L.localRegion i p=true→t.cells[L.address i p]! = newPayload p) :
    Snapshot L background (update payload i newPayload) player' t := by
  refine ⟨hout.1.trans hs.1,hp,hlive,?_⟩
  intro q hq
  cases he : L.owner q with
  | none=>
    have hnot : ¬InRegion L i q := by
      intro h
      obtain ⟨p,hp⟩:=owner_region.mp h
      rw [he] at hp
      contradiction
    rw [hout.2 q (hs.1.symm ▸ hq) hnot,hs.2.2.2 q hq]
    simp [expected,he]
  | some a=>
    rcases a with ⟨j,p⟩
    have hloc:=L.owner_sound he
    by_cases hj:j=i
    · subst j
      simpa [expected,he,update,hloc.2.2] using hin p hloc.2.1
    · have hnot : ¬InRegion L i q := by
        intro h
        obtain ⟨p',ho⟩:=owner_region.mp h
        rw [he] at ho
        exact hj (congrArg Prod.fst (Option.some.inj ho))
      rw [hout.2 q (hs.1.symm ▸ hq) hnot,hs.2.2.2 q hq]
      simp [expected,he,update,hj]

/-- A module payload is its residual inventory and its exactly ordered
active carrier. The normalization is the same mapEntity used by
the actual guarded frame theorem. -/
def carrierPayload (inventory : List Object) (p h a ah : Nat) (q : Nat) : Entity :=
  mapEntity (fun _=>0) q (objectCell (inventory++[(p,1,h),(a,103,ah)]) q)

theorem carrierPayload_stationary {L : Layout} {background : Nat→Entity} {payload : Nat→Nat→Entity}
    {i player player' p h a ah : Nat} {stock : List Object} {s t : State}
    (hs : Snapshot L background payload player s)
    (hout : Outside (InRegion L i) s t) (hp : t.player=player') (hlive : t.status=0)
    (hin : ∀ q,L.localRegion i q=true→
      t.cells[L.address i q]! = mapEntity (fun _=>0) q (objectCell (stock++[(p,1,h),(a,103,ah)]) q)) :
    Snapshot L background (update payload i (carrierPayload stock p h a ah)) player' t :=
  snapshot_update hs hout hp hlive hin

/-- A global canonical snapshot whose active region contains the exact
source-board payload supplies the actual frame entry relation. -/
theorem snapshot_related {L : Layout} {background : Nat→Entity} {payload : Nat→Nat→Entity}
    {src global : State} {i : Nat} (hs : Snapshot L background payload (L.address i src.player) global)
    (hlive : src.status=0)
    (hlocal : ∀ p,L.localRegion i p=true→p<src.cells.size ∧
      payload i p=mapEntity (fun _=>0) p src.cells[p]!) :
    HyperbolicBugma.DamageFrame.related (fun p=>L.localRegion i p=true)
      (L.address i) (fun _=>0) src global := by
  refine ⟨?_,hs.2.1,hs.2.2.1.trans hlive.symm⟩
  intro p hp
  have he:=L.owner_complete hp
  have hab:=(L.owner_sound he).1
  refine ⟨(hlocal p hp).1,hs.1.symm ▸ hab,?_⟩
  rw [hs.2.2.2 _ hab]
  simpa [expected,he] using (hlocal p hp).2

/-- A canonical region owner can be computed from explicit finite cell
records. No classical choice is hidden in the lookup. -/
abbrev CellRecord := Nat×Nat×Nat

def ownerFromList (cells : List CellRecord) (q : Nat) : Option (Nat×Nat) :=
  (cells.find? (fun c=>c.1==q)).map Prod.snd

theorem ownerFromList_sound {cells : List CellRecord} {q i p : Nat}
    (h : ownerFromList cells q=some (i,p)) : (q,i,p)∈cells := by
  unfold ownerFromList at h
  cases he : cells.find? (fun c=>c.1==q) with
  | none=>simp [he] at h
  | some a=>
    have hm:=List.mem_of_find?_eq_some he
    have hp:=List.find?_some he
    rcases a with ⟨r,j,t⟩
    simp [he] at h
    simp at hp
    obtain ⟨rfl,rfl⟩:=h
    simpa [hp] using hm

theorem ownerFromList_complete {cells : List CellRecord} {q i p : Nat}
    (hm : (q,i,p)∈cells)
    (hu : ∀ {a b : CellRecord},a∈cells→b∈cells→a.1=b.1→a=b) :
    ownerFromList cells q=some (i,p) := by
  unfold ownerFromList
  cases he:cells.find? (fun c=>c.1==q) with
  | none=>
    have ha:=List.find?_eq_none.mp he (q,i,p) hm
    simp at ha
  | some a=>
    have ha:=List.mem_of_find?_eq_some he
    have hp:=List.find?_some he
    have hab:=hu ha hm (by simpa using hp)
    rw [hab]
    rfl

def fromRecords (size : Nat) (region : Nat→Nat→Bool) (address : Nat→Nat→Nat)
    (cells : List CellRecord)
    (sound : ∀ {q i p},(q,i,p)∈cells→q<size ∧ region i p=true ∧ address i p=q)
    (complete : ∀ {i p},region i p=true→(address i p,i,p)∈cells)
    (unique : ∀ {a b : CellRecord},a∈cells→b∈cells→a.1=b.1→a=b) : Layout :=
  ⟨size,region,address,ownerFromList cells,
    fun h=>sound (ownerFromList_sound h),
    fun h=>ownerFromList_complete (complete h) unique⟩

/-- Finite union of physical regions that may be changed by an action.
This supports transport across a shared cut without assigning the same
physical cell to two regions. -/
def InRegions (L : Layout) (active : Nat→Prop) (q : Nat) : Prop :=
  ∃ i,active i ∧ InRegion L i q

theorem snapshot_replace_many {L : Layout} {background : Nat→Entity}
    {old new : Nat→Nat→Entity} {active : Nat→Prop}
    {player player' : Nat} {s t : State}
    (hs : Snapshot L background old player s)
    (hout : Outside (InRegions L active) s t)
    (hp : t.player=player') (hlive : t.status=0)
    (hin : ∀ i p,active i→L.localRegion i p=true→t.cells[L.address i p]! = new i p)
    (hquiet : ∀ i,¬active i→new i=old i) :
    Snapshot L background new player' t := by
  refine ⟨hout.1.trans hs.1,hp,hlive,?_⟩
  intro q hq
  cases he:L.owner q with
  | none=>
    have hnot:¬InRegions L active q:=by
      rintro ⟨i,_,hr⟩
      obtain ⟨p,hp⟩:=owner_region.mp hr
      rw [he] at hp
      contradiction
    rw [hout.2 q (hs.1.symm ▸ hq) hnot,hs.2.2.2 q hq]
    simp [expected,he]
  | some a=>
    rcases a with ⟨j,p⟩
    have hloc:=L.owner_sound he
    by_cases hj:active j
    · simpa [expected,he,hloc.2.2] using hin j p hj hloc.2.1
    · have hnot:¬InRegions L active q:=by
        rintro ⟨i,hi,hr⟩
        obtain ⟨p',hh⟩:=owner_region.mp hr
        rw [he] at hh
        have heq : j=i := congrArg Prod.fst (Option.some.inj hh)
        exact hj (heq.symm ▸ hi)
      rw [hout.2 q (hs.1.symm ▸ hq) hnot,hs.2.2.2 q hq]
      simp [expected,he,hquiet j hj]

/-- For every movement between distinct regions, restore the old region's
parked stock and place the carrier in the destination. Other stock and
the fixed goal cells remain identical. The statement consumes exactly
the two mapped board equations and the outside-union frame. -/
theorem snapshot_transport {L : Layout} {background : Nat→Entity} {payload : Nat→Nat→Entity}
    {i j player player' : Nat} {s t : State} (hij : i≠j)
    (depart arrive : Nat→Entity)
    (hs : Snapshot L background payload player s)
    (hout : Outside (InRegions L (fun k=>k=i∨k=j)) s t)
    (hp : t.player=player') (hlive : t.status=0)
    (hdepart : ∀ p,L.localRegion i p=true→t.cells[L.address i p]! = depart p)
    (harrive : ∀ p,L.localRegion j p=true→t.cells[L.address j p]! = arrive p) :
    Snapshot L background (update (update payload i depart) j arrive) player' t := by
  apply snapshot_replace_many hs hout hp hlive
  · intro k p hk hr
    rcases hk with he|he
    · subst k; simpa [update,hij] using hdepart p hr
    · subst k; simpa [update] using harrive p hr
  · intro k hk
    have hi:k≠i:=fun h=>hk (Or.inl h)
    have hj:k≠j:=fun h=>hk (Or.inr h)
    simp [update,hi,hj]

/-- Canonical full board construction is finite and executable. -/
def make (L : Layout) (background : Nat→Entity) (payload : Nat→Nat→Entity)
    (player : Nat) : State :=
  ⟨Array.ofFn (fun q : Fin L.size=>expected L background payload q.val),player,0⟩

theorem make_snapshot (L : Layout) (background : Nat→Entity) (payload : Nat→Nat→Entity)
    (player : Nat) : Snapshot L background payload player (make L background payload player) := by
  refine ⟨by simp [make],rfl,rfl,?_⟩
  intro q hq
  have hi:q<(make L background payload player).cells.size := by simpa [make] using hq
  rw [getElem!_pos (make L background payload player).cells q hi]
  simp [make]

/-- The canonical payload has exactly one corresponding full game state.
This eliminates any reliance on an existentially chosen global board. -/
theorem snapshot_unique {L : Layout} {background : Nat→Entity} {payload : Nat→Nat→Entity}
    {player : Nat} {s t : State}
    (hs : Snapshot L background payload player s)
    (ht : Snapshot L background payload player t) : s=t := by
  have hc:s.cells=t.cells := by
    apply Array.ext (hs.1.trans ht.1.symm)
    intro q hq hq'
    have hi:q<L.size := hs.1 ▸ hq
    rw [←getElem!_pos s.cells q hq,←getElem!_pos t.cells q hq',hs.2.2.2 _ hi,ht.2.2.2 _ hi]
  have hp:s.player=t.player := hs.2.1.trans ht.2.1.symm
  have hl:s.status=t.status := hs.2.2.1.trans ht.2.2.1.symm
  cases s
  cases t
  simp_all

theorem snapshot_eq_make {L : Layout} {background : Nat→Entity} {payload : Nat→Nat→Entity}
    {player : Nat} {s : State} (hs : Snapshot L background payload player s) :
    s=make L background payload player :=
  snapshot_unique hs (make_snapshot L background payload player)

end HyperbolicBugma.RegionalSnapshot

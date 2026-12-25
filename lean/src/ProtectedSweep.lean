import ProtectedLookup
import SweepFrame
namespace HyperbolicBugma.GlobalGeometry
open HyperbolicBugma.Physical HyperbolicBugma.LocalGeometry HyperbolicBugma.Game
open HyperbolicBugma.RoomSweep HyperbolicBugma.RoomTransport HyperbolicBugma.GlobalTransport
open HyperbolicBugma.SweepFrame
open HyperbolicBugma.PushFrame (heading)

def mapContact (A : ChartMove) (f : Nat→Nat) (c : Contact) : Contact :=
  ⟨c.e,A.pt c.center,c.cell.map f⟩

def makeContacts (rows : Array Row) (es : List CanonicalEvent) (p port h : Nat) : List Contact :=
  es.map fun e=>let c:=baseTransform rows[p]! port h e.center
                ⟨e,c,centerIndex rows c⟩

def predecessors (cs : List Contact) (c : Contact) : List Contact :=
  cs.filter (fun x=>x.e.rankEnd==c.e.rank && x.e.rankEnd>x.e.rank && x.center != c.center)

def contactEvent (rows : Array Row) (cs : List Contact) (c : Contact) : Event :=
  let ip : Option Nat := do
    let i ← c.cell
    if c.e.start || c.e.rankEnd≤c.e.rank then none else
    match predecessors cs c with
    | [v]=>pure (((rows[i]!.adjacent.findIdx? (fun r=>r==v.center)).getD 0+2)%4)
    | _=>none
  ⟨c.cell,ip,c.e.rank,c.e.rankEnd⟩

theorem long_contacts_eq (rows : Array Row) (es : List CanonicalEvent) (p port h : Nat) :
    HyperbolicBugma.LongLock.contacts rows es p port h=
      let cs:=makeContacts rows es p port h; cs.map (contactEvent rows cs) := rfl

theorem predecessor_map (A : ChartMove) (f : Nat→Nat) (cs : List Contact) (c : Contact) :
    predecessors (cs.map (mapContact A f)) (mapContact A f c)=
      (predecessors cs c).map (mapContact A f) := by
  unfold predecessors
  rw [List.filter_map]
  congr 1
  apply List.filter_congr
  intro x hx
  have h : ((A.pt x.center)==(A.pt c.center))=(x.center==c.center) := by
    by_cases he : x.center=c.center
    · simp [he]
    · have hn : A.pt x.center≠A.pt c.center := fun hh=>he (A.inj _ _ hh)
      have h1 : (A.pt x.center==A.pt c.center)=false := by simpa using hn
      have h2 : (x.center==c.center)=false := by simpa using he
      rw [h1,h2]
  simp [Function.comp_def,mapContact,bne,h]

theorem ProtectedEmbed.contacts_map {A : ChartMove} {fs ts : Array Frame} {Q : Vec→Prop}
    (h : ProtectedEmbed A fs ts Q) {p port hd : Nat} {es : List CanonicalEvent}
    (hp : p<fs.size) (hc : Q fs[p]!.c0)
    (he : ∀ e∈es,Q (baseTransform (fromFrames fs).rows[p]! port hd e.center)) :
    makeContacts (fromFrames ts).rows es (ProtectedEmbed.slot A fs ts p) port hd=
      (makeContacts (fromFrames fs).rows es p port hd).map (mapContact A (ProtectedEmbed.slot A fs ts)) := by
  unfold makeContacts
  rw [List.map_map]
  apply List.map_congr_left
  intro e hm
  let F:=ProtectedEmbed.slot A fs ts
  have hframe:=h.frame hp hc
  have ht : baseTransform (fromFrames ts).rows[F p]! port hd e.center =
      A.pt (baseTransform (fromFrames fs).rows[p]! port hd e.center) := by
    rw [fastRow_at _ _ hp,fastRow_at _ _ hframe.1,hframe.2]
    exact baseTransform_chart _ _ _ _ _ _ _ _ _ _ _
  dsimp only [Function.comp_apply,mapContact]
  change (⟨e,baseTransform (fromFrames ts).rows[F p]! port hd e.center,centerIndex _ (baseTransform (fromFrames ts).rows[F p]! port hd e.center)⟩ : Contact)=_
  rw [ht,h.centerLookup (he e hm)]

theorem contact_event_map {A : ChartMove} {f : Nat→Nat} {rows rows' : Array Row}
    {cs : List Contact} {c : Contact}
    (hrow : ∀ i,c.cell=some i→rows'[f i]!.adjacent=rows[i]!.adjacent.map A.pt) :
    contactEvent rows' (cs.map (mapContact A f)) (mapContact A f c)=
      mapEvent f (fun _=>0) (contactEvent rows cs c) := by
  unfold contactEvent mapEvent
  simp only [mapContact,predecessor_map,mapContact]
  cases he : c.cell with
  | none=>rfl
  | some i=>
    simp only [Option.map_some,bind,Option.bind,he]
    by_cases hb : (c.e.start || decide (c.e.rankEnd≤c.e.rank))=true
    · simp [hb]
    · simp only [hb,Bool.false_eq_true,if_false]
      have hm : (⟨c.e,A.pt c.center,Option.map f (some i)⟩ : Contact)=mapContact A f c := by simp [mapContact,he]
      rw [hm,predecessor_map]
      -- Reduce only the predecessor list; all non-singleton cases have no incoming edge.
      cases hs : predecessors cs c with
      | nil => rfl
      | cons v vs =>
        cases vs with
        | nil =>
          simp only [List.map_cons,List.map_nil,mapContact,Option.map_some,bind,Option.bind,Pure.pure]
          simp only [Option.map]
          rw [hrow i he,findIdx_chart]
          simp [heading]
        | cons w ws => rfl

end HyperbolicBugma.GlobalGeometry

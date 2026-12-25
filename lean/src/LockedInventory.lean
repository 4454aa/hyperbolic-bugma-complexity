import StockBoardCore
import CarrierOverlay
import StripStockCore

namespace HyperbolicBugma.LockedInventory
open HyperbolicBugma.Game HyperbolicBugma.CellList HyperbolicBugma.WriteFrame
open HyperbolicBugma.RegionalSnapshot HyperbolicBugma.StockBoardCore
open HyperbolicBugma.StripStockCore HyperbolicBugma.OutsideBasic
open HyperbolicBugma.PushFrame (heading)

def normalizedOption (a : Entity) : Option Entity := if a.id=0 then none else some a

def parked (xs : List Object) (q : Nat) : Entity :=
  mapEntity (fun _=>0) q (objectCell xs q)

theorem normalizedOption_get {xs : List Object} {q : Nat} :
    (normalizedOption (parked xs q)).getD default=parked xs q := by
  unfold normalizedOption parked mapEntity
  by_cases h:(objectCell xs q).id=0
  · simp [h];rfl
  · simp [h]

theorem optional_nonzero {a b : Entity} (h : normalizedOption a=some b) : b.id≠0 := by
  unfold normalizedOption at h
  split at h <;> rename_i H
  · contradiction
  · have hEq:=Option.some.inj h
    simpa [←hEq] using H

def goalStock (e eh v vh q : Nat) : Option Entity :=
  if q=e then some ⟨11,eh⟩ else if q=v then some ⟨101,vh⟩ else none

/-- The region owner is exactly a lock block index. The other cells,
including crossing and transport cells, contain only the goal pair or
the two active carrier cells; crossing has no dormant stock. -/
def stationary {Stock : Type} (L : Layout) (entities : Stock→List Object)
    (stocks : Nat→Stock) (e eh v vh q : Nat) : Option Entity :=
  match L.owner q with
  | none=>goalStock e eh v vh q
  | some (i,p)=>normalizedOption (parked (entities (stocks i)) p)

theorem stationary_well {Stock : Type} (L : Layout) (entities : Stock→List Object)
    (stocks : Nat→Stock) (e eh v vh : Nat) :
    WellStock (stationary L entities stocks e eh v vh) := by
  intro q b hb
  unfold stationary at hb
  cases h:L.owner q with
  | none=>
    simp only [h,goalStock] at hb
    split at hb
    · have he:=Option.some.inj hb;subst b;simp
    · split at hb
      · have he:=Option.some.inj hb;subst b;simp
      · contradiction
  | some t=>exact optional_nonzero (by simpa [h] using hb)

theorem stationary_local {Stock : Type} (L : Layout) (entities : Stock→List Object)
    (stocks : Nat→Stock) (e eh v vh : Nat) {i q : Nat} (hr : L.localRegion i q=true) :
    (stationary L entities stocks e eh v vh (L.address i q)).getD default =
      parked (entities (stocks i)) q := by
  simp [stationary,L.owner_complete hr,normalizedOption_get]

theorem stationary_change_other {Stock : Type} (L : Layout) (entities : Stock→List Object)
    (stocks : Nat→Stock) (e eh v vh i : Nat) (r : Stock) {q : Nat}
    (hout : ¬InRegion L i q) :
    stationary L entities (changeStock stocks i r) e eh v vh q =
      stationary L entities stocks e eh v vh q := by
  unfold stationary
  cases he:L.owner q with
  | none=>rfl
  | some t=>
    rcases t with ⟨j,p⟩
    have hji:j≠i := by
      intro H; subst j; exact hout (owner_region.mpr ⟨p,he⟩)
    simp [changeStock,GadgetSource.update,he,hji]

theorem stationary_goal {Stock : Type} (L : Layout) (entities : Stock→List Object)
    {stocks : Nat→Stock} {g : Geometry} {e eh v vh : Nat}
    (hpos : 0<g.rows.size) (he:e<g.rows.size) (hv:v<g.rows.size) (hev:e≠v)
    (hE : L.owner e=none) (hV : L.owner v=none)
    (hstep : step g e eh=some (v,vh))
    (hheart : ∀ i p,enemy (parked (entities (stocks i)) p).id=false) :
    StockGoal g (stationary L entities stocks e eh v vh) e eh v vh := by
  refine ⟨hpos,he,hv,hev,by simp [stationary,hE,goalStock],
    by simp [stationary,hV,goalStock,Ne.symm hev],hstep,?_⟩
  intro q b hb hEnemy
  unfold stationary at hb
  cases ho:L.owner q with
  | none=>
    simp only [ho,goalStock] at hb
    split at hb
    · assumption
    · split at hb
      · have he:=Option.some.inj hb;subst b;simp [enemy] at hEnemy
      · contradiction
  | some t=>
    rcases t with ⟨i,p⟩
    simp only [ho,normalizedOption] at hb
    split at hb
    · contradiction
    · have hEq:=Option.some.inj hb;subst b
      rw [hheart] at hEnemy
      contradiction

/-- Exact overlay formula inside a region: normalization of empty cells
and orientation agree with the source simulator's mapEntity operation. -/
theorem carrierPayload_eq {xs : List Object} {p h a ah q : Nat}
    (hpa:p≠a) :
    carrierPayload xs p h a ah q =
      stockCell (fun j=>normalizedOption (parked xs j)) p (h%4) a (ah%4) q := by
  unfold carrierPayload stockCell objectCell
  simp only [List.foldl_append,List.foldl_cons,List.foldl_nil]
  by_cases hqp:q=p
  · subst q
    simp [readObj,objEntity,mapEntity,heading,Ne.symm hpa]
  · by_cases hqa:q=a
    · subst q; simp [readObj,objEntity,mapEntity,heading,hqp,Ne.symm hqp]
    · simp [readObj,hqp,hqa,Ne.symm hqp,Ne.symm hqa]
      exact (normalizedOption_get (xs:=xs) (q:=q)).symm

theorem chart_address_inj {L : Layout} {i p q : Nat}
    (hp : L.localRegion i p=true) (hq : L.localRegion i q=true) :
    L.address i p=L.address i q ↔ p=q := by
  constructor
  · intro h;exact (distinct_regions hp hq h).2
  · intro h; rw [h]

/-- The full concrete global board restricted to a given active lock
is exactly its source-local stock/carrier payload. No data from another
lock or the goal changes this equation. -/
theorem local_payload {Stock : Type} (L : Layout) (entities : Stock→List Object)
    (stocks : Nat→Stock) (e eh v vh : Nat) {i p h a ah q : Nat}
    (hp:L.localRegion i p=true) (ha:L.localRegion i a=true)
    (hq:L.localRegion i q=true) (hpa:p≠a) :
    (StockBoardCore.make L.size (stationary L entities stocks e eh v vh)
      (L.address i p) (h%4) (L.address i a) (ah%4)).cells[L.address i q]! =
      carrierPayload (entities (stocks i)) p h a ah q := by
  have hbound :=(L.owner_sound (L.owner_complete hq)).1
  rw [read_make hbound,carrierPayload_eq hpa]
  unfold stockCell
  simp only [chart_address_inj hq hp,chart_address_inj hq ha]
  split
  · rfl
  · split
    · rfl
    · exact (stationary_local L entities stocks e eh v vh hq).trans
        (normalizedOption_get (xs:=entities (stocks i)) (q:=q)).symm

end HyperbolicBugma.LockedInventory

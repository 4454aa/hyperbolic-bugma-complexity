import LockedBoardReturns
import CrossRootOverlay

namespace HyperbolicBugma.FreeChartBoard
open HyperbolicBugma.Game HyperbolicBugma.CellList HyperbolicBugma.WriteFrame
open HyperbolicBugma.RegionalSnapshot HyperbolicBugma.StockBoardCore HyperbolicBugma.LockedInventory
open HyperbolicBugma.LockedBoardReturns HyperbolicBugma.OutsideBasic HyperbolicBugma.DamageFrame

/-- A crossing/empty transport protected chart has no dormant inventory
and no goal objects. Its addresses need not be part of the lock-owner
partition, but its local cell map is injective and in range. -/
structure FreeChart (L : Layout) (R : Nat→Bool) (f : Nat→Nat) (e v : Nat) : Prop where
  bound : ∀ q,R q=true→f q<L.size
  injective : ∀ {p q},R p=true→R q=true→f p=f q→p=q
  outsideStock : ∀ q,R q=true→L.owner (f q)=none
  outsideGoal : ∀ q,R q=true→f q≠e ∧ f q≠v

def image (R : Nat→Bool) (f : Nat→Nat) (q : Nat) : Prop :=
  ∃ p,R p=true ∧ f p=q

theorem free_stock {Stock : Type} {L : Layout} {R : Nat→Bool} {f : Nat→Nat}
    {e v : Nat} (C : FreeChart L R f e v)
    (entities : Stock→List Object) (stocks : Nat→Stock) (eh vh : Nat)
    {q : Nat} (hq:R q=true) :
    stationary L entities stocks e eh v vh (f q)=none := by
  have h:=C.outsideGoal q hq
  simp [stationary,C.outsideStock q hq,goalStock,h.1,h.2]

theorem empty_parked (q : Nat) : parked [] q=default := by
  rfl

theorem free_payload {Stock : Type} {L : Layout} {R : Nat→Bool} {f : Nat→Nat}
    {e v : Nat} (C : FreeChart L R f e v)
    (entities : Stock→List Object) (stocks : Nat→Stock) (eh vh : Nat)
    {p h a ah q : Nat} (hp:R p=true) (ha:R a=true)
    (hq:R q=true) (hd:p≠a) :
    (board L entities stocks e eh v vh (f p) (h%4) (f a) (ah%4)).cells[f q]! =
      carrierPayload [] p h a ah q := by
  rw [read_make (C.bound q hq),carrierPayload_eq hd]
  unfold stockCell
  have hqp:f q=f p ↔ q=p := ⟨C.injective hq hp,fun h=>by rw [h]⟩
  have hqa:f q=f a ↔ q=a := ⟨C.injective hq ha,fun h=>by rw [h]⟩
  simp only [hqp,hqa]
  split
  · rfl
  · split
    · rfl
    · rw [free_stock C entities stocks eh vh hq]
      rfl

theorem free_entry_related {Stock : Type} {L : Layout} {R : Nat→Bool} {f : Nat→Nat}
    {e v : Nat} (C : FreeChart L R f e v)
    (entities : Stock→List Object) (stocks : Nat→Stock) (eh vh : Nat)
    {p h a ah : Nat} {s : State}
    (hp:R p=true) (ha:R a=true) (hd:p≠a)
    (hsP:s.player=p) (hsL:s.status=0)
    (hs : ∀ q,R q=true→q<s.cells.size ∧
      mapEntity (fun _=>0) q s.cells[q]! = carrierPayload [] p h a ah q) :
    related (fun q=>R q=true) f (fun _=>0) s
      (board L entities stocks e eh v vh (f p) (h%4) (f a) (ah%4)) := by
  refine ⟨?_,by simp [board,StockBoardCore.make,hsP],by simp [board,StockBoardCore.make,hsL]⟩
  intro q hq
  refine ⟨(hs q hq).1,by simpa [board,make_size] using C.bound q hq,?_⟩
  exact (free_payload C entities stocks eh vh hp ha hq hd).trans (hs q hq).2.symm

/-- The actual guarded crossing return leaves all lock stocks invariant,
not just their abstract labels. The exact new board has its active
carrier in the two mapped cells of the same free chart. -/
theorem free_return {Stock : Type} {L : Layout} {R : Nat→Bool} {f : Nat→Nat}
    {e v : Nat} (C : FreeChart L R f e v)
    (entities : Stock→List Object) (stocks : Nat→Stock) (eh vh : Nat)
    {p h a ah p' h' a' ah' : Nat} {t : State}
    (hp:R p=true) (ha:R a=true) (hp':R p'=true) (ha':R a'=true) (hd':p'≠a')
    (hout : Outside (image R f) (board L entities stocks e eh v vh (f p) (h%4) (f a) (ah%4)) t)
    (hplayer:t.player=f p') (hlive:t.status=0)
    (hin : ∀ q,R q=true→t.cells[f q]! = carrierPayload [] p' h' a' ah' q) :
    t=board L entities stocks e eh v vh (f p') (h'%4) (f a') (ah'%4) := by
  have hsz:t.cells.size=L.size:=hout.1.trans (make_size _ _ _ _ _ _)
  apply board_eq (hsz.trans (make_size _ _ _ _ _ _).symm) hplayer hlive
  intro q hq
  have hq' : q<L.size := by rwa [hsz] at hq
  by_cases hr:image R f q
  · obtain ⟨j,hj,he⟩:=hr
    subst q
    exact (hin j hj).trans (free_payload C entities stocks eh vh (h:=h') (ah:=ah') hp' ha' hj hd').symm
  · have hnp:q≠f p:=fun he=>hr ⟨p,hp,he.symm⟩
    have hna:q≠f a:=fun he=>hr ⟨a,ha,he.symm⟩
    have hnp':q≠f p':=fun he=>hr ⟨p',hp',he.symm⟩
    have hna':q≠f a':=fun he=>hr ⟨a',ha',he.symm⟩
    have hqold:q<(board L entities stocks e eh v vh (f p) (h%4) (f a) (ah%4)).cells.size := by
      simpa [board,make_size] using hq'
    rw [hout.2 q hqold hr,read_make hq',read_make hq']
    simp [stockCell,hnp,hna,hnp',hna']

end HyperbolicBugma.FreeChartBoard

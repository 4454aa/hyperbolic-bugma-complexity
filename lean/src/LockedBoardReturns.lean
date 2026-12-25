import LockedInventory

namespace HyperbolicBugma.LockedBoardReturns
open HyperbolicBugma.Game HyperbolicBugma.CellList HyperbolicBugma.WriteFrame
open HyperbolicBugma.RegionalSnapshot HyperbolicBugma.StockBoardCore HyperbolicBugma.LockedInventory
open HyperbolicBugma.StripStockCore HyperbolicBugma.OutsideBasic HyperbolicBugma.DamageFrame

abbrev board {Stock : Type} (L : Layout) (entities : Stock→List Object)
    (stocks : Nat→Stock) (e eh v vh p h a ah : Nat) : State :=
  StockBoardCore.make L.size (stationary L entities stocks e eh v vh) p h a ah

theorem board_eq {s t : State} (hsz : s.cells.size=t.cells.size)
    (hp : s.player=t.player) (hl : s.status=t.status)
    (he : ∀ q,q<s.cells.size→s.cells[q]! =t.cells[q]!) :
    s=t := by
  have hc : s.cells=t.cells := by
    apply Array.ext hsz
    intro q hq ht
    rw [←getElem!_pos s.cells q hq,←getElem!_pos t.cells q ht]
    exact he q hq
  cases s;cases t;simp_all

/-- Exact lifting of a lock root from the canonical global board.
Only the actual source cell equation, protected-address bounds and
the physical player pose are needed to construct the real relation. -/
theorem board_entry_related {Stock : Type} (L : Layout) (entities : Stock→List Object)
    (stocks : Nat→Stock) (e eh v vh : Nat)
    {i p h a ah : Nat} {s : State}
    (hp:L.localRegion i p=true) (ha:L.localRegion i a=true) (hpa:p≠a)
    (hsP:s.player=p) (hsL:s.status=0)
    (hs : ∀ q,L.localRegion i q=true→q<s.cells.size ∧
      mapEntity (fun _=>0) q s.cells[q]! = carrierPayload (entities (stocks i)) p h a ah q) :
    related (fun q=>L.localRegion i q=true) (L.address i) (fun _=>0) s
      (board L entities stocks e eh v vh (L.address i p) (h%4) (L.address i a) (ah%4)) := by
  refine ⟨?_,by simp [board,StockBoardCore.make,hsP],by simp [board,StockBoardCore.make,hsL]⟩
  intro q hq
  have hq':=(L.owner_sound (L.owner_complete hq)).1
  refine ⟨(hs q hq).1,by simpa [board,make_size] using hq',?_⟩
  exact (local_payload L entities stocks e eh v vh hp ha hq hpa).trans (hs q hq).2.symm

/-- No argument about full-board equality is left to the map builder:
the actual returned local stock/carrier equation and the frame outside
the active lock force the unique actual board with exactly one changed
stock and the returned carrier. -/
theorem board_lock_return {Stock : Type} (L : Layout) (entities : Stock→List Object)
    (stocks : Nat→Stock) (e eh v vh i : Nat) (r : Stock)
    {p h a ah p' h' a' ah' : Nat} {t : State}
    (hp:L.localRegion i p=true) (ha:L.localRegion i a=true)
    (hp':L.localRegion i p'=true) (ha':L.localRegion i a'=true) (hd':p'≠a')
    (hout : Outside (InRegion L i)
      (board L entities stocks e eh v vh (L.address i p) (h%4) (L.address i a) (ah%4)) t)
    (hplayer:t.player=L.address i p') (hlive:t.status=0)
    (hin : ∀ q,L.localRegion i q=true→
      t.cells[L.address i q]! = carrierPayload (entities r) p' h' a' ah' q) :
    t=board L entities (changeStock stocks i r) e eh v vh
      (L.address i p') (h'%4) (L.address i a') (ah'%4) := by
  let U:=board L entities (changeStock stocks i r) e eh v vh
      (L.address i p') (h'%4) (L.address i a') (ah'%4)
  have hsz:t.cells.size=L.size:=hout.1.trans (make_size _ _ _ _ _ _)
  apply board_eq (hsz.trans (make_size _ _ _ _ _ _).symm) hplayer hlive
  intro q hq
  have hq' : q<L.size := by rwa [hsz] at hq
  by_cases hr:InRegion L i q
  · obtain ⟨j,hj,he⟩:=hr
    subst q
    rw [hin j hj]
    have h:=local_payload L entities (changeStock stocks i r) e eh v vh (h:=h') (ah:=ah') hp' ha' hj hd'
    simpa [board,changeStock,GadgetSource.update] using h.symm
  · have hnp:q≠L.address i p:=fun he=>hr ⟨p,hp,he.symm⟩
    have hna:q≠L.address i a:=fun he=>hr ⟨a,ha,he.symm⟩
    have hnp':q≠L.address i p':=fun he=>hr ⟨p',hp',he.symm⟩
    have hna':q≠L.address i a':=fun he=>hr ⟨a',ha',he.symm⟩
    have hqold : q<(board L entities stocks e eh v vh
      (L.address i p) (h%4) (L.address i a) (ah%4)).cells.size := by simpa [board,make_size] using hq'
    rw [hout.2 q hqold hr,read_make hq',read_make hq']
    simp [stockCell,hnp,hna,hnp',hna',stationary_change_other L entities stocks e eh v vh i r hr]

end HyperbolicBugma.LockedBoardReturns

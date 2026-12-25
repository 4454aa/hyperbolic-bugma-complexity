import ModuleEntryCarrier
import CrossActualVisitSome
namespace HyperbolicBugma.ModuleReturnBoard
open HyperbolicBugma.Game HyperbolicBugma.LongLock HyperbolicBugma.CrossingTransport
open HyperbolicBugma.CrossingTheorems HyperbolicBugma.GuardGeometry
open HyperbolicBugma.ModuleCutGeometry HyperbolicBugma.ModuleTailAudit HyperbolicBugma.ModuleTailFacts
open HyperbolicBugma.CellList HyperbolicBugma.WriteFrame HyperbolicBugma.LockedInventory
open HyperbolicBugma.RegionalSnapshot HyperbolicBugma.CarrierOverlay HyperbolicBugma.LockedBoardReturns
open HyperbolicBugma.FreeChartBoard HyperbolicBugma.StockBoardCore HyperbolicBugma.ChartCarrier
open HyperbolicBugma.GlobalGeometry HyperbolicBugma.DamageFrame HyperbolicBugma.GuardedScan
open HyperbolicBugma.CarrierActions HyperbolicBugma.RemoteSettlement HyperbolicBugma.ModuleEntryData
open HyperbolicBugma.ModuleEntryCarrier HyperbolicBugma.ReadAudit
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000
attribute [local irreducible] longGeometry longRows cutPoses crossingGeometry normalCutPoses lockR19 crossR19 inventory

theorem cross_mkState_data {p h : Nat} {s : State}
    (H:mkState crossingGeometry p h=some s) :
    ∃ a ah e eh v vh,step crossingGeometry p h=some (a,ah) ∧
      poseFor crossingGeometry sentinel=some (e,eh) ∧
      step crossingGeometry e eh=some (v,vh) ∧
      s=buildRoot crossingGeometry.rows.size p h a ah e eh v vh [] := by
  cases he:step crossingGeometry p h with
  | none=>simp [mkState,he] at H
  | some a=>
    rcases a with ⟨q,qh⟩
    cases hE:poseFor crossingGeometry sentinel with
    | none=>simp [mkState,he,hE] at H
    | some et=>
      rcases et with ⟨e,eh⟩
      cases hV:step crossingGeometry e eh with
      | none=>simp [mkState,he,hE,hV] at H
      | some vt=>
        rcases vt with ⟨v,vh⟩
        exact ⟨q,qh,e,eh,v,vh,rfl,rfl,hV,Option.some.inj
          (H.symm.trans (HyperbolicBugma.CrossRootOverlay.crossing_mkState_exact he hE hV))⟩

/-- The exact first-return relation at a real protected crossing forces
the entire global returned board, not merely equality of logical labels. -/
theorem crossing_return_board {L : Layout} {stocks : Nat→Stock} {f : Nat→Nat}
    {p h a ah e eh v vh : Nat} {u T : State} {j : Nat}
    (C:FreeChart L crossR19 f e v)
    (hp:crossR19 p=true) (ha:crossR19 a=true) (hh0:h<4) (hah0:ah<4)
    (hcut:exitIndex u=some j)
    (hstate:mkState crossingGeometry u.player u.cells[u.player]!.h=some u)
    (hm:moduleRel crossR19 f (fun _=>0)
      (board L Stock.entities stocks e eh v vh (f p) h (f a) ah) u T) :
    ∃ b bh,step crossingGeometry u.player u.cells[u.player]!.h=some (b,bh) ∧
      crossR19 u.player=true ∧ crossR19 b=true ∧
      T=board L Stock.entities stocks e eh v vh (f u.player) u.cells[u.player]!.h (f b) bh := by
  obtain ⟨b,bh,E,EH,V,VH,Hstep,HE,HV,HU⟩:=cross_mkState_data hstate
  obtain ⟨hj,hp',hb',hd,hh,hbh⟩:=cross_cut_carrier hcut Hstep
  obtain ⟨HEout,HVout⟩:=sentinel_facts cross_sentinel_audit HE HV
  have hlive:u.status=0:=by rw [HU];exact buildRoot_status _ _ _ _ _ _ _ _ _ _
  have hpay : ∀ q,crossR19 q=true→T.cells[f q]! =
    carrierPayload [] u.player u.cells[u.player]!.h b bh q := by
    intro q hq
    have HQ : q<crossingGeometry.rows.size:=by rw [crossing_actual_rows,atlas_row_size]; exact crossR19_in hq
    have hQ := (hm.1.1 q hq).2.2
    conv at hQ => rhs; rw [HU]
    exact hQ.trans (buildRoot_payload [] HQ (fun he=>by rw [←he,HEout] at hq;contradiction)
      (fun hv=>by rw [←hv,HVout] at hq;contradiction))
  have ho: OutsideBasic.Outside (image crossR19 f)
    (board L Stock.entities stocks e eh v vh (f p) (h%4) (f a) (ah%4)) T := by
    simpa only [Nat.mod_eq_of_lt hh0,Nat.mod_eq_of_lt hah0] using hm.2
  exact ⟨b,bh,Hstep,hp',hb',by
    simpa only [Nat.mod_eq_of_lt hh,Nat.mod_eq_of_lt hbh] using
      free_return C Stock.entities stocks eh vh hp ha hp' hb' hd ho hm.1.2.1 (hm.1.2.2.trans hlive) hpay⟩

end HyperbolicBugma.ModuleReturnBoard

namespace HyperbolicBugma.ModuleReturnBoard
open HyperbolicBugma.Game HyperbolicBugma.LongLock HyperbolicBugma.GuardGeometry
open HyperbolicBugma.ModuleCutGeometry HyperbolicBugma.CellList HyperbolicBugma.WriteFrame
open HyperbolicBugma.LockedInventory HyperbolicBugma.RegionalSnapshot HyperbolicBugma.LockedBoardReturns
open HyperbolicBugma.ReadAudit
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000
attribute [local irreducible] longGeometry longRows cutPoses lockR19 inventory

/-- A local exact stock payload and unchanged remote board force the
actual long-lock output globally, including the identity of the two
returned carrier cells. This is the missing pure terminal
reconstruction in the concrete source-to-game module certificate. -/
theorem long_return_board {L : Layout} {stocks : Nat→Stock} {i p h a ah e eh v vh : Nat}
    {u T : State} {j b bh : Nat} {r : Stock}
    (Hreg:∀ q,L.localRegion i q=lockR19 q)
    (hp:lockR19 p=true) (ha:lockR19 a=true) (hh0:h<4) (hah0:ah<4)
    (hcut:cutIndexLong u=some j) (hstep:step longGeometry u.player u.cells[u.player]!.h=some (b,bh))
    (hlive:u.status=0)
    (hm:moduleRel lockR19 (L.address i) (fun _=>0)
      (board L Stock.entities stocks e eh v vh (L.address i p) h (L.address i a) ah) u T)
    (hpay:∀ q,lockR19 q=true→T.cells[L.address i q]! = mapEntity (fun _=>0) q
      (objectCell (r.entities++[(u.player,1,u.cells[u.player]!.h),(b,103,bh)]) q)) :
    T=board L Stock.entities (StripStockCore.changeStock stocks i r) e eh v vh
      (L.address i u.player) u.cells[u.player]!.h (L.address i b) bh := by
  obtain ⟨hj,hp',hb',hd,hh,hbh⟩:=long_cut_carrier hcut hstep
  have Hout : OutsideBasic.Outside (InRegion L i)
      (board L Stock.entities stocks e eh v vh (L.address i p) (h%4) (L.address i a) (ah%4)) T := by
    have H : InRegion L i = imageRegion lockR19 (L.address i) := by
      funext q; apply propext; exact ⟨fun ⟨p,hp,hq⟩=>⟨p,by rwa [Hreg] at hp,hq⟩,fun ⟨p,hp,hq⟩=>⟨p,by rwa [Hreg],hq⟩⟩
    simpa only [H,Nat.mod_eq_of_lt hh0,Nat.mod_eq_of_lt hah0] using hm.2
  have Hp : ∀ q,L.localRegion i q=true→T.cells[L.address i q]! =
      carrierPayload r.entities u.player u.cells[u.player]!.h b bh q := by
    intro q hq
    rw [Hreg] at hq
    exact hpay q hq
  simpa only [Nat.mod_eq_of_lt hh,Nat.mod_eq_of_lt hbh] using
    board_lock_return L Stock.entities stocks e eh v vh i r (by rwa [Hreg]) (by rwa [Hreg])
      (by rwa [Hreg]) (by rwa [Hreg]) hd Hout hm.1.2.1 (hm.1.2.2.trans hlive) Hp

end HyperbolicBugma.ModuleReturnBoard

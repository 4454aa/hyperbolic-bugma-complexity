import ModuleTailFacts
import ChartCarrier
import FreeChartBoard

namespace HyperbolicBugma.ModuleEntryData
open HyperbolicBugma.Game HyperbolicBugma.LongLock HyperbolicBugma.CrossingTransport
open HyperbolicBugma.CrossingTheorems HyperbolicBugma.GuardGeometry
open HyperbolicBugma.ModuleCutGeometry HyperbolicBugma.ModuleTailAudit HyperbolicBugma.ModuleTailFacts
open HyperbolicBugma.CellList HyperbolicBugma.WriteFrame HyperbolicBugma.LockedInventory
open HyperbolicBugma.RegionalSnapshot HyperbolicBugma.CarrierOverlay HyperbolicBugma.LockedBoardReturns
open HyperbolicBugma.FreeChartBoard HyperbolicBugma.StockBoardCore HyperbolicBugma.ChartCarrier
open HyperbolicBugma.GlobalGeometry HyperbolicBugma.DamageFrame HyperbolicBugma.GuardedScan HyperbolicBugma.CarrierActions
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000
attribute [local irreducible] longGeometry longRows cutPoses crossingGeometry normalCutPoses lockR19 crossR19 inventory

theorem indexed_cut {g : Geometry} {R : Nat→Bool} {poses : List (Nat×Nat)} {i : Nat}
    (H:cutAudit g R poses=true) (hi:i<4) :
    ∃ j,poses.findIdx? (fun q=>q.1==poses[i]!.1)=some j := by
  have hp:poses.length=4:=by simpa only [cutAudit,Bool.and_eq_true,beq_iff_eq] using (show (poses.length==4)=true from by unfold cutAudit at H; simp only [Bool.and_eq_true] at H; exact H.1)
  have him:i<poses.length:=by omega
  have hm:poses[i]!∈poses:=by rw [getElem!_pos poses i him]; exact List.getElem_mem _
  cases h:poses.findIdx? (fun q=>q.1==poses[i]!.1) with
  | none=> 
    have Hn:=List.findIdx?_eq_none_iff.mp h (poses[i]!) hm
    simp at Hn
  | some j=>exact ⟨j,rfl⟩

theorem indexed_carrier {g : Geometry} {R : Nat→Bool} {poses : List (Nat×Nat)}
    {i p h0 h a ah : Nat} (H:cutAudit g R poses=true) (hi:i<4)
    (Hc:poses[i]! = (p,h0)) (hs:step g p h=some (a,ah)) :
    R p=true ∧ R a=true ∧ p≠a ∧ h<4 ∧ ah<4 := by
  obtain ⟨j,hj⟩:=indexed_cut H hi
  rw [Hc] at hj
  exact (cut_carrier H hj hs).2

theorem indexed_tail {g : Geometry} {R : Nat→Bool} {poses : List (Nat×Nat)}
    {lo i p h0 h a ah : Nat} (H:cutAudit g R poses=true) (T:tailAudit g R poses lo=true) (hi:i<4)
    (Hc:poses[i]! = (p,h0)) (hs:step g p h=some (a,ah)) :
    lo≤p ∧ lo≤a ∧ (∀ b bh,step g a ah=some (b,bh)→R b=true ∧ lo≤b ∧ b≠p ∧ b≠a) := by
  obtain ⟨j,hj⟩:=indexed_cut H hi
  rw [Hc] at hj
  exact tail_facts T hj (cut_carrier H hj hs).2.2.2.2.1 hs

theorem long_stationary_cut {L : Layout} {stocks : Nat→Stock} {i p h0 h a ah e eh v vh j : Nat}
    (Hreg:∀ q,L.localRegion i q=lockR19 q) (Hw:∀ t,stocks t∈inventory)
    (hi:j<4) (Hc:cutPoses[j]! = (p,h0)) (Hs:step longGeometry p h=some (a,ah)) :
    stationary L Stock.entities stocks e eh v vh (L.address i p)=none ∧
    stationary L Stock.entities stocks e eh v vh (L.address i a)=none ∧
    (∀ b bh,step longGeometry a ah=some (b,bh)→lockR19 b=true ∧ b≠p ∧ b≠a ∧
     stationary L Stock.entities stocks e eh v vh (L.address i b)=none) := by
  obtain ⟨hp,ha,_,_,_⟩:=indexed_carrier long_cut_audit hi Hc Hs
  obtain ⟨hplo,halo,H⟩:=indexed_tail long_cut_audit long_tail_audit hi Hc Hs
  have E {q:Nat} (hq:lockR19 q=true) (hl:255≤q) :
      stationary L Stock.entities stocks e eh v vh (L.address i q)=none :=
    long_stationary_tail Hw (by rwa [Hreg]) hl
  refine ⟨E hp hplo,E ha halo,?_⟩
  intro b bh hb
  obtain ⟨hR,hlo,hbp,hba⟩:=H b bh hb
  exact ⟨hR,hbp,hba,E hR hlo⟩

theorem long_root_related {L : Layout} {stocks : Nat→Stock} {i e eh v vh j : Nat} {rev : Bool}
    {s : State}
    (Hreg:∀ q,L.localRegion i q=lockR19 q) (Hw:stocks i∈inventory) (hi:j<4)
    (hs:rootState (stocks i) j rev=some s) :
    ∃ p h0 a ah,cutPoses[j]! = (p,h0) ∧
      step longGeometry p ((h0+if rev then 2 else 0)%4)=some (a,ah) ∧
      related (fun q=>lockR19 q=true) (L.address i) (fun _=>0) s
        (board L Stock.entities stocks e eh v vh (L.address i p) ((h0+if rev then 2 else 0)%4) (L.address i a) ah) := by
  obtain ⟨p,h0,a,ah,E,EH,V,VH,Hc,Ha,He,Hv,rfl⟩:=LongRootFiniteOverlay.root_data_valid Hw hi hs
  obtain ⟨hp,ha,hpa,h4,ha4⟩:=indexed_carrier long_cut_audit hi Hc Ha
  obtain ⟨eout,vout⟩:=sentinel_facts long_sentinel_audit He Hv
  let h := (h0+if rev then 2 else 0)%4
  have Hsrc : ∀ q,L.localRegion i q=true→q<(buildRoot longRows.size p h a ah E EH V VH (stocks i).entities).cells.size ∧
    mapEntity (fun _=>0) q (buildRoot longRows.size p h a ah E EH V VH (stocks i).entities).cells[q]! =
    carrierPayload (stocks i).entities p h a ah q := by
    intro q hq
    rw [Hreg] at hq
    have hsize : q<longRows.size := by
      have hh:=lockR19_in hq
      -- frame and source rows have matching cardinalities.
      have heq : longGeometry.rows.size=lockFrames.size := by rw [lock_actual_rows,atlas_row_size]
      rw [←heq] at hh
      simpa only [longGeometry] using hh
    refine ⟨(buildRoot_size _ _ _ _ _ _ _ _ _ _).symm ▸ hsize,
      buildRoot_payload _ hsize ?_ ?_⟩
    · intro H; rw [←H,eout] at hq; contradiction
    · intro H; rw [←H,vout] at hq; contradiction
  have hr:=board_entry_related L Stock.entities stocks e eh v vh
    (by rwa [Hreg]) (by rwa [Hreg]) hpa
    (buildRoot_player _ _ _ _ _ _ _ _ _ _) (buildRoot_status _ _ _ _ _ _ _ _ _ _) Hsrc
  simp only [Hreg,Nat.mod_mod,Nat.mod_eq_of_lt ha4] at hr
  exact ⟨p,h0,a,ah,Hc,Ha,by simpa [h,Nat.mod_mod] using hr⟩

end HyperbolicBugma.ModuleEntryData

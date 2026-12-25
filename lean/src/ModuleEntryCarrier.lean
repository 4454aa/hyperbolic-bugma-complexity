import ModuleEntryData

namespace HyperbolicBugma.ModuleEntryCarrier
open HyperbolicBugma.Game HyperbolicBugma.LongLock HyperbolicBugma.CrossingTransport
open HyperbolicBugma.CrossingTheorems HyperbolicBugma.GuardGeometry
open HyperbolicBugma.ModuleCutGeometry HyperbolicBugma.ModuleTailAudit HyperbolicBugma.ModuleTailFacts
open HyperbolicBugma.CellList HyperbolicBugma.WriteFrame HyperbolicBugma.LockedInventory
open HyperbolicBugma.RegionalSnapshot HyperbolicBugma.CarrierOverlay HyperbolicBugma.LockedBoardReturns
open HyperbolicBugma.FreeChartBoard HyperbolicBugma.StockBoardCore HyperbolicBugma.ChartCarrier
open HyperbolicBugma.GlobalGeometry HyperbolicBugma.DamageFrame HyperbolicBugma.GuardedScan
open HyperbolicBugma.CarrierActions HyperbolicBugma.RemoteSettlement HyperbolicBugma.ModuleEntryData
open HyperbolicBugma.RoomTransport HyperbolicBugma.LocalGeometry HyperbolicBugma.RoomSweep
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000
attribute [local irreducible] longGeometry longRows cutPoses crossingGeometry normalCutPoses lockR19 crossR19 inventory

theorem long_entry_carrier {L : Layout} {stocks : Nat→Stock} {i p h0 h a ah e eh v vh j : Nat}
    {G : Geometry} (Hsize:L.size=G.rows.size)
    (Hreg:∀ q,L.localRegion i q=lockR19 q) (Hw:∀ t,stocks t∈inventory)
    (Hmatch:StepMatch (fun q=>lockR19 q=true) (L.address i) longGeometry G)
    (hi:j<4) (Hc:cutPoses[j]! = (p,h0)) (Hs:step longGeometry p h=some (a,ah)) :
    Carrier G (board L Stock.entities stocks e eh v vh (L.address i p) h (L.address i a) ah)
      (L.address i p) h (L.address i a) ah ∧
    stationary L Stock.entities stocks e eh v vh (L.address i p)=none ∧
    stationary L Stock.entities stocks e eh v vh (L.address i a)=none := by
  obtain ⟨hp,ha,hd,hh,hah⟩:=indexed_carrier long_cut_audit hi Hc Hs
  obtain ⟨hp0,ha0,hstop⟩:=long_stationary_cut (e:=e) (eh:=eh) (v:=v) (vh:=vh) Hreg Hw hi Hc Hs
  have hb : ∀ q,lockR19 q=true→L.address i q<G.rows.size := by
    intro q H
    rw [←Hsize]
    exact (L.owner_sound (L.owner_complete (by rwa [Hreg]))).1
  have hinj : ∀ {p q},lockR19 p=true→lockR19 q=true→L.address i p=L.address i q→p=q := by
    intro p q hp hq he
    exact (chart_address_inj (by rwa [Hreg]) (by rwa [Hreg])).mp he
  have hc:=mapped_carrier Hmatch hb hinj hp ha hd hh hah Hs hstop
  simpa only [board,Hsize] using And.intro hc (And.intro hp0 ha0)

theorem local_cross_root_data {i : Nat} {rev : Bool} {s : State}
    (hs:CrossingTheorems.initial i rev=some s) :
    ∃ p h0 a ah e eh v vh,normalCutPoses[i]! = (p,h0) ∧
      step crossingGeometry p ((h0+if rev then 2 else 0)%4)=some (a,ah) ∧
      poseFor crossingGeometry sentinel=some (e,eh) ∧
      step crossingGeometry e eh=some (v,vh) ∧
      s=buildRoot crossingGeometry.rows.size p ((h0+if rev then 2 else 0)%4) a ah e eh v vh [] := by
  unfold CrossingTheorems.initial at hs
  change mkState crossingGeometry (normalCutPoses[i]!).1 (((normalCutPoses[i]!).2+if rev then 2 else 0)%4)=some s at hs
  rcases hc:normalCutPoses[i]! with ⟨p,h0⟩
  rw [hc] at hs
  let h:=(h0+if rev then 2 else 0)%4
  change mkState crossingGeometry p h=some s at hs
  cases he:step crossingGeometry p h with
  | none=>simp [mkState,he] at hs
  | some a=>
    rcases a with ⟨q,qh⟩
    cases hE:poseFor crossingGeometry sentinel with
    | none=>simp [mkState,he,hE] at hs
    | some et=>
      rcases et with ⟨e,eh⟩
      cases hV:step crossingGeometry e eh with
      | none=>simp [mkState,he,hE,hV] at hs
      | some vt=>
        rcases vt with ⟨v,vh⟩
        exact ⟨p,h0,q,qh,e,eh,v,vh,rfl,he,rfl,hV,Option.some.inj
          (hs.symm.trans (HyperbolicBugma.CrossRootOverlay.crossing_mkState_exact he hE hV))⟩

theorem crossing_root_related {L : Layout} {stocks : Nat→Stock} {f : Nat→Nat}
    {e eh v vh j : Nat} {rev : Bool} {s : State}
    (C:FreeChart L crossR19 f e v) (hi:j<4)
    (hs:CrossingTheorems.initial j rev=some s) :
    ∃ p h0 a ah,normalCutPoses[j]! = (p,h0) ∧
      step crossingGeometry p ((h0+if rev then 2 else 0)%4)=some (a,ah) ∧
      related (fun q=>crossR19 q=true) f (fun _=>0) s
        (board L Stock.entities stocks e eh v vh (f p) ((h0+if rev then 2 else 0)%4) (f a) ah) := by
  obtain ⟨p,h0,a,ah,E,EH,V,VH,Hc,Ha,He,Hv,rfl⟩:=local_cross_root_data hs
  obtain ⟨hp,ha,hpa,h4,ha4⟩:=indexed_carrier cross_cut_audit hi Hc Ha
  obtain ⟨eout,vout⟩:=sentinel_facts cross_sentinel_audit He Hv
  let h:=(h0+if rev then 2 else 0)%4
  have Hsrc : ∀ q,crossR19 q=true→q<(buildRoot crossingGeometry.rows.size p h a ah E EH V VH []).cells.size ∧
    mapEntity (fun _=>0) q (buildRoot crossingGeometry.rows.size p h a ah E EH V VH []).cells[q]! =
    carrierPayload [] p h a ah q := by
    intro q hq
    have hsize : q<crossingGeometry.rows.size := by rw [crossing_actual_rows,atlas_row_size]; exact crossR19_in hq
    refine ⟨(buildRoot_size _ _ _ _ _ _ _ _ _ _).symm ▸ hsize,buildRoot_payload _ hsize ?_ ?_⟩
    · intro H; rw [←H,eout] at hq; contradiction
    · intro H; rw [←H,vout] at hq; contradiction
  have hr:=free_entry_related C Stock.entities stocks eh vh hp ha hpa
    (buildRoot_player _ _ _ _ _ _ _ _ _ _) (buildRoot_status _ _ _ _ _ _ _ _ _ _) Hsrc
  exact ⟨p,h0,a,ah,Hc,Ha,by simpa [h,Nat.mod_mod,Nat.mod_eq_of_lt ha4] using hr⟩

theorem crossing_entry_carrier {L : Layout} {stocks : Nat→Stock} {f : Nat→Nat}
    {p h0 h a ah e eh v vh j : Nat}
    {G : Geometry} (Hsize:L.size=G.rows.size)
    (C:FreeChart L crossR19 f e v)
    (Hmatch:StepMatch (fun q=>crossR19 q=true) f crossingGeometry G)
    (hi:j<4) (Hc:normalCutPoses[j]! = (p,h0)) (Hs:step crossingGeometry p h=some (a,ah)) :
    Carrier G (board L Stock.entities stocks e eh v vh (f p) h (f a) ah)
      (f p) h (f a) ah ∧
    stationary L Stock.entities stocks e eh v vh (f p)=none ∧
    stationary L Stock.entities stocks e eh v vh (f a)=none := by
  obtain ⟨hp,ha,hd,hh,hah⟩:=indexed_carrier cross_cut_audit hi Hc Hs
  have hb : ∀ q,crossR19 q=true→f q<G.rows.size := by
    intro q H; rw [←Hsize];exact C.bound q H
  have hstop : ∀ b bh,step crossingGeometry a ah=some (b,bh)→
    crossR19 b=true ∧ b≠p ∧ b≠a ∧ stationary L Stock.entities stocks e eh v vh (f b)=none := by
    intro b bh H
    have hB:=(indexed_tail cross_cut_audit cross_tail_audit hi Hc Hs).2.2 b bh H
    exact ⟨hB.1,hB.2.2.1,hB.2.2.2,free_stock C Stock.entities stocks eh vh hB.1⟩
  have hc:=mapped_carrier Hmatch hb C.injective hp ha hd hh hah Hs hstop
  simpa only [board,Hsize] using And.intro hc
    (And.intro (free_stock C Stock.entities stocks eh vh hp) (free_stock C Stock.entities stocks eh vh ha))

end HyperbolicBugma.ModuleEntryCarrier

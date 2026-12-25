import ModuleCutMap
import FullAtlasGeometry
import CrossActualVisitSome
namespace HyperbolicBugma.ModuleContextAssembly
open HyperbolicBugma.Game HyperbolicBugma.LongLock HyperbolicBugma.CrossingTransport
open HyperbolicBugma.CrossingTheorems HyperbolicBugma.GuardGeometry
open HyperbolicBugma.ModuleCutGeometry HyperbolicBugma.ModuleTailAudit HyperbolicBugma.ModuleTailFacts
open HyperbolicBugma.CellList HyperbolicBugma.WriteFrame HyperbolicBugma.LockedInventory
open HyperbolicBugma.RegionalSnapshot HyperbolicBugma.CarrierOverlay HyperbolicBugma.LockedBoardReturns
open HyperbolicBugma.FreeChartBoard HyperbolicBugma.StockBoardCore HyperbolicBugma.ChartCarrier
open HyperbolicBugma.GlobalGeometry HyperbolicBugma.DamageFrame HyperbolicBugma.GuardedScan
open HyperbolicBugma.CarrierActions HyperbolicBugma.RemoteSettlement HyperbolicBugma.ModuleEntryData
open HyperbolicBugma.ModuleEntryCarrier HyperbolicBugma.ModuleCutMap HyperbolicBugma.ReadAudit
open HyperbolicBugma.FullAtlasGeometry HyperbolicBugma.Physical HyperbolicBugma.LocalGeometry
open HyperbolicBugma.RoomSweep HyperbolicBugma.RoomTransport
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000
attribute [local irreducible] longGeometry longRows cutPoses crossingGeometry normalCutPoses lockR19 crossR19 inventory

/-- Every legal crossing entry in an arbitrary actual protected chart
creates a concrete global module context. The only map-dependent fields
are finite chart embedding, ownership, size and global cut recognition.
The board relation, real carrier and sole-living-goal sentinel have
already been proved from those map fields. -/
theorem cross_context_from_layout {L : Layout} {stocks : Nat→Stock}
    {A : ChartMove} {ts : Array Frame} {G : Geometry} {e eh v vh j : Nat} {rev : Bool}
    (HG:G=fullG ts) (Hsize:L.size=G.rows.size)
    (Hgeom:ProtectedEmbed A crossFrames ts crossQ19)
    (Hn:crossingGeometry.rows.size≤G.rows.size)
    (Hstock:∀ q,stocks q∈inventory)
    (C:FreeChart L crossR19 (ProtectedEmbed.slot A crossFrames ts) e v)
    (Hgoal:StockGoal G (stationary L Stock.entities stocks e eh v vh) e eh v vh)
    {Cut:State→Bool}
    (Hcut:∀ s q,crossR19 q=true→s.player=ProtectedEmbed.slot A crossFrames ts q→
      Cut s=chartCut normalCutPoses (ProtectedEmbed.slot A crossFrames ts) s)
    {s:State} (hj:j<4) (hs:CrossingTheorems.initial j rev=some s) :
    ∃ p h0 a ah,normalCutPoses[j]! = (p,h0) ∧
      step crossingGeometry p ((h0+if rev then 2 else 0)%4)=some (a,ah) ∧
      let f:=ProtectedEmbed.slot A crossFrames ts
      let h:=(h0+if rev then 2 else 0)%4
      let Root:=board L Stock.entities stocks e eh v vh (f p) h (f a) ah
      Carrier G Root (f p) h (f a) ah ∧
      ActualCrossContextSome A ts G j rev s Root Cut := by
  obtain ⟨p,h0,a,ah,Hc,Ha,Hr⟩:=crossing_root_related (stocks:=stocks) (eh:=eh) (vh:=vh) C hj hs
  have hrows:G.rows=(fromFrames ts).rows:=HG ▸ full_rows ts
  have hsw:∀ p d h,G.sweep p d h 1=some (LongLock.contacts (fromFrames ts).rows events1 p d h):=by
    intro p d h; rw [HG];exact full_sweep ts p d h (Or.inl rfl)
  have hc:=crossing_entry_carrier (stocks:=stocks) (eh:=eh) (vh:=vh) Hsize C
    (cross_step_match19 Hgeom hrows) hj Hc Ha
  let f:=ProtectedEmbed.slot A crossFrames ts
  let h:=(h0+if rev then 2 else 0)%4
  let Root:=board L Stock.entities stocks e eh v vh (f p) h (f a) ah
  have hsen:Sentinel G Root e eh v vh := by
    simpa only [Root,board,Hsize] using make_sentinel (h:=h) (ah:=ah) Hgoal hc.2.1 hc.2.2
  have he:¬imageRegion crossR19 f e:=by
    rintro ⟨q,hq,he⟩;exact (C.outsideGoal q hq).1 he
  have hv:¬imageRegion crossR19 f v:=by
    rintro ⟨q,hq,hv⟩;exact (C.outsideGoal q hq).2 hv
  have hctx:ActualCrossContextSome A ts G j rev s Root Cut := by
    refine ⟨Hgeom,hrows,hsw,hj,hs,Hr,Hn,⟨e,eh,v,vh,hsen,he,hv⟩,?_⟩
    intro z t hp hr
    exact mapped_global_cut cross_cut_audit C.injective Hcut hp hr
  exact ⟨p,h0,a,ah,Hc,Ha,hc.1,hctx⟩

end HyperbolicBugma.ModuleContextAssembly

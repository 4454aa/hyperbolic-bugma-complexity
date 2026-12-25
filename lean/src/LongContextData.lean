import ModuleContextAssembly

namespace HyperbolicBugma.LongContextData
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
set_option maxHeartbeats 200000
attribute [local irreducible] longGeometry longRows cutPoses crossingGeometry normalCutPoses lockR19 crossR19 inventory lockFrames crossFrames fullG

/-- All geometric and initial-state fields of the actual long lock
context, excluding the independently checked finite run audit. -/
structure ContextData (A:ChartMove) (ts:Array Frame) (G:Geometry) (r:Stock) (j:Nat)
    (rev:Bool) (s Root:State) (Cut:State→Bool) : Prop where
  geom : ProtectedEmbed A lockFrames ts lockQ19
  rows : G.rows=(fromFrames ts).rows
  sweep : ∀ p d h k,k=1∨k=2→
      G.sweep p d h k=some (LongLock.contacts (fromFrames ts).rows (if k=1 then events1 else events2) p d h)
  stock : r∈inventory
  port : j<4
  root : rootState r j rev=some s
  relate : related (fun q=>lockR19 q=true) (ProtectedEmbed.slot A lockFrames ts) (fun _=>0) s Root
  size : longGeometry.rows.size≤G.rows.size
  sentinel : ∃ e eh v vh, Sentinel G Root e eh v vh ∧
    ¬imageRegion lockR19 (ProtectedEmbed.slot A lockFrames ts) e ∧
    ¬imageRegion lockR19 (ProtectedEmbed.slot A lockFrames ts) v
  cut : ∀ s t,lockR19 s.player=true→related (fun q=>lockR19 q=true)
      (ProtectedEmbed.slot A lockFrames ts) (fun _=>0) s t→LongLock.isCut s=Cut t

/-- The concrete global long-lock root context is forced from a
protected chart and the map's exact ownership/cut rules. -/
theorem long_context_data_from_layout {L : Layout} {stocks : Nat→Stock}
    {A : ChartMove} {ts : Array Frame} {G : Geometry} {e eh v vh j i : Nat} {rev : Bool}
    (HG:G=fullG ts) (Hsize:L.size=G.rows.size)
    (Hgeom:ProtectedEmbed A lockFrames ts lockQ19)
    (Hn:longGeometry.rows.size≤G.rows.size)
    (Hstock:∀ q,stocks q∈inventory)
    (Hreg:∀ q,L.localRegion i q=lockR19 q)
    (Haddress:L.address i=ProtectedEmbed.slot A lockFrames ts)
    (Hgoal:StockGoal G (stationary L Stock.entities stocks e eh v vh) e eh v vh)
    (HE:L.owner e=none) (HV:L.owner v=none)
    {Cut:State→Bool}
    (Hcut:∀ s q,lockR19 q=true→s.player=ProtectedEmbed.slot A lockFrames ts q→
      Cut s=chartCut cutPoses (ProtectedEmbed.slot A lockFrames ts) s)
    {s:State} (hj:j<4) (hs:rootState (stocks i) j rev=some s) :
    ∃ p h0 a ah,cutPoses[j]! = (p,h0) ∧
      step longGeometry p ((h0+if rev then 2 else 0)%4)=some (a,ah) ∧
      let f:=ProtectedEmbed.slot A lockFrames ts
      let h:=(h0+if rev then 2 else 0)%4
      let Root:=board L Stock.entities stocks e eh v vh (f p) h (f a) ah
      Carrier G Root (f p) h (f a) ah ∧ ContextData A ts G (stocks i) j rev s Root Cut := by
  obtain ⟨p,h0,a,ah,Hc,Ha,Hr⟩:=long_root_related (e:=e) (eh:=eh) (v:=v) (vh:=vh) Hreg (Hstock i) hj hs
  rw [Haddress] at Hr
  have hrows:G.rows=(fromFrames ts).rows:=HG ▸ full_rows ts
  have hsw:∀ p d h k,k=1∨k=2→G.sweep p d h k=
      some (LongLock.contacts (fromFrames ts).rows (if k=1 then events1 else events2) p d h):=by
    intro p d h k hk;rw [HG];exact full_sweep ts p d h hk
  have hmatch:StepMatch (fun q=>lockR19 q=true) (L.address i) longGeometry G:=by
    rw [Haddress];exact lock_step_match19 Hgeom hrows
  have hc:=long_entry_carrier (e:=e) (eh:=eh) (v:=v) (vh:=vh) Hsize Hreg Hstock hmatch hj Hc Ha
  rw [Haddress] at hc
  let f:=ProtectedEmbed.slot A lockFrames ts
  let h:=(h0+if rev then 2 else 0)%4
  let Root:=board L Stock.entities stocks e eh v vh (f p) h (f a) ah
  have hsen:Sentinel G Root e eh v vh := by
    simpa only [Root,board,Hsize] using make_sentinel (h:=h) (ah:=ah) Hgoal hc.2.1 hc.2.2
  have he:¬imageRegion lockR19 f e:=by
    rintro ⟨q,hq,he⟩
    change ProtectedEmbed.slot A lockFrames ts q=e at he
    have h:=L.owner_complete (i:=i) (p:=q) (by rwa [Hreg])
    rw [Haddress,he,HE] at h;contradiction
  have hv:¬imageRegion lockR19 f v:=by
    rintro ⟨q,hq,hv⟩
    change ProtectedEmbed.slot A lockFrames ts q=v at hv
    have h:=L.owner_complete (i:=i) (p:=q) (by rwa [Hreg])
    rw [Haddress,hv,HV] at h;contradiction
  have hinj : ∀ {p q},lockR19 p=true→lockR19 q=true→f p=f q→p=q := by
    intro p q hp hq He
    have H1:L.localRegion i p=true:=by rwa [Hreg]
    have H2:L.localRegion i q=true:=by rwa [Hreg]
    have H3:L.address i p=L.address i q:=by rw [Haddress];exact He
    exact (chart_address_inj H1 H2).mp H3
  have hctx:ContextData A ts G (stocks i) j rev s Root Cut := by
    refine ⟨Hgeom,hrows,hsw,Hstock i,hj,hs,Hr,Hn,⟨e,eh,v,vh,hsen,he,hv⟩,?_⟩
    intro z t hp hr
    exact mapped_global_cut long_cut_audit hinj Hcut hp hr
  exact ⟨p,h0,a,ah,Hc,Ha,hc.1,hctx⟩

end HyperbolicBugma.LongContextData

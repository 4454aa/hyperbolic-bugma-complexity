import GaugeStepMap
import CompactStepData
import CompactGaugeFast
import CompactBackStandalone
namespace HyperbolicBugma.GlobalTransport
open HyperbolicBugma.Physical HyperbolicBugma.LocalGeometry HyperbolicBugma.Game
open HyperbolicBugma.Periodic HyperbolicBugma.GlobalGeometry HyperbolicBugma.RoomSweep
set_option maxRecDepth 10000
set_option maxHeartbeats 500000
attribute [local irreducible] compactIndex lockFrame lockRows

theorem periodic_family_atlas (n : Nat) : periodicAtlas n=fromFrames (pFrames n) := rfl

theorem step_same_rows {g g' : Geometry} (h : g.rows=g'.rows) (p d : Nat) : step g p d=step g' p d := by
  unfold step
  rw [h]

theorem compact_step_mirrored {n l b p d : Nat} (hn : 3≤n) (hl : l<n) (hb : b<2)
    (hp : compactSlot p) (hd : d<4) (hx : compactQuery ((neighborsOf compactFrames[p]!)[d]!))
    {g g' : Geometry} (hg : g.rows=lockRows) (hg' : g'.rows=(periodicAtlas n).rows) :
    step g' (compactIndex n l b p) (compactHeading n l b p d) =
      (step g p d).map (fun (q,h)=>(compactIndex n l b q,compactHeading n l b q h)) := by
  have hpF := compact_frame_at hn hl hb hp.1 hp.2
  have hj := compact_gauge_frame hn hl hb hp
  have hquery := compact_index_query hn hl hb hx
  rw [periodic_family_atlas] at hquery
  have hrows : g'.rows=(fromFrames (pFrames n)).rows := hg'.trans (congrArg Atlas.rows (periodic_family_atlas n))
  have hdst : step g' (compactIndex n l b p) (compactHeading n l b p d) =
    step ⟨(fromFrames (pFrames n)).rows,g'.sweep⟩ (compactIndex n l b p) (compactHeading n l b p d) :=
      step_same_rows hrows _ _
  rw [hdst]
  cases hs : step g p d with
  | none =>
    have hnone := compact_step_none_index hg hp.1 hd hs
    rw [hnone] at hquery
    exact gauge_atlas_step_none (fs:=compactFrames) (p:=p) (j:=compactGauge n l b p) (rev:=(b==1))
      g'.sweep hpF.1 hd hj hquery
  | some z=>
    rcases z with ⟨q,h⟩
    have he := compact_step_some_index hg hp.1 hd hs
    have hq := compact_query_slot hx he
    have hqF := compact_frame_at hn hl hb hq.1 hq.2
    have hk := compact_gauge_frame hn hl hb hq
    have hback := compact_back hg hp.1 hd hs
    rw [he] at hquery
    have hgram : gramValid (pFrames n)[compactIndex n l b q]! = true := by
      apply List.all_eq_true.mp (periodic_gram n)
      rw [getElem!_pos (pFrames n) (compactIndex n l b q) hqF.1]
      simpa [pFrames] using (Array.mem_toList.mpr (Array.getElem_mem hqF.1))
    exact gauge_atlas_step_some (fs:=compactFrames) (ts:=pFrames n) (p:=p) (q:=q) (h:=h)
      (j:=compactGauge n l b p) (k:=compactGauge n l b q) (rev:=(b==1)) g'.sweep hpF.1 hd hback.2.1 hj hk hquery hpF.2 hback.2.2 hgram
end HyperbolicBugma.GlobalTransport

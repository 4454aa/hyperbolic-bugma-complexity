import CanonicalGaugeMatch
import ActualInputWinning
namespace HyperbolicBugma.CanonicalGaugeGeometry
open HyperbolicBugma.Physical HyperbolicBugma.RoomTransport HyperbolicBugma.RoomSweep
open HyperbolicBugma.LocalGeometry HyperbolicBugma.GlobalGeometry HyperbolicBugma.FullAtlasGeometry
open HyperbolicBugma.GramInverse HyperbolicBugma.ActualInputStep HyperbolicBugma.InputResolve
open HyperbolicBugma.Game HyperbolicBugma.RawGauge HyperbolicBugma.RestrictedEncoding
open HyperbolicBugma.RestrictedStateRel HyperbolicBugma.FullBridge HyperbolicBugma.RestrictedPathBridge
open HyperbolicBugma.RealFirstCompose HyperbolicBugma.FullGeometry
set_option maxHeartbeats 500000
set_option maxRecDepth 2000

theorem canonical_typed_win (fs:Array Frame) (hv:legalCenters (centerVector fs))
    (hn:(fs.toList.map Frame.c0).Nodup) (hg:∀ p<fs.size,gramValid fs[p]! =true)
    (ho:∀ p<fs.size,det fs[p]! =Phi.one)
    (s:Game.State) (hs:goodState (fullG fs).rows.size s) (HL:LiveHero s) (HS:NoError (fullG fs) s) :
    let ts:=preparedArray fs
    ∃ t : FullState.State (fullG ts).rows.size,
      stateOf (fullG ts).rows.size (gaugeState (fullG fs).rows.size (offset fs ts) s)=some t ∧
      ((∃ u n,Segments.Path (RawAction (fullG fs)) s u n∧u.status=1) ↔
      (∃ v n,Segments.Path (FullAction (build (framesVector ts) (fun _=>none))) t v n∧v.terminal=1)) := by
  dsimp only
  let ts:=preparedArray fs
  let off:=offset fs ts
  let H:=prepare_same fs hv hn hg ho
  let s':=gaugeState (fullG fs).rows.size off s
  have ht:goodState (fullG fs).rows.size s':=gauge_good off s hs
  have Hrel:=gauge_related off s hs
  obtain ⟨hsafe,Hwin⟩:=gauge_win_noerror (geometry_match H) (sweep_match H) (reciprocal_match H) hs ht Hrel HL HS
  have hsize:(fullG fs).rows.size=(fullG ts).rows.size:=by
    rw [full_rows,full_rows,atlas_row_size,atlas_row_size,H.size]
  have ht':goodState (fullG ts).rows.size s':=hsize ▸ ht
  obtain ⟨t,ht0,_,_,_,_,_⟩:=stateOf_good ht'
  have htR:=from_stateOf ht' ht0
  exact ⟨t,ht0,Hwin.trans (actual_input_win_iff ts H.uniqueTarget H.targetGram H.targetDet htR ht' hsafe)⟩

#print axioms canonical_typed_win
end HyperbolicBugma.CanonicalGaugeGeometry

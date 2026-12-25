import CanonicalLevelFast
import RawGaugeUntil
namespace HyperbolicBugma.CanonicalGaugeGeometry
open HyperbolicBugma.Physical HyperbolicBugma.RoomTransport HyperbolicBugma.RoomSweep
open HyperbolicBugma.LocalGeometry HyperbolicBugma.GlobalGeometry HyperbolicBugma.FullAtlasGeometry
open HyperbolicBugma.GramInverse HyperbolicBugma.ActualInputStep HyperbolicBugma.InputResolve
open HyperbolicBugma.Game HyperbolicBugma.RawGauge HyperbolicBugma.RestrictedEncoding
open HyperbolicBugma.RestrictedStateRel HyperbolicBugma.FullBridge HyperbolicBugma.RestrictedPathBridge
open HyperbolicBugma.RestrictedScanBridge HyperbolicBugma.RestrictedEvents HyperbolicBugma.RealFirstCompose
open HyperbolicBugma.FullGeometry HyperbolicBugma.CanonicalFrame HyperbolicBugma.DecimalKey
set_option maxHeartbeats 500000
set_option maxRecDepth 2000

theorem canonical_forward (fs:Array Frame) (hv:legalCenters (centerVector fs))
    (hn:(fs.toList.map Frame.c0).Nodup) (hg:∀ p<fs.size,gramValid fs[p]! =true)
    (ho:∀ p<fs.size,det fs[p]! =Phi.one)
    (s:Game.State) (hs:goodState (fullG fs).rows.size s) (HL:LiveHero s) :
    let ts:=preparedArray fs
    ∃ I,levelFromFrames fs ts s=some I ∧ I.centers=centerVector ts ∧ legalCenters I.centers ∧
      ((∃ u n,Segments.Path (RawAction (fullG fs)) s u n∧u.status=1) → solveInput I=true) := by
  dsimp only
  let ts:=preparedArray fs
  let off:=offset fs ts
  let H:=prepare_same fs hv hn hg ho
  let s':=gaugeState (fullG fs).rows.size off s
  have ht:goodState (fullG fs).rows.size s':=gauge_good off s hs
  have Hrel:=gauge_related off s hs
  have Hraw:=rel_init hs ht Hrel
  have hsize:(fullG fs).rows.size=(fullG ts).rows.size:=(prepared_rows_size fs).symm
  have ht':goodState (fullG ts).rows.size s':=hsize ▸ ht
  obtain ⟨t,ht0,_,_,_,_,_⟩:=stateOf_good ht'
  have htR:=from_stateOf ht' ht0
  let I:LevelInput (fullG ts).rows.size:=⟨centerVector ts,Vector.ofFn (fun _=>none),t⟩
  have hlegal:legalCenters I.centers:=prepared_centers_legal fs hv
  refine ⟨I,?_,rfl,hlegal,?_⟩
  · unfold levelFromFrames
    rw [ht0]
    rfl
  · rintro ⟨u,k,P,hu⟩
    have E:=extended_sweep_extension ts H.uniqueTarget H.targetGram
    have hstep:StepSafe (extended ts):=full_step_safe ts
    obtain ⟨v,P',hv'⟩:=typed_forward_any (geometry_match H) (sweep_match H) (reciprocal_match H)
      E hstep (extended_sweep_safe ts) Hraw HL htR ht' P
    rw [extended_adapt ts H.uniqueTarget H.targetGram H.targetDet] at P'
    apply (solveInput_correct I hlegal).mpr
    apply (sourceWinnable_prepared I hlegal).mpr
    have hfloor:floorOf I=(fun _=>none):=by
      funext i
      unfold floorOf I
      exact Vector.getElem_ofFn i.isLt
    have he:prepare I.centers=framesVector ts:=prepare_idempotent fs hv
    rw [hfloor,he]
    exact (winnable_segment _ _).mp ⟨v,k,P',Fin.ext (hv'.symm.trans hu)⟩

theorem fastLevel_forward (fs:Array Frame) (hv:legalCenters (centerVector fs))
    (hn:(fs.toList.map Frame.c0).Nodup) (hg:∀ p<fs.size,gramValid fs[p]! =true)
    (ho:∀ p<fs.size,det fs[p]! =Phi.one)
    (s:Game.State) (hs:goodState (fullG fs).rows.size s) (HL:LiveHero s) :
    ∃ I,fastLevel fs s=some I ∧ I.centers=centerVector (fastPreparedArray fs) ∧ legalCenters I.centers ∧
      ((∃ u n,Segments.Path (RawAction (fullG fs)) s u n∧u.status=1) → solveInput I=true) := by
  unfold fastLevel
  have he:fastPreparedArray fs=preparedArray fs:=(prepared_fast fs hv hg ho).symm
  rw [he]
  exact canonical_forward fs hv hn hg ho s hs HL

#print axioms fastLevel_forward
end HyperbolicBugma.CanonicalGaugeGeometry

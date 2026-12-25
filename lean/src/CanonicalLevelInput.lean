import CanonicalTypedWin
import CanonicalInputCenters
namespace HyperbolicBugma.CanonicalGaugeGeometry
open HyperbolicBugma.Physical HyperbolicBugma.RoomTransport HyperbolicBugma.RoomSweep
open HyperbolicBugma.LocalGeometry HyperbolicBugma.GlobalGeometry HyperbolicBugma.FullAtlasGeometry
open HyperbolicBugma.GramInverse HyperbolicBugma.ActualInputStep HyperbolicBugma.InputResolve
open HyperbolicBugma.Game HyperbolicBugma.RawGauge HyperbolicBugma.RestrictedEncoding
open HyperbolicBugma.RestrictedStateRel HyperbolicBugma.FullBridge HyperbolicBugma.RestrictedPathBridge
open HyperbolicBugma.RealFirstCompose HyperbolicBugma.FullGeometry HyperbolicBugma.FullSearch
set_option maxHeartbeats 500000
set_option maxRecDepth 2000

theorem winnable_segment {n:Nat} (g:FullRules.Geometry n) (s:FullState.State n) :
    (∃ v k,Segments.Path (FullAction g) s v k∧v.terminal=1) ↔ winnable g s := by
  constructor
  · rintro ⟨v,k,P,h⟩
    obtain ⟨xs,he⟩:=segment_to_listPath P
    exact ⟨v,h,xs,he⟩
  · rintro ⟨v,h,xs,P⟩
    exact ⟨v,_,listPath_to_segment P,h⟩

theorem sourceWinnable_prepared {n:Nat} (I:LevelInput n) (hv:legalCenters I.centers) :
    sourceWinnable I↔winnable (build (prepare I.centers) (floorOf I)) I.start := by
  constructor
  · rintro ⟨fs,H,Hw⟩
    rw [source_unique I.centers fs H]
    exact Hw
  · intro h
    exact ⟨prepare I.centers,prepare_source _ hv,h⟩

/-- Canonical input of the actual original full game (no supplied frame
orientation or sweep table). The state is computed by the explicit indexwise
gauge change and the original finite-state encoder. -/
theorem canonical_level_win (fs:Array Frame) (hv:legalCenters (centerVector fs))
    (hn:(fs.toList.map Frame.c0).Nodup) (hg:∀ p<fs.size,gramValid fs[p]! =true)
    (ho:∀ p<fs.size,det fs[p]! =Phi.one)
    (s:Game.State) (hs:goodState (fullG fs).rows.size s) (HL:LiveHero s) (HS:NoError (fullG fs) s) :
    let ts:=preparedArray fs
    ∃ I : LevelInput (fullG ts).rows.size,
      I.centers=centerVector ts ∧
      legalCenters I.centers ∧
      (∀ i : Fin (fullG ts).rows.size, I.floors[i]=none) ∧
      stateOf (fullG ts).rows.size (gaugeState (fullG fs).rows.size (offset fs ts) s)=some I.start ∧
      ((∃ u n,Segments.Path (RawAction (fullG fs)) s u n∧u.status=1) ↔
         sourceWinnable I) := by
  dsimp only
  let ts:=preparedArray fs
  obtain ⟨t,ht,H⟩:=canonical_typed_win fs hv hn hg ho s hs HL HS
  let I : LevelInput (fullG ts).rows.size :=
    ⟨centerVector ts,Vector.ofFn (fun _=>none),t⟩
  have hlegal:legalCenters I.centers:=prepared_centers_legal fs hv
  have hfloor:floorOf I=(fun _=>none):=by
    funext i
    unfold floorOf I
    exact Vector.getElem_ofFn i.isLt
  refine ⟨I,rfl,hlegal,?_,ht,?_⟩
  · intro i
    exact Vector.getElem_ofFn i.isLt
  · rw [sourceWinnable_prepared I hlegal,hfloor]
    have he:prepare I.centers=framesVector ts:=prepare_idempotent fs hv
    rw [he]
    exact H.trans (winnable_segment _ _)

#print axioms canonical_level_win
end HyperbolicBugma.CanonicalGaugeGeometry

import CanonicalLevelInput
import CanonicalNormalizeFast
namespace HyperbolicBugma.CanonicalGaugeGeometry
open HyperbolicBugma.Physical HyperbolicBugma.RoomTransport HyperbolicBugma.RoomSweep
open HyperbolicBugma.LocalGeometry HyperbolicBugma.GlobalGeometry HyperbolicBugma.FullAtlasGeometry
open HyperbolicBugma.GramInverse HyperbolicBugma.ActualInputStep HyperbolicBugma.InputResolve
open HyperbolicBugma.Game HyperbolicBugma.RawGauge HyperbolicBugma.RestrictedEncoding
open HyperbolicBugma.FullBridge HyperbolicBugma.RealFirstCompose
open HyperbolicBugma.CanonicalFrame HyperbolicBugma.DecimalKey
set_option maxHeartbeats 500000
set_option maxRecDepth 2000

def fastPreparedArray (fs:Array Frame) : Array Frame := fs.map (canonicalNormalize decimalKey)

def levelFromFrames (fs ts:Array Frame) (s:Game.State) :
    Option (LevelInput (fullG ts).rows.size) :=
  (stateOf (fullG ts).rows.size (gaugeState (fullG fs).rows.size (offset fs ts) s)).map
    (fun t=> ⟨centerVector ts,Vector.ofFn (fun _=>none),t⟩)

def fastLevel (fs:Array Frame) (s:Game.State) :
    Option (LevelInput (fullG (fastPreparedArray fs)).rows.size) :=
  levelFromFrames fs (fastPreparedArray fs) s

theorem levelFromFrames_spec (fs:Array Frame) (hv:legalCenters (centerVector fs))
    (hn:(fs.toList.map Frame.c0).Nodup) (hg:∀ p<fs.size,gramValid fs[p]! =true)
    (ho:∀ p<fs.size,det fs[p]! =Phi.one)
    (s:Game.State) (hs:goodState (fullG fs).rows.size s) (HL:LiveHero s) (HS:NoError (fullG fs) s) :
    let ts:=preparedArray fs
    ∃ I,levelFromFrames fs ts s=some I ∧
      I.centers=centerVector ts ∧ legalCenters I.centers ∧
      ((∃ u n,Segments.Path (RawAction (fullG fs)) s u n∧u.status=1) ↔
         sourceWinnable I) := by
  obtain ⟨I,hc,hl,hf,hstate,H⟩:=canonical_level_win fs hv hn hg ho s hs HL HS
  have he : I.floors=Vector.ofFn (fun _=>none):=by
    apply Vector.ext
    intro i hi
    rw [Vector.getElem_ofFn]
    exact hf ⟨i,hi⟩
  refine ⟨I,?_,hc,hl,H⟩
  unfold levelFromFrames
  rw [hstate]
  change some (LevelInput.mk (centerVector (preparedArray fs)) (Vector.ofFn (fun _=>none)) I.start)=some I
  rw [←hc,←he]

/-- A real executable canonicalizing reduction from the finite physical atlas.
No ambient address search is needed in the output construction. -/
theorem fastLevel_spec (fs:Array Frame) (hv:legalCenters (centerVector fs))
    (hn:(fs.toList.map Frame.c0).Nodup) (hg:∀ p<fs.size,gramValid fs[p]! =true)
    (ho:∀ p<fs.size,det fs[p]! =Phi.one)
    (s:Game.State) (hs:goodState (fullG fs).rows.size s) (HL:LiveHero s) (HS:NoError (fullG fs) s) :
    ∃ I,fastLevel fs s=some I ∧ I.centers=centerVector (fastPreparedArray fs) ∧ legalCenters I.centers ∧
      ((∃ u n,Segments.Path (RawAction (fullG fs)) s u n∧u.status=1) ↔
         sourceWinnable I) := by
  unfold fastLevel
  have he:fastPreparedArray fs=preparedArray fs:=(prepared_fast fs hv hg ho).symm
  rw [he]
  exact levelFromFrames_spec fs hv hn hg ho s hs HL HS

#print axioms fastLevel_spec
end HyperbolicBugma.CanonicalGaugeGeometry

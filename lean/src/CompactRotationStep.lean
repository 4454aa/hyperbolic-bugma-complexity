import CompactGaugeStepActual
import CompactMirrorSteps
namespace HyperbolicBugma.GlobalTransport
open HyperbolicBugma.Physical HyperbolicBugma.LocalGeometry HyperbolicBugma.Game
open HyperbolicBugma.Periodic HyperbolicBugma.GlobalGeometry HyperbolicBugma.RoomSweep
open HyperbolicBugma.ReadAudit HyperbolicBugma.MirrorTemplate HyperbolicBugma.PushFrame
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
attribute [local irreducible] pFrames compactIndex lockFrame compactFrames

def compactOff (n l b : Nat) (p : Nat) : Nat := rotationOffset (compactGauge n l b p) (b==1)

theorem compact_heading_factor (n l b p : Nat) {h : Nat} (hh : h<4) :
    compactHeading n l b p h=
      heading (compactOff n l b) p (normalizedHeading (b==1) h) :=
  inverseGauge_factor _ _ hh

/-- The normalized (original/mirrored) source lock uses relative actions
unchanged; only the per-cell rotational offset remains. This is the
step interface consumed by the complete guarded D/off rule pipeline. -/
theorem compact_step_rotation {n l b p d : Nat} (hn : 3≤n) (hl : l<n) (hb : b<2)
    (hp : compactSlot p) (hd : d<4)
    (hx : compactQuery ((neighborsOf compactFrames[p]!)[normalizedHeading (b==1) d]!))
    {g' : Geometry} (hg' : g'.rows=(periodicAtlas n).rows) :
    step g' (compactIndex n l b p) (heading (compactOff n l b) p d) =
      (step (normalCompactGeometry (b==1)) p d).map
        (fun (q,h)=>(compactIndex n l b q,heading (compactOff n l b) q h)) := by
  let e:=normalizedHeading (b==1) d
  have he : e<4 := normalizedHeading_lt _ hd
  have hnrm : normalizedHeading (b==1) e=d := normalizedHeading_involution _ _
  have hc : compactHeading n l b p e=heading (compactOff n l b) p d := by
    rw [compact_heading_factor _ _ _ _ he,hnrm]
  have hs := compact_step_mirrored hn hl hb hp he hx (g:=compactGeometry) rfl hg'
  rw [hc] at hs
  rw [hs]
  have hnormal := compact_normal_step (b==1) hp.1 he
  rw [hnrm] at hnormal
  rw [hnormal]
  cases hsource : step compactGeometry p e with
  | none=>rfl
  | some z=>
    rcases z with ⟨q,h⟩
    have hback:=compact_back (g:=compactGeometry) rfl hp.1 he hsource
    change some (compactIndex n l b q,compactHeading n l b q h)=some (compactIndex n l b q,heading (compactOff n l b) q (normalizedHeading (b==1) h))
    rw [compact_heading_factor _ _ _ _ hback.2.1]

end HyperbolicBugma.GlobalTransport

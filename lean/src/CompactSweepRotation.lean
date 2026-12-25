import CompactSweepActualShort
import CompactNormalizedSweep
import WallNormGeometry
import GaugeContactFactor
namespace HyperbolicBugma.GlobalTransport
open HyperbolicBugma.Physical HyperbolicBugma.LocalGeometry HyperbolicBugma.Game
open HyperbolicBugma.Periodic HyperbolicBugma.GlobalGeometry HyperbolicBugma.RoomSweep
open HyperbolicBugma.ReadAudit HyperbolicBugma.MirrorTemplate HyperbolicBugma.PushFrame
open HyperbolicBugma.WallPortNorm HyperbolicBugma.SweepFrame
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
attribute [local irreducible] compactGeometry compactFrames pFrames lockFrame compactIndex

def normalizedCompactGeometry (rev : Bool) : Geometry :=
  if rev then mirrorGeometry (normGeometry compactGeometry) else normGeometry compactGeometry

theorem normalized_compact_sweep (rev : Bool) {p d h k : Nat} (hd : d<4) (hh : h<4) :
    (normalizedCompactGeometry rev).sweep p d h k =
      ((compactGeometry.sweep p (normalizedHeading rev d) (normalizedHeading rev h) k).map
        (List.map norm)).map (List.map (normalizeEvent rev)) := by
  cases rev
  · cases he : compactGeometry.sweep p d h k <;> simp [normalizedCompactGeometry,normGeometry,normalizedHeading,normalizeEvent,he]
  · simp [normalizedCompactGeometry,normGeometry,mirrorGeometry,normalizedHeading,mirrorHeading_valid hd,mirrorHeading_valid hh,normalizeEvent]
    rfl

theorem compact_heading_normalized (n l b p : Nat) {d : Nat} (hd : d<4) :
    compactHeading n l b p (normalizedHeading (b==1) d)=
      heading (fun q=>rotationOffset (compactGauge n l b q) (b==1)) p d := by
  unfold compactHeading heading
  rw [inverseGauge_factor _ _ (normalizedHeading_lt _ hd),normalizedHeading_involution]

/-- Complete exact source sweep-table bridge to the original or mirrored
normalized local geometry. The only required geometric premise is the
actual source consumption guard for the two canonical side sweeps. -/
theorem compact_sweep_rotation {n l b p d h k : Nat} (hn : 3≤n) (hl : l<n) (hb : b<2)
    (hp : compactSlot p) (hd : d<4) (hh : h<4) (hodd : (h+d)%2=1)
    (hs : (step compactGeometry p (normalizedHeading (b==1) d)).isSome=true)
    (hk : k=1∨k=2)
    (hqueries : ∀ e∈(if k=1 then events1 else events2),
      compactQuery (baseTransform (fromFrames compactFrames).rows[p]!
        (normalizedHeading (b==1) d) (normalizedHeading (b==1) h) e.center)) :
    some (HyperbolicBugma.LongLock.contacts (periodicAtlas n).rows (if k=1 then events1 else events2)
      (compactIndex n l b p)
      (heading (fun q=>rotationOffset (compactGauge n l b q) (b==1)) p d)
      (heading (fun q=>rotationOffset (compactGauge n l b q) (b==1)) p h)) =
    ((normalizedCompactGeometry (b==1)).sweep p d h k).map
      (List.map (mapEvent (compactIndex n l b) (fun q=>rotationOffset (compactGauge n l b q) (b==1)))) := by
  let dd := normalizedHeading (b==1) d
  let hh' := normalizedHeading (b==1) h
  let es := if k=1 then events1 else events2
  have hD : dd<4 := normalizedHeading_lt _ hd
  have hH : hh'<4 := normalizedHeading_lt _ hh
  have hOdd : (hh'+dd)%2=1 := by
    exact (normalizedHeading_parity (b==1) hh hd).trans hodd
  have hEs : es=events1∨es=events2 := by unfold es; split <;> simp
  obtain ⟨hpa,hpb⟩:=compact_slot_exclusions hp
  have htab := compactNormalizedSweep_exact hp.1 hpa hpb hD hH (by omega : (dd+hh')%2=1) hs
  have htable : (compactGeometry.sweep p dd hh' k).map (List.map norm)=
      some (HyperbolicBugma.LongLock.contacts (fromFrames compactFrames).rows es p dd hh') := by
    rcases hk with rfl|rfl
    · exact htab.1
    · exact htab.2
  have hactual := compact_sweep_mirrored hn hl hb hp hD hH hOdd hEs hqueries
  rw [compact_heading_normalized n l b p hd,compact_heading_normalized n l b p hh] at hactual
  rw [hactual]
  unfold compactHeading
  rw [contacts_factor,normalized_compact_sweep _ hd hh,htable]
  rfl

end HyperbolicBugma.GlobalTransport

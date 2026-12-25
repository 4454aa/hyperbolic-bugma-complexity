import CanonicalGaugeSweep
import CanonicalPrepareMap
import RawGaugePath
import AtlasReciprocalExact
namespace HyperbolicBugma.CanonicalGaugeGeometry
open HyperbolicBugma.Physical HyperbolicBugma.RoomTransport HyperbolicBugma.RoomSweep
open HyperbolicBugma.LocalGeometry HyperbolicBugma.GlobalGeometry HyperbolicBugma.FullAtlasGeometry
open HyperbolicBugma.Game HyperbolicBugma.RawGauge HyperbolicBugma.RestrictedEncoding
open HyperbolicBugma.RestrictedScanBridge HyperbolicBugma.RestrictedEvents
open HyperbolicBugma.HaloTransport HyperbolicBugma.DamageFrame HyperbolicBugma.WriteFrame
set_option maxHeartbeats 500000
set_option maxRecDepth 2000

theorem geometry_match {fs ts:Array Frame} (H:SameCenters fs ts) :
    GeometryMatch (fullG fs).rows.size (offset fs ts) (fullG fs) (fullG ts) := by
  refine ⟨rfl,?_,fun p _ d _ q h he=>full_step_safe fs p d q h he,?_⟩
  · rw [full_rows,full_rows,atlas_row_size,atlas_row_size,H.size]
  · intro p hp d hd
    have hp':p<fs.size:=by rw [full_rows,atlas_row_size] at hp;exact hp
    exact step_gauge H hp' hd

theorem sweep_match {fs ts:Array Frame} (H:SameCenters fs ts) :
    SweepMatch (fullG fs).rows.size (offset fs ts) (fullG fs) (fullG ts) := by
  intro p hp h hh d hd k es he
  have hp':p<fs.size:=by rw [full_rows,atlas_row_size] at hp;exact hp
  have hs:=sweep_gauge H hp' hd hh (k:=k)
  rw [he] at hs
  exact ⟨hs,fun ev hm=>full_sweep_safe fs _ _ _ _ _ he ev hm⟩

theorem reciprocal_match {fs ts:Array Frame} (H:SameCenters fs ts) :
    Reciprocal (fullG fs).rows.size (fullG fs) := by
  intro p hp d hd q a he
  exact full_reciprocal_exact H.uniqueSource H.sourceGram H.sourceDet he

def gaugeState (n:Nat) (off:Nat→Nat) (s:State) : State :=
  ⟨Array.ofFn (fun i:Fin n=>mapEntity off i.val s.cells[i.val]!),s.player,s.status⟩

theorem gauge_size (n:Nat) (off:Nat→Nat) (s:State) :
    (gaugeState n off s).cells.size=n := by simp [gaugeState]

theorem gauge_related {n:Nat} (off:Nat→Nat) (s:State) (hs:goodState n s) :
    related (fun p=>p<n) id off s (gaugeState n off s) := by
  refine ⟨?_,rfl,rfl⟩
  intro p hp
  have hs':p<s.cells.size:=by rw [hs.1];exact hp
  have ht':id p<(gaugeState n off s).cells.size:=by rw [gauge_size];exact hp
  refine ⟨hs',ht',?_⟩
  rw [getElem!_pos (gaugeState n off s).cells (id p) ht']
  simp [gaugeState]

theorem gauge_good {n:Nat} (off:Nat→Nat) (s:State) (hs:goodState n s) :
    goodState n (gaugeState n off s) :=
  good_gauge hs (gauge_size n off s) (gauge_related off s hs)

end HyperbolicBugma.CanonicalGaugeGeometry

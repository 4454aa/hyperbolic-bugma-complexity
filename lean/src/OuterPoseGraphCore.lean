import TimerGeometryCore
import MoveChoicesChart
import ProtectedLookup
import EmptyFastBridge
import OuterGraphCore
namespace HyperbolicBugma.GlobalTransport
open HyperbolicBugma.Game HyperbolicBugma.Physical HyperbolicBugma.LocalGeometry
open HyperbolicBugma.Periodic HyperbolicBugma.GlobalGeometry HyperbolicBugma.RoomTransport
open HyperbolicBugma.RoomSweep HyperbolicBugma.EmptyFastBridge
open HyperbolicBugma.FastDistances
set_option maxHeartbeats 1000000
/-- Actual timerGeometry's poseStep is exactly the relaxed network's
fastStep, with the actual coordinate/heading index encoding. -/
theorem timer_pose_fast {n p h d : Nat} {U : Network} (hU : buildPeriodic n=some U)
    (hp : p<(pFrames n).size) (hh : h<4) (hd : d<4) :
    (poseStep (timerInitialGeometry n) p h d).map (fun v=>4*v.1+v.2)=fastStep U.atlas p h d := by
  rw [periodic_network_atlas hU]
  have hp' : p<(periodicAtlas n).rows.size := by rwa [periodic_rows_size]
  have hlen : (periodicAtlas n).rows[p]!.links.length=4:=row_links_len (pFrames n) p hp
  have hq : ∀ q∈(periodicAtlas n).rows[p]!.links,∀ k,q=some k→k<(periodicAtlas n).rows.size := by
    intro q hq k he
    subst q
    change some k∈(fromFrames (pFrames n)).rows[p]!.links at hq
    rw [row_links_eq _ _ hp,row_neighbors_eq _ _ hp] at hq
    obtain ⟨x,hx,hx'⟩:=List.mem_map.mp hq
    have hb:=(indexed_center hx').1
    rwa [periodic_rows_size]
  exact poseStep_fast (periodicAtlas n) p h d hp' hq hlen hh hd
    (centerIndex_hash (pFrames_nodup n))

theorem live_move_member {n p h d q nh : Nat} {U : Network} (hU : buildPeriodic n=some U)
    (hp : p<(pFrames n).size) (hh : h<4) (hd : d<4)
    (hs : poseStep (timerInitialGeometry n) p h d=some (q,nh)) : (d,4*q+nh)∈U.base[4*p+h]! := by
  have H:=timer_pose_fast hU hp hh hd
  rw [hs] at H
  have H':fastStep U.atlas p h d=some (4*q+nh):=H.symm
  rw [periodic_base hU hp hh,←periodic_network_atlas hU]
  unfold moveChoices
  refine List.mem_flatMap.mpr ⟨d,List.mem_range.mpr hd,?_⟩
  simp [H']

/-- The actual terminal step into the network's distinguished enemy
produces the explicit win arc, independently of any fixture board. -/
theorem winning_move_member_core {n p h d td : Nat} {U : Network}
    (hU : buildPeriodic n=some U) (hp : p<(pFrames n).size) (hh : h<4) (hd : d<4)
    (hs : step (timerInitialGeometry n) p ((h+d)%4)=some (U.goals.1,td)) :
    (d,win U)∈U.base[4*p+h]! := by
  have hp' : p<(periodicAtlas n).rows.size := by rwa [periodic_rows_size]
  change step (atlasGeometry (periodicAtlas n)) p ((h+d)%4)=some (U.goals.1,td) at hs
  rw [step_at _ hp'] at hs
  have hl : (periodicAtlas n).rows[p]!.links[(h+d)%4]! = some U.goals.1 := by
    cases hL : (periodicAtlas n).rows[p]!.links[(h+d)%4]! with
    | none=>simp [hL] at hs
    | some q=>
      have hq : q=U.goals.1:=by simpa [hL] using congrArg (Option.map Prod.fst) hs
      rw [hq]
  rw [periodic_base hU hp hh]
  exact moveChoices_win hd hl

end HyperbolicBugma.GlobalTransport

import AtlasBallSteps
import TimerGeometryCore
import PeriodicFrameGramCore
import BaseAlgebra
import PeriodicOrientationVerified
import ProtectedLookup
namespace HyperbolicBugma.GlobalTransport
open HyperbolicBugma.Game HyperbolicBugma.LocalGeometry
open HyperbolicBugma.Physical HyperbolicBugma.Periodic HyperbolicBugma.GlobalGeometry
open HyperbolicBugma.HaloTransport HyperbolicBugma.RoomTransport HyperbolicBugma.RoomSweep
open HyperbolicBugma.NearTransport HyperbolicBugma.EmptyFastBridge HyperbolicBugma.BaseAlgebra
open HyperbolicBugma.GramInverse
set_option maxHeartbeats 1000000
set_option maxRecDepth 3000

theorem periodic_orientation_at {n p : Nat} (hp : p<(pFrames n).size) :
    det (pFrames n)[p]! = Phi.one := periodic_index_orientation slab_orientation_verified hp

theorem timer_step_atlas (n p d : Nat) :
    step (timerInitialGeometry n) p d=step (atlasG (pFrames n)) p d := rfl

theorem periodic_step_bounds {n p d q td : Nat}
    (hs : step (timerInitialGeometry n) p d=some (q,td)) :
    p<(pFrames n).size ∧ d<4 ∧ q<(pFrames n).size ∧ td<4 := by
  rw [timer_step_atlas] at hs
  obtain ⟨a,b,c,d,_,_⟩:=atlas_step_semantics hs
  exact ⟨a,b,c,d⟩

theorem timer_one_ball {n p d q td : Nat} (hp : p<(pFrames n).size)
    (hs : step (timerInitialGeometry n) p d=some (q,td)) :
    q<(pFrames n).size ∧ ∃ H∈ball3,(pFrames n)[q]!.c0=shift (pFrames n)[p]! H.c0 := by
  refine ⟨(periodic_step_bounds hs).2.2.1,?_⟩
  exact atlas_one_in_ball (fun _ hb=>periodic_frame_gram_at hb) (fun _ hb=>periodic_orientation_at hb)
    (periodic_frame_gram_at hp) (periodic_orientation_at hp) rfl hs

theorem timer_two_ball {n p d q td e r te : Nat} (hp : p<(pFrames n).size)
    (hs : step (timerInitialGeometry n) p d=some (q,td))
    (ht : step (timerInitialGeometry n) q e=some (r,te)) :
    r<(pFrames n).size ∧ ∃ H∈ball3,(pFrames n)[r]!.c0=shift (pFrames n)[p]! H.c0 := by
  refine ⟨(periodic_step_bounds ht).2.2.1,?_⟩
  exact atlas_two_in_ball (fun _ hb=>periodic_frame_gram_at hb) (fun _ hb=>periodic_orientation_at hb)
    (periodic_frame_gram_at hp) (periodic_orientation_at hp) rfl hs ht

theorem timer_three_ball {n p d q td e r te b s tb : Nat} (hp : p<(pFrames n).size)
    (hs : step (timerInitialGeometry n) p d=some (q,td))
    (ht : step (timerInitialGeometry n) q e=some (r,te))
    (hu : step (timerInitialGeometry n) r b=some (s,tb)) :
    s<(pFrames n).size ∧ ∃ H∈ball3,(pFrames n)[s]!.c0=shift (pFrames n)[p]! H.c0 := by
  refine ⟨(periodic_step_bounds hu).2.2.1,?_⟩
  exact atlas_three_in_ball (fun _ hb=>periodic_frame_gram_at hb) (fun _ hb=>periodic_orientation_at hb)
    (periodic_frame_gram_at hp) (periodic_orientation_at hp) rfl hs ht hu

theorem timer_contact_ball {n p d h j : Nat} (hp : p<(pFrames n).size)
    (hd : d<4) (hh : h<4) {ev : Event}
    (he : ev∈eventsAt (timerInitialGeometry n).rows p d h) (hj : ev.cell=some j) :
    j<(pFrames n).size ∧ ∃ H∈ball3,(pFrames n)[j]!.c0=shift (pFrames n)[p]! H.c0 := by
  have hm : some j∈(eventsAt (timerInitialGeometry n).rows p d h).map Event.cell :=
    List.mem_map.mpr ⟨ev,he,hj⟩
  rw [events_cells] at hm
  obtain ⟨e,he',hec⟩:=List.mem_map.mp hm
  change centerIndex (fromFrames (pFrames n)).rows
    (baseTransform (fromFrames (pFrames n)).rows[p]! d h e.center)=some j at hec
  obtain ⟨hjB,hjc⟩:=centerIndex_sound hec
  refine ⟨hjB,?_⟩
  obtain ⟨H,Hm,Hc⟩:=List.mem_map.mp (contact_ball hd hh he')
  refine ⟨H,Hm,?_⟩
  rw [hjc,fastRow_at _ _ hp]
  unfold baseTransform at Hc ⊢
  rw [frameOf_fastRow]
  rw [frameOf_row_exact] at Hc
  change H.c0=shift unitFrame _ at Hc
  rw [shift_unit] at Hc
  rw [Hc]

end HyperbolicBugma.GlobalTransport

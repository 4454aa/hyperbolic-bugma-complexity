import AtlasReciprocal
import FullAtlasGeometry
namespace HyperbolicBugma.HaloTransport
open HyperbolicBugma.Game HyperbolicBugma.Physical HyperbolicBugma.LocalGeometry
open HyperbolicBugma.RoomTransport HyperbolicBugma.RoomSweep HyperbolicBugma.GlobalGeometry
open HyperbolicBugma.Periodic HyperbolicBugma.EmptyFastBridge HyperbolicBugma.CanonicalFrame
open HyperbolicBugma.GlobalTransport
open HyperbolicBugma.GramInverse HyperbolicBugma.FrameUniqueness HyperbolicBugma.FramePorts
open HyperbolicBugma.RayPaths HyperbolicBugma.StraightFrames

set_option maxHeartbeats 700000
set_option maxRecDepth 3000

theorem atlas_reciprocal_exact {fs : Array Frame} (hn : (fs.toList.map Frame.c0).Nodup)
    (hg : ∀ p<fs.size,gramValid fs[p]! =true)
    (ho : ∀ p<fs.size,det fs[p]! =Phi.one) {p d q td : Nat}
    (hs : step (atlasG fs) p d=some (q,td)) :
    step (atlasG fs) q ((td+2)%4)=some (p,(d+2)%4) := by
  obtain ⟨hp,hd,hq,htd,hlink,hc⟩:=atlas_step_semantics hs
  let D : Fin 4:=⟨d,hd⟩
  let F:=nextFrame fs[p]! d
  obtain ⟨j,hj⟩:=same_center_rotation F fs[q]! (nextFrame_gram _ D (hg _ hp)) (hg _ hq)
    hc.symm (nextFrame_det _ D (ho _ hp)) (ho _ hq)
  let B:=unshiftPort (opposite D) j
  have hb : (neighborsOf fs[q]!)[B.val]! = fs[p]!.c0 := by
    rw [neighbor_index _ B,hj,neighboring_ports_rotate,unshift_right]
    exact next_back fs[p]! D
  have hstep:=atlas_step_some fs (atlasG fs).sweep hp hd B.isLt hlink (hg _ hq) hb
  have htdEq : td=(B.val+2)%4 := by
    change step (atlasG fs) p d=some (q,(B.val+2)%4) at hstep
    rw [hs] at hstep
    exact congrArg Prod.snd (Option.some.inj hstep)
  have hqB : (td+2)%4=B.val := by rw [htdEq];have := B.isLt;omega
  rw [hqB]
  have hpM : fs[p]!∈fs.toList := by rw [getElem!_pos fs p hp];exact Array.mem_toList.mpr (Array.getElem_mem hp)
  obtain ⟨z,hz,hz'⟩:=indexed_frame hn hpM
  have hi:=indexed_center hz
  have hzEq : z=p := array_center_inj hn hi.1 hp (congrArg Frame.c0 hz')
  subst z
  have hr : (fromFrames fs).index.get? ((neighborsOf fs[q]!)[B.val]!)=some p := by rwa [hb]
  have hpB : (neighborsOf fs[p]!)[d]! = fs[q]!.c0 := by
    rw [neighbor_index fs[p]! D];exact hc.symm
  exact atlas_step_some fs (atlasG fs).sweep hq B.isLt hd hr (hg _ hp) hpB

open HyperbolicBugma.FullAtlasGeometry
theorem full_reciprocal_exact {fs : Array Frame} (hn : (fs.toList.map Frame.c0).Nodup)
    (hg : ∀ p<fs.size,gramValid fs[p]! =true)
    (ho : ∀ p<fs.size,det fs[p]! =Phi.one) {p d q td : Nat}
    (hs : step (fullG fs) p d=some (q,td)) :
    step (fullG fs) q ((td+2)%4)=some (p,(d+2)%4) := by
  rw [full_step] at hs ⊢
  exact atlas_reciprocal_exact hn hg ho hs

end HyperbolicBugma.HaloTransport

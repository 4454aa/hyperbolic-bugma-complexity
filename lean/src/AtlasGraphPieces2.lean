import AtlasDotStep
namespace HyperbolicBugma.HaloTransport
open HyperbolicBugma.Game HyperbolicBugma.Physical HyperbolicBugma.LocalGeometry
open HyperbolicBugma.RoomTransport HyperbolicBugma.RoomSweep HyperbolicBugma.GlobalGeometry
open HyperbolicBugma.Periodic HyperbolicBugma.EmptyFastBridge HyperbolicBugma.CanonicalFrame
open HyperbolicBugma.GlobalTransport
open HyperbolicBugma.GramInverse HyperbolicBugma.FrameUniqueness HyperbolicBugma.FramePorts
open HyperbolicBugma.RayPaths HyperbolicBugma.StraightFrames

set_option maxHeartbeats 2000000
set_option maxRecDepth 3000

theorem atlas_no_loop {fs : Array Frame}
    (hg : ∀ p<fs.size,gramValid fs[p]! =true) {p d q td : Nat}
    (hs : step (atlasG fs) p d=some (q,td)) : p≠q := by
    intro hEq
    subst q
    have h1:=atlas_step_geom_dot hg hs
    have h2 : dot fs[p]!.c0 fs[p]!.c0=Phi.one := (of_decide_eq_true (hg _ (atlas_step_semantics hs).1)).1
    exact dot_not_self (h1.symm.trans h2)

theorem atlas_inject_ports {fs : Array Frame}
    (hg : ∀ p<fs.size,gramValid fs[p]! =true) {p d e q td te : Nat}
    (hd : d<4) (he : e<4)
    (hs : step (atlasG fs) p d=some (q,td))
    (ht : step (atlasG fs) p e=some (q,te)) : d=e := by
    obtain ⟨hp,_,_,_,_,hc⟩:=atlas_step_semantics hs
    obtain ⟨_,_,_,_,_,hc'⟩:=atlas_step_semantics ht
    exact congrArg Fin.val (neighbor_injective fs[p]! (hg _ hp) ⟨d,hd⟩ ⟨e,he⟩ (hc.symm.trans hc'))

theorem atlas_triangle_free {fs : Array Frame}
    (hn : (fs.toList.map Frame.c0).Nodup)
    (hg : ∀ p<fs.size,gramValid fs[p]! =true) {p d q td e a ah b bh : Nat}
    (hqa : q≠a) (hq : step (atlasG fs) p d=some (q,td))
    (ha : step (atlasG fs) p e=some (a,ah))
    (hb : step (atlasG fs) q b=some (a,bh)) : False := by
    obtain ⟨hp,hd,hqB,_,_,hc⟩:=atlas_step_semantics hq
    obtain ⟨_,he,haB,_,_,hc'⟩:=atlas_step_semantics ha
    have hde : (⟨d,hd⟩ : Fin 4)≠⟨e,he⟩ := by
      intro hx
      apply hqa
      apply array_center_inj hn hqB haB
      rw [hc,hc']
      have hde':d=e:=congrArg Fin.val hx
      rw [hde']
    have h2:=atlas_step_geom_dot hg hb
    rw [hc,hc'] at h2
    change dot (shift fs[p]! (moveVec d unitK)) (shift fs[p]! (moveVec e unitK))=onestepDot at h2
    rw [dot_shift _ _ _ (hg _ hp)] at h2
    exact two_port_dot_table ⟨d,hd⟩ ⟨e,he⟩ hde h2

end HyperbolicBugma.HaloTransport

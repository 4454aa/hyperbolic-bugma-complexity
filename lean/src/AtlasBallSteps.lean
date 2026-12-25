import AtlasStepSimple
import BallFootprint
namespace HyperbolicBugma.HaloTransport
open HyperbolicBugma.Game HyperbolicBugma.Physical HyperbolicBugma.LocalGeometry
open HyperbolicBugma.RoomTransport HyperbolicBugma.RoomSweep HyperbolicBugma.GlobalGeometry
open HyperbolicBugma.Periodic HyperbolicBugma.EmptyFastBridge HyperbolicBugma.CanonicalFrame
open HyperbolicBugma.GramInverse HyperbolicBugma.FrameUniqueness HyperbolicBugma.FramePorts
open HyperbolicBugma.RayPaths HyperbolicBugma.StraightFrames HyperbolicBugma.NearTransport
open HyperbolicBugma.GlobalTransport

theorem neighbor_of_chart {fs : Array Frame}
    (hg : ∀ p<fs.size,gramValid fs[p]! = true)
    (ho : ∀ p<fs.size,det fs[p]! = Phi.one)
    {F H : Frame} (hf : gramValid F=true) (hfd : det F=Phi.one)
    (hh : gramValid H=true) (hhd : det H=Phi.one)
    {p d q td : Nat} (hc : fs[p]!.c0=shift F H.c0)
    (hs : step (atlasG fs) p d=some (q,td)) :
    ∃ a : Fin 4,fs[q]!.c0=shift F (nextFrame H a.val).c0 := by
  obtain ⟨hp,hd,_,_,_,hc'⟩:=atlas_step_semantics hs
  have hG:=HyperbolicBugma.BaseAlgebra.compose_gram F H hf hh
  have hD : det (compose F H)=Phi.one := by rw [det_mul,hfd,hhd];decide
  obtain ⟨j,hj⟩:=same_center_rotation (compose F H) fs[p]! hG (hg _ hp) hc.symm hD (ho _ hp)
  let a:=shiftPort ⟨d,hd⟩ j
  refine ⟨a,?_⟩
  rw [hc',hj]
  change (nextFrame (compose (compose F H) (rotationFrame j)) (⟨d,hd⟩ : Fin 4).val).c0=_
  rw [neighboring_ports_rotate,nextFrame_shift]
  rfl

/-- Three consecutive actual steps, regardless of the per-cell atlas
gauge, always lie in the original 45-cell local physical chart. -/
theorem atlas_three_in_ball {fs : Array Frame}
    (hg : ∀ p<fs.size,gramValid fs[p]! = true)
    (ho : ∀ p<fs.size,det fs[p]! = Phi.one)
    {F : Frame} (hf : gramValid F=true) (hfd : det F=Phi.one)
    {p d q td e r te b s tb : Nat} (hp : fs[p]!.c0=F.c0)
    (hs1 : step (atlasG fs) p d=some (q,td))
    (hs2 : step (atlasG fs) q e=some (r,te))
    (hs3 : step (atlasG fs) r b=some (s,tb)) :
    ∃ H∈ball3,fs[s]!.c0=shift F H.c0 := by
  have hc : fs[p]!.c0=shift F origin.c0 := hp.trans (congrArg Frame.c0 (compose_unit_right F)).symm
  obtain ⟨a,ha⟩:=neighbor_of_chart hg ho hf hfd (H:=origin) (by decide) (by decide) hc hs1
  have h1 : gramValid (nextFrame origin a.val)=true := nextFrame_gram _ a (by decide)
  have h1d : det (nextFrame origin a.val)=Phi.one := nextFrame_det _ a (by decide)
  obtain ⟨c,hc'⟩:=neighbor_of_chart hg ho hf hfd h1 h1d ha hs2
  have h2 : gramValid (nextFrame (nextFrame origin a.val) c.val)=true := nextFrame_gram _ c h1
  have h2d : det (nextFrame (nextFrame origin a.val) c.val)=Phi.one := nextFrame_det _ c h1d
  obtain ⟨v,hv⟩:=neighbor_of_chart hg ho hf hfd h2 h2d hc' hs3
  obtain ⟨K,hK,he⟩:=List.mem_map.mp (path_three_ball a.isLt c.isLt v.isLt)
  exact ⟨K,hK,hv.trans (congrArg (shift F) he.symm)⟩

theorem atlas_two_in_ball {fs : Array Frame}
    (hg : ∀ p<fs.size,gramValid fs[p]! = true)
    (ho : ∀ p<fs.size,det fs[p]! = Phi.one)
    {F : Frame} (hf : gramValid F=true) (hfd : det F=Phi.one)
    {p d q td e r te : Nat} (hp : fs[p]!.c0=F.c0)
    (hs1 : step (atlasG fs) p d=some (q,td))
    (hs2 : step (atlasG fs) q e=some (r,te)) :
    ∃ H∈ball3,fs[r]!.c0=shift F H.c0 := by
  have hc : fs[p]!.c0=shift F origin.c0 := hp.trans (congrArg Frame.c0 (compose_unit_right F)).symm
  obtain ⟨a,ha⟩:=neighbor_of_chart hg ho hf hfd (H:=origin) (by decide) (by decide) hc hs1
  obtain ⟨c,hc'⟩:=neighbor_of_chart hg ho hf hfd
    (nextFrame_gram _ a (by decide)) (nextFrame_det _ a (by decide)) ha hs2
  obtain ⟨K,hK,he⟩:=List.mem_map.mp (path_two_ball a.isLt c.isLt)
  exact ⟨K,hK,hc'.trans (congrArg (shift F) he.symm)⟩

theorem atlas_one_in_ball {fs : Array Frame}
    (hg : ∀ p<fs.size,gramValid fs[p]! = true)
    (ho : ∀ p<fs.size,det fs[p]! = Phi.one)
    {F : Frame} (hf : gramValid F=true) (hfd : det F=Phi.one)
    {p d q td : Nat} (hp : fs[p]!.c0=F.c0)
    (hs1 : step (atlasG fs) p d=some (q,td)) :
    ∃ H∈ball3,fs[q]!.c0=shift F H.c0 := by
  have hc : fs[p]!.c0=shift F origin.c0 := hp.trans (congrArg Frame.c0 (compose_unit_right F)).symm
  obtain ⟨a,ha⟩:=neighbor_of_chart hg ho hf hfd (H:=origin) (by decide) (by decide) hc hs1
  obtain ⟨K,hK,he⟩:=List.mem_map.mp (path_one_ball a.isLt)
  exact ⟨K,hK,ha.trans (congrArg (shift F) he.symm)⟩

end HyperbolicBugma.HaloTransport

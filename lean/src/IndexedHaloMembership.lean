import ActualIndexedWideRoute
namespace HyperbolicBugma.IndexedHaloMembership
open HyperbolicBugma.Game HyperbolicBugma.Physical HyperbolicBugma.RoomTransport HyperbolicBugma.RoomSweep
open HyperbolicBugma.FullAtlasFootprint HyperbolicBugma.ActualRouteFrames HyperbolicBugma.FrameUniqueness
open HyperbolicBugma.PackedWideAt HyperbolicBugma.HaloFrameAtlas HyperbolicBugma.Periodic
open HyperbolicBugma.ActualPackedAtlas HyperbolicBugma.FermiMacroFrames

theorem in_ball_halo {fs:Array Frame} {F:Frame} {p j:Nat}
    (hF:frameValid F) (hp:frameValid fs[p]!) (hc:fs[p]!.c0=F.c0)
    (H:InBall fs p j):fs[j]!.c0∈(haloFrames F).map Frame.c0:=by
  obtain ⟨_,K,hK,he⟩:=H
  obtain ⟨r,hr⟩:=same_center_rotation F fs[p]! hF.1 hp.1 hc.symm hF.2.1 hp.2.1
  obtain ⟨D,hD,hDe⟩:=ball_rotate r hK
  refine List.mem_map.mpr ⟨compose F D,List.mem_map.mpr ⟨D,hD,rfl⟩,?_⟩
  rw [he,hr]
  change shift F D.c0=shift (compose F (rotationFrame r)) K.c0
  rw [←shift_compose,hDe]

theorem widened_ball_member {fs:Array Frame} {vs:List Vec} {v:Vec} {T:Frame}
    (hv:v∈vs) (hV:HyperbolicBugma.LorentzCone.Future v ∧ dot v v=Phi.one)
    (hT:frameValid T) {p j:Nat} (hp:frameValid fs[p]!)
    (hc:fs[p]!.c0=shift T v) (H:InBall fs p j):
    ∃ D∈(widen vs).map (compose T),D.c0=fs[j]!.c0:=by
  have hV':=center_frame_spec hV
  let F:=compose T (centerFrame v)
  have hf:frameValid F:=compose_valid hT hV'.1
  have he:fs[p]!.c0=F.c0:=by change fs[p]!.c0=shift T (centerFrame v).c0; rw [hV'.2];exact hc
  obtain ⟨D,hD,hDe⟩:=List.mem_map.mp (in_ball_halo hf hp he H)
  exact ⟨D,installed_widen_ball hv T hD,hDe⟩

end HyperbolicBugma.IndexedHaloMembership

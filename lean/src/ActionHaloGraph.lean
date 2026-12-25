import ActionFootprintCore
import ActionHaloCore
import HaloGraph
namespace HyperbolicBugma.HaloTransport
open HyperbolicBugma.Game HyperbolicBugma.RoomTransport HyperbolicBugma.RoomSweep
open HyperbolicBugma.CarrierProjection HyperbolicBugma.RemoteSettlement HyperbolicBugma.CarrierActions

theorem action_halo_graph {R : Nat→Prop} {g : Geometry} (L : StepLaws g) {p h a ah d : Nat}
    (hh : h<4) (ha : step g p h=some (a,ah)) (hd : d<4)
    (hs : ∀ j∈actionFootprint g p h d,R j) : ActionHalo R g p h a ah d := by
  have hP : R p := hs p (by simp [actionFootprint])
  have hA : R a := hs a (by simp [actionFootprint,ha])
  refine ⟨L.positive,hP,hA,L.noLoop _ _ _ _ ha,?_,?_⟩
  · intro hd0 b bh hb
    subst d
    have hmB : b∈actionFootprint g p h 0 := by simp [actionFootprint,stepFootprint,ha,hb]
    refine ⟨hs _ hmB,straight_noBack L ha hb,Ne.symm (L.noLoop _ _ _ _ hb),L.headings _ _ _ _ hb,?_⟩
    intro j jh hj
    exact ⟨hs _ (by simp [actionFootprint,stepFootprint,ha,hb,hj]),straight_noBack L hb hj,Ne.symm (L.noLoop _ _ _ _ hj)⟩
  · intro hd0 q td hq
    have hmQ : q∈actionFootprint g p h d := by simp [actionFootprint,movedFootprint,hd0,hq]
    have hqa : q≠a := by
      intro he;subst q
      have hh':=L.injectPorts p ((h+d)%4) h a td ah (by omega) hh hq ha
      omega
    refine ⟨hs _ hmQ,Ne.symm (L.noLoop _ _ _ _ hq),hqa,?_,?_,?_⟩
    · intro b bh hb
      have hbM : b∈actionFootprint g p h d := by simp [actionFootprint,movedFootprint,hd0,hq,hb]
      have hba : b≠a := by intro hh';subst b;exact L.triangleFree p ((h+d)%4) q td h a ah ((td+4-d)%4) bh hqa hq ha hb
      refine ⟨hs _ hbM,Ne.symm (L.noLoop _ _ _ _ hb),hba,?_⟩
      intro j jh hj
      exact ⟨hs _ (by simp [actionFootprint,movedFootprint,hd0,hq,hb,hj]),
        straight_noBack L hb hj,Ne.symm (L.noLoop _ _ _ _ hj)⟩
    · intro _
      obtain ⟨x,hx⟩:=L.reciprocal _ _ _ _ ha
      exact ⟨p,x,hx⟩
    · intro hd2
      refine ⟨L.swept p ((h+d)%4) h,?_⟩
      intro ev hev j hj
      apply hs
      have hodd : d%2=1 := by omega
      simp only [actionFootprint,hd0,if_false,List.mem_cons,List.mem_append,movedFootprint,hq,
        Option.toList_some,List.flatMap_cons,List.flatMap_nil,List.append_nil,hodd,if_true]
      exact Or.inr (Or.inr (List.mem_filterMap.mpr ⟨ev,hev,hj⟩))
end HyperbolicBugma.HaloTransport

import FullAtlasGeometry
import AtlasBallSteps
import ProtectedLookup
import BoardTransport

namespace HyperbolicBugma.FullAtlasFootprint
open HyperbolicBugma.Game HyperbolicBugma.LocalGeometry HyperbolicBugma.Physical
open HyperbolicBugma.GlobalGeometry HyperbolicBugma.HaloTransport HyperbolicBugma.RoomTransport
open HyperbolicBugma.RoomSweep HyperbolicBugma.NearTransport HyperbolicBugma.EmptyFastBridge
open HyperbolicBugma.BaseAlgebra HyperbolicBugma.GramInverse HyperbolicBugma.BoardTransport
open HyperbolicBugma.FullAtlasGeometry HyperbolicBugma.Periodic
set_option maxHeartbeats 1000000
set_option maxRecDepth 3000

def InBall (fs : Array Frame) (p j : Nat) : Prop :=
  j<fs.size ∧ ∃ H∈ball3,fs[j]!.c0=shift fs[p]! H.c0

theorem full_one_ball {fs : Array Frame}
    (hg : ∀ p<fs.size,gramValid fs[p]! = true)
    (ho : ∀ p<fs.size,det fs[p]! = Phi.one)
    {p d q td : Nat} (hp:p<fs.size)
    (hs:step (fullG fs) p d=some (q,td)) : InBall fs p q := by
  refine ⟨(full_step_semantics hs).2.2.1,?_⟩
  exact atlas_one_in_ball hg ho (hg _ hp) (ho _ hp) rfl ((full_step fs p d).symm.trans hs)

theorem full_two_ball {fs : Array Frame}
    (hg : ∀ p<fs.size,gramValid fs[p]! = true)
    (ho : ∀ p<fs.size,det fs[p]! = Phi.one)
    {p d q td e r te : Nat} (hp:p<fs.size)
    (hs:step (fullG fs) p d=some (q,td)) (ht:step (fullG fs) q e=some (r,te)) :
    InBall fs p r := by
  refine ⟨(full_step_semantics ht).2.2.1,?_⟩
  exact atlas_two_in_ball hg ho (hg _ hp) (ho _ hp) rfl
    ((full_step fs p d).symm.trans hs) ((full_step fs q e).symm.trans ht)

theorem full_three_ball {fs : Array Frame}
    (hg : ∀ p<fs.size,gramValid fs[p]! = true)
    (ho : ∀ p<fs.size,det fs[p]! = Phi.one)
    {p d q td e r te b s tb : Nat} (hp:p<fs.size)
    (hs:step (fullG fs) p d=some (q,td)) (ht:step (fullG fs) q e=some (r,te))
    (hu:step (fullG fs) r b=some (s,tb)) : InBall fs p s := by
  refine ⟨(full_step_semantics hu).2.2.1,?_⟩
  exact atlas_three_in_ball hg ho (hg _ hp) (ho _ hp) rfl
    ((full_step fs p d).symm.trans hs) ((full_step fs q e).symm.trans ht)
    ((full_step fs r b).symm.trans hu)

theorem full_contact_ball {fs : Array Frame} {p d h j : Nat} (hp:p<fs.size)
    (hd:d<4) (hh:h<4) {ev:Event} (he:ev∈eventsAt (fullG fs).rows p d h) (hj:ev.cell=some j) :
    InBall fs p j := by
  have hm : some j∈(eventsAt (fullG fs).rows p d h).map Event.cell:=
    List.mem_map.mpr ⟨ev,he,hj⟩
  rw [events_cells] at hm
  obtain ⟨e,he',hec⟩:=List.mem_map.mp hm
  change centerIndex (fromFrames fs).rows (baseTransform (fromFrames fs).rows[p]! d h e.center)=some j at hec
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

theorem full_center_ball {fs : Array Frame} {p : Nat} (hp:p<fs.size) : InBall fs p p := by
  obtain ⟨H,hm,hc⟩:=List.mem_map.mp center_ball
  exact ⟨hp,H,hm,by rw [hc];exact (congrArg Frame.c0 (compose_unit_right fs[p]!)).symm⟩

theorem full_chain_ball {fs : Array Frame}
    (hg : ∀ p<fs.size,gramValid fs[p]! = true)
    (ho : ∀ p<fs.size,det fs[p]! = Phi.one)
    {p d q td nh j : Nat} (hp:p<fs.size)
    (hs:step (fullG fs) p d=some (q,td))
    (hj:j∈[q]++((step (fullG fs) q nh).toList.flatMap
      (fun (b,bh)=>[b]++((step (fullG fs) b bh).toList.map Prod.fst)))) : InBall fs p j := by
  simp only [List.mem_append,List.mem_singleton] at hj
  rcases hj with rfl|hj
  · exact full_one_ball hg ho hp hs
  · obtain ⟨⟨b,bh⟩,ht,hM⟩:=List.mem_flatMap.mp hj
    have ht':step (fullG fs) q nh=some (b,bh):=by simpa using ht
    simp only [List.mem_append,List.mem_singleton] at hM
    rcases hM with rfl|hM
    · exact full_two_ball hg ho hp hs ht'
    · obtain ⟨⟨r,rh⟩,hu,he⟩:=List.mem_map.mp hM
      have hu':step (fullG fs) b bh=some (r,rh):=by simpa using hu
      simp only [Prod.fst] at he
      subst j
      exact full_three_ball hg ho hp hs ht' hu'

/-- Every single cell consumed by *any* of the four original empty
carrier actions is within the true radius-three relative physical
ball, including all nonadjacent sweep contacts. -/
theorem full_footprint_ball {fs : Array Frame}
    (hg : ∀ p<fs.size,gramValid fs[p]! = true)
    (ho : ∀ p<fs.size,det fs[p]! = Phi.one)
    {p h j : Nat} (hp:p<fs.size) (hh:h<4)
    (hj:j∈footprint (fullG fs) p h) : InBall fs p j := by
  simp only [footprint,List.mem_cons,List.mem_append] at hj
  rcases hj with (rfl|hf)|hm
  · exact full_center_ball hp
  · unfold stepFootprint at hf
    obtain ⟨⟨q,td⟩,hs,hM⟩:=List.mem_flatMap.mp hf
    have hs':step (fullG fs) p h=some (q,td):=by simpa using hs
    exact full_chain_ball hg ho hp hs' hM
  · obtain ⟨d,hd,hM⟩:=List.mem_flatMap.mp hm
    unfold movedFootprint at hM
    dsimp only at hM
    cases hs:step (fullG fs) p ((h+d)%4) with
    | none=>simp [hs] at hM
    | some a=>
      rcases a with ⟨q,td⟩
      simp only [hs,Option.toList_some,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.mem_append] at hM
      rcases hM with (hr|hr)|hevents
      · have he:j=q:=by simpa using hr
        subst j
        exact full_one_ball hg ho hp hs
      · exact full_chain_ball hg ho hp hs (nh:=(td+4-d)%4) (List.mem_append.mpr (Or.inr hr))
      · by_cases hodd:d%2=1
        · simp only [hodd,if_true] at hevents
          obtain ⟨ev,he,hj⟩:=List.mem_filterMap.mp hevents
          exact full_contact_ball hp (by omega) hh he hj
        · simp [hodd] at hevents

theorem halo_weaken {R S : Nat→Prop} {g : Geometry} {p h a ah : Nat}
    (H:HaloGeometry R g p h a ah) (hf:∀ j,R j→S j) :
    HaloGeometry S g p h a ah := by
  refine ⟨H.positive,hf _ H.heroMem,hf _ H.heartMem,H.distinct,H.heading,H.heartHeading,H.ahead,?_,?_⟩
  · intro b bh hb
    obtain ⟨hR,hP,hA,hH,hrest⟩:=H.forward b bh hb
    exact ⟨hf _ hR,hP,hA,hH,fun j jh hj=>let K:=hrest j jh hj;⟨hf _ K.1,K.2⟩⟩
  · intro d hd hd0 q td hq
    obtain ⟨hR,hP,hA,hrest,hRev,hSide⟩:=H.other d hd hd0 q td hq
    refine ⟨hf _ hR,hP,hA,?_,hRev,?_⟩
    · intro b bh hb
      obtain ⟨hRb,hQ,hA',hstop⟩:=hrest b bh hb
      exact ⟨hf _ hRb,hQ,hA',fun j jh hj=>let K:=hstop j jh hj;⟨hf _ K.1,K.2⟩⟩
    · intro h2
      obtain ⟨he,hM⟩:=hSide h2
      exact ⟨he,fun ev hev j hj=>hf _ (hM ev hev j hj)⟩

/-- The exact local geometric obligation needed by the actual transport
theorem. Its only map-specific premise is that all actual cells whose
addresses lie in the original radius-three ball avoid the stock/goal. -/
theorem full_vacant_halo {fs : Array Frame}
    (hg : ∀ p<fs.size,gramValid fs[p]! = true)
    (ho : ∀ p<fs.size,det fs[p]! = Phi.one)
    (laws:StepLaws (fullG fs)) {stock : Nat→Option Entity} {e v p h a ah : Nat}
    (hp:p<fs.size) (hh:h<4) (ha:step (fullG fs) p h=some (a,ah))
    (clear:∀ j,InBall fs p j→Vacant (fullG fs) stock e v j) :
    HaloGeometry (Vacant (fullG fs) stock e v) (fullG fs) p h a ah :=
  halo_weaken (halo_from_graph laws hh ha) (fun _ hj=>clear _ (full_footprint_ball hg ho hp hh hj))

end HyperbolicBugma.FullAtlasFootprint

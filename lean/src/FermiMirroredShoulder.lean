import FermiShoulderAttach
import FermiNearestRelocation
import ActualArmTransport

namespace HyperbolicBugma.FermiMirroredShoulder
set_option maxRecDepth 10000
set_option maxHeartbeats 1500000
open HyperbolicBugma.Physical HyperbolicBugma.Periodic HyperbolicBugma.AddressCoefficients
open HyperbolicBugma.DistanceCoefficient HyperbolicBugma.ExactVoronoi HyperbolicBugma.QuadraticOrder
open HyperbolicBugma.FermiFieldOrder HyperbolicBugma.FermiStrip HyperbolicBugma.LorentzCone
open HyperbolicBugma.FermiTemplateWindow HyperbolicBugma.FermiNearestRoute HyperbolicBugma.FermiAxisNearest
open HyperbolicBugma.RoomTransport HyperbolicBugma.ActualCenterRoute HyperbolicBugma.MetricDiscretization
open HyperbolicBugma.FermiDirectAttach HyperbolicBugma.ActualRouteFrames HyperbolicBugma.ActualRoomSeparation
open HyperbolicBugma.FrameUniqueness HyperbolicBugma.GramInverse HyperbolicBugma.BoundedCenterSearch HyperbolicBugma.FermiEdges
open HyperbolicBugma.FermiAnyChartAttach HyperbolicBugma.FermiNearestRelocation
open HyperbolicBugma.FermiShoulder HyperbolicBugma.FermiShoulderAttach HyperbolicBugma.FermiIncident

def mirror (rev : Bool) (u : Vec) : Vec := if rev then ⟨u.k,pneg u.x,u.y⟩ else u

theorem mirror_k (rev : Bool) (u : Vec) : (mirror rev u).k=u.k := by cases rev <;> rfl

theorem mirror_y (rev : Bool) (u : Vec) : (mirror rev u).y=u.y := by cases rev <;> rfl

theorem mirror_x_axis (rev : Bool) {u : Vec} (h : u.x=Phi.zero) : (mirror rev u).x=Phi.zero := by
  cases rev
  · exact h
  · change pneg u.x=Phi.zero
    rw [h]
    rfl

theorem neg_neg_phi (a : Phi) : pneg (pneg a)=a := by
  unfold pneg
  apply phi_ext <;> simp [Phi.zero,Phi.sub]

theorem mirror_twice (rev : Bool) (u : Vec) : mirror rev (mirror rev u)=u := by
  cases rev
  · rfl
  · unfold mirror
    apply vec_ext
    · rfl
    · exact neg_neg_phi _
    · rfl

theorem mirror_dot (rev : Bool) (u v : Vec) : dot (mirror rev u) (mirror rev v)=dot u v := by
  cases rev
  · rfl
  · unfold mirror dot pneg
    apply phi_ext <;> simp [Phi.zero,Phi.mul,Phi.sub,Phi.add,phi,
      Int.mul_neg,Int.neg_mul,Int.neg_neg,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]

theorem mirror_future (rev : Bool) {u : Vec} (hu : Future u) : Future (mirror rev u) := by
  exact ⟨by rw [mirror_k]; exact hu.1,by rw [mirror_dot]; exact hu.2⟩

theorem mirror_edge (rev : Bool) {u v : Vec} (he : originalEdge u v) :
    originalEdge (mirror rev u) (mirror rev v) := by
  obtain ⟨hn,hp,hvn,hvp,hd⟩:=originalEdge_data he
  apply dot_originalEdge
  · rwa [mirror_dot]
  · rwa [mirror_k]
  · rwa [mirror_dot]
  · rwa [mirror_k]
  · rwa [mirror_dot]

def chartMap (F : Frame) (rev : Bool) (u : Vec) : Vec := shift F (mirror rev u)
def chartInv (F : Frame) (rev : Bool) (u : Vec) : Vec := mirror rev (RoomSweep.inverseShift F u)

theorem chart_map_dot (F : Frame) (hF : frameValid F) (rev : Bool) (u v : Vec) :
    dot (chartMap F rev u) (chartMap F rev v)=dot u v := by
  unfold chartMap
  rw [dot_shift F _ _ hF.1,mirror_dot]

theorem chart_map_future (F : Frame) (hF : frameValid F) (rev : Bool) {u : Vec} (hu : Future u) :
    Future (chartMap F rev u) := shift_future F hF (mirror_future rev hu)

theorem chart_inv_dot (F : Frame) (hF : frameValid F) (rev : Bool) (u v : Vec) :
    dot (chartInv F rev u) (chartInv F rev v)=dot u v := by
  unfold chartInv
  rw [mirror_dot,inverse_preserves_dot F hF.1]

theorem chart_inv_future (F : Frame) (hF : frameValid F) (rev : Bool) {u : Vec} (hu : Future u) :
    Future (chartInv F rev u) := mirror_future rev (local_future F hF hu)

theorem chart_map_inverse (F : Frame) (hF : frameValid F) (rev : Bool) (u : Vec) :
    chartMap F rev (chartInv F rev u)=u := by
  unfold chartMap chartInv
  rw [mirror_twice,inverseShift_right F u hF.1]

theorem chart_map_close (F : Frame) (hF : frameValid F) (rev : Bool) {u v : Vec} {C : Int} :
    closeSq C (chartMap F rev u) (chartMap F rev v) ↔ closeSq C u v := by
  unfold closeSq
  rw [chart_map_dot F hF,chart_map_dot F hF,chart_map_dot F hF]

theorem chart_inv_close (F : Frame) (hF : frameValid F) (rev : Bool) {u v : Vec} {C : Int} :
    closeSq C (chartInv F rev u) (chartInv F rev v) ↔ closeSq C u v := by
  unfold closeSq
  rw [chart_inv_dot F hF,chart_inv_dot F hF,chart_inv_dot F hF]

theorem chart_map_edge (F : Frame) (hF : frameValid F) (rev : Bool) {u v : Vec} (he : originalEdge u v) :
    originalEdge (chartMap F rev u) (chartMap F rev v) :=
  FermiAnyChartAttach.shift_edge F hF (mirror_edge rev he)

/-- Relocate from the shared global nearest center to any rotated or
    reflected chart's selected center. Actual reflection is an exact
    lattice isometry, not a visual change of coordinates. -/
theorem chart_nearest_join (F : Frame) (hF : frameValid F) (rev : Bool)
    (u : Vec) (hu : Future u) (hn : NN ((dot u u).sub Phi.one)) :
    ∃ xs,Route originalEdge (nearest u) (chartMap F rev (nearest (chartInv F rev u))) xs ∧
      xs.length≤(2*bound 8+1)^6+1 ∧
      ∀ w∈xs,dot w w=Phi.one ∧ Future w ∧ closeSq 32 w u := by
  let a:=chartInv F rev u
  have ha := chart_inv_future F hF rev hu
  have hna : NN ((dot a a).sub Phi.one) := by unfold a; rwa [chart_inv_dot F hF]
  have hs:=nearest_spec ha.1 hna
  let b:=nearest a
  have hb : Future b:=center_future hs.2.1 hs.1
  let v:=chartMap F rev b
  have hv:=chart_map_future F hF rev hb
  have hvn : dot v v=Phi.one := by unfold v; rw [chart_map_dot F hF]; exact hs.2.1
  have hnear : closeSq 2 u v := by
    have h: closeSq 2 (chartMap F rev a) (chartMap F rev b):=(chart_map_close F hF rev (C:=2) (u:=a) (v:=b)).mpr hs.2.2
    unfold a at h
    rwa [chart_map_inverse F hF rev u] at h
  have hg:=nearest_spec hu.1 hn
  have hgF:=center_future hg.2.1 hg.1
  have hc : closeSq 8 (nearest u) v:=close_triangle (K:=2) (L:=2) hgF hu hv (close_symm hg.2.2) hnear
  obtain ⟨xs,hxs,hlen,hmem⟩:=bounded_center_join (M:=8) (u:=nearest u) (v:=v) (by decide) hgF hv hg.2.1 hvn hc
  refine ⟨xs,hxs,hlen,?_⟩
  intro w hw
  obtain ⟨hwn,hwF,hwc⟩:=hmem w hw
  exact ⟨hwn,hwF,close_triangle (K:=8) (L:=2) hwF hv hu hwc (close_symm hnear)⟩

/-- A geometric exit sample on either side of a local vertical geodesic
    attaches to the corresponding positive or negative horizontal ray.
    This generic theorem covers both ends of each elevated strip edge. -/
theorem either_shoulder (F : Frame) (hF : frameValid F) (rev : Bool)
    (u : Vec) (hu : Future u) (hn : NN ((dot u u).sub Phi.one))
    (hx : (chartInv F rev u).x.positive=true)
    (hy : (pneg (chartInv F rev u).y).positive=true)
    {L B : Int} (hL : 0≤L) (hmargin : 4096*L≤B)
    (htrans : Lt ((Z (B*B)).mul (dot (chartInv F rev u) (chartInv F rev u)))
      (phi.mul (sq (chartInv F rev u).x))) :
    ∃ k xs,Route originalEdge (nearest u) (chartMap F rev (eastCenter k)) xs ∧
       ∀ w∈xs,dot w w=Phi.one ∧ Future w ∧
         ∀ v : Vec,Future v→(RoomSweep.inverseShift F v).x=Phi.zero→¬closeSq L w v := by
  let a:=chartInv F rev u
  have ha := chart_inv_future F hF rev hu
  have hna : NN ((dot a a).sub Phi.one) := by unfold a; rwa [chart_inv_dot F hF]
  obtain ⟨b,hb,hmesh,m,k,hm,hmB,hbefore,ys,hys,hylen,hym⟩:=shoulder_to_east a ha hna hx hy
  obtain ⟨zs,hzs,hzlen,hzm⟩:=chart_nearest_join F hF rev u hu hn
  have hys' := route_map hys (chartMap F rev) (fun _ _ _ _ he=>chart_map_edge F hF rev he)
  obtain ⟨hxy,hlen,hxm⟩:=HyperbolicBugma.AnnulusStageList.splice_route hzs hys'
  refine ⟨k,HyperbolicBugma.AnnulusStageList.splice zs (ys.map (chartMap F rev)),hxy,?_⟩
  intro w hw
  rcases hxm w hw with hz|hy'
  · obtain ⟨hwn,hwF,hwp⟩:=hzm w hz
    refine ⟨hwn,hwF,?_⟩
    intro v hv hvert hclosewv
    let v':=chartInv F rev v
    have hv' := chart_inv_future F hF rev hv
    have hver' : v'.x=Phi.zero:=mirror_x_axis rev hvert
    have hAv : farSq B a v' := transverse_far ha hv' hver' htrans
    let w':=chartInv F rev w
    have hw' := chart_inv_future F hF rev hwF
    have hwa : closeSq 32 w' a := (chart_inv_close F hF rev (C:=32) (u:=w) (v:=u)).mpr hwp
    have hwv : closeSq L w' v' := (chart_inv_close F hF rev (C:=L) (u:=w) (v:=v)).mpr hclosewv
    have hclose' := close_triangle (K:=32) (L:=L) ha hw' hv' (close_symm hwa) hwv
    have hclose'' : closeSq B a v' := close_mono ha hv' (by omega) (by omega) hclose'
    exact not_close_far hAv hclose''
  · obtain ⟨w',hw',rfl⟩:=List.mem_map.mp hy'
    obtain ⟨hwn,hwF,t,ht,hwc⟩:=hym w' hw'
    have hnorm : dot (chartMap F rev w') (chartMap F rev w')=Phi.one := by rwa [chart_map_dot F hF]
    refine ⟨hnorm,chart_map_future F hF rev hwF,?_⟩
    intro v hv hvert hclose'
    let v':=chartInv F rev v
    have hv' := chart_inv_future F hF rev hv
    have hver' : v'.x=Phi.zero:=mirror_x_axis rev hvert
    have hvEq : chartMap F rev v'=v := chart_map_inverse F hF rev v
    have hclose'' := hclose'
    rw [←hvEq] at hclose''
    have hc := shoulder_clear ha hx (Or.inr hy) hb hmesh hm hmB hbefore hL hmargin htrans hwF hv' hver' ht hwc
    exact hc ((chart_map_close F hF rev (C:=L)).mp hclose'')

end HyperbolicBugma.FermiMirroredShoulder

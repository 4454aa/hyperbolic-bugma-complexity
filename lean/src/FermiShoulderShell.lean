import FermiShoulderRadius
namespace HyperbolicBugma.FermiShoulderShell
set_option maxRecDepth 10000
set_option maxHeartbeats 1500000
open HyperbolicBugma.Physical HyperbolicBugma.Periodic HyperbolicBugma.AddressCoefficients
open HyperbolicBugma.DistanceCoefficient HyperbolicBugma.ExactVoronoi HyperbolicBugma.QuadraticOrder
open HyperbolicBugma.FermiFieldOrder HyperbolicBugma.FermiStrip HyperbolicBugma.LorentzCone
open HyperbolicBugma.FermiTemplateWindow HyperbolicBugma.FermiNearestRoute HyperbolicBugma.FermiAxisNearest
open HyperbolicBugma.FermiShoulder HyperbolicBugma.FermiShoulderMesh HyperbolicBugma.FermiShoulderAttach
open HyperbolicBugma.RoomTransport HyperbolicBugma.ActualCenterRoute HyperbolicBugma.MetricDiscretization
open HyperbolicBugma.FermiMirroredShoulder HyperbolicBugma.FermiNearestRelocation HyperbolicBugma.FermiShoulderRadius
open HyperbolicBugma.FiniteRouteList HyperbolicBugma.FrameUniqueness HyperbolicBugma.GramInverse
open HyperbolicBugma.ActualRoomSeparation HyperbolicBugma.ActualRouteFrames HyperbolicBugma.FermiAnyChartAttach
open HyperbolicBugma.FermiIncident

theorem chart_origin_map (F : Frame) (rev : Bool) : chartMap F rev unitK=F.c0 := by
  cases rev <;> change shift F unitK=F.c0 <;> exact shift_unit_center F

theorem chart_origin_close (F : Frame) (hF : frameValid F) (rev : Bool) (u : Vec) (K : Int) :
    closeSq K F.c0 u ↔ closeSq K unitK (chartInv F rev u) := by
  have h:=chart_map_close F hF rev (C:=K) (u:=unitK) (v:=chartInv F rev u)
  rw [chart_origin_map,chart_map_inverse F hF] at h
  exact h

theorem chart_origin_far (F : Frame) (hF : frameValid F) (rev : Bool) (u : Vec) (K : Int) :
    farSq K F.c0 u ↔ farSq K unitK (chartInv F rev u) := by
  have h : farSq K (chartMap F rev unitK) (chartMap F rev (chartInv F rev u)) ↔
      farSq K unitK (chartInv F rev u) := by
    unfold farSq
    rw [chart_map_dot F hF,chart_map_dot F hF,chart_map_dot F hF]
  rw [chart_origin_map,chart_map_inverse F hF] at h
  exact h

theorem either_shoulder_shell (F : Frame) (hF : frameValid F) (rev : Bool)
    (u : Vec) (hu : Future u) (hn : NN ((dot u u).sub Phi.one))
    (hx : (chartInv F rev u).x.positive=true)
    (hy : (pneg (chartInv F rev u).y).positive=true)
    {L B : Int} (hL : 0≤L) (hmargin : 4096*L≤B)
    (htrans : Lt ((Z (B*B)).mul (dot (chartInv F rev u) (chartInv F rev u)))
      (phi.mul (sq (chartInv F rev u).x))) :
    ∃ k xs,Route originalEdge (nearest u) (chartMap F rev (eastCenter k)) xs ∧
       ∀ w∈xs,dot w w=Phi.one ∧ Future w ∧
         (∀ v : Vec,Future v→(RoomSweep.inverseShift F v).x=Phi.zero→¬closeSq L w v) ∧
         (∀ K : Int,0≤K→closeSq K F.c0 u→closeSq (1024*K) F.c0 w) ∧
         (∀ K : Int,0≤K→farSq (1024*K) F.c0 u→¬closeSq K F.c0 w) := by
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
    refine ⟨hwn,hwF,?_,?_,?_⟩
    · intro v hv hvert hclosewv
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
    · intro K hK hk
      have hc:=close_triangle (K:=K) (L:=32) (valid_center_future hF) hu hwF hk (close_symm hwp)
      exact close_mono (valid_center_future hF) hwF (by omega) (by omega) hc
    · intro K hK hfar hnear
      have hc:=close_triangle (K:=K) (L:=32) (valid_center_future hF) hwF hu hnear hwp
      exact not_close_far hfar (close_mono (valid_center_future hF) hu (by omega) (by omega) hc)
  · obtain ⟨w',hw',rfl⟩:=List.mem_map.mp hy'
    obtain ⟨hwn,hwF,t,ht,hwc⟩:=hym w' hw'
    have hnorm : dot (chartMap F rev w') (chartMap F rev w')=Phi.one := by rwa [chart_map_dot F hF]
    refine ⟨hnorm,chart_map_future F hF rev hwF,?_,?_,?_⟩
    · intro v hv hvert hclose'
      let v':=chartInv F rev v
      have hv' := chart_inv_future F hF rev hv
      have hver' : v'.x=Phi.zero:=mirror_x_axis rev hvert
      have hvEq : chartMap F rev v'=v := chart_map_inverse F hF rev v
      have hclose'' := hclose'
      rw [←hvEq] at hclose''
      have hc := shoulder_clear ha hx (Or.inr hy) hb hmesh hm hmB hbefore hL hmargin htrans hwF hv' hver' ht hwc
      exact hc ((chart_map_close F hF rev (C:=L)).mp hclose'')
    · intro K hK hk
      have hlocal : closeSq K unitK a := (chart_origin_close F hF rev u K).mp hk
      have hwLocal := (tube_shell hb ha ht hwF hwc).1 K hlocal
      have hg := (chart_map_close F hF rev (C:=1024*K) (u:=unitK) (v:=w')).mpr hwLocal
      rwa [chart_origin_map] at hg
    · intro K hK hfar hnear
      have hlocal : farSq (1024*K) unitK a := (chart_origin_far F hF rev u (1024*K)).mp hfar
      rw [←chart_origin_map F rev] at hnear
      exact (tube_shell hb ha ht hwF hwc).2 K hlocal ((chart_map_close F hF rev (C:=K)).mp hnear)

end HyperbolicBugma.FermiShoulderShell

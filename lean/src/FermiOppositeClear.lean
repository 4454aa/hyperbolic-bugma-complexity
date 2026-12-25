import FermiMiddleClear
import FermiEndpointShell

namespace HyperbolicBugma.FermiOppositeClear
set_option maxRecDepth 10000
set_option maxHeartbeats 1500000
open HyperbolicBugma.Physical HyperbolicBugma.Periodic HyperbolicBugma.AddressCoefficients
open HyperbolicBugma.DistanceCoefficient HyperbolicBugma.ExactVoronoi HyperbolicBugma.QuadraticOrder
open HyperbolicBugma.FermiFieldOrder HyperbolicBugma.FermiStrip HyperbolicBugma.LorentzCone
open HyperbolicBugma.FermiTemplateWindow HyperbolicBugma.FermiNearestRoute HyperbolicBugma.FermiAxisNearest
open HyperbolicBugma.FermiAdvance HyperbolicBugma.FermiBoost HyperbolicBugma.FermiVerticalRoute
open HyperbolicBugma.FermiHorizontalMetric HyperbolicBugma.FermiHorizontalPoint HyperbolicBugma.FermiHorizontalPointValid
open HyperbolicBugma.FermiHorizontalListSplit HyperbolicBugma.FermiHorizontalPointClose
open HyperbolicBugma.FermiHighRowCrossing HyperbolicBugma.FermiLocalCoordinates HyperbolicBugma.FermiLocalShoulder
open HyperbolicBugma.FermiRightEndpoint HyperbolicBugma.FermiMirroredShoulder HyperbolicBugma.FermiMarginMonotone
open HyperbolicBugma.ActualCenterRoute HyperbolicBugma.MetricDiscretization HyperbolicBugma.RoomTransport
open HyperbolicBugma.FermiHorizontalAttachSplit HyperbolicBugma.FermiTrimmedRoute HyperbolicBugma.FermiIncident
open HyperbolicBugma.ActualRoomSeparation HyperbolicBugma.FermiEdges HyperbolicBugma.FermiHorizontalSplice
open HyperbolicBugma.FermiHighRowShoulder HyperbolicBugma.ActualRouteFrames HyperbolicBugma.FermiAnyChartAttach
open HyperbolicBugma.FermiEndpointShell HyperbolicBugma.FermiMiddleClear HyperbolicBugma.StraightFrames HyperbolicBugma.FramePorts

theorem right_frame_center (j : Nat) : (rightFrame j).c0=anchor 1 j := by
  unfold rightFrame
  change shift (eastFrame 1) (southFrame j).c0=_
  rw [south_center,show eastFrame 1=boost 1 by decide,east_boost_action,anchor_translate 1 j]
  rfl

theorem left_anchor_opposite_clear (j : Nat) {D B : Int} (hD : 0<D) (hB : B*B≤2*(D-1))
    (hAB : farSq D (anchor 0 j) (anchor 1 j)) {v : Vec} (hv : Future v)
    (hx : (RoomSweep.inverseShift (rightFrame j) v).x=Phi.zero) :
    farSq B (anchor 0 j) v := by
  let F:=rightFrame j
  have hF:=right_frame_valid j
  let t:=axis 0
  have hfar : farSq D (anchor 0 j) (fermi (retreat t) (axis j)) := right_far_transfer j t (far_swap hAB)
  have hgap:=local_far_k (retreat t) j hD hfar
  have hgap' : Lt ((Z D).mul (mirrorLine (retreat t)).d) (localP (mirrorLine (retreat t)) j).k := by
    rw [←mirror_local]
    exact hgap
  have htrans:=localP_transverse (mirrorLine (retreat t)) j hB hgap'
  let a:=chartInv F true (anchor 0 j)
  let b:=chartInv F true v
  have ha : Future a:=chart_inv_future F hF true (anchor_actual 0 j).2
  have hb : Future b:=chart_inv_future F hF true hv
  have haEq : a=localP (mirrorLine (retreat t)) j := right_chart_local j t
  have htrans' : Lt ((Z (B*B)).mul (dot a a)) (phi.mul (sq a.x)) := by rwa [haEq]
  have hh:=transverse_far ha hb (mirror_x_axis true hx) htrans'
  unfold a b farSq at hh
  rwa [chart_inv_dot F hF,chart_inv_dot F hF,chart_inv_dot F hF] at hh

theorem right_anchor_opposite_clear (j : Nat) {D B : Int} (hD : 0<D) (hB : B*B≤2*(D-1))
    (hAB : farSq D (anchor 0 j) (anchor 1 j)) {v : Vec} (hv : Future v)
    (hx : (RoomSweep.inverseShift (southFrame j) v).x=Phi.zero) :
    farSq B (anchor 1 j) v := by
  let F:=southFrame j
  have hF:=south_frame_valid j
  let t:=axis 1
  have hgap:=local_far_k t j hD hAB
  have htrans:=localP_transverse t j hB hgap
  let a:=chartInv F false (anchor 1 j)
  let b:=chartInv F false v
  have ha : Future a:=chart_inv_future F hF false (anchor_actual 1 j).2
  have hb : Future b:=chart_inv_future F hF false hv
  have haEq : a=localP t j := rfl
  have htrans' : Lt ((Z (B*B)).mul (dot a a)) (phi.mul (sq a.x)) := by rwa [haEq]
  have hh:=transverse_far ha hb (mirror_x_axis false hx) htrans'
  unfold a b farSq at hh
  rwa [chart_inv_dot F hF,chart_inv_dot F hF,chart_inv_dot F hF] at hh

theorem full_sample_mem {A : Type} (f : Nat→A) (n i r : Nat)
    (hl : i≤r) (hh : r≤i+n) : f r∈HyperbolicBugma.FiniteRouteList.steps f n i := by
  induction n generalizing i with
  | zero=>
    have he : r=i := by omega
    subst r
    simp [HyperbolicBugma.FiniteRouteList.steps]
  | succ n ih=>
    unfold HyperbolicBugma.FiniteRouteList.steps
    by_cases h : r=i
    · subst r; simp
    · exact List.mem_cons_of_mem _ (ih (i+1) (by omega) (by omega))

/-- A complete original-lattice horizontal connection clears *both*
    vertical lines. Every center is either in the retained horizontal
    sample tube or in a fixed bounded box around one of its incident
    anchors. This is the clearance contract needed to place it in a
    large rectangular strip of such boxes. -/
theorem elevated_horizontal_clearance {C B L D G : Int} {k j : Nat}
    (hC : 1≤C) (hj0 : 0<j) (hk : 2*(2*(2*C*3)*(2*C*3))<(2:Int)^k) (hj : 2*k≤j)
    (hL : 0≤L) (hmargin : 4096*L≤B) (hBC : B*B≤2*(C-1))
    (hD : 1≤D) (hkD : 2*D<(2:Int)^k) (hG : G*G≤2*(D-1))
    (hOpp : 2*(6144*C)*L≤G) :
    ∃ n m xs,Route originalEdge (shift (southFrame j) (eastCenter n))
      (chartMap (rightFrame j) true (eastCenter m)) xs ∧
      ∀ w∈xs,dot w w=Phi.one ∧ Future w ∧
        (∀ v : Vec,Future v→
          ((RoomSweep.inverseShift (southFrame j) v).x=Phi.zero∨(RoomSweep.inverseShift (rightFrame j) v).x=Phi.zero)→
          ¬closeSq L w v) ∧
        ((∃ p∈samples j 0 (subdivisions j),closeSq 192 w p) ∨
          closeSq (6144*C) (anchor 0 j) w ∨ closeSq (6144*C) (anchor 1 j) w) := by
  obtain ⟨lo,hi,hlo,hord,hhi,hFarL,hNearL,hFarR,hNearR,_,_⟩:=horizontal_trim hC hk hj
  obtain ⟨n,ys,hys,hym⟩:=left_shoulder_shell j lo hj0 hlo (by omega) hC hL hmargin hBC hFarL
  obtain ⟨m,right,hright,hrm⟩:=right_shoulder_shell j hi hj0 hhi hC hL hmargin hBC hFarR
  obtain ⟨left,hleft,hlm⟩:=route_reverse hys
  obtain ⟨mid,hmid,_,hmm⟩:=subroute j lo hi (by omega) (by omega)
  obtain ⟨hLM,_,hLMmem⟩:=HyperbolicBugma.AnnulusStageList.splice_route hleft hmid
  obtain ⟨hAll,_,hAllmem⟩:=HyperbolicBugma.AnnulusStageList.splice_route hLM hright
  have hAB:=high_row_endpoint hD hkD hj
  have hnon : 0≤2*(6144*C)*L := Int.mul_nonneg (by omega) hL
  rw [show 2*C*3=6*C by omega] at hNearL hNearR
  refine ⟨n,m,_,hAll,?_⟩
  intro w hw
  rcases hAllmem w hw with hLm|hr
  · rcases hLMmem w hLm with hl|hm
    · obtain ⟨hwn,hwF,hclear,hclose,_⟩:=hym w (hlm w hl)
      have hnear : closeSq (6144*C) (anchor 0 j) w := by
        have h:=hclose (6*C) (by omega) (by rw [south_center]; exact hNearL)
        rwa [south_center,show (1024:Int)*(6*C)=6144*C by omega] at h
      refine ⟨hwn,hwF,?_,Or.inr (Or.inl hnear)⟩
      intro v hv haxis hwv
      rcases haxis with hx|hx
      · exact hclear v hv hx hwv
      · have hfar:=left_anchor_opposite_clear j (by omega) hG hAB hv hx
        have hclose' := close_triangle (K:=6144*C) (L:=L) (anchor_actual 0 j).2 hwF hv hnear hwv
        exact not_close_far hfar (close_mono (anchor_actual 0 j).2 hv hnon hOpp hclose')
    · obtain ⟨hwn,hwF,p,hp,hnear⟩:=hmm w hm
      refine ⟨hwn,hwF,middle_clear j lo hi hlo (by omega) hhi hC hL (by omega) hBC hFarL hFarR hp hwF hnear,Or.inl ⟨p,?_,hnear⟩⟩
      obtain ⟨r,_,hr,rfl⟩:=HyperbolicBugma.FiniteRouteList.steps_member (point j) (hi-lo) lo hp
      have hr' : r≤subdivisions j := by omega
      unfold samples
      exact full_sample_mem (point j) (subdivisions j) 0 r (by omega) (by omega)
  · obtain ⟨hwn,hwF,hclear,hclose,_⟩:=hrm w hr
    have hnear : closeSq (6144*C) (anchor 1 j) w := by
      have h:=hclose (6*C) (by omega) (by rw [right_frame_center]; exact hNearR)
      rwa [right_frame_center,show (1024:Int)*(6*C)=6144*C by omega] at h
    refine ⟨hwn,hwF,?_,Or.inr (Or.inr hnear)⟩
    intro v hv haxis hwv
    rcases haxis with hx|hx
    · have hfar:=right_anchor_opposite_clear j (by omega) hG hAB hv hx
      have hclose' := close_triangle (K:=6144*C) (L:=L) (anchor_actual 1 j).2 hwF hv hnear hwv
      exact not_close_far hfar (close_mono (anchor_actual 1 j).2 hv hnon hOpp hclose')
    · exact hclear v hv hx hwv

end HyperbolicBugma.FermiOppositeClear

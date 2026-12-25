import FermiTrimmedRoute
import FermiLeftEndpoint
import FermiRightEndpoint
import FermiHorizontalAttachSplit
namespace HyperbolicBugma.FermiHorizontalSplice
set_option maxRecDepth 10000
set_option maxHeartbeats 1500000
open HyperbolicBugma.Physical HyperbolicBugma.Periodic HyperbolicBugma.AddressCoefficients
open HyperbolicBugma.DistanceCoefficient HyperbolicBugma.ExactVoronoi HyperbolicBugma.QuadraticOrder
open HyperbolicBugma.FermiFieldOrder HyperbolicBugma.FermiStrip HyperbolicBugma.LorentzCone
open HyperbolicBugma.FermiTemplateWindow HyperbolicBugma.FermiNearestRoute HyperbolicBugma.FermiAxisNearest
open HyperbolicBugma.FermiAdvance HyperbolicBugma.FermiBoost HyperbolicBugma.FermiVerticalRoute
open HyperbolicBugma.FermiHorizontalMetric HyperbolicBugma.FermiHorizontalPoint HyperbolicBugma.FermiHorizontalPointValid
open HyperbolicBugma.FermiHorizontalListSplit HyperbolicBugma.FermiHorizontalPointClose
open HyperbolicBugma.FermiHighRowCrossing HyperbolicBugma.FermiLocalCoordinates
open HyperbolicBugma.FermiLeftEndpoint HyperbolicBugma.FermiRightEndpoint HyperbolicBugma.FermiMirroredShoulder
open HyperbolicBugma.ActualCenterRoute HyperbolicBugma.MetricDiscretization HyperbolicBugma.RoomTransport
open HyperbolicBugma.FermiHorizontalAttachSplit HyperbolicBugma.FermiScaleMetric HyperbolicBugma.FermiTrimmedRoute
open HyperbolicBugma.ActualRoomSeparation HyperbolicBugma.FermiEdges

theorem far_swap {C : Int} {u v : Vec} (h : farSq C u v) : farSq C v u := by
  unfold farSq at *
  rwa [TailSeparation.dot_swap v u,pmul_comm (dot v v) (dot u u)]

theorem far_shrink {C K : Int} {u v : Vec} (hu : Future u) (hv : Future v)
    (hC : 0≤C) (hCK : C≤K) (h : farSq K u v) : farSq C u v := by
  unfold farSq at *
  exact le_trans_lt (le_mul_right (le_z (Int.mul_self_le_mul_self hC hCK))
    (nn_mul (Or.inr hu.2) (Or.inr hv.2))) h

theorem horizontal_trim {C : Int} {k j : Nat} (hC : 1≤C)
    (hk : 2*(2*(2*C*3)*(2*C*3))<(2:Int)^k) (hj : 2*k≤j) :
    ∃ lo hi : Nat,0<lo ∧ lo<hi ∧ hi<subdivisions j ∧
      farSq C (anchor 0 j) (point j lo) ∧ closeSq (2*C*3) (anchor 0 j) (point j lo) ∧
      farSq C (anchor 1 j) (point j hi) ∧ closeSq (2*C*3) (anchor 1 j) (point j hi) ∧
      (∀ n,n<lo→closeSq C (anchor 0 j) (point j n)) ∧
      (∀ n,hi<n→n≤subdivisions j→closeSq C (anchor 1 j) (point j n)) := by
  let K : Int := 2*(2*C*3)*(2*C*3)
  have hU : 1≤2*C*3 := by omega
  have hK : 1≤K := by unfold K; have hh:=Int.mul_pos (by omega : 0<2*(2*C*3)) (by omega : 0<2*C*3); omega
  have hKC : C≤K := by
    have h:=Int.mul_le_mul_of_nonneg_left hU (by omega : 0≤2*(2*C*3))
    rw [Int.mul_one] at h
    unfold K
    omega
  have hF0 := (anchor_actual 0 j).2
  have hF1 := (anchor_actual 1 j).2
  have hAB := high_row_endpoint hK hk hj
  have hAB' := far_shrink hF0 hF1 (by omega : 0≤C) hKC hAB
  let c := Z ((subdivisions j:Int)*(subdivisions j:Int))
  have hc : c.positive=true:=integer_pos _ (Int.mul_pos (by have h:=subdivisions_pos j; omega) (by have h:=subdivisions_pos j; omega))
  let d := (boostSample (subdivisions j) (subdivisions j) (by have h:=subdivisions_pos j; omega) (by omega) (by omega)).d
  have hd : d.positive=true := (boostSample _ _ _ _ _).dpos
  have hS : closeSq C (anchor 0 j) (point j 0) := by
    rw [horizontal_start_scale]
    have h:=close_mono hF0 hF0 (by decide : (0:Int)≤1) hC (close_self (anchor 0 j))
    have hh := (close_scale (c:=Phi.one) (d:=c) (u:=anchor 0 j) (v:=anchor 0 j) (K:=C) (by decide) hc).mpr h
    simpa only [scale_one] using hh
  have hE : closeSq C (anchor 1 j) (point j (subdivisions j)) := by
    rw [horizontal_end_scale]
    have h:=close_mono hF1 hF1 (by decide : (0:Int)≤1) hC (close_self (anchor 1 j))
    have hh := (close_scale (c:=Phi.one) (d:=d) (u:=anchor 1 j) (v:=anchor 1 j) (K:=C) (by decide) hd).mpr h
    simpa only [scale_one] using hh
  have hfarA : farSq C (anchor 0 j) (point j (subdivisions j)) := by
    rw [horizontal_end_scale]
    have h := (far_scale (c:=Phi.one) (d:=d) (u:=anchor 0 j) (v:=anchor 1 j) (K:=C) (by decide) hd).mpr hAB'
    simpa only [scale_one] using h
  have hfarB : farSq C (anchor 1 j) (point j 0) := by
    rw [horizontal_start_scale]
    have h := (far_scale (c:=Phi.one) (d:=c) (u:=anchor 1 j) (v:=anchor 0 j) (K:=C) (by decide) hc).mpr (far_swap hAB')
    simpa only [scale_one] using h
  have hF (m : Nat) (_ : m≤subdivisions j) : Future (point j m) := by
    have h:=point_valid j m
    exact sample_future h.1 h.2
  exact two_sided_trim (anchor 0 j) (anchor 1 j) hF0 hF1 (point j) (subdivisions j) hC
    (by decide : (1:Int)≤3) hS hE hfarA hfarB hAB hF (fun n hn=>point_close j n (by omega))

theorem edge_symm {u v : Vec} (h : originalEdge u v) : originalEdge v u := by
  obtain ⟨hun,hup,hvn,hvp,hd⟩:=originalEdge_data h
  exact dot_originalEdge hvn hvp hun hup (by rwa [TailSeparation.dot_swap v u])

theorem route_reverse {a b : Vec} {xs : List Vec} (r : Route originalEdge a b xs) :
    ∃ ys,Route originalEdge b a ys ∧ ∀ w∈ys,w∈xs := by
  induction r with
  | single a => exact ⟨[a],Route.single a,fun _ h=>h⟩
  | @cons a b c xs h r ih=>
    obtain ⟨ys,hr,hm⟩:=ih
    have hs := Route.cons (edge_symm h) (Route.single a)
    obtain ⟨hroute,hlen,hmem⟩:=HyperbolicBugma.AnnulusStageList.splice_route hr hs
    refine ⟨HyperbolicBugma.AnnulusStageList.splice ys [b,a],hroute,?_⟩
    intro w hw
    rcases hmem w hw with hy|hs'
    · exact List.mem_cons_of_mem _ (hm w hy)
    · simp at hs'
      rcases hs' with rfl|rfl
      · exact List.mem_cons_of_mem _ (by cases r <;> simp)
      · simp

theorem elevated_horizontal_connection {C B L : Int} {k j : Nat} (hC : 1≤C)
    (hj0 : 0<j) (hk : 2*(2*(2*C*3)*(2*C*3))<(2:Int)^k) (hj : 2*k≤j)
    (hL : 0≤L) (hmargin : 4096*L≤B) (hBC : B*B≤2*(C-1)) :
    ∃ n m xs,Route originalEdge (shift (southFrame j) (eastCenter n))
       (chartMap (rightFrame j) true (eastCenter m)) xs ∧
      ∃ lo hi left mid right,
        0<lo ∧ lo<hi ∧ hi<subdivisions j ∧
        Route originalEdge (shift (southFrame j) (eastCenter n)) (nearest (point j lo)) left ∧
        Route originalEdge (nearest (point j lo)) (nearest (point j hi)) mid ∧
        Route originalEdge (nearest (point j hi)) (chartMap (rightFrame j) true (eastCenter m)) right ∧
        (∀ w∈xs,w∈left∨w∈mid∨w∈right) ∧
        (∀ w∈left,dot w w=Phi.one ∧ Future w ∧
          ∀ v : Vec,Future v→(RoomSweep.inverseShift (southFrame j) v).x=Phi.zero→¬closeSq L w v) ∧
        (∀ w∈mid,dot w w=Phi.one ∧ Future w ∧ ∃ p∈samples j lo (hi-lo),closeSq 192 w p) ∧
        (∀ w∈right,dot w w=Phi.one ∧ Future w ∧
          ∀ v : Vec,Future v→(RoomSweep.inverseShift (rightFrame j) v).x=Phi.zero→¬closeSq L w v) := by
  obtain ⟨lo,hi,hlo,hord,hhi,hfarL,_,hfarR,_,_,_⟩:=horizontal_trim hC hk hj
  obtain ⟨n,ys,hys,hym⟩:=left_shoulder_at j lo hj0 hlo (by omega) hC hL hmargin hBC hfarL
  obtain ⟨m,right,hright,hrm⟩:=right_shoulder_at j hi hj0 hhi hC hL hmargin hBC hfarR
  obtain ⟨left,hleft,hlm⟩:=route_reverse hys
  obtain ⟨mid,hmid,_,hmm⟩:=subroute j lo hi (by omega) (by omega)
  obtain ⟨hLM,_,hLMmem⟩:=HyperbolicBugma.AnnulusStageList.splice_route hleft hmid
  obtain ⟨hAll,_,hAllmem⟩:=HyperbolicBugma.AnnulusStageList.splice_route hLM hright
  refine ⟨n,m,_,hAll,lo,hi,left,mid,right,hlo,hord,hhi,hleft,hmid,hright,?_,?_,hmm,hrm⟩
  · intro w hw
    rcases hAllmem w hw with hLm|hr
    · rcases hLMmem w hLm with hl|hm
      · exact Or.inl hl
      · exact Or.inr (Or.inl hm)
    · exact Or.inr (Or.inr hr)
  · exact fun w hw=>hym w (hlm w hw)

end HyperbolicBugma.FermiHorizontalSplice

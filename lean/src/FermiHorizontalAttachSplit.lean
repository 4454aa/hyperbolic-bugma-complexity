import FermiHorizontalListSplit
import FermiVerticalRoute
import FermiExactEndpoint

namespace HyperbolicBugma.FermiHorizontalAttachSplit
set_option maxRecDepth 10000
set_option maxHeartbeats 5000000
open HyperbolicBugma.Physical HyperbolicBugma.Periodic HyperbolicBugma.AddressCoefficients
open HyperbolicBugma.DistanceCoefficient HyperbolicBugma.ExactVoronoi HyperbolicBugma.QuadraticOrder
open HyperbolicBugma.FermiFieldOrder HyperbolicBugma.FermiStrip HyperbolicBugma.LorentzCone
open HyperbolicBugma.FermiAdvance HyperbolicBugma.FermiBoost HyperbolicBugma.FermiTemplateWindow
open HyperbolicBugma.FermiNearestRoute HyperbolicBugma.FermiExactEndpoint HyperbolicBugma.FermiEdges
open HyperbolicBugma.FermiHorizontalMetric HyperbolicBugma.FermiHorizontalListSplit HyperbolicBugma.FermiHorizontalPoint HyperbolicBugma.FermiHorizontalPointValid HyperbolicBugma.FermiVerticalRoute
open HyperbolicBugma.ActualCenterRoute HyperbolicBugma.MetricDiscretization HyperbolicBugma.RoomTransport

theorem horizontal_start_scale (j : Nat) :
    point j 0=Vec.scale (Z ((subdivisions j:Int)*(subdivisions j:Int))) (anchor 0 j) := by
  rw [point_direct j 0 (by omega)]
  have hn : (0:Int)<subdivisions j := by have h:=subdivisions_pos j; omega
  obtain ⟨hc,hs,hd⟩:=boostSample_start hn
  simp only [fermi,anchor,axis,row,Int.natCast_zero]
  rw [hc,hs,hd]
  change ⟨_,_,_⟩=Vec.scale _ (fermi axisOrigin (advanceN j axisOrigin))
  unfold fermi axisOrigin Vec.scale
  dsimp only
  apply vec_ext
  · simp only [pone_mul]
  · simp only [pmul_comm Phi.zero,FermiStrip.pmul_zero,pmul_zero]
  · simp only [pone_mul]

theorem horizontal_end_scale (j : Nat) :
    let n:=(subdivisions j:Int)
    let t:=boostSample n n (by have h:=subdivisions_pos j; omega) (by omega) (by omega)
    point j (subdivisions j)=Vec.scale t.d (anchor 1 j) := by
  dsimp only
  rw [point_direct j (subdivisions j) (by omega)]
  have hn : (0:Int)<subdivisions j := by have h:=subdivisions_pos j; omega
  obtain ⟨hc,hs⟩:=boostSample_end hn
  simp only [fermi,anchor,axis,row]
  rw [hc,hs]
  have hc1 : (advanceN 1 axisOrigin).c=phi := by decide
  have hs1 : (advanceN 1 axisOrigin).s=Phi.one := by decide
  have hd1 : (advanceN 1 axisOrigin).d=Phi.one := by decide
  rw [hc1,hs1,hd1]
  unfold Vec.scale
  apply vec_ext <;> simp only [pmul_assoc,pmul_left_comm,pmul_comm,pone_mul,pmul_one]

theorem horizontal_start_nearest (j : Nat) : nearest (point j 0)=anchor 0 j := by
  have hvalid:=point_valid j 0
  have he:=horizontal_start_scale j
  rw [he] at hvalid ⊢
  obtain ⟨hn,hF⟩:=anchor_actual 0 j
  apply nearest_exact_scaled _ hn hF.1 hvalid.1 hvalid.2
  have hpos : (0:Int)<subdivisions j := by have h:=subdivisions_pos j; omega
  exact integer_pos _ (Int.mul_pos hpos hpos)

theorem horizontal_end_nearest (j : Nat) : nearest (point j (subdivisions j))=anchor 1 j := by
  have hvalid:=point_valid j (subdivisions j)
  have he:=horizontal_end_scale j
  dsimp only at he
  rw [he] at hvalid ⊢
  obtain ⟨hn,hF⟩:=anchor_actual 1 j
  exact nearest_exact_scaled (by exact (boostSample _ _ _ _ _).dpos) hn hF.1 hvalid.1 hvalid.2

theorem exact_horizontal_anchor_route (j : Nat) :
    ∃ xs,Route originalEdge (anchor 0 j) (anchor 1 j) xs ∧
      xs.length≤(subdivisions j+1)*localBudget ∧
      ∀ w∈xs,dot w w=Phi.one ∧ Future w ∧
        ∃ p∈samples j 0 (subdivisions j),closeSq 192 w p := by
  obtain ⟨xs,hr,hlen,hm⟩:=original_horizontal_route j
  rw [horizontal_start_nearest,horizontal_end_nearest] at hr
  exact ⟨xs,hr,hlen,hm⟩

theorem translate_edge (i : Nat) {u v : Vec} (he : originalEdge u v) :
    originalEdge (xTranslate i u) (xTranslate i v) := by
  obtain ⟨hu,hup,hv,hvp,hd⟩:=originalEdge_data he
  apply dot_originalEdge
  · rwa [translate_dot]
  · exact (translate_future i (center_future hu hup)).1
  · rwa [translate_dot]
  · exact (translate_future i (center_future hv hvp)).1
  · rwa [translate_dot]

theorem anchor_translate_add (i k j : Nat) :
    anchor (i+k) j=xTranslate i (anchor k j) := by
  unfold anchor axis
  rw [advanceN_add]
  induction i with
  | zero=>rfl
  | succ i ih=>rw [advanceN,fermi_advance_x,ih,xTranslate]

/-- A single fixed template per row builds every horizontal unit route
    at any column; the endpoints are the exact intended centers. -/
theorem horizontal_at_any_column (j : Nat) :
    ∃ xs : List Vec, xs.length≤(subdivisions j+1)*localBudget ∧
      ∀ i : Nat,Route originalEdge (anchor i j) (anchor (i+1) j) (xs.map (xTranslate i)) := by
  obtain ⟨xs,hr,hlen,_⟩:=exact_horizontal_anchor_route j
  refine ⟨xs,hlen,?_⟩
  intro i
  rw [anchor_translate_add i 1 j,anchor_translate i j]
  exact route_map hr (xTranslate i) (fun _ _ _ _ he=>translate_edge i he)

end HyperbolicBugma.FermiHorizontalAttachSplit

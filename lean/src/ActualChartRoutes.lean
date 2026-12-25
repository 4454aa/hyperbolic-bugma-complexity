import AnnulusCanonicalStep
import ActualSampleRoutes
import ComputableNearest
import SamplePolynomial
import ComputedEdges

namespace HyperbolicBugma.ActualChartRoutes
set_option maxRecDepth 10000
set_option maxHeartbeats 5000000
open HyperbolicBugma.Physical HyperbolicBugma.Periodic HyperbolicBugma.AddressCoefficients
open HyperbolicBugma.DistanceCoefficient HyperbolicBugma.ExactVoronoi HyperbolicBugma.QuadraticOrder
open HyperbolicBugma.PhiInequalities HyperbolicBugma.SampleMargins HyperbolicBugma.LorentzCone
open HyperbolicBugma.AllCenters HyperbolicBugma.CenteredBalls HyperbolicBugma.BoundedCenterSearch
open HyperbolicBugma.ActualNearest HyperbolicBugma.CoefficientBound HyperbolicBugma.RoomTransport
open HyperbolicBugma.FieldMetric HyperbolicBugma.ActualCenterRoute HyperbolicBugma.MetricDiscretization
open HyperbolicBugma.ActualSampleRoutes HyperbolicBugma.ComputableNearest
open HyperbolicBugma.RationalHyperboloid HyperbolicBugma.SampleTransfer HyperbolicBugma.SamplePolynomial
open HyperbolicBugma.FieldSampleApprox HyperbolicBugma.AnnulusCanonicalStep

def nearest (p : Vec) : Vec := (select p).getD unitK

theorem nearest_spec {p : Vec} (hp : p.k.positive=true) (hn : NN ((dot p p).sub Phi.one)) :
    (nearest p).k.positive=true ∧ dot (nearest p) (nearest p)=Phi.one ∧
      closeSq 2 p (nearest p) := by
  obtain ⟨v,hv,hmem,_,hmin⟩:=select_exists p
  have hnear : nearest p=v := by unfold nearest; simp [hv]
  rw [hnear]
  obtain ⟨hvn,hvp,_⟩:=candidate_spec.mp hmem
  have hvF:=center_future hvn hvp
  have hpF:=sample_future hp hn
  obtain ⟨w,hw,hwF,hwclose⟩:=close_actual_nearest hp hn
  obtain ⟨hwn,_,_⟩:=candidate_spec.mp hw
  have hle : Le (dot p v) (dot p w) := hmin w hw
  have hs:=le_sq hle (Or.inr (future_product hpF hvF)) (Or.inr (future_product hpF hwF))
  refine ⟨hvp,hvn,?_⟩
  unfold closeSq at *
  rw [hvn,pmul_one]
  rw [hwn,pmul_one] at hwclose
  exact le_trans hs hwclose

theorem route_map {A C : Type} {E : A→A→Prop} {F : C→C→Prop}
    {a b : A} {xs : List A} (r : Route E a b xs) (f : A→C)
    (h : ∀ x∈xs,∀ y∈xs,E x y→F (f x) (f y)) :
    Route F (f a) (f b) (xs.map f) := by
  induction r with
  | single a=>exact Route.single _
  | @cons a b c xs he r ih=>
    have h1 : a∈a::xs := by simp
    have h2 : b∈a::xs := List.mem_cons_of_mem _ (route_start r)
    exact Route.cons (h a h1 b h2 he) (ih (fun x hx y hy=>h x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy)))

/-- A rational chart list is now converted to a single consistent
    original-lattice walk, using one executable nearest-center selector. -/
theorem rational_route {p r : RationalPoint} {samples : List RationalPoint}
    (hr : Route ChartClose p r samples) {n q : Int} (hn : 1≤n)
    (hd : NN (defect n q)) (hs : Lt (defect n q) (Z (4*n+2)))
    (hsize : ∀ s∈samples,∀ t∈samples,6*((spatial s t).natAbs:Int)≤n) :
    ∃ xs,Route originalEdge (nearest (fieldSample p n q)) (nearest (fieldSample r n q)) xs ∧
      xs.length≤samples.length*localBudget ∧
      ∀ w∈xs,dot w w=Phi.one ∧ Future w ∧ ∃ s∈samples,closeSq 192 w (fieldSample s n q) := by
  let f:=fun s : RationalPoint=>fieldSample s n q
  have hroute:=route_map hr f (F:=closeSq 3) (by
    intro s hsm t htm h
    apply transfer_close hn hd hs s t (hsize s hsm s hsm) (hsize t htm t htm) (hsize s hsm t htm)
    rw [weight_product]
    unfold ChartClose at h
    omega)
  obtain ⟨xs,hx,hlen,hm⟩:=route_sample_list hroute nearest (by
    intro s hs
    obtain ⟨u,hu,rfl⟩:=List.mem_map.mp hs
    obtain ⟨hp,hn'⟩:=sample_valid u (by omega : 0<n) hd
    exact ⟨sample_future hp hn',nearest_spec hp hn'⟩)
  refine ⟨xs,hx,by simpa using hlen,?_⟩
  intro w hw
  obtain ⟨hwn,hwp,s,hsm,hsc⟩:=hm w hw
  obtain ⟨t,ht,rfl⟩:=List.mem_map.mp hsm
  exact ⟨hwn,hwp,t,ht,hsc⟩

/-- A verified old cutoff that is close to the first homogeneous chart
    sample joins the deterministic nearest center by a genuine lattice
    route whose full tube stays within the claimed fixed bound. -/
theorem join_cutoff {p u : Vec}
    (hp : p.k.positive=true) (hn : NN ((dot p p).sub Phi.one))
    (hun : dot u u=Phi.one) (hup : u.k.positive=true) (hu : closeSq 8 p u) :
    ∃ xs,Route originalEdge u (nearest p) xs ∧ xs.length≤(2*bound 32+1)^6+1 ∧
      ∀ w∈xs,dot w w=Phi.one ∧ Future w ∧ closeSq 128 w p := by
  let v:=nearest p
  obtain ⟨hvp,hvn,hv⟩:=nearest_spec hp hn
  have hpF:=sample_future hp hn
  have huF:=center_future hun hup
  have hvF:=center_future hvn hvp
  have hclose := close_triangle huF hpF hvF (close_symm hu) hv
  have hle : Le (dot u v) (Z 32) := close_center_le huF hvF hun hvn (by decide) hclose
  obtain ⟨ds,hds⟩:=actual_center hvn hvp
  have huBall : u∈ballAt ds 32 := by
    apply ballAt_spec.mpr
    refine ⟨hun,hup,?_⟩
    rw [hds,TailSeparation.dot_swap v u]
    have hh:=nn_not_negative hle
    rwa [neg_sub_swap] at hh
  obtain ⟨n,hn',hpath⟩:=original_route_in_ball (target:=ds) (M:=32) (u:=u) huBall
  obtain ⟨xs,hxs,hlen,hlast⟩:=DescentRouting.path_to_enumeration hpath
  obtain ⟨hroute,hm⟩:=finite_path_route hxs hlast
  rw [hds] at hroute
  refine ⟨xs,route_actual hroute,by rw [hlen]; exact Nat.add_le_add_right hn' 1,?_⟩
  intro w hw
  have hwb:=hm w hw
  obtain ⟨hwn,hwp,_⟩:=ballAt_spec.mp hwb
  obtain ⟨hwF,hw32⟩:=close_ball_member hwb
  rw [hds] at hw32
  exact ⟨hwn,hwF,close_triangle hwF hvF hpF hw32 (close_symm hv)⟩

/-- The choice of precision and all chart sizes are under one explicit
    polynomial envelope in the rational point coordinate magnitudes. -/
theorem bounded_rational_route {p r : RationalPoint} {samples : List RationalPoint}
    (hr : Route ChartClose p r samples) {B : Nat} (hsmall : ∀ s∈samples,Small B s) :
    ∃ q : Nat,q≤precision B ∧
      ∃ xs,Route originalEdge (nearest (fieldSample p (precision B) q)) (nearest (fieldSample r (precision B) q)) xs ∧
        xs.length≤samples.length*localBudget ∧
        ∀ w∈xs,dot w w=Phi.one ∧ Future w ∧ ∃ s∈samples,closeSq 192 w (fieldSample s (precision B) q) := by
  obtain ⟨q,hq,hd,hs,hsize⟩:=uniform_scale B
  have hn : (1:Int)≤(precision B:Int) := by have h:=precision_pos B; omega
  exact ⟨q,hq,rational_route hr hn hd hs (fun s hsm t htm=>hsize s t (hsmall s hsm) (hsmall t htm))⟩

end HyperbolicBugma.ActualChartRoutes

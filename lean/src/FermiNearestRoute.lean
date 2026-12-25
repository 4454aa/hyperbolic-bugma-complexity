import FermiTemplateWindow
import ActualCenterRoute
import MetricDiscretization
import ComputableNearest

namespace HyperbolicBugma.FermiNearestRoute
set_option maxRecDepth 10000
set_option maxHeartbeats 5000000
open HyperbolicBugma.Physical HyperbolicBugma.Periodic HyperbolicBugma.AddressCoefficients
open HyperbolicBugma.DistanceCoefficient HyperbolicBugma.ExactVoronoi HyperbolicBugma.QuadraticOrder
open HyperbolicBugma.FermiFieldOrder HyperbolicBugma.FermiStrip HyperbolicBugma.LorentzCone
open HyperbolicBugma.FermiTemplateWindow
open HyperbolicBugma.AllCenters HyperbolicBugma.CenteredBalls HyperbolicBugma.BoundedCenterSearch
open HyperbolicBugma.ActualNearest HyperbolicBugma.CoefficientBound HyperbolicBugma.RoomTransport
open HyperbolicBugma.ActualCenterRoute HyperbolicBugma.MetricDiscretization HyperbolicBugma.ComputableNearest
theorem center_future {a : Vec} (hn : dot a a=Phi.one) (hp : a.k.positive=true) : Future a := by
  refine ⟨hp,?_⟩; rw [hn]; decide

theorem close_center_le {a b : Vec} {K : Int} (ha : Future a) (hb : Future b)
    (hna : dot a a=Phi.one) (hnb : dot b b=Phi.one)
    (hpos : 0<K) (h : closeSq K a b) : Le (dot a b) (Z K) := by
  unfold closeSq at h
  rw [hna,hnb,pmul_one,pmul_one,←z_sq] at h
  rcases positive_trichotomy ((Z K).sub (dot a b)) with he|hp|hn
  · exact Or.inl he
  · exact Or.inr hp
  · exfalso
    rw [neg_sub_swap] at hn
    have hs := lt_sq hn (integer_pos K hpos) (Or.inr (future_product ha hb))
    unfold Lt at hs
    have hf:=nn_not_negative h
    rw [neg_sub_swap] at hf
    simp_all

theorem center_le_close {a b : Vec} {K : Int} (ha : Future a) (hb : Future b)
    (hna : dot a a=Phi.one) (hnb : dot b b=Phi.one) (hpos : 0≤K)
    (h : Le (dot a b) (Z K)) : closeSq K a b := by
  unfold closeSq
  rw [hna,hnb,pmul_one,pmul_one,←z_sq]
  exact le_sq h (Or.inr (future_product ha hb)) (integer_nn _ hpos)

theorem close_actual_nearest {p : Vec} (hp : p.k.positive=true)
    (hn : NN ((dot p p).sub Phi.one)) :
    ∃ v∈candidates (cutoff p), Future v ∧ closeSq 2 p v := by
  obtain ⟨v,hv,_,hclose⟩ := actual_nearest_center p hp hn
  obtain ⟨hvn,hvp,_⟩ := candidate_spec.mp hv
  refine ⟨v,hv,center_future hvn hvp,?_⟩
  unfold closeSq
  rw [hvn,pmul_one]
  have h1 : Le (sq (dot p v)) ((sq phi).mul (dot p p)) := Or.inr hclose
  have h2 : Le (sq phi) (Z (2*2)) := Or.inr (by decide)
  exact le_trans h1 (le_mul_right h2 (Or.inr (sample_nn_positive p hn)))

theorem sample_future {p : Vec} (hp : p.k.positive=true) (hn : NN ((dot p p).sub Phi.one)) :
    Future p := ⟨hp,sample_nn_positive _ hn⟩

theorem close_ball_member {target : List (Fin 4)} {a : Vec} {M : Nat} (h : a∈ballAt target M) :
    Future a ∧ closeSq M a (follow origin target).c0 := by
  obtain ⟨ha,hap,hM⟩:=ballAt_spec.mp h
  obtain ⟨ht,htp⟩:=word_sheet target
  have hLe : Le (dot (follow origin target).c0 a) (Z M) := nn_sub_from_not_greater hM
  rw [TailSeparation.dot_swap] at hLe
  exact ⟨center_future ha hap,center_le_close (center_future ha hap) (center_future ht htp) ha ht (by omega) hLe⟩


def localBudget : Nat := (2*bound 48+1)^6+1

theorem originalAdj_spec {u v : Vec} : originalAdj u v=true ↔ originalEdge u v := by
  classical
  unfold originalAdj
  constructor <;> intro h
  · exact @of_decide_eq_true (originalEdge u v) _ h
  · exact @decide_eq_true (originalEdge u v) _ h

theorem route_actual {u v : Vec} {xs : List Vec}
    (h : Route (fun a b=>originalAdj a b=true) u v xs) : Route originalEdge u v xs := by
  induction h with
  | single a => exact Route.single _
  | cons h r ih => exact Route.cons (originalAdj_spec.mp h) ih

/-- Actual route between two selected centers of consecutive field samples.
    All its original lattice cells are controlled by one constant exact
    metric radius around the latter sample. -/
theorem original_sample_pair_general {p q u v : Vec} {M : Nat} (hM : 48≤M)
    (hp : Future p) (hq : Future q) (hup : u.k.positive=true) (hvp : v.k.positive=true)
    (hun : dot u u=Phi.one) (hvn : dot v v=Phi.one)
    (hu : closeSq 2 p u) (hv : closeSq 2 q v) (hclose : closeSq 3 p q) :
    ∃ xs, Route originalEdge u v xs ∧ xs.length≤(2*bound M+1)^6+1 ∧
      ∀ w∈xs, dot w w=Phi.one ∧ Future w ∧ closeSq (4*(M:Int)) w q := by
  have huF := center_future hun hup
  have hvF := center_future hvn hvp
  have h12 := close_triangle huF hp hq (close_symm hu) hclose
  have h48 := close_triangle huF hq hvF h12 hv
  have hMclose : closeSq M u v := close_mono huF hvF (by decide) (by omega) h48
  have hle : Le (dot u v) (Z M) := close_center_le huF hvF hun hvn (by omega) hMclose
  obtain ⟨ds,hds⟩:=actual_center hvn hvp
  have huBall : u∈ballAt ds M := by
    apply ballAt_spec.mpr
    refine ⟨hun,hup,?_⟩
    rw [hds,TailSeparation.dot_swap v u]
    have hh:=nn_not_negative hle
    rwa [neg_sub_swap] at hh
  obtain ⟨n,hn,hpath⟩:=original_route_in_ball (target:=ds) (M:=M) (u:=u) huBall
  obtain ⟨xs,hxs,hlen,hlast⟩:=DescentRouting.path_to_enumeration hpath
  obtain ⟨hroute,hm⟩:=finite_path_route hxs hlast
  rw [hds] at hroute
  refine ⟨xs,route_actual hroute,by rw [hlen]; exact Nat.add_le_add_right hn 1,?_⟩
  intro w hw
  have hwb:=hm w hw
  obtain ⟨hwn,hwp,_⟩:=ballAt_spec.mp hwb
  obtain ⟨hwF,hw48⟩:=close_ball_member hwb
  rw [hds] at hw48
  have hh:=close_triangle hwF hvF hq hw48 (close_symm hv)
  have he : 2*(M:Int)*2=4*(M:Int) := by omega
  rw [he] at hh
  exact ⟨hwn,hwF,hh⟩

theorem original_sample_pair {p q u v : Vec}
    (hp : Future p) (hq : Future q) (hup : u.k.positive=true) (hvp : v.k.positive=true)
    (hun : dot u u=Phi.one) (hvn : dot v v=Phi.one)
    (hu : closeSq 2 p u) (hv : closeSq 2 q v) (hclose : closeSq 3 p q) :
    ∃ xs, Route originalEdge u v xs ∧ xs.length≤localBudget ∧
      ∀ w∈xs, dot w w=Phi.one ∧ Future w ∧ closeSq 192 w q := by
  exact original_sample_pair_general (M:=48) (by omega) hp hq hup hvp hun hvn hu hv hclose


theorem route_sample_list {p q : Vec} {samples : List Vec}
    (r : Route (closeSq 3) p q samples)
    (chooseCenter : Vec→Vec)
    (hc : ∀ s∈samples, Future s ∧ (chooseCenter s).k.positive=true ∧
      dot (chooseCenter s) (chooseCenter s)=Phi.one ∧ closeSq 2 s (chooseCenter s)) :
    ∃ xs, Route originalEdge (chooseCenter p) (chooseCenter q) xs ∧
      xs.length≤samples.length*localBudget ∧
      ∀ w∈xs, dot w w=Phi.one ∧ Future w ∧ ∃ s∈samples, closeSq 192 w s := by
  induction r with
  | single p =>
    obtain ⟨hp,hkp,hn,hr⟩ := hc p (by simp)
    refine ⟨[chooseCenter p],Route.single _,by simp only [List.length_singleton,Nat.one_mul]; exact Nat.succ_le_succ (Nat.zero_le _),?_⟩
    intro w hw
    have he : w=chooseCenter p := by simpa using hw
    subst w
    have hF := center_future hn hkp
    exact ⟨hn,hF,p,by simp,close_mono hF hp (by decide) (by decide) (close_symm hr)⟩
  | @cons p u q samples he r ih =>
    obtain ⟨hp,hpk,hpn,hpc⟩:=hc p (by simp)
    obtain ⟨hu,huk,hun,huc⟩:=hc u (by simp [route_start r])
    obtain ⟨as,ha,hla,hma⟩:=original_sample_pair hp hu hpk huk hpn hun hpc huc he
    obtain ⟨bs,hb,hlb,hmb⟩:=ih (fun s hs=>hc s (List.mem_cons_of_mem _ hs))
    obtain ⟨xs,hx,hl,hm⟩:=route_append ha hb
    refine ⟨xs,hx,?_,?_⟩
    · simp only [List.length_cons,Nat.add_mul,Nat.one_mul]
      omega
    · intro w hw
      rcases hm w hw with ha|hb
      · obtain ⟨hwn,hwF,hwu⟩:=hma w ha
        exact ⟨hwn,hwF,u,by simp [route_start r],hwu⟩
      · obtain ⟨hwn,hwF,s,hs,hws⟩:=hmb w hb
        exact ⟨hwn,hwF,s,List.mem_cons_of_mem _ hs,hws⟩

/-- If two distinct sampled branches are separated by an exact B-bound
    and centers stay within the fixed sample tube radius, the branches
    cannot share a center. This is a direct consequence of the proven
    field metric comparisons, not a visual or geometric assumption. -/
theorem distinct_route_centers {p q u v : Vec} (hp : Future p) (hq : Future q)
    (hu : Future u) (hv : Future v) (hup : closeSq 192 u p) (hvq : closeSq 192 v q)
    (hfar : farSq (2*192*192) p q) : u≠v := by
  intro he
  subst v
  exact not_close_far hfar (close_triangle hp hu hq (close_symm hup) hvq)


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


/-- The complete list of homogeneous Fermi points has an actual
    original-lattice route using the same executable nearest-center
    selector at shared samples. This does not require a rational chart
    or any arbitrary continuum/lattice coverage postulate. -/
theorem lift_fermi_route {p q : Vec} {samples : List Vec} (h : Route (closeSq 3) p q samples)
    (hs : ∀ s∈samples,s.k.positive=true ∧ NN ((dot s s).sub Phi.one)) :
    ∃ xs,Route originalEdge (nearest p) (nearest q) xs ∧
      xs.length≤samples.length*localBudget ∧
      ∀ w∈xs,dot w w=Phi.one ∧ Future w ∧ ∃ s∈samples,closeSq 192 w s := by
  apply route_sample_list h nearest
  intro s hsm
  obtain ⟨hsp,hsn⟩:=hs s hsm
  exact ⟨sample_future hsp hsn,nearest_spec hsp hsn⟩

end HyperbolicBugma.FermiNearestRoute

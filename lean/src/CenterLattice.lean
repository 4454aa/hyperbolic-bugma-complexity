import ExactVoronoi
import DescentRouting

namespace HyperbolicBugma.CenterLattice
open HyperbolicBugma.Physical HyperbolicBugma.Periodic HyperbolicBugma.LocalGeometry
open HyperbolicBugma.RoomTransport HyperbolicBugma.StraightFrames
open HyperbolicBugma.AddressCoefficients HyperbolicBugma.CoefficientBound
open HyperbolicBugma.QuadraticOrder HyperbolicBugma.DistanceCoefficient HyperbolicBugma.BoundedCenterSearch
open HyperbolicBugma.ExactVoronoi HyperbolicBugma.FramePorts HyperbolicBugma.GramInverse
open HyperbolicBugma.FrameUniqueness

theorem square_neg (p : Phi) : sq (pneg p)=sq p := by
  apply phi_ext <;> simp [sq,pneg,Phi.mul,Phi.zero,Phi.sub,Int.neg_mul,Int.mul_neg]

theorem positive_diff_of_sq {a b : Phi} (ha : a.positive=true)
    (h : ((sq a).sub (sq b)).positive=true) : (a.sub b).positive=true := by
  by_cases hp : (a.sub b).positive=true
  · exact hp
  · have hf : (a.sub b).positive=false := by cases he:(a.sub b).positive <;> simp_all
    have hn := nn_sub_from_not_greater hf
    have hh := nn_add hn (Or.inr (positive_add ha ha))
    have hEq : (b.sub a).add (a.add a)=b.add a := by
      apply phi_ext <;> simp [Phi.sub,Phi.add] <;> omega
    rw [hEq] at hh
    have hm:=nn_mul hn hh
    rw [square_difference] at hm
    have hv:=nn_not_negative hm
    rw [neg_sub_swap] at hv
    simp_all

theorem positive_sum_of_sq {a b : Phi} (ha : a.positive=true)
    (h : ((sq a).sub (sq b)).positive=true) : (a.add b).positive=true := by
  have hh : ((sq a).sub (sq (pneg b))).positive=true := by rwa [square_neg]
  have h':=positive_diff_of_sq ha hh
  have he : a.sub (pneg b)=a.add b := by
    apply phi_ext <;> simp [pneg,Phi.sub,Phi.add,Phi.zero] <;> omega
  rwa [he] at h'

theorem center_coord_gap_x {v : Vec} (hv : dot v v=Phi.one) :
    ((sq v.k).sub (sq v.x)).positive=true := by
  have hg:=gram_center v hv
  have hEq : (sq v.k).sub (sq v.x)=
      Phi.one.add (((⟨-1,1⟩ : Phi).mul (sq v.x)).add (phi.mul (sq v.y))) := by
    apply phi_ext
    · have hh:=congrArg Phi.a hg
      simp [Phi.mul,Phi.add,Phi.sub,Phi.one,phi] at hh ⊢
      omega
    · have hh:=congrArg Phi.b hg
      simp [Phi.mul,Phi.add,Phi.sub,Phi.one,phi] at hh ⊢
      omega
  rw [hEq]
  exact positive_add_weak (by decide)
    (nn_add (nn_mul (Or.inr (by decide)) (nn_square _))
      (nn_mul (Or.inr (by decide)) (nn_square _)))

theorem center_coord_gap_y {v : Vec} (hv : dot v v=Phi.one) :
    ((sq v.k).sub (sq v.y)).positive=true := by
  have hg:=gram_center v hv
  have hEq : (sq v.k).sub (sq v.y)=
      Phi.one.add (((⟨-1,1⟩ : Phi).mul (sq v.y)).add (phi.mul (sq v.x))) := by
    apply phi_ext
    · have hh:=congrArg Phi.a hg
      simp [Phi.mul,Phi.add,Phi.sub,Phi.one,phi] at hh ⊢
      omega
    · have hh:=congrArg Phi.b hg
      simp [Phi.mul,Phi.add,Phi.sub,Phi.one,phi] at hh ⊢
      omega
  rw [hEq]
  exact positive_add_weak (by decide)
    (nn_add (nn_mul (Or.inr (by decide)) (nn_square _))
      (nn_mul (Or.inr (by decide)) (nn_square _)))

theorem neighbor_time_positive (v : Vec) (hv : dot v v=Phi.one) (hp : v.k.positive=true) (d : Fin 4) :
    (dot (nextFrame origin d.val).c0 v).positive=true := by
  have hx:=center_coord_gap_x hv
  have hy:=center_coord_gap_y hv
  have h0 : dot nearNorth v=phi.mul (v.k.add v.y) := by
    apply phi_ext <;> simp [nearNorth,dot,Phi.mul,Phi.add,Phi.sub,Phi.zero,phi] <;> omega
  have h1 : dot nearEast v=phi.mul (v.k.sub v.x) := by
    apply phi_ext <;> simp [nearEast,dot,Phi.mul,Phi.add,Phi.sub,Phi.zero,Phi.one,phi] <;> omega
  have h2 : dot nearSouth v=phi.mul (v.k.sub v.y) := by
    apply phi_ext <;> simp [nearSouth,dot,Phi.mul,Phi.add,Phi.sub,Phi.zero,Phi.one,phi] <;> omega
  have h3 : dot nearWest v=phi.mul (v.k.add v.x) := by
    apply phi_ext <;> simp [nearWest,dot,Phi.mul,Phi.add,Phi.sub,Phi.zero,phi] <;> omega
  have hc : ∀ e : Fin 4, e=0∨e=1∨e=2∨e=3 := by decide
  rcases hc d with rfl|rfl|rfl|rfl
  · change (dot (nextFrame origin 0).c0 v).positive=true
    rw [north_c,h0]
    exact positive_mul (by decide) (positive_sum_of_sq hp hy)
  · change (dot (nextFrame origin 1).c0 v).positive=true
    rw [east_c,h1]
    exact positive_mul (by decide) (positive_diff_of_sq hp hx)
  · change (dot (nextFrame origin 2).c0 v).positive=true
    rw [south_c,h2]
    exact positive_mul (by decide) (positive_diff_of_sq hp hy)
  · change (dot (nextFrame origin 3).c0 v).positive=true
    rw [west_c,h3]
    exact positive_mul (by decide) (positive_sum_of_sq hp hx)

def reduce (d : Fin 4) (v : Vec) : Vec := HyperbolicBugma.RoomSweep.inverseShift (boost d) v
theorem reduce_norm (d : Fin 4) (v : Vec) : dot (reduce d v) (reduce d v)=dot v v :=
  inverse_preserves_dot (boost d) (boost_gram d) v v

theorem reduce_time (d : Fin 4) (v : Vec) :
    (reduce d v).k=dot (nextFrame origin d.val).c0 v := by
  change (HyperbolicBugma.RoomSweep.inverseShift (boost d) v).k=dot (shift origin (boost d).c0) v
  change dot (boost d).c0 v=dot (shift unitFrame (boost d).c0) v
  rw [shift_unit]

theorem reduce_positive (d : Fin 4) {v : Vec} (hv : dot v v=Phi.one) (hp : v.k.positive=true) :
    (reduce d v).k.positive=true := by
  rw [reduce_time]
  exact neighbor_time_positive v hv hp d

def closer (v u : Vec) : Bool := (u.k.sub v.k).positive
def adj (u v : Vec) : Bool := (List.finRange 4).any (fun d => reduce d u==v)

theorem closer_trans {a b c : Vec} (h1 : closer a b=true) (h2 : closer b c=true) :
    closer a c=true := by
  unfold closer at *
  have h:=positive_add h1 h2
  have he : (b.k.sub a.k).add (c.k.sub b.k)=c.k.sub a.k := by
    apply phi_ext <;> simp [Phi.sub,Phi.add] <;> omega
  rwa [he] at h

theorem closer_irrefl (a : Vec) : closer a a=false := by
  unfold closer
  have he : a.k.sub a.k=Phi.zero := by apply phi_ext <;> simp [Phi.sub,Phi.zero]
  rw [he]
  decide

theorem decrease_stays {v w : Vec} {M : Nat} (h : (v.k.sub ⟨M,0⟩).positive=false)
    (hc : closer w v=true) : (w.k.sub ⟨M,0⟩).positive=false := by
  by_cases hw : (w.k.sub ⟨M,0⟩).positive=true
  · exfalso
    have hh:=positive_add hc hw
    have he : (v.k.sub w.k).add (w.k.sub ⟨M,0⟩)=v.k.sub ⟨M,0⟩ := by
      apply phi_ext <;> simp [Phi.sub,Phi.add] <;> omega
    rw [he,h] at hh
    contradiction
  · cases he:(w.k.sub ⟨M,0⟩).positive <;> simp_all

theorem candidate_improves {M : Nat} {v : Vec} (hm : v∈candidates M) (hne : v≠unitK) :
    ∃ w,w∈candidates M ∧ adj v w=true ∧ closer w v=true := by
  obtain ⟨hv,hp,hM⟩ := candidate_spec.mp hm
  obtain ⟨d,hd⟩:=improving_neighbor v hv hp hne
  let w:=reduce d v
  have hclose : closer w v=true := by unfold closer w; rwa [reduce_time]
  have hw := (candidate_spec (M:=M) (v:=w)).mpr
    ⟨by unfold w; rw [reduce_norm,hv],reduce_positive d hv hp,decrease_stays hM hclose⟩
  have ha : adj v w=true := by
    unfold adj; apply List.any_eq_true.mpr
    have hmem : ∀ d : Fin 4,d ∈ List.finRange 4 := by decide
    exact ⟨d,hmem d,beq_iff_eq.mpr rfl⟩
  exact ⟨w,hw,ha,hclose⟩

theorem follow_compose (F G : Frame) (ds : List (Fin 4)) :
    follow (compose F G) ds=compose F (follow G ds) := by
  induction ds generalizing G with
  | nil => rfl
  | cons d ds ih =>
    change follow (compose (compose F G) (boost d)) ds=compose F (follow (compose G (boost d)) ds)
    rw [compose_assoc,ih]

theorem follow_prepend (v w : Vec) (d : Fin 4)
    (h : reduce d v=w) {ds : List (Fin 4)} (he : (follow origin ds).c0=w) :
    (follow origin (d::ds)).c0=v := by
  have hshift : shift (boost d) w=v := by
    rw [←h]; exact inverseShift_right (boost d) v (boost_gram d)
  have ho : nextFrame origin d.val=boost d := by
    change compose unitFrame (boost d)=_
    exact compose_unit_left _
  change (follow (nextFrame origin d.val) ds).c0=v
  rw [ho,←compose_unit_right (boost d),follow_compose]
  change shift (boost d) (follow origin ds).c0=v
  rwa [he]

theorem path_reconstruct {ls : List Vec} {u w : Vec} {n : Nat}
    (p : DescentRouting.Path ls adj closer u w n)
    {ds : List (Fin 4)} (he : (follow origin ds).c0=w) :
    ∃ es : List (Fin 4), es.length=n+ds.length ∧ (follow origin es).c0=u := by
  induction p with
  | done _ => exact ⟨ds,by simp,he⟩
  | @cons u v w n hu ha hc hp ih =>
    obtain ⟨es,hlen,he⟩:=ih he
    obtain ⟨d,_,hd⟩:=List.any_eq_true.mp ha
    have he' : reduce d u=v := beq_iff_eq.mp hd
    exact ⟨d::es,by simp [hlen]; omega,follow_prepend u v d he' he⟩

/-- Every positive unit integral Lorentz center with bounded time
    coordinate is reached by a genuine finite sequence of the original
    four move generators. The length is bounded by the polynomial
    candidate count, not by a hypothetical real-arithmetic resolver. -/
theorem actual_center_with_word {v : Vec} {M : Nat} (hv : dot v v=Phi.one)
    (hp : v.k.positive=true) (hM : (v.k.sub ⟨M,0⟩).positive=false) :
    ∃ ds : List (Fin 4),ds.length≤(2*bound M+1)^6 ∧ (follow origin ds).c0=v := by
  have hm := candidate_spec.mpr ⟨hv,hp,hM⟩
  obtain ⟨n,hn,hpath⟩ := DescentRouting.finite_descent
    (ls:=candidates M) (adj:=adj) (closer:=closer) (target:=unitK)
    closer_trans closer_irrefl (fun v hm hne=> candidate_improves hm hne) hm
  obtain ⟨ds,hlen,he⟩ := path_reconstruct hpath (ds:=[]) rfl
  exact ⟨ds,by have h:=candidate_length M; simp at hlen; omega,he⟩

end HyperbolicBugma.CenterLattice

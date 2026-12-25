import BoundedCenterSearch
import StraightFrames

namespace HyperbolicBugma.ExactVoronoi
open HyperbolicBugma.Physical HyperbolicBugma.Periodic HyperbolicBugma.LocalGeometry
open HyperbolicBugma.RoomTransport HyperbolicBugma.StraightFrames
open HyperbolicBugma.AddressCoefficients HyperbolicBugma.CoefficientBound
open HyperbolicBugma.QuadraticOrder HyperbolicBugma.DistanceCoefficient HyperbolicBugma.BoundedCenterSearch

def T (v : Vec) : Phi := (⟨-1,1⟩ : Phi).mul v.k
def C : Phi := ⟨-4,3⟩

theorem nn_of_neg_false {p : Phi} (h : (pneg p).positive=false) : NN p := by
  rcases positive_trichotomy p with h'|h'|h'
  · exact Or.inl h'
  · exact Or.inr h'
  · simp_all

theorem neg_sub_swap (p q : Phi) : pneg (p.sub q)=q.sub p := by
  apply phi_ext <;> simp [pneg,Phi.zero,Phi.sub] <;> omega

theorem nn_sub_from_not_greater {p q : Phi} (h : (p.sub q).positive=false) :
    NN (q.sub p) := nn_of_neg_false (by rwa [neg_sub_swap])

theorem square_difference (p q : Phi) :
    (p.sub q).mul (p.add q)=(sq p).sub (sq q) := by
  unfold sq
  simp only [pmul_sub,pmul_add,psub_mul]
  apply phi_ext <;> simp [Phi.add,Phi.sub,pmul_comm] <;> omega

theorem positive_add_weak {p q : Phi} (hp : p.positive=true) (hq : NN q) :
    (p.add q).positive=true := by
  rcases hq with rfl|hq
  · rwa [nn_add_zero]
  · exact positive_add hp hq

theorem sides_sum (v : Vec) (hv : dot v v=Phi.one) :
    ((sq (T v)).sub (sq (phi.mul v.x))).add
      ((sq (T v)).sub (sq (phi.mul v.y)))=
      phi.sub (C.mul (sq v.k)) := by
  have hg := gram_center v hv
  have H : (sq (phi.mul v.x)).add (sq (phi.mul v.y))=
      phi.mul ((sq v.k).sub Phi.one) := by
    rw [sq_mul,sq_mul,←pmul_add]
    unfold sq
    rw [pmul_assoc]
    change phi.mul (phi.mul ((sq v.x).add (sq v.y)))=phi.mul ((sq v.k).sub Phi.one)
    rw [hg]
  have hT : sq (T v)=(⟨2,-1⟩ : Phi).mul (sq v.k) := by
    unfold T
    rw [sq_mul]
    rfl
  rw [hT]
  apply phi_ext
  · have hh := congrArg Phi.a H
    simp only [Phi.add,Phi.sub,Phi.mul,phi] at hh ⊢
    simp [C,Phi.one,Int.mul_add] at hh ⊢
    omega
  · have hh := congrArg Phi.b H
    simp only [Phi.add,Phi.sub,Phi.mul,phi] at hh ⊢
    simp [C,Phi.one,Int.mul_add] at hh ⊢
    omega

theorem side_bound (v : Vec) (hv : dot v v=Phi.one)
    (hx1 : NN ((T v).sub (phi.mul v.x))) (hx2 : NN ((T v).add (phi.mul v.x)))
    (hy1 : NN ((T v).sub (phi.mul v.y))) (hy2 : NN ((T v).add (phi.mul v.y))) :
    NN (phi.sub (C.mul (sq v.k))) := by
  have hx:=nn_mul hx1 hx2
  have hy:=nn_mul hy1 hy2
  rw [square_difference] at hx hy
  have h:=nn_add hx hy
  rwa [sides_sum v hv] at h

theorem side_strict_time (v : Vec) (hv : dot v v=Phi.one)
    (h : NN (phi.sub (C.mul (sq v.k)))) :
    (phi.sub v.k).positive=true := by
  rcases positive_trichotomy (v.k.sub phi) with he|he|he
  · exfalso
    have hk : v.k=phi := by
      apply phi_ext
      · have h := congrArg Phi.a he
        simp [Phi.sub,Phi.zero] at h; omega
      · have h := congrArg Phi.b he
        simp [Phi.sub,Phi.zero] at h; omega
    rw [hk] at h
    have hf : ¬NN (phi.sub (C.mul (sq phi))) := by unfold NN; decide
    exact hf h
  · exfalso
    have hTwo : ((⟨0,2⟩ : Phi)).positive=true := by decide
    have hp:=positive_add he hTwo
    have hEq : (v.k.sub phi).add ⟨0,2⟩=v.k.add phi := by
      apply phi_ext <;> simp [Phi.sub,Phi.add,phi] <;> omega
    rw [hEq] at hp
    have hp' := positive_mul he hp
    rw [square_difference] at hp'
    have hC : C.positive=true := by decide
    have hprod := positive_mul hC hp'
    rw [pmul_sub] at hprod
    have hsum := positive_add_weak hprod h
    have heq : ((C.mul (sq v.k)).sub (C.mul (sq phi))).add
        (phi.sub (C.mul (sq v.k)))=phi.sub (C.mul (sq phi)) := by
      apply phi_ext <;> simp [Phi.sub,Phi.add] <;> omega
    rw [heq] at hsum
    have hf : (phi.sub (C.mul (sq phi))).positive=false := by decide
    simp_all
  · rwa [neg_sub_swap] at he

def nearK (k : Phi) : Bool :=
    k.positive && (phi.sub k).positive &&
    !((conj k).sub Phi.one).positive && !((pneg (conj k)).sub Phi.one).positive

theorem nearK_checked :
    (phis 8).all (fun p => !nearK p || p==Phi.one)=true := by native_decide

theorem no_nonorigin_time {v : Vec} (hv : dot v v=Phi.one)
    (hp : v.k.positive=true) (hk : (phi.sub v.k).positive=true) :
    v.k=Phi.one := by
  have he := positive_add (show ((⟨2,0⟩ : Phi).sub phi).positive=true by decide) hk
  have heq : ((⟨2,0⟩ : Phi).sub phi).add (phi.sub v.k)=(⟨2,0⟩ : Phi).sub v.k := by
    apply phi_ext <;> simp [Phi.add,Phi.sub] <;> omega
  rw [heq] at he
  have hu := neg_positive_false he
  rw [neg_sub_swap] at hu
  have hb := center_time_coeff (M:=2) (by decide) hv hp hu
  have hh : pn v.k≤8 := by omega
  obtain ⟨hchi,hclo⟩:=conjugate_time_bound hv
  have hm := List.all_eq_true.mp nearK_checked v.k (phis_mem hh)
  simp [nearK,hp,hk,hchi,hclo] at hm
  exact hm

theorem origin_from_time_one {v : Vec} (hv : dot v v=Phi.one)
    (hk : v.k=Phi.one) : v=unitK := by
  have hg := gram_center v hv
  rw [hk] at hg
  have hs : (sq (phi.mul v.x)).add (sq (phi.mul v.y))=Phi.zero := by
    rw [sq_mul,sq_mul,←pmul_add]
    unfold sq
    rw [pmul_assoc]
    change phi.mul (phi.mul ((sq v.x).add (sq v.y)))=_
    rw [hg]
    decide
  have he := congrArg tr hs
  rw [tr_add] at he
  have h0 : tr Phi.zero=0 := by decide
  rw [h0] at he
  have hx := pn_le_trace_square (phi.mul v.x)
  have hy := pn_le_trace_square (phi.mul v.y)
  have hpx:=pn_unscale_phi v.x
  have hpy:=pn_unscale_phi v.y
  have hx' : pn v.x=0 := by omega
  have hy' : pn v.y=0 := by omega
  have hx0 : v.x=Phi.zero := by
    unfold pn at hx'
    apply phi_ext <;> simp [Phi.zero] <;> omega
  have hy0 : v.y=Phi.zero := by
    unfold pn at hy'
    apply phi_ext <;> simp [Phi.zero] <;> omega
  apply vec_ext
  · exact hk
  · exact hx0
  · exact hy0

def nearNorth : Vec := ⟨phi,Phi.zero,⟨-1,0⟩⟩
def nearEast : Vec := ⟨phi,Phi.one,Phi.zero⟩
def nearSouth : Vec := ⟨phi,Phi.zero,Phi.one⟩
def nearWest : Vec := ⟨phi,⟨-1,0⟩,Phi.zero⟩

theorem north_c : (nextFrame origin 0).c0=nearNorth := by decide
theorem east_c : (nextFrame origin 1).c0=nearEast := by decide
theorem south_c : (nextFrame origin 2).c0=nearSouth := by decide
theorem west_c : (nextFrame origin 3).c0=nearWest := by decide

theorem north_side (v : Vec) :
    (dot nearNorth v).sub v.k=(T v).add (phi.mul v.y) := by
  apply phi_ext <;> simp [nearNorth,T,dot,Phi.mul,Phi.sub,Phi.add,Phi.zero,phi] <;> omega
theorem east_side (v : Vec) :
    (dot nearEast v).sub v.k=(T v).sub (phi.mul v.x) := by
  apply phi_ext <;> simp [nearEast,T,dot,Phi.mul,Phi.sub,Phi.add,Phi.zero,Phi.one,phi] <;> omega
theorem south_side (v : Vec) :
    (dot nearSouth v).sub v.k=(T v).sub (phi.mul v.y) := by
  apply phi_ext <;> simp [nearSouth,T,dot,Phi.mul,Phi.sub,Phi.add,Phi.zero,Phi.one,phi] <;> omega
theorem west_side (v : Vec) :
    (dot nearWest v).sub v.k=(T v).add (phi.mul v.x) := by
  apply phi_ext <;> simp [nearWest,T,dot,Phi.mul,Phi.sub,Phi.add,Phi.zero,phi] <;> omega

/-- Exact Voronoi descent for the original four lattice moves: every
    positive unit integral Lorentz vector other than the origin admits
    a neighboring tile center strictly closer to it than the origin.
    No continuum tiling covering theorem is used in this local fact. -/
theorem improving_neighbor (v : Vec) (hv : dot v v=Phi.one)
    (hp : v.k.positive=true) (hne : v≠unitK) :
    ∃ d : Fin 4, (v.k.sub (dot (nextFrame origin d.val).c0 v)).positive=true := by
  apply Classical.byContradiction
  intro h
  have hno (d : Fin 4) : (v.k.sub (dot (nextFrame origin d.val).c0 v)).positive=false := by
    cases he : (v.k.sub (dot (nextFrame origin d.val).c0 v)).positive
    · rfl
    · exact False.elim (h ⟨d,he⟩)
  have hn := nn_sub_from_not_greater (hno 0)
  have he := nn_sub_from_not_greater (hno 1)
  have hs := nn_sub_from_not_greater (hno 2)
  have hw := nn_sub_from_not_greater (hno 3)
  change NN ((dot (nextFrame origin 0).c0 v).sub v.k) at hn
  change NN ((dot (nextFrame origin 1).c0 v).sub v.k) at he
  change NN ((dot (nextFrame origin 2).c0 v).sub v.k) at hs
  change NN ((dot (nextFrame origin 3).c0 v).sub v.k) at hw
  rw [north_c,north_side] at hn
  rw [east_c,east_side] at he
  rw [south_c,south_side] at hs
  rw [west_c,west_side] at hw
  have hbound := side_bound v hv he hw hs hn
  exact hne (origin_from_time_one hv (no_nonorigin_time hv hp (side_strict_time v hv hbound)))

end HyperbolicBugma.ExactVoronoi

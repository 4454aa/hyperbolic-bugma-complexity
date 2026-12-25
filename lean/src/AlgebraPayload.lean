import CoefficientBound
import ContactBound

/-! Explicit coefficient magnitudes of every stored quadratic coefficient
and radical root used by the original exact-contact algorithm. The sign
comparators themselves contain only a constant number of operations. -/
namespace HyperbolicBugma.AlgebraPayload
open HyperbolicBugma.Physical HyperbolicBugma.LocalGeometry HyperbolicBugma.RoomSweep
open HyperbolicBugma.CoefficientBound HyperbolicBugma.ContactBound

theorem pn_neg (x : Phi) : pn (neg x)=pn x := by
  unfold pn neg
  simp

theorem pn_scale (x : Phi) (k : Int) : pn (scale x k)=pn x*k.natAbs := by
  unfold pn scale
  simp [Int.natAbs_mul,Nat.add_mul]

theorem pn_phi : pn phi=1 := by decide
theorem pn_invphi : pn (⟨1,-1⟩ : Phi)=2 := by decide
theorem pn_K : pn ((⟨2,0⟩ : Phi).sub phi)=3 := by decide

theorem vk_bound (v : Vec) : pn v.k≤vn v := by unfold vn; omega
theorem vx_bound (v : Vec) : pn v.x≤vn v := by unfold vn; omega
theorem vy_bound (v : Vec) : pn v.y≤vn v := by unfold vn; omega

theorem dot_bound (u v : Vec) : pn (dot u v)≤10*vn u*vn v := by
  unfold dot
  have h1 := pn_mul u.k v.k
  have h2 := pn_mul u.x v.x
  have h3 := pn_mul u.y v.y
  have h4 := pn_add (u.x.mul v.x) (u.y.mul v.y)
  have h5 := pn_mul phi ((u.x.mul v.x).add (u.y.mul v.y))
  have h6 := pn_sub (u.k.mul v.k) (phi.mul ((u.x.mul v.x).add (u.y.mul v.y)))
  rw [pn_phi] at h5
  have hk : 2*pn u.k*pn v.k≤2*vn u*vn v :=
    Nat.mul_le_mul (Nat.mul_le_mul_left 2 (vk_bound u)) (vk_bound v)
  have hx : 2*pn u.x*pn v.x≤2*vn u*vn v :=
    Nat.mul_le_mul (Nat.mul_le_mul_left 2 (vx_bound u)) (vx_bound v)
  have hy : 2*pn u.y*pn v.y≤2*vn u*vn v :=
    Nat.mul_le_mul (Nat.mul_le_mul_left 2 (vy_bound u)) (vy_bound v)
  change pn ((u.k.mul v.k).sub (phi.mul ((u.x.mul v.x).add (u.y.mul v.y))))≤_
  have he : 10*vn u*vn v=5*(2*vn u*vn v) := by rw [←Nat.mul_assoc,←Nat.mul_assoc]
  rw [he]
  omega

theorem inverse_bound (F : Frame) (v : Vec) : vn (inverseShift F v)≤90*fn F*vn v := by
  have hk := dot_bound F.c0 v
  have hx := dot_bound F.c1 v
  have hy := dot_bound F.c2 v
  have h1 := pn_mul (⟨1,-1⟩ : Phi) (dot F.c1 v)
  have h2 := pn_mul (⟨1,-1⟩ : Phi) (dot F.c2 v)
  rw [pn_invphi] at h1 h2
  have k := Nat.mul_le_mul_right (vn v) (Nat.mul_le_mul_left 10 (show vn F.c0≤fn F by unfold fn; omega))
  have x := Nat.mul_le_mul_right (vn v) (Nat.mul_le_mul_left 10 (show vn F.c1≤fn F by unfold fn; omega))
  have y := Nat.mul_le_mul_right (vn v) (Nat.mul_le_mul_left 10 (show vn F.c2≤fn F by unfold fn; omega))
  change pn (dot F.c0 v)+pn ((⟨1,-1⟩:Phi).mul (dot F.c1 v))+pn ((⟨1,-1⟩:Phi).mul (dot F.c2 v))≤_
  have he : 90*fn F*vn v=9*(10*fn F*vn v) := by rw [←Nat.mul_assoc,←Nat.mul_assoc]
  rw [he]
  omega

theorem initial_step_bound (v : Vec) :
    vn (⟨phi.mul (v.k.sub v.y),v.x,(phi.mul v.y).sub v.k⟩ : Vec)≤4*vn v := by
  have h1 := pn_sub v.k v.y
  have h2 := pn_mul phi (v.k.sub v.y)
  have h3 := pn_mul phi v.y
  have h4 := pn_sub (phi.mul v.y) v.k
  rw [pn_phi] at h2 h3
  unfold vn
  simp only
  omega

theorem initial_bound (k : Nat) : vn (initial k)≤4^k := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [initial,Nat.pow_succ,Nat.mul_comm]
    exact Nat.le_trans (initial_step_bound (initial k)) (Nat.mul_le_mul_left 4 ih)

def polyBound (M : Nat) (p : Poly) : Prop := pn p.a≤M ∧ pn p.b≤M ∧ pn p.c≤M

def rootBound (M : Nat) (r : Root) : Prop :=
  pn r.n≤M ∧ pn r.d≤M ∧ pn r.D≤M ∧ r.s.natAbs≤1

theorem coefficient_bound (i : Nat) (s : Int) (hs : s.natAbs≤1) (v : Vec) :
    pn (((⟨2,0⟩ : Phi).sub phi).mul v.k |>.add (scale (if i=1 then v.x else v.y) s))≤7*vn v := by
  have hk := pn_mul ((⟨2,0⟩ : Phi).sub phi) v.k
  rw [pn_K] at hk
  have hv : pn (if i=1 then v.x else v.y)≤vn v := by split; exact vx_bound v; exact vy_bound v
  have hh := pn_scale (if i=1 then v.x else v.y) s
  have hg := Nat.mul_le_mul hv hs
  have ha := pn_add (((⟨2,0⟩ : Phi).sub phi).mul v.k) (scale (if i=1 then v.x else v.y) s)
  have hkv := vk_bound v
  simp at hg
  omega

theorem X0_bound (v : Vec) :
    vn (⟨v.k.mul phi,Phi.zero,neg (v.y.mul phi)⟩ : Vec)≤2*vn v := by
  have hk := pn_mul v.k phi
  have hy := pn_mul v.y phi
  rw [pn_phi,Nat.mul_one] at hk hy
  unfold vn
  simp only [pn_neg]
  have hz : pn Phi.zero=0 := by decide
  simp only [hz]
  omega

theorem X1_bound (v : Vec) :
    vn (⟨Phi.zero,scale v.k 2,Phi.zero⟩ : Vec)≤2*vn v := by
  unfold vn
  have hz : pn Phi.zero=0 := by decide
  simp only [hz,pn_scale]
  have h : (2:Int).natAbs=2 := by decide
  rw [h]
  omega

theorem X2_bound (v : Vec) : vn (⟨v.k,Phi.zero,v.y⟩ : Vec)≤2*vn v := by
  unfold vn
  have hz : pn Phi.zero=0 := by decide
  simp only [hz]
  omega

def contactBudget (F : Frame) (k : Nat) := 1260*fn F*4^k

theorem contactPolys_bound (F : Frame) (k : Nat) (p : Poly) (hp : p∈contactPolys F k) :
    polyBound (contactBudget F k) p := by
  let v := initial k
  let X0 : Vec := ⟨v.k.mul phi,Phi.zero,neg (v.y.mul phi)⟩
  let X1 : Vec := ⟨Phi.zero,scale v.k 2,Phi.zero⟩
  let X2 : Vec := ⟨v.k,Phi.zero,v.y⟩
  let Y0 := inverseShift F X0
  let Y1 := inverseShift F X1
  let Y2 := inverseShift F X2
  have hX0 : vn X0≤2*4^k := Nat.le_trans (X0_bound v) (Nat.mul_le_mul_left 2 (initial_bound k))
  have hX1 : vn X1≤2*4^k := Nat.le_trans (X1_bound v) (Nat.mul_le_mul_left 2 (initial_bound k))
  have hX2 : vn X2≤2*4^k := Nat.le_trans (X2_bound v) (Nat.mul_le_mul_left 2 (initial_bound k))
  have hY0 := Nat.le_trans (inverse_bound F X0) (Nat.mul_le_mul_left (90*fn F) hX0)
  have hY1 := Nat.le_trans (inverse_bound F X1) (Nat.mul_le_mul_left (90*fn F) hX1)
  have hY2 := Nat.le_trans (inverse_bound F X2) (Nat.mul_le_mul_left (90*fn F) hX2)
  unfold contactPolys at hp
  dsimp only at hp
  obtain ⟨i,hi,hpi⟩ := List.mem_flatMap.mp hp
  obtain ⟨s,hs,hp⟩ := List.mem_map.mp hpi
  have hs' : s.natAbs≤1 := by
    simp at hs
    rcases hs with hs|hs <;> subst s <;> decide
  subst p
  have h0 := coefficient_bound i s hs' Y0
  have h1 := coefficient_bound i s hs' Y1
  have h2 := coefficient_bound i s hs' Y2
  have He : 7*(90*fn F*(2*4^k))=contactBudget F k := by
    unfold contactBudget
    calc
      _ = (7*90*2)*fn F*4^k := by ac_rfl
      _ = _ := rfl
  exact ⟨Nat.le_trans h0 (He ▸ Nat.mul_le_mul_left 7 hY0),
    Nat.le_trans h1 (He ▸ Nat.mul_le_mul_left 7 hY1),
    Nat.le_trans h2 (He ▸ Nat.mul_le_mul_left 7 hY2)⟩

end HyperbolicBugma.AlgebraPayload

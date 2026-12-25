import TailSeparation
namespace HyperbolicBugma.Periodic
open HyperbolicBugma.Physical HyperbolicBugma.LocalGeometry

def pneg (x : Phi) := Phi.zero.sub x
def vneg (v : Vec) := Vec.scale ⟨-1,0⟩ v

theorem phi_ext {a b : Phi} (h1 : a.a=b.a) (h2 : a.b=b.b) : a=b := by
  cases a; cases b; simp_all
theorem vec_ext {a b : Vec} (h1 : a.k=b.k) (h2 : a.x=b.x) (h3 : a.y=b.y) : a=b := by
  cases a; cases b; simp_all

theorem padd_comm (a b : Phi) : a.add b=b.add a := by
  apply phi_ext <;> simp [Phi.add] <;> omega
theorem padd_assoc (a b c : Phi) : (a.add b).add c=a.add (b.add c) := by
  apply phi_ext <;> simp [Phi.add] <;> omega
theorem pmul_comm (a b : Phi) : a.mul b=b.mul a := by
  apply phi_ext <;> simp [Phi.mul,Int.mul_comm] <;> omega
theorem pmul_assoc (a b c : Phi) : (a.mul b).mul c=a.mul (b.mul c) := by
  apply phi_ext <;> simp [Phi.mul,Int.add_mul,Int.mul_add,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm] <;> omega
theorem pmul_add (a b c : Phi) : a.mul (b.add c)=(a.mul b).add (a.mul c) := by
  apply phi_ext <;> simp [Phi.mul,Phi.add,Int.mul_add] <;> omega
theorem padd_mul (a b c : Phi) : (a.add b).mul c=(a.mul c).add (b.mul c) := by
  rw [pmul_comm,pmul_add] -- corrected below
  rw [pmul_comm c a,pmul_comm c b]
theorem pmul_sub (a b c : Phi) : a.mul (b.sub c)=(a.mul b).sub (a.mul c) := by
  apply phi_ext <;> simp [Phi.mul,Phi.sub,Int.mul_sub] <;> omega

theorem dot_scale_left (c : Phi) (a b : Vec) : dot (Vec.scale c a) b = c.mul (dot a b) := by
  unfold dot Vec.scale
  simp only [pmul_sub,pmul_add,pmul_assoc]
  have h (x : Phi) : phi.mul (c.mul x)=c.mul (phi.mul x) := by
    rw [← pmul_assoc,pmul_comm phi c,pmul_assoc]
  rw [h,h]

theorem dot_scale_right (c : Phi) (a b : Vec) : dot a (Vec.scale c b)=c.mul (dot a b) := by
  rw [TailSeparation.dot_swap,dot_scale_left,TailSeparation.dot_swap b a]

theorem dot_add_right (a b c : Vec) : dot a (b.add c)=(dot a b).add (dot a c) := by
  rw [TailSeparation.dot_swap,TailSeparation.dot_add_left,TailSeparation.dot_swap b a,TailSeparation.dot_swap c a]

theorem dot_shift (F : Frame) (a b : Vec)
    (hg : gramValid F=true) : dot (shift F a) (shift F b)=dot a b := by
  have ⟨g00,g11,g22,g01,g02,g12⟩ := of_decide_eq_true hg
  have g10 := (TailSeparation.dot_swap F.c1 F.c0).trans g01
  have g20 := (TailSeparation.dot_swap F.c2 F.c0).trans g02
  have g21 := (TailSeparation.dot_swap F.c2 F.c1).trans g12
  unfold shift
  simp only [TailSeparation.dot_add_left,dot_add_right,dot_scale_left,dot_scale_right,g00,g11,g22,g01,g02,g12,g10,g20,g21]
  apply phi_ext <;> simp [dot,Phi.add,Phi.sub,Phi.mul,Phi.one,Phi.zero,phi,Int.neg_mul,Int.mul_neg,Int.add_mul,Int.mul_add,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm] <;> omega

theorem shift_add (F : Frame) (a b : Vec) : shift F (a.add b)=(shift F a).add (shift F b) := by
  apply vec_ext <;> apply phi_ext <;>
  simp [shift,Vec.add,Vec.scale,Phi.mul,Phi.add,Int.add_mul,Int.mul_add] <;> omega

theorem shift_sub (F : Frame) (a b : Vec) : shift F (Vec.sub a b)=Vec.sub (shift F a) (shift F b) := by
  apply vec_ext <;> apply phi_ext <;>
  simp [shift,Vec.sub,Vec.add,Vec.scale,Phi.mul,Phi.add,Phi.sub,Int.sub_mul,Int.mul_sub] <;> omega

theorem shift_scale (F : Frame) (c : Phi) (a : Vec) :
    shift F (Vec.scale c a)=Vec.scale c (shift F a) := by
  apply vec_ext <;>
  simp only [shift,Vec.scale,Vec.add,pmul_add,pmul_assoc]

def compose (F H : Frame) : Frame := ⟨shift F H.c0,shift F H.c1,shift F H.c2⟩
theorem shift_compose (F H : Frame) (a : Vec) : shift F (shift H a) = shift (compose F H) a := by
  change shift F (((Vec.scale a.k H.c0).add (Vec.scale a.x H.c1)).add (Vec.scale a.y H.c2)) = _
  simp only [shift_add,shift_scale]
  rfl

def unitFrame : Frame := ⟨⟨Phi.one,Phi.zero,Phi.zero⟩,⟨Phi.zero,Phi.one,Phi.zero⟩,⟨Phi.zero,Phi.zero,Phi.one⟩⟩
theorem shift_unit (a : Vec) : shift unitFrame a=a := by
  apply vec_ext <;> apply phi_ext <;> simp [unitFrame,shift,Vec.add,Vec.scale,Phi.mul,Phi.add,Phi.one,Phi.zero]

def inverse : Frame :=
  let invPhi : Phi := ⟨-1,1⟩
  ⟨⟨frame.c0.k,pneg (invPhi.mul frame.c1.k),pneg (invPhi.mul frame.c2.k)⟩,
    ⟨pneg (phi.mul frame.c0.x),frame.c1.x,frame.c2.x⟩,
    ⟨pneg (phi.mul frame.c0.y),frame.c1.y,frame.c2.y⟩⟩

theorem inverse_l : compose inverse frame=unitFrame := by native_decide
theorem inverse_r : compose frame inverse=unitFrame := by native_decide
theorem shift_inverse_l (a : Vec) : shift inverse (shift frame a)=a := by rw [shift_compose,inverse_l,shift_unit]
theorem shift_inverse_r (a : Vec) : shift frame (shift inverse a)=a := by rw [shift_compose,inverse_r,shift_unit]

theorem shift_injective {a b : Vec} (h : shift frame a=shift frame b) : a=b := by
  have hh := congrArg (shift inverse) h
  simpa [shift_inverse_l] using hh

theorem shift_forward (a b : Vec) : forward (shift frame a) (shift frame b)=forward a b := by
  simp [forward,dot_shift frame a b frame_gram]

theorem dot_inverse_shift (a b : Vec) : dot a (shift frame b)=dot (shift inverse a) b := by
  have h := dot_shift frame (shift inverse a) b frame_gram
  rw [shift_inverse_r] at h
  exact h

def iterate (F : Frame) : Nat→Vec→Vec
  | 0,x=>x
  | n+1,x=>shift F (iterate F n x)

theorem iterate_add (F : Frame) (m n : Nat) (a : Vec) :
    iterate F (m+n) a=iterate F m (iterate F n a) := by
  induction m with
  | zero => simp [iterate]
  | succ m ih => rw [show m+1+n=m+n+1 by omega,iterate,ih,iterate]

theorem iterate_forward (n : Nat) (a b : Vec) : forward (iterate frame n a) (iterate frame n b)=forward a b := by
  induction n with
  | zero => rfl
  | succ n ih => simp [iterate,shift_forward,ih]

theorem iterate_shift (F : Frame) (n : Nat) (a : Vec) :
    iterate F n (shift F a)=shift F (iterate F n a) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [iterate,ih]

theorem iterate_inverse (n : Nat) (a b : Vec) :
    forward a (iterate frame n b)=forward (iterate inverse n a) b := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    simp only [iterate,forward] at *
    rw [dot_inverse_shift]
    have h := ih (shift inverse a)
    rw [h,iterate_shift]

end HyperbolicBugma.Periodic

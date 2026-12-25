import LocalGeometry

namespace HyperbolicBugma.TailSeparation
open HyperbolicBugma.Physical HyperbolicBugma.LocalGeometry

/-- A stronger coefficient cone than the real positive cone. All finite
    separation data lie here, making arbitrary extension a linear induction. -/
def Cone (x : Phi) : Prop := 0≤x.a ∧ x.a≤x.b
def LE (x y : Phi) : Prop := x.a≤y.a ∧ x.b≤y.b
def Strict (x y : Phi) : Prop := x.a<y.a ∧ x.b<y.b

theorem cone_add {x y : Phi} (hx : Cone x) (hy : Cone y) : Cone (x.add y) := by
  unfold Cone at *
  simp [Phi.add]
  omega

theorem cone_phi {x : Phi} (hx : Cone x) : Cone (phi.mul x) := by
  unfold Cone at *
  simp [phi,Phi.mul]
  omega

theorem phi_grows {x : Phi} (hx : Cone x) : LE x (phi.mul x) := by
  unfold Cone LE at *
  simp [Phi.mul,phi]
  omega

theorem add_grows {x y : Phi} (hy : Cone y) : LE x (x.add y) := by
  unfold Cone LE at *
  simp [Phi.add]
  omega

theorem le_trans {a b c : Phi} (h1 : LE a b) (h2 : LE b c) : LE a c := by
  unfold LE at *; omega

theorem strict_trans {a b c : Phi} (h1 : Strict a b) (h2 : LE b c) : Strict a c := by
  unfold Strict LE at *; omega

theorem strict_positive {a b : Phi} (h : Strict a b) : (b.sub a).positive=true := by
  unfold Strict at h
  have hp : 0 < b.a-a.a := by omega
  have hq : 0 < b.b-a.b := by omega
  simp [Phi.positive,Phi.sub,show 0≤2*(b.a-a.a)+(b.b-a.b) by omega,
    show 0≤b.b-a.b by omega,show 0<2*(b.a-a.a)+(b.b-a.b) by omega]

/-- One exact hyperbolic lattice step on a center and its outgoing tangent:
    if u=q−φp, then the next pair is (φp+u, φ(p+u)). -/
def advance (r : Vec×Vec) : Vec×Vec :=
  ((Vec.scale phi r.1).add r.2,Vec.scale phi (r.1.add r.2))
def ray : Nat → Vec×Vec → Vec×Vec
  | 0,r => r
  | n+1,r => advance (ray n r)

def scalarAdvance (q : Phi×Phi) : Phi×Phi :=
  ((phi.mul q.1).add q.2,phi.mul (q.1.add q.2))

theorem phi_mul_add (a b : Phi) : phi.mul (a.add b) = (phi.mul a).add (phi.mul b) := by
  cases a; cases b
  simp [phi,Phi.add,Phi.mul]
  omega

theorem dot_add_left (a b z : Vec) : dot (a.add b) z = (dot a z).add (dot b z) := by
  cases a; cases b; cases z
  simp only [Vec.add,dot,Phi.mul,Phi.add,Phi.sub,phi]
  congr 1 <;> simp only [Int.add_mul,Int.mul_add,Int.mul_sub,Int.sub_mul,Int.zero_mul,Int.one_mul,Int.add_zero,Int.zero_add]
  all_goals omega

theorem dot_phi_left (a z : Vec) : dot (Vec.scale phi a) z = phi.mul (dot a z) := by
  cases a; cases z
  simp only [Vec.scale,dot,Phi.mul,Phi.add,Phi.sub,phi]
  congr 1 <;> simp only [Int.add_mul,Int.mul_add,Int.mul_sub,Int.sub_mul,Int.zero_mul,Int.one_mul,Int.add_zero,Int.zero_add]
  all_goals omega

theorem dot_swap (a b : Vec) : dot a b=dot b a := by
  cases a; cases b
  simp only [dot,Phi.mul,Phi.add,Phi.sub,phi]
  congr 1 <;> simp only [Int.mul_comm] <;> omega

theorem dot_advance (r : Vec×Vec) (z : Vec) :
    (dot (advance r).1 z,dot (advance r).2 z)=
    scalarAdvance (dot r.1 z,dot r.2 z) := by
  simp [advance,scalarAdvance,dot_add_left,dot_phi_left]

theorem scalar_cone {x y : Phi} (hx : Cone x) (hy : Cone y) :
    Cone (scalarAdvance (x,y)).1 ∧ Cone (scalarAdvance (x,y)).2 :=
  ⟨cone_add (cone_phi hx) hy,cone_phi (cone_add hx hy)⟩

theorem scalar_growth {x y : Phi} (hx : Cone x) (hy : Cone y) :
    LE x (scalarAdvance (x,y)).1 ∧ LE y (scalarAdvance (x,y)).2 := by
  constructor
  · exact le_trans (phi_grows hx) (add_grows hy)
  · have h : LE y (x.add y) := by unfold LE Cone at *; simp [Phi.add]; omega
    exact le_trans h (phi_grows (cone_add hx hy))

theorem ray_cone_growth (n : Nat) (r : Vec×Vec) (z : Vec)
    (hp : Cone (dot r.1 z)) (hu : Cone (dot r.2 z)) :
    Cone (dot (ray n r).1 z) ∧ Cone (dot (ray n r).2 z) ∧
      LE (dot r.1 z) (dot (ray n r).1 z) ∧ LE (dot r.2 z) (dot (ray n r).2 z) := by
  induction n with
  | zero => exact ⟨hp,hu,⟨Int.le_refl _,Int.le_refl _⟩,⟨Int.le_refl _,Int.le_refl _⟩⟩
  | succ n ih =>
    obtain ⟨ha,hb,hc,hd⟩ := ih
    have hh := dot_advance (ray n r) z
    have h1 := congrArg Prod.fst hh
    have h2 := congrArg Prod.snd hh
    obtain ⟨hA,hB⟩ := scalar_cone ha hb
    obtain ⟨hC,hD⟩ := scalar_growth ha hb
    change dot (advance (ray n r)).1 z = (scalarAdvance (dot (ray n r).1 z,dot (ray n r).2 z)).1 at h1
    change dot (advance (ray n r)).2 z = (scalarAdvance (dot (ray n r).1 z,dot (ray n r).2 z)).2 at h2
    simp only [ray]
    rw [h1,h2]
    exact ⟨hA,hB,le_trans hc hC,le_trans hd hD⟩

/-- No future center on a certified tail hits a protected point. -/
theorem ray_separated (n : Nat) (r : Vec×Vec) (z : Vec) (bound : Phi)
    (hp : Cone (dot r.1 z)) (hu : Cone (dot r.2 z))
    (h : Strict bound (dot r.1 z)) :
    ((dot (ray n r).1 z).sub bound).positive=true :=
  strict_positive (strict_trans h (ray_cone_growth n r z hp hu).2.2.1)

/-- Two arbitrary outward extensions remain mutually separated. -/
theorem two_rays_separated (n m : Nat) (r s : Vec×Vec) (bound : Phi)
    (h00 : Cone (dot r.1 s.1)) (h01 : Cone (dot r.1 s.2))
    (h10 : Cone (dot r.2 s.1)) (h11 : Cone (dot r.2 s.2))
    (h : Strict bound (dot r.1 s.1)) :
    ((dot (ray n r).1 (ray m s).1).sub bound).positive=true := by
  obtain ⟨ha,_,hc,_⟩ := ray_cone_growth n r s.1 h00 h10
  obtain ⟨hb,_,_,_⟩ := ray_cone_growth n r s.2 h01 h11
  rw [dot_swap] at ha hb
  have hh : Strict bound (dot s.1 (ray n r).1) := by rw [dot_swap]; exact strict_trans h hc
  have hsep := ray_separated m s (ray n r).1 bound ha hb hh
  rw [dot_swap] at hsep
  exact hsep

end HyperbolicBugma.TailSeparation

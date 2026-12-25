import AnnulusAngle
import AnnulusJoins

namespace HyperbolicBugma.AnnulusCanonicalStep
open HyperbolicBugma.RationalDisk HyperbolicBugma.RationalHyperboloid
open HyperbolicBugma.RadialMetric HyperbolicBugma.AnnulusAngle HyperbolicBugma.AnnulusJoins
open HyperbolicBugma.AnnulusSteps HyperbolicBugma.CyclicChord HyperbolicBugma.QuarterChord HyperbolicBugma.BoxSeparation

def ChartClose (p r : RationalPoint) : Prop :=
  2*hnum p r≤4*hden p r

def diskAt (a b R : Int) (hb : 0<b) (hR : 1≤R) : DiskPoint :=
  radial (angle a b hb) R hR

def pointAt (a b R : Int) (hb : 0<b) (hR : 1≤R) : RationalPoint :=
  cayley (diskAt a b R hb hR)

theorem chartClose_symm {p r : RationalPoint} (h : ChartClose p r) : ChartClose r p := by
  unfold ChartClose at *
  have he : hden p r=hden r p := by unfold hden; ac_rfl
  have hn : hnum p r=hnum r p := by
    unfold hnum
    rw [show (p.x*r.d-r.x*p.d)=-(r.x*p.d-p.x*r.d) by omega,
      show (p.y*r.d-r.y*p.d)=-(r.y*p.d-p.y*r.d) by omega]
    simp only [Int.neg_mul,Int.mul_neg,Int.neg_neg]
    have hf : 2*p.y*r.y*p.d*r.d=2*r.y*p.y*r.d*p.d := by ac_rfl
    rw [hf]
  rwa [←he,←hn]

theorem qindex_next_same {a b : Int} (hb : 0<b) (hr : qrem a b+1<b) :
    qindex (a+1) b=qindex a b ∧ qrem (a+1) b=qrem a b+1 := by
  have h := Int.ediv_add_emod a b
  obtain ⟨h0,_⟩ := rem_bounds a b hb
  have h' := (Int.ediv_emod_unique (a:=a+1) (b:=b) (r:=qrem a b+1) (q:=a/b) hb).mpr
    ⟨by unfold qrem; omega,by omega,hr⟩
  unfold qindex qrem
  rw [h'.1,h'.2]
  simp [qrem]

theorem qindex_next_boundary {a b : Int} (hb : 0<b) (hr : qrem a b+1=b) :
    (a+1)/b=a/b+1 ∧ qrem (a+1) b=0 := by
  have h := Int.ediv_add_emod a b
  have h' := (Int.ediv_emod_unique (a:=a+1) (b:=b) (r:=0) (q:=a/b+1) hb).mpr
    ⟨by rw [Int.mul_add,Int.mul_one]; unfold qrem at hr; omega,by omega,hb⟩
  exact h'

theorem qindex_succ_boundary {a b : Int} (hb : 0<b) (hr : qrem a b+1=b) :
    qindex (a+1) b=(qindex a b+1)%4 := by
  have h:= (qindex_next_boundary hb hr).1
  unfold qindex
  rw [h,Int.add_emod]
  have h0 := Int.emod_nonneg (a/b) (by decide : (4:Int)≠0)
  have h1 := Int.emod_lt_of_pos (a/b) (by decide : 0<(4:Int))
  have hfin : ∀ i : Fin 4, (((i.val:Int)+1)%4).toNat=(i.val+1)%4 := by decide
  have hi : ((a/b)%4:Int)=(((a/b)%4).toNat:Int) := (Int.toNat_of_nonneg h0).symm
  rw [show (1:Int)%4=1 by decide,hi]
  exact hfin ⟨((a/b)%4).toNat,by omega⟩

theorem rotate_succ_mod (j : Nat) (h : j<4) (u : CirclePoint) :
    rotate ((j+1)%4) u=rotate (j+1) u := by
  have hcases : j=0∨j=1∨j=2∨j=3 := by omega
  rcases hcases with rfl|rfl|rfl|rfl
  · rfl
  · rfl
  · rfl
  · change u=rotate 4 u
    exact (rotate_four u).symm

theorem boundary_circle_fields (b : Int) (hb : 0<b) :
    let u:=firstQuadrant b b hb
    let v:=rotate 1 (firstQuadrant 0 b hb)
    u.x=2*v.x ∧ u.y=2*v.y ∧ u.d=2*v.d := by
  dsimp [firstQuadrant,rotate,rot]
  constructor
  · simp
  · constructor
    · simp only [Int.mul_zero,Int.sub_zero]
      ac_rfl
    · omega

theorem circle_chord_scale_two {u v w : CirclePoint}
    (hx : v.x=2*w.x) (hy : v.y=2*w.y) (hd : v.d=2*w.d) :
    circleChord u v=4*circleChord u w := by
  unfold circleChord
  rw [hx,hy,hd]
  have h (a b : Int) : a*2*b=2*(a*b) := by ac_rfl
  rw [show u.x*(2*w.d)=2*(u.x*w.d) by ac_rfl,
    show u.y*(2*w.d)=2*(u.y*w.d) by ac_rfl,Int.mul_assoc 2,Int.mul_assoc 2]
  rw [←Int.mul_sub,←Int.mul_sub,Int.mul_add]
  congr 1 <;> rw [show (4:Int)=2*2 by decide] <;> ac_rfl

theorem boundary_unscaled_step (R b : Int) (hR : 1≤R) (hb : 0<b) (hRb : R≤b) :
    ChartClose (cayley (radial (firstQuadrant (b-1) b hb) R hR))
      (cayley (radial (rotate 1 (firstQuadrant 0 b hb)) R hR)) := by
  let u:=firstQuadrant (b-1) b hb
  let v:=firstQuadrant b b hb
  let w:=rotate 1 (firstQuadrant 0 b hb)
  have h:=same_quarter_unit_step R (b-1) b hR hb hRb (by omega) (by omega)
  have he : b-1+1=b := by omega
  rw [he] at h
  have hc:=disk_close_converse _ _ h
  change 2*chord (radial u R hR) (radial v R hR)≤gap (radial u R hR)*gap (radial v R hR) at hc
  obtain ⟨hx,hy,hd⟩ := boundary_circle_fields b hb
  change v.x=2*w.x at hx
  change v.y=2*w.y at hy
  change v.d=2*w.d at hd
  rw [radial_chord,radial_gap_product,circle_chord_scale_two hx hy hd,hd] at hc
  simp only [Int.sub_self,Int.mul_zero,Int.zero_mul,Int.zero_add] at hc
  apply disk_close
  rw [radial_chord,radial_gap_product]
  simp only [Int.sub_self,Int.mul_zero,Int.zero_mul,Int.zero_add]
  have hl : 2*((R*R-1)*(R*R-1)*(4*circleChord u w))=4*(2*((R*R-1)*(R*R-1)*circleChord u w)) := by ac_rfl
  have hr : 16*R*R*(u.d*(2*w.d)*(u.d*(2*w.d)))=4*(16*R*R*(u.d*w.d*(u.d*w.d))) := by rw [show (4:Int)=2*2 by decide]; ac_rfl
  rw [hl,hr] at hc
  change 2*((R*R-1)*(R*R-1)*circleChord u w)≤16*R*R*(u.d*w.d*(u.d*w.d))
  omega

/-- For canonical modulo-four rational angular coordinates, incrementing
    the integer numerator by one is a genuine chart-close move, even
    at the unique representation change at a quadrant boundary. -/
theorem canonical_angular_step (a b R : Int) (hb : 0<b) (hR : 1≤R) (hRb : R≤b) :
    ChartClose (pointAt a b R hb hR) (pointAt (a+1) b R hb hR) := by
  obtain ⟨h0,hlt⟩:=rem_bounds a b hb
  by_cases hr : qrem a b+1<b
  · obtain ⟨hq,hrem⟩ := qindex_next_same hb hr
    unfold pointAt diskAt angle ChartClose
    rw [hq,hrem]
    exact angular_step_rotated (qindex a b) R (qrem a b) b hR hb hRb h0 (by omega)
  · have he : qrem a b+1=b := by omega
    obtain ⟨_,hrem⟩ := qindex_next_boundary hb he
    have hq := qindex_succ_boundary hb he
    have hq' : rotate (qindex (a+1) b) (firstQuadrant 0 b hb)=
        rotate (qindex a b+1) (firstQuadrant 0 b hb) := by
      rw [hq,rotate_succ_mod _ (qindex_bound a b)]
    have hrem' : qrem a b=b-1 := by omega
    unfold pointAt diskAt angle ChartClose
    rw [hrem,hrem',hq',rotate_add]
    exact rotated_disk_close _ _ (qindex a b) R R hR hR
      (disk_close_converse _ _ (boundary_unscaled_step R b hR hb hRb))

theorem canonical_radial_step (a b R : Int) (hb : 0<b) (hR : 1≤R) :
    ChartClose (pointAt a b R hb hR) (pointAt a b (R+1) hb (by omega)) :=
  radial_same_angle_step (angle a b hb) R hR

end HyperbolicBugma.AnnulusCanonicalStep

import QuadraticOrder

namespace HyperbolicBugma.QuadraticOrder
open HyperbolicBugma.Physical HyperbolicBugma.Periodic

theorem ev_mul_identity (p q : Phi) (n r : Int) :
    2*n*ev (p.mul q) n r =
      ev p n r*ev q n r+p.b*q.b*(5*n*n-r*r) := by
  have htwo (a : Int) : 2*a=a+a := by omega
  have hfive (a : Int) : 5*a=a+a+a+a+a := by omega
  simp only [ev,abA,Phi.mul,htwo,hfive,Int.mul_add,Int.add_mul,
    Int.mul_sub,Int.sub_mul,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]
  omega

theorem bracket_error {n r : Int} (h : Bracket n r) :
    0≤5*n*n-r*r ∧ 5*n*n-r*r≤7*n := by
  have h1:=h.2.2.1
  have h2:=h.2.2.2
  have hn:=h.1
  have hr:=bracket_bounds h
  simp only [Int.add_mul,Int.mul_add,Int.one_mul,Int.mul_one] at h2
  omega

theorem positive_ev_twice {p : Phi} (hp : p.positive=true) {n r : Int}
    (hr : Bracket n r) (hn : 2*(limit p*(p.b.natAbs:Int))≤n) :
    n≤2*limit p*ev p n r ∧ 0<ev p n r := by
  have hl:=positive_ev_lower hp hr
  have hpL:=limit_pos p
  have h1 : n≤2*limit p*ev p n r := by
    rw [Int.mul_assoc]
    omega
  have h2 : 0<ev p n r := by
    apply Classical.byContradiction
    intro h
    have he := Int.mul_nonneg (show 0≤2*limit p by omega) (show 0≤-(ev p n r) by omega)
    rw [Int.mul_neg] at he
    have hp:=hr.1
    omega
  exact ⟨h1,h2⟩

theorem error_le {p q : Phi} {n r : Int} (hr : Bracket n r) :
    -(7*((p.b*q.b).natAbs:Int)*n)≤p.b*q.b*(5*n*n-r*r) := by
  have h:=bracket_error hr
  have hn := hr.1
  have hab : -(p.b*q.b)≤((p.b*q.b).natAbs:Int) := by
    have hh : -(p.b*q.b)≤((-(p.b*q.b)).natAbs:Int) := Int.le_natAbs
    simpa [Int.natAbs_neg] using hh
  have h1:=Int.mul_le_mul_of_nonneg_right hab h.1
  have h2:=Int.mul_le_mul_of_nonneg_left h.2 (show 0≤((p.b*q.b).natAbs:Int) by omega)
  rw [Int.neg_mul] at h1
  have he : ((p.b*q.b).natAbs:Int)*(7*n)=7*((p.b*q.b).natAbs:Int)*n := by ac_rfl
  rw [he] at h2
  omega

/-- Positivity of products follows from exact rational brackets, with a
    uniform O(n) defect in the product comparison against positive O(n²)
    factors. Thus the quadratic field arithmetic of original coordinates
    has a certified strict ordered positive cone. -/
theorem positive_mul {p q : Phi} (hp : p.positive=true) (hq : q.positive=true) :
    (p.mul q).positive=true := by
  apply Classical.byContradiction
  intro he
  have hbad : (p.mul q).positive=false := by cases h:(p.mul q).positive <;> simp_all
  let Dp : Int := limit p*(p.b.natAbs:Int)
  let Dq : Int := limit q*(q.b.natAbs:Int)
  let C : Int := 2*((p.mul q).b.natAbs:Int)+7*((p.b*q.b).natAbs:Int)
  let L : Int := 4*limit p*limit q
  let n : Int := 2*(Dp+Dq+1)+L*C+1
  have hLp:=limit_pos p
  have hLq:=limit_pos q
  have hL : 0<L := Int.mul_pos (Int.mul_pos (by decide) hLp) hLq
  have hpD : 0≤Dp := Int.mul_nonneg (by omega) (by omega)
  have hqD : 0≤Dq := Int.mul_nonneg (by omega) (by omega)
  have hC : 0≤C := by unfold C; omega
  have hLC := Int.mul_nonneg (show 0≤L by omega) hC
  have hn : 0<n := by unfold n; omega
  have hnDp : 2*(limit p*(p.b.natAbs:Int))≤n := by change 2*Dp≤n; unfold n; omega
  have hnDq : 2*(limit q*(q.b.natAbs:Int))≤n := by change 2*Dq≤n; unfold n; omega
  obtain ⟨r,hr⟩:=bracket_exists hn
  obtain ⟨hp1,hp2⟩:=positive_ev_twice hp hr hnDp
  obtain ⟨hq1,hq2⟩:=positive_ev_twice hq hr hnDq
  have hM1 := Int.mul_le_mul_of_nonneg_right hp1 (show 0≤n by omega)
  have hnon1 := Int.mul_nonneg (Int.mul_nonneg (by decide : 0≤(2:Int)) (show 0≤limit p by omega)) (show 0≤ev p n r by omega)
  have hM2 : (2*limit p*ev p n r)*n≤(2*limit p*ev p n r)*(2*limit q*ev q n r) :=
    Int.mul_le_mul_of_nonneg_left hq1 hnon1
  have hMM : (2*limit p*ev p n r)*(2*limit q*ev q n r)=L*(ev p n r*ev q n r) := by unfold L; rw [show (4:Int)=2*2 by decide]; ac_rfl
  rw [hMM] at hM2
  have hM3 : n*n≤L*(ev p n r*ev q n r) := Int.le_trans hM1 hM2
  have hu:=nonpos_ev_upper hbad hr
  have hu1:=Int.mul_le_mul_of_nonneg_left hu (show 0≤2*n by omega)
  have hm:=ev_mul_identity p q n r
  have hl:=error_le (p:=p) (q:=q) hr
  have hcalc : 2*n*((p.mul q).b.natAbs:Int)=2*((p.mul q).b.natAbs:Int)*n := by ac_rfl
  rw [hcalc] at hu1
  have hCn : C*n=2*((p.mul q).b.natAbs:Int)*n+7*((p.b*q.b).natAbs:Int)*n := by unfold C; rw [Int.add_mul]
  have hbound : ev p n r*ev q n r≤C*n := by rw [hCn]; omega
  have hbound' := Int.mul_le_mul_of_nonneg_left hbound (show 0≤L by omega)
  rw [←Int.mul_assoc L C n] at hbound'
  have hcontra : n*n≤(L*C)*n := Int.le_trans hM3 hbound'
  have hne := Int.le_of_mul_le_mul_right hcontra hn
  unfold n at hne
  omega

end HyperbolicBugma.QuadraticOrder

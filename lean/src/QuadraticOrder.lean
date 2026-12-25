import AddressCoefficients

namespace HyperbolicBugma.QuadraticOrder
open HyperbolicBugma.Physical HyperbolicBugma.Periodic

/-- An integer rational bracket on sqrt(5). No real-number library or
    approximate comparison enters the sign argument. -/
def Bracket (n r : Int) : Prop :=
  0<n ∧ 0≤r ∧ r*r≤5*n*n ∧ 5*n*n<(r+1)*(r+1)

theorem sqBracket (m : Nat) : ∃ r : Nat, r*r≤m ∧ m<(r+1)*(r+1) := by
  induction m with
  | zero=>exact ⟨0,by decide,by decide⟩
  | succ m ih =>
    obtain ⟨r,h1,h2⟩:=ih
    by_cases h : m+1=(r+1)*(r+1)
    · refine ⟨r+1,by omega,?_⟩
      have h' : (r+1)*(r+1)<(r+1+1)*(r+1+1) := by
        simp [Nat.add_mul,Nat.mul_add]; omega
      omega
    · exact ⟨r,by omega,by omega⟩

theorem bracket_exists {n : Int} (h : 0<n) : ∃ r,Bracket n r := by
  obtain ⟨r,hl,hh⟩ := sqBracket (5*n.natAbs*n.natAbs)
  refine ⟨(r:Int),h,by omega,?_,?_⟩
  · have hle : ((r*r:Nat):Int)≤((5*n.natAbs*n.natAbs:Nat):Int) := by omega
    simpa [Int.natAbs_of_nonneg (by omega : 0≤n)] using hle
  · have hlt : ((5*n.natAbs*n.natAbs:Nat):Int)<(((r+1)*(r+1):Nat):Int) := by omega
    simpa [Int.natAbs_of_nonneg (by omega : 0≤n)] using hlt

theorem bracket_bounds {n r : Int} (h : Bracket n r) :
    2*n≤r ∧ r≤3*n ∧ r+1≤4*n := by
  obtain ⟨hn,hr,hlo,hhi⟩ := h
  have hn2 := Int.mul_pos hn hn
  have ha : r≥2*n := by
    apply Classical.byContradiction
    intro hbad
    have H := Int.mul_self_le_mul_self (by omega : 0≤r+1) (by omega : r+1≤2*n)
    have H2 : (2*n)*(2*n)=4*(n*n) := by rw [show (4:Int)=2*2 by decide]; ac_rfl
    rw [H2] at H
    have H3 : 5*n*n=5*(n*n) := by ac_rfl
    rw [H3] at hhi
    omega
  have hb : r≤3*n := by
    apply Classical.byContradiction
    intro hbad
    have H := Int.mul_self_le_mul_self (by omega : 0≤3*n) (by omega : 3*n≤r)
    have H2 : (3*n)*(3*n)=9*(n*n) := by rw [show (9:Int)=3*3 by decide]; ac_rfl
    rw [H2] at H
    have H3 : 5*n*n=5*(n*n) := by ac_rfl
    rw [H3] at hlo
    omega
  exact ⟨ha,hb,by omega⟩

def abA (p : Phi) : Int := 2*p.a+p.b
def ev (p : Phi) (n r : Int) : Int := abA p*n+p.b*r
def limit (p : Phi) : Int := (abA p).natAbs + 4*(p.b.natAbs:Int)+1

theorem limit_pos (p : Phi) : 0<limit p := by unfold limit; omega
theorem limit_A (p : Phi) : abA p≤limit p := by
  have h : abA p≤((abA p).natAbs:Int) := Int.le_natAbs
  unfold limit; omega
theorem limit_negA (p : Phi) : -abA p≤limit p := by
  have h : -abA p≤((-abA p).natAbs:Int) := Int.le_natAbs
  rw [Int.natAbs_neg] at h
  unfold limit; omega
theorem limit_abs (p : Phi) :
    abA p+3*(-p.b)≤limit p ∧ -abA p+4*p.b≤limit p := by
  have ha : abA p≤((abA p).natAbs:Int) := Int.le_natAbs
  have hna : -abA p≤((-abA p).natAbs:Int) := Int.le_natAbs
  have hb : p.b≤(p.b.natAbs:Int) := Int.le_natAbs
  have hnb : -p.b≤((-p.b).natAbs:Int) := Int.le_natAbs
  rw [Int.natAbs_neg] at hna hnb
  unfold limit; omega

theorem gap_factor {n P Q L : Int}
    (hn : 0<n) (hP : 0≤P) (hQ : 0≤Q)
    (hg : n*n≤P*P-Q*Q) (hL : P+Q≤L*n) :
    n≤L*(P-Q) := by
  have hn2 := Int.mul_pos hn hn
  have hpos : 0<P-Q := by
    apply Classical.byContradiction
    intro hneg
    have hh := Int.mul_self_le_mul_self hP (show P≤Q by omega)
    omega
  have h := Int.mul_le_mul_of_nonneg_right hL (by omega : 0≤P-Q)
  have h1 : (P+Q)*(P-Q)=P*P-Q*Q := by
    rw [Int.mul_sub,Int.add_mul,Int.add_mul,Int.mul_comm Q P]; omega
  rw [h1] at h
  have h2 : L*n*(P-Q)=(L*(P-Q))*n := by ac_rfl
  rw [h2] at h
  exact Int.le_of_mul_le_mul_right (by omega : n*n≤(L*(P-Q))*n) hn

theorem product_square (a b : Int) : (a*b)*(a*b)=(a*a)*(b*b) := by ac_rfl

/-- Every actually positive quadratic integer eventually has a linear
    positive lower bound under *all* rational brackets. This is stronger
    than deciding its sign with bounded precision. -/
theorem positive_ev_lower {p : Phi} (hp : p.positive=true) {n r : Int} (hr : Bracket n r) :
    n≤limit p*ev p n r+limit p*(p.b.natAbs:Int) := by
  let A:=abA p
  let B:=p.b
  let L:=limit p
  have hL : 0<L := limit_pos p
  have hn := hr.1
  have hn2 := Int.mul_pos hn hn
  have hr0 := hr.2.1
  have hbr := bracket_bounds hr
  have h5n : 5*n*n=5*(n*n) := by ac_rfl
  have h5B : 5*B*B=5*(B*B) := by ac_rfl
  change (if 0≤A then if 0≤B then decide (0<A∨0<B)
    else decide (5*B*B<A*A) else if 0<B then decide (A*A<5*B*B) else false)=true at hp
  change n≤L*(A*n+B*r)+L*(B.natAbs:Int)
  have hnon := Int.mul_nonneg (by omega : 0≤L) (by omega : 0≤(B.natAbs:Int))
  by_cases ha : 0≤A
  · by_cases hb : 0≤B
    · simp [ha,hb] at hp
      have hAn := Int.mul_nonneg ha (by omega : 0≤n)
      have hBr := Int.mul_nonneg hb hr0
      have hlo : n≤A*n+B*r := by
        rcases hp with hp|hp
        · have hh := Int.mul_le_mul_of_nonneg_right (show 1≤A by omega) (show 0≤n by omega)
          simp at hh; omega
        · have hh := Int.mul_le_mul_of_nonneg_right (show 1≤B by omega) hr0
          simp at hh; omega
      have hm := Int.mul_le_mul_of_nonneg_right (show 1≤L by omega) (show 0≤A*n+B*r by omega)
      simp at hm
      omega
    · simp [ha,hb] at hp
      let P:=A*n
      let Q:=(-B)*r
      have hP : 0≤P := Int.mul_nonneg ha (by omega)
      have hQ : 0≤Q := Int.mul_nonneg (by omega) hr0
      have hB2 := HyperbolicBugma.AddressCoefficients.intSq_nonneg B
      have hA := Int.mul_le_mul_of_nonneg_right (show 5*(B*B)+1≤A*A by omega) (show 0≤n*n by omega)
      have hB := Int.mul_le_mul_of_nonneg_left hr.2.2.1 hB2
      rw [h5n] at hB
      have hcomm : (B*B)*(5*(n*n))=(5*(B*B))*(n*n) := by ac_rfl
      rw [hcomm] at hB
      rw [Int.add_mul,Int.one_mul] at hA
      have hgap : n*n≤P*P-Q*Q := by
        unfold P Q
        rw [product_square,product_square,Int.neg_mul,Int.mul_neg,Int.neg_neg]
        omega
      have hL' : A+3*(-B)≤L := (limit_abs p).1
      have hL1 := Int.mul_le_mul_of_nonneg_right hL' (show 0≤n by omega)
      have hL2 := Int.mul_le_mul_of_nonneg_left hbr.2.1 (show 0≤-B by omega)
      have hL3 : P+Q≤L*n := by
        unfold P Q
        rw [Int.add_mul] at hL1
        have he : -B*(3*n)=3*(-B)*n := by ac_rfl
        rw [he] at hL2
        omega
      have h:=gap_factor hn hP hQ hgap hL3
      have he : P-Q=A*n+B*r := by unfold P Q; rw [Int.neg_mul]; omega
      rw [he] at h
      omega
  · by_cases hb : 0<B
    · simp [ha,hb] at hp
      let P:=B*(r+1)
      let Q:=(-A)*n
      have hP : 0≤P := Int.mul_nonneg (by omega) (by omega)
      have hQ : 0≤Q := Int.mul_nonneg (by omega) (by omega)
      have hB2 := HyperbolicBugma.AddressCoefficients.intSq_nonneg B
      have hA := Int.mul_le_mul_of_nonneg_right (show A*A+1≤5*(B*B) by omega) (show 0≤n*n by omega)
      have hB := Int.mul_le_mul_of_nonneg_left (Int.le_of_lt hr.2.2.2) hB2
      rw [h5n] at hB
      have hcomm : (B*B)*(5*(n*n))=(5*(B*B))*(n*n) := by ac_rfl
      rw [hcomm] at hB
      rw [Int.add_mul,Int.one_mul] at hA
      have hgap : n*n≤P*P-Q*Q := by
        unfold P Q
        rw [product_square,product_square,Int.neg_mul,Int.mul_neg,Int.neg_neg]
        omega
      have hL' : -A+4*B≤L := (limit_abs p).2
      have hL1 := Int.mul_le_mul_of_nonneg_right hL' (show 0≤n by omega)
      have hL2 := Int.mul_le_mul_of_nonneg_left hbr.2.2 (show 0≤B by omega)
      have hL3 : P+Q≤L*n := by
        unfold P Q
        rw [Int.add_mul] at hL1
        have he : B*(4*n)=4*B*n := by ac_rfl
        rw [he] at hL2
        omega
      have h:=gap_factor hn hP hQ hgap hL3
      have he : P-Q=A*n+B*r+B := by unfold P Q; rw [Int.neg_mul,Int.mul_add,Int.mul_one]; omega
      rw [he,Int.mul_add] at h
      rw [Int.natAbs_of_nonneg (show 0≤B by omega)]
      exact h
    · simp [ha,hb] at hp

/-- A nonpositive algebraic number has a uniformly bounded positive
    overshoot, independent of bracket denominator. -/
theorem nonpos_ev_upper {p : Phi} (hp : p.positive=false) {n r : Int} (hr : Bracket n r) :
    ev p n r≤(p.b.natAbs:Int) := by
  let A:=abA p
  let B:=p.b
  have hn := hr.1
  have hr0 := hr.2.1
  have hB2 := HyperbolicBugma.AddressCoefficients.intSq_nonneg B
  have hn2 := Int.mul_pos hn hn
  have h5n : 5*n*n=5*(n*n) := by ac_rfl
  have h5B : 5*B*B=5*(B*B) := by ac_rfl
  change (if 0≤A then if 0≤B then decide (0<A∨0<B)
    else decide (5*B*B<A*A) else if 0<B then decide (A*A<5*B*B) else false)=false at hp
  change A*n+B*r≤(B.natAbs:Int)
  by_cases ha : 0≤A
  · by_cases hb : 0≤B
    · simp [ha,hb] at hp
      have hA : A=0 := by omega
      have hB : B=0 := by omega
      simp [hA,hB]
    · simp [ha,hb] at hp
      have hA := Int.mul_le_mul_of_nonneg_right (show A*A≤5*(B*B) by omega) (show 0≤n*n by omega)
      have hB := Int.mul_le_mul_of_nonneg_left (Int.le_of_lt hr.2.2.2) hB2
      rw [h5n] at hB
      have hcomm : (B*B)*(5*(n*n))=(5*(B*B))*(n*n) := by ac_rfl
      rw [hcomm] at hB
      have hsq : (A*n)*(A*n)≤((-B)*(r+1))*((-B)*(r+1)) := by
        rw [product_square,product_square,Int.neg_mul,Int.mul_neg,Int.neg_neg]; omega
      have hle : A*n≤(-B)*(r+1) := by
        apply Classical.byContradiction
        intro hn'
        have H := Int.mul_self_lt_mul_self (Int.mul_nonneg (by omega : 0≤-B) (by omega : 0≤r+1)) (show (-B)*(r+1)<A*n by omega)
        omega
      rw [←Int.natAbs_neg B,Int.natAbs_of_nonneg (by omega : 0≤-B)]
      rw [Int.mul_add,Int.mul_one,Int.neg_mul] at hle
      omega
  · by_cases hb : 0<B
    · simp [ha,hb] at hp
      have hA := Int.mul_le_mul_of_nonneg_right (show 5*(B*B)≤A*A by omega) (show 0≤n*n by omega)
      have hB := Int.mul_le_mul_of_nonneg_left hr.2.2.1 hB2
      rw [h5n] at hB
      have hcomm : (B*B)*(5*(n*n))=(5*(B*B))*(n*n) := by ac_rfl
      rw [hcomm] at hB
      have hsq : (B*r)*(B*r)≤((-A)*n)*((-A)*n) := by
        rw [product_square,product_square,Int.neg_mul,Int.mul_neg,Int.neg_neg]; omega
      have hle : B*r≤(-A)*n := by
        apply Classical.byContradiction
        intro hn'
        have H := Int.mul_self_lt_mul_self (Int.mul_nonneg (by omega : 0≤-A) (by omega : 0≤n)) (show (-A)*n<B*r by omega)
        omega
      rw [Int.neg_mul] at hle
      omega
    · have hAn' := Int.mul_nonneg (show 0≤-A by omega) (show 0≤n by omega)
      have hBr := Int.mul_nonneg (show 0≤-B by omega) hr0
      rw [Int.neg_mul] at hAn' hBr
      omega

theorem ev_add (p q : Phi) (n r : Int) :
    ev (p.add q) n r=ev p n r+ev q n r := by
  simp [ev,abA,Phi.add,Int.add_mul,Int.mul_add]
  omega

/-- The actual quadratic-field sign algorithm is closed under addition,
    without relying on an unverified real comparison oracle. -/
theorem positive_add {p q : Phi} (hp : p.positive=true) (hq : q.positive=true) :
    (p.add q).positive=true := by
  apply Classical.byContradiction
  intro h
  have hbad : (p.add q).positive=false := by cases e:(p.add q).positive <;> simp_all
  let M : Int := ((p.add q).b.natAbs:Int)+1
  let n : Int := limit p*(M+(p.b.natAbs:Int)+1)+limit q*((q.b.natAbs:Int)+1)
  have hmp : 0<M := by unfold M; omega
  have hLp := limit_pos p
  have hLq := limit_pos q
  have hpn := Int.mul_pos hLp (show 0<M+(p.b.natAbs:Int)+1 by omega)
  have hqn := Int.mul_pos hLq (show 0<(q.b.natAbs:Int)+1 by omega)
  have hn : 0<n := by unfold n; omega
  obtain ⟨r,hr⟩:=bracket_exists hn
  have hp' := positive_ev_lower hp hr
  have hq' := positive_ev_lower hq hr
  have hnot := nonpos_ev_upper hbad hr
  rw [ev_add] at hnot
  have hpM : M<ev p n r := by
    apply Classical.byContradiction
    intro he
    have hh := Int.mul_le_mul_of_nonneg_left (show ev p n r≤M by omega) (show 0≤limit p by omega)
    have hne : n=limit p*M+limit p*(p.b.natAbs:Int)+limit p+limit q*((q.b.natAbs:Int)+1) := by
      unfold n
      rw [Int.mul_add,Int.mul_add,Int.mul_one]
    omega
  have hqM : 0<ev q n r := by
    apply Classical.byContradiction
    intro he
    have hh := Int.mul_nonneg (a:=limit q) (b:= -(ev q n r)) (by omega) (by omega)
    rw [Int.mul_neg] at hh
    have hne : n=limit p*(M+(p.b.natAbs:Int)+1)+limit q*(q.b.natAbs:Int)+limit q := by
      unfold n
      rw [Int.mul_add (limit q),Int.mul_one]
      omega
    omega
  unfold M at hpM
  omega

end HyperbolicBugma.QuadraticOrder

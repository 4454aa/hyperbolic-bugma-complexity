import FermiStrip

namespace HyperbolicBugma.FermiBoost
set_option maxRecDepth 10000
set_option maxHeartbeats 5000000
open HyperbolicBugma.Physical HyperbolicBugma.Periodic HyperbolicBugma.AddressCoefficients
open HyperbolicBugma.DistanceCoefficient HyperbolicBugma.ExactVoronoi HyperbolicBugma.QuadraticOrder
open HyperbolicBugma.FermiFieldOrder HyperbolicBugma.FermiStrip HyperbolicBugma.LorentzCone
open HyperbolicBugma.RoomTransport HyperbolicBugma.CenterLattice

def paramD (a b : Phi) : Phi := (sq b).sub (phi.mul (sq a))
def paramC (a b : Phi) : Phi := (sq b).add (phi.mul (sq a))
def paramS (a b : Phi) : Phi := (Z 2).mul (a.mul b)

theorem two_mul (x : Phi) : (Z 2).mul x=x.add x := by
  apply phi_ext <;> simp [Z,Phi.mul,Phi.add] <;> omega

theorem param_norm (a b : Phi) :
    (sq (paramC a b)).sub (phi.mul (sq (paramS a b)))=sq (paramD a b) := by
  unfold paramC paramD paramS
  rw [two_mul]
  unfold sq
  simp only [pmul_add,padd_mul,pmul_sub,psub_mul,pmul_assoc,pmul_comm,pmul_left_comm]
  apply phi_ext <;> simp [Phi.add,Phi.sub] <;> omega

theorem paramC_pos {a b : Phi} (h : (paramD a b).positive=true) :
    (paramC a b).positive=true := by
  have he : paramC a b=(paramD a b).add ((Z 2).mul (phi.mul (sq a))) := by
    unfold paramC paramD
    apply phi_ext <;> simp [Z,Phi.mul,Phi.add,Phi.sub] <;> omega
  rw [he]
  exact positive_add_weak h (nn_mul (Or.inr (by decide)) (nn_mul (Or.inr (by decide)) (nn_square _)))

def parameter (a b : Phi) (h : (paramD a b).positive=true) : LinePoint :=
  ⟨paramC a b,paramS a b,paramD a b,h,paramC_pos h,param_norm a b⟩

theorem parameter_dot (a b x y : Phi)
    (h : (paramD a b).positive=true) (h' : (paramD x y).positive=true) :
    (lineDot (parameter a b h) (parameter x y h')).sub ((paramD a b).mul (paramD x y)) =
      (Z 2).mul (phi.mul (sq ((a.mul y).sub (x.mul b)))) := by
  unfold lineDot parameter paramC paramS paramD
  dsimp only
  simp only [two_mul]
  unfold sq
  simp only [pmul_add,padd_mul,pmul_sub,psub_mul,pmul_assoc,pmul_comm,pmul_left_comm]
  apply phi_ext <;> simp [Phi.add,Phi.sub] <;> omega

/-- The half-angle parameter for one actual lattice boost is the exact
    unit 2-phi; it has positive denominator throughout the unit interval. -/
def A : Phi := ⟨2,-1⟩

theorem A_pos : A.positive=true := by decide
theorem A_small : Lt (phi.mul (sq A)) (Z 1) := by unfold Lt; decide
theorem A_half : Le ((Z 2).mul (phi.mul (sq A))) (Z 1) := Or.inr (by decide)

theorem parameter_d_lower {n j : Int} (hn : 0<n) (hj : 0≤j) (hjn : j≤n) :
    Le (Z (n*n)) ((Z 2).mul (paramD ((Z j).mul A) (Z n))) := by
  have hsq := le_z (Int.mul_self_le_mul_self hj hjn)
  have hb := le_mul_right hsq (nn_mul (Or.inr (by decide : phi.positive=true)) (nn_square A))
  have hc := le_mul_left hb (integer_nn 2 (by decide))
  have hd := le_mul_right A_half (integer_nn (n*n) (Int.mul_nonneg (by omega) (by omega)))
  have he : (Z 2).mul ((Z (n*n)).mul (phi.mul (sq A)))=
      ((Z 2).mul (phi.mul (sq A))).mul (Z (n*n)) := by simp only [pmul_assoc,pmul_left_comm,pmul_comm]
  rw [he] at hc
  have hh:=le_trans hc hd
  rw [show Z 1=Phi.one by rfl,pone_mul] at hh
  have hh' : Le ((Z 2).mul (phi.mul (sq ((Z j).mul A)))) (Z (n*n)) := by
    rw [sq_mul,z_sq]
    simpa only [pmul_assoc,pmul_left_comm,pmul_comm] using hh
  unfold paramD Le at *
  simp only [sq_mul,z_sq] at *
  have he' : ((Z 2).mul ((Z (n*n)).sub (phi.mul ((Z (j*j)).mul (sq A))))).sub (Z (n*n))=
      (Z (n*n)).sub ((Z 2).mul (phi.mul ((Z (j*j)).mul (sq A)))) := by
    rw [pmul_sub,z_mul]
    apply phi_ext <;> simp [Z,Phi.sub] <;> omega
  rwa [he']
  
theorem parameter_d_pos {n j : Int} (hn : 0<n) (hj : 0≤j) (hjn : j≤n) :
    (paramD ((Z j).mul A) (Z n)).positive=true := by
  have h:=lt_pos (integer_pos (n*n) (Int.mul_pos hn hn)) (parameter_d_lower hn hj hjn)
  rcases positive_trichotomy (paramD ((Z j).mul A) (Z n)) with hz|hp|hn'
  · rw [hz,pmul_zero] at h; contradiction
  · exact hp
  · have hneg := positive_mul (integer_pos 2 (by decide)) hn'
    have he : (Z 2).mul (pneg (paramD ((Z j).mul A) (Z n)))=
        pneg ((Z 2).mul (paramD ((Z j).mul A) (Z n))) := by
      unfold pneg; rw [pmul_sub,pmul_zero]
    rw [he] at hneg
    have hfalse:=neg_positive_false h
    simp_all

def boostSample (n j : Int) (hn : 0<n) (hj : 0≤j) (hjn : j≤n) : LinePoint :=
  parameter ((Z j).mul A) (Z n) (parameter_d_pos hn hj hjn)

theorem boostSample_s_nonneg {n j : Int} (hn : 0<n) (hj : 0≤j) (hjn : j≤n) :
    NN (boostSample n j hn hj hjn).s := by
  unfold boostSample parameter paramS
  exact nn_mul (integer_nn 2 (by decide))
    (nn_mul (nn_mul (integer_nn j hj) (Or.inr A_pos)) (integer_nn n (by omega)))

theorem boostSample_start {n : Int} (hn : 0<n) :
    (boostSample n 0 hn (by omega) (by omega)).c = Z (n*n) ∧
    (boostSample n 0 hn (by omega) (by omega)).s = Phi.zero ∧
    (boostSample n 0 hn (by omega) (by omega)).d = Z (n*n) := by
  unfold boostSample parameter paramC paramS paramD A
  dsimp only
  constructor
  · apply phi_ext <;> simp [Z,sq,Phi.mul,Phi.add,phi]
  · constructor <;> apply phi_ext <;> simp [Z,sq,Phi.mul,Phi.sub,phi,Phi.zero]

theorem boostSample_end {n : Int} (hn : 0<n) :
    (boostSample n n hn (by omega) (by omega)).c=
      phi.mul ((boostSample n n hn (by omega) (by omega)).d) ∧
    (boostSample n n hn (by omega) (by omega)).s=
      (boostSample n n hn (by omega) (by omega)).d := by
  change paramC ((Z n).mul A) (Z n)=phi.mul (paramD ((Z n).mul A) (Z n)) ∧
    paramS ((Z n).mul A) (Z n)=paramD ((Z n).mul A) (Z n)
  unfold paramC paramD paramS
  rw [sq_mul]
  have hd : (sq (Z n)).sub (phi.mul ((sq (Z n)).mul (sq A)))=
    (sq (Z n)).mul (Phi.one.sub (phi.mul (sq A))) := by
    rw [pmul_sub,pmul_one]
    simp only [pmul_assoc,pmul_comm,pmul_left_comm]
  rw [hd]
  have hc : (sq (Z n)).add (phi.mul ((sq (Z n)).mul (sq A)))=
    (sq (Z n)).mul (Phi.one.add (phi.mul (sq A))) := by
    rw [pmul_add,pmul_one]
    simp only [pmul_assoc,pmul_comm,pmul_left_comm]
  rw [hc]
  constructor
  · rw [show Phi.one.add (phi.mul (sq A))=phi.mul (Phi.one.sub (phi.mul (sq A))) by decide]
    simp only [pmul_assoc,pmul_comm,pmul_left_comm]
  · rw [←show (Z 2).mul A=Phi.one.sub (phi.mul (sq A)) by decide]
    unfold sq
    simp only [pmul_assoc,pmul_comm,pmul_left_comm]

/-- Exact gap for consecutive subdivisions of one original lattice
    boost. The error above the denominator product is O(n²), whereas
    both denominators are Ω(n²). -/
theorem boostSample_delta {n j : Int} (hn : 0<n) (hj : 0≤j) (hjn : j+1≤n) :
    let p:=boostSample n j hn hj (by omega)
    let q:=boostSample n (j+1) hn (by omega) hjn
    (lineDot p q).sub (p.d.mul q.d)=
      (Z (n*n)).mul ((Z 2).mul (phi.mul (sq A))) := by
  dsimp only [boostSample]
  change (lineDot (parameter ((Z j).mul A) (Z n) _) (parameter ((Z (j+1)).mul A) (Z n) _)).sub
    ((paramD ((Z j).mul A) (Z n)).mul (paramD ((Z (j+1)).mul A) (Z n)))=_
  rw [parameter_dot]
  have he : (((Z j).mul A).mul (Z n)).sub (((Z (j+1)).mul A).mul (Z n))=
      pneg ((Z n).mul A) := by
    apply phi_ext <;> simp [Z,pneg,A,Phi.mul,Phi.sub,Phi.zero,Int.mul_add,Int.add_mul,Int.mul_assoc,Int.mul_left_comm,Int.mul_comm,Int.mul_neg,Int.neg_mul,Int.neg_neg] <;> omega
  rw [he]
  have hq : sq (pneg ((Z n).mul A))=sq ((Z n).mul A) := by
    apply phi_ext <;> simp [sq,pneg,Z,A,Phi.zero,Phi.mul,Phi.sub,Int.mul_neg,Int.neg_mul]
  rw [hq,sq_mul,z_sq]
  simp only [pmul_assoc,pmul_comm,pmul_left_comm]

end HyperbolicBugma.FermiBoost

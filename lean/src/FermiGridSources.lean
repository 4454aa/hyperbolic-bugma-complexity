import FermiStrip
import FermiAdvance
import FermiBoost
import FramePortCore

namespace HyperbolicBugma.FermiGridSources
set_option maxRecDepth 10000
set_option maxHeartbeats 5000000
open HyperbolicBugma.Physical HyperbolicBugma.Periodic HyperbolicBugma.AddressCoefficients
open HyperbolicBugma.DistanceCoefficient HyperbolicBugma.ExactVoronoi HyperbolicBugma.QuadraticOrder
open HyperbolicBugma.FermiFieldOrder HyperbolicBugma.FermiStrip HyperbolicBugma.LorentzCone
open HyperbolicBugma.FermiAdvance HyperbolicBugma.FermiBoost
open HyperbolicBugma.RoomTransport

def closeSq (K : Int) (a b : Vec) : Prop :=
  Le (sq (dot a b)) ((Z (K*K)).mul ((dot a a).mul (dot b b)))

theorem fermi_advance_x (t r : LinePoint) :
    fermi (advance t) r=eastBoost (fermi t r) := by
  unfold fermi advance eastBoost
  dsimp only
  apply vec_ext
  · simp only [pmul_assoc,pmul_comm,pmul_left_comm,padd_mul,pmul_add]
  · simp only [pmul_assoc,pmul_comm,pmul_left_comm,padd_mul,pmul_add]
  · rfl

theorem fermi_retreat_x (t r : LinePoint) :
    fermi (retreat t) r=
      ⟨phi.mul ((fermi t r).k.sub (fermi t r).x),
        (phi.mul (fermi t r).x).sub (fermi t r).k,(fermi t r).y⟩ := by
  unfold fermi retreat
  apply vec_ext
  · simp only [pmul_assoc,pmul_comm,pmul_left_comm,psub_mul,pmul_sub]
  · simp only [pmul_assoc,pmul_comm,pmul_left_comm,psub_mul,pmul_sub]
  · rfl

theorem line_c_mono (a : LinePoint) (ha : NN a.s) : Le a.c (advance a).c := by
  have h0 := le_mul_right (Or.inr (by decide) : Le Phi.one phi) (Or.inr a.cpos)
  rw [pone_mul] at h0
  exact le_trans h0 (advance_c_lower a ha)

theorem line_c_monoN (n : Nat) (a : LinePoint) (ha : NN a.s) : Le a.c (advanceN n a).c := by
  induction n with
  | zero=>exact le_refl _
  | succ n ih=>exact le_trans ih (line_c_mono _ (advanceN_s_nonneg n a ha))

theorem advance_d_lower (a : LinePoint) {n : Nat} :
    Le a.d (advanceN n a).c := by
  rw [←advanceN_d n a]
  exact line_c_ge_d _

theorem retreat_sample_s_nonpos {n j : Int} (hn : 0<n) (hj : 0≤j) (hjn : j≤n) :
    NN (pneg (retreat (boostSample n j hn hj hjn)).s) := by
  -- The inverse one-step boost has nonpositive parameter on [0,1].
  have he : pneg (retreat (boostSample n j hn hj hjn)).s =
      ((Z (n-j)).mul (Z (n-j))).add ((Z (j*(n-j))).mul ⟨4,-2⟩) := by
    unfold retreat boostSample parameter paramS paramC pneg A
    dsimp only
    apply phi_ext <;> simp [Z,sq,Phi.mul,Phi.add,Phi.sub,Phi.zero,phi,
      Int.mul_sub,Int.sub_mul,Int.mul_add,Int.add_mul,Int.mul_neg,Int.neg_mul,Int.neg_neg,
      Int.mul_assoc,Int.mul_comm,Int.mul_left_comm] <;>
      simp only [show n*(j*4)=4*(n*j) by ac_rfl,show j*(j*4)=4*(j*j) by ac_rfl,
        show n*(j*2)=2*(n*j) by ac_rfl,show j*(j*2)=2*(j*j) by ac_rfl] <;> omega
  rw [he,z_mul]
  exact nn_add (integer_nn _ (by
    exact Int.mul_nonneg (by omega) (by omega)))
    (nn_mul (integer_nn _ (Int.mul_nonneg hj (by omega))) (Or.inr (by decide)))

/-- Exact horizontal or vertical coordinate separation of samples in
    two distinct Fermi unit intervals, separated by an odd boost count. -/
theorem grid_line_far {n m j l : Int} (hn : 0<n) (hm : 0<m)
    (hj : 0≤j) (hjn : j≤n) (hl : 0≤l) (hlm : l≤m)
    (i k : Nat) {K : Int} (hK : K<(2:Int)^k) :
    let a:=boostSample n j hn hj hjn
    let b:=boostSample m l hm hl hlm
    Lt ((Z K).mul ((advanceN i a).d.mul (advanceN (i+(2*k+1)) b).d))
      (lineDot (advanceN i a) (advanceN (i+(2*k+1)) b)) := by
  dsimp only
  rw [advanceN_add,dot_advanceN,advanceN_d,advanceN_d,advanceN_d]
  exact line_interval_far k _ _ (retreat_sample_s_nonpos hn hj hjn) (boostSample_s_nonneg hm hl hlm) hK

/-- A normalized upper bound on the one-dimensional gap of consecutive
    samples survives the vertical hypercycle magnification if their
    number is chosen according to the fixed row radius. -/
theorem horizontal_gap_upper (t t' r : LinePoint) (K : Int) (hK : 1≤K)
    (hgap : Le ((sq r.c).mul ((lineDot t t').sub (t.d.mul t'.d)))
      ((Z (K-1)).mul ((t.d.mul t'.d).mul (sq r.d)))) :
    closeSq K (fermi t r) (fermi t' r) := by
  have hr : lineDot r r=sq r.d := r.norm
  rw [←hr] at hgap
  have h := le_add_left (c:=(t.d.mul t'.d).mul (lineDot r r)) hgap
  change Le (((t.d.mul t'.d).mul (lineDot r r)).add
    ((r.c.mul r.c).mul ((lineDot t t').sub (t.d.mul t'.d)))) _ at h
  rw [←fermi_dot] at h
  have hEq : ((t.d.mul t'.d).mul (lineDot r r)).add
      ((Z (K-1)).mul ((t.d.mul t'.d).mul (lineDot r r))) =
      (Z K).mul ((denom t r).mul (denom t' r)) := by
    rw [hr]
    unfold denom sq
    have ht : (Z (K-1)).add Phi.one=Z K := by
      apply phi_ext <;> simp [Z,Phi.add,Phi.one] <;> omega
    rw [show Z K=(Z (K-1)).add Phi.one by exact ht.symm,padd_mul,pone_mul]
    simp only [pmul_assoc,pmul_comm,pmul_left_comm,padd_comm]
  rw [hEq] at h
  have hpos := positive_mul (integer_pos K (by omega))
    (positive_mul (positive_mul t.dpos r.dpos) (positive_mul t'.dpos r.dpos))
  have hh:=le_sq h (Or.inr (future_product (fermi_future t r) (fermi_future t' r))) (Or.inr hpos)
  unfold closeSq
  rw [fermi_norm,fermi_norm,sq_mul,sq_mul,z_sq] at *
  exact hh

end HyperbolicBugma.FermiGridSources

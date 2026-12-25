import FermiGridSources
import FermiNearestRoute
import FermiTemplateSize

namespace HyperbolicBugma.FermiHorizontalMetric
set_option maxRecDepth 10000
set_option maxHeartbeats 5000000
open HyperbolicBugma.Physical HyperbolicBugma.Periodic HyperbolicBugma.AddressCoefficients
open HyperbolicBugma.DistanceCoefficient HyperbolicBugma.ExactVoronoi HyperbolicBugma.QuadraticOrder
open HyperbolicBugma.FermiFieldOrder HyperbolicBugma.FermiStrip HyperbolicBugma.LorentzCone
open HyperbolicBugma.FermiAdvance HyperbolicBugma.FermiBoost HyperbolicBugma.FermiGridSources
open HyperbolicBugma.FermiTemplateWindow HyperbolicBugma.FermiNearestRoute
open HyperbolicBugma.ActualCenterRoute HyperbolicBugma.MetricDiscretization
open HyperbolicBugma.RoomTransport HyperbolicBugma.CoefficientBound HyperbolicBugma.AllCenters

def row (j : Nat) : LinePoint := advanceN j axisOrigin

def rowBudget (j : Nat) : Nat := 4*pn (sq (row j).c)+1

theorem row_d (j : Nat) : (row j).d=Phi.one := by
  unfold row
  rw [advanceN_d]
  rfl

theorem row_bound (j : Nat) : Le (sq (row j).c) (Z (rowBudget j)) := by
  unfold Le Z rowBudget
  exact nn_sub_from_not_greater (time_cutoff (sq (row j).c))

def subdivisions (j : Nat) : Nat := 2*(rowBudget j+1)

theorem subdivisions_pos (j : Nat) : 2≤subdivisions j := by unfold subdivisions; omega
theorem subdivisions_square (j : Nat) : 4*(rowBudget j:Int)≤(subdivisions j:Int)*(subdivisions j:Int) := by
  have h : (1:Int)≤(rowBudget j:Int)+1 := by omega
  have hh:=Int.mul_self_le_mul_self (by decide : (0:Int)≤1) h
  have h1:=Int.mul_le_mul_of_nonneg_left h (by omega : (0:Int)≤(rowBudget j:Int)+1)
  rw [Int.mul_one] at h1
  have h2 : (subdivisions j:Int)=2*((rowBudget j:Int)+1) := by simp [subdivisions]
  rw [h2,show (2*((rowBudget j:Int)+1))*(2*((rowBudget j:Int)+1))=4*(((rowBudget j:Int)+1)*((rowBudget j:Int)+1)) by
    rw [show (4:Int)=2*2 by decide]; ac_rfl]
  omega

theorem boost_delta_upper {n k : Int} (hn : 0<n) (hk : 0≤k) (hkn : k+1≤n) :
    let p:=boostSample n k hn hk (by omega)
    let q:=boostSample n (k+1) hn (by omega) hkn
    Le ((lineDot p q).sub (p.d.mul q.d)) (Z (n*n)) := by
  dsimp only
  rw [boostSample_delta hn hk hkn]
  have h:=le_mul_left A_half (integer_nn (n*n) (Int.mul_nonneg (by omega) (by omega)))
  rw [show Z 1=Phi.one by rfl,pmul_one] at h
  exact h

theorem boost_den_product_lower {n k : Int} (hn : 0<n) (hk : 0≤k) (hkn : k+1≤n) :
    let p:=boostSample n k hn hk (by omega)
    let q:=boostSample n (k+1) hn (by omega) hkn
    Le (Z ((n*n)*(n*n))) ((Z 4).mul (p.d.mul q.d)) := by
  dsimp only
  have h1:=parameter_d_lower hn hk (by omega : k≤n)
  have h2:=parameter_d_lower hn (by omega : 0≤k+1) hkn
  have hpos : (0:Int)≤n*n := Int.mul_nonneg (by omega) (by omega)
  have h:=le_mul h1 h2 (integer_nn _ hpos)
    (nn_mul (integer_nn 2 (by decide)) (Or.inr (parameter_d_pos hn hk (by omega))))
  rw [z_mul] at h
  have he : ((Z 2).mul (paramD ((Z k).mul A) (Z n))).mul ((Z 2).mul (paramD ((Z (k+1)).mul A) (Z n)))=
    (Z 4).mul ((paramD ((Z k).mul A) (Z n)).mul (paramD ((Z (k+1)).mul A) (Z n))) := by
    rw [show Z 4=(Z 2).mul (Z 2) by decide]
    simp only [pmul_assoc,pmul_comm,pmul_left_comm]
  rw [he] at h
  exact h

theorem horizontal_sample_close {n k : Int} (hn : 0<n) (hk : 0≤k) (hkn : k+1≤n)
    (j : Nat) (hN : 4*(rowBudget j:Int)≤n*n) :
    let p:=boostSample n k hn hk (by omega)
    let q:=boostSample n (k+1) hn (by omega) hkn
    FermiTemplateWindow.closeSq 2 (fermi p (row j)) (fermi q (row j)) := by
  dsimp only
  let p:=boostSample n k hn hk (by omega)
  let q:=boostSample n (k+1) hn (by omega) hkn
  let r:=row j
  have hgap:=boost_delta_upper hn hk hkn
  have h1:=le_mul (row_bound j) hgap (line_dot_ge_den p q)
    (integer_nn (rowBudget j) (by omega))
  have hM : 4*(rowBudget j:Int)*(n*n)≤(n*n)*(n*n) :=
    Int.mul_le_mul_of_nonneg_right hN (Int.mul_nonneg (by omega) (by omega))
  have h2 := le_trans (le_z hM) (boost_den_product_lower hn hk hkn)
  have he : Z (4*(rowBudget j:Int)*(n*n))=(Z 4).mul ((Z (rowBudget j)).mul (Z (n*n))) := by
    rw [z_mul,z_mul,Int.mul_assoc]
  rw [he] at h2
  have h3:=le_cancel_left h2 (integer_pos 4 (by decide))
  have h4:=le_trans h1 h3
  change FermiGridSources.closeSq 2 (fermi p r) (fermi q r)
  apply horizontal_gap_upper p q r 2 (by decide)
  rw [show r.d=Phi.one from row_d j]
  rw [show Z (2-1)=Phi.one by decide,pone_mul]
  simpa only [sq,pmul_one] using h4


end HyperbolicBugma.FermiHorizontalMetric

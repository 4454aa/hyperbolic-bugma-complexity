import FermiStripClearance

namespace HyperbolicBugma.FermiFarIntervals
set_option maxRecDepth 10000
set_option maxHeartbeats 1500000
open HyperbolicBugma.Physical HyperbolicBugma.Periodic HyperbolicBugma.AddressCoefficients
open HyperbolicBugma.DistanceCoefficient HyperbolicBugma.ExactVoronoi HyperbolicBugma.QuadraticOrder
open HyperbolicBugma.FermiFieldOrder HyperbolicBugma.FermiStrip HyperbolicBugma.LorentzCone
open HyperbolicBugma.FermiTemplateWindow HyperbolicBugma.FermiNearestRoute HyperbolicBugma.FermiAxisNearest
open HyperbolicBugma.FermiAdvance HyperbolicBugma.FermiBoost HyperbolicBugma.FermiVerticalRoute
open HyperbolicBugma.FermiHorizontalMetric HyperbolicBugma.FermiHorizontalPoint HyperbolicBugma.FermiHorizontalPointValid
open HyperbolicBugma.FermiHorizontalListSplit HyperbolicBugma.FermiHorizontalPointClose
open HyperbolicBugma.FermiHighRowCrossing HyperbolicBugma.FermiLocalCoordinates
open HyperbolicBugma.FermiRightEndpoint HyperbolicBugma.FermiMirroredShoulder HyperbolicBugma.FermiMarginMonotone
open HyperbolicBugma.ActualCenterRoute HyperbolicBugma.MetricDiscretization HyperbolicBugma.RoomTransport
open HyperbolicBugma.FermiHorizontalAttachSplit HyperbolicBugma.FermiTrimmedRoute HyperbolicBugma.FermiIncident
open HyperbolicBugma.ActualRoomSeparation HyperbolicBugma.FermiEdges HyperbolicBugma.FermiHorizontalSplice
open HyperbolicBugma.FermiOppositeClear HyperbolicBugma.FermiTemplateSize

theorem line_interval_far_long (k n : Nat) (hn : 2*k≤n) (a b : LinePoint)
    (ha : NN (pneg (retreat a).s)) (hb : NN b.s) {K : Int}
    (hK : K<(2:Int)^k) :
    Lt ((Z K).mul (a.d.mul b.d))
      (lineDot a (advanceN (n+1) b)) := by
  have he : lineDot a (advanceN (n+1) b)=
      lineDot (retreat a) (advanceN n b) := by
    rw [advanceN]
    have hh := dot_advance (retreat a) (advanceN n b)
    rwa [advance_retreat] at hh
  rw [he]
  let y:=advanceN n b
  have h1:=advance_lower_long hn b hb
  have hpow : ∀ m : Nat,0≤(2:Int)^m := by
    intro m
    induction m with
    | zero=>decide
    | succ m ih=>rw [Int.pow_succ]; exact Int.mul_nonneg ih (by decide)
  have h2:=le_mul_left (line_c_ge_d b) (integer_nn ((2:Int)^k) (hpow k))
  have hC:=le_trans h2 h1
  have h3:=le_mul (line_c_ge_d (retreat a)) hC (by
    apply nn_mul
    · exact integer_nn _ (hpow k)
    · exact Or.inr b.dpos) (Or.inr (retreat a).cpos)
  have hS:=nn_mul (Or.inr (by decide : phi.positive=true))
    (nn_mul ha (advanceN_s_nonneg n b hb))
  have hS' : NN (pneg (phi.mul ((retreat a).s.mul y.s))) := by
    unfold y
    have hh : phi.mul ((pneg (retreat a).s).mul (advanceN n b).s)=
      pneg (phi.mul ((retreat a).s.mul (advanceN n b).s)) := by
      unfold pneg
      rw [psub_mul,pmul_sub]
      simp only [pmul_comm Phi.zero,pmul_zero]
    rwa [hh] at hS
  have h4 : Le ((retreat a).c.mul y.c) (lineDot (retreat a) y) := by
    unfold Le lineDot pneg at *
    have hh : (((retreat a).c.mul y.c).sub (phi.mul ((retreat a).s.mul y.s))).sub ((retreat a).c.mul y.c)=
      Phi.zero.sub (phi.mul ((retreat a).s.mul y.s)) := by
      apply phi_ext <;> simp [Phi.sub,Phi.zero] <;> omega
    rwa [hh]
  have h5:=le_trans h3 h4
  change Le (a.d.mul ((Z ((2:Int)^k)).mul b.d)) _ at h5
  rw [show a.d.mul ((Z ((2:Int)^k)).mul b.d)=(Z ((2:Int)^k)).mul (a.d.mul b.d) by simp only [pmul_assoc,pmul_comm,pmul_left_comm]] at h5
  exact lt_trans_le (lt_mul_right (lt_z hK) (positive_mul a.dpos b.dpos)) h5


end HyperbolicBugma.FermiFarIntervals

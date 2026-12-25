import CutArmSharpBundle
import FermiLocalExtension
namespace HyperbolicBugma.OldPrefixRadiusBound
open HyperbolicBugma.CompleteCutArms HyperbolicBugma.TailPrefixData
open HyperbolicBugma.Physical HyperbolicBugma.Periodic HyperbolicBugma.AddressCoefficients
open HyperbolicBugma.DistanceCoefficient HyperbolicBugma.ExactVoronoi HyperbolicBugma.QuadraticOrder
open HyperbolicBugma.PhiInequalities HyperbolicBugma.SampleMargins HyperbolicBugma.LorentzCone
open HyperbolicBugma.FieldMetric HyperbolicBugma.ComputedEdges HyperbolicBugma.FieldSampleApprox
open HyperbolicBugma.RoomTransport HyperbolicBugma.ActualNearest
open HyperbolicBugma.DyadicAnnulus HyperbolicBugma.AnnulusStageList
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

def oldGuardChecked (v : Vec) : Bool :=
  decide (dot v v=Phi.one) && v.k.positive && !((v.k.sub (Z (2^110))).positive)

theorem old_guard_all : ∀ lock : Bool,∀ i : Fin 4,
    (List.range (cutPrefix lock i).length).all (fun j=>oldGuardChecked (oldCenter lock i j))=true := by native_decide

theorem old_guard_bound (lock : Bool) (i : Fin 4) {j : Nat} (hj : j<(cutPrefix lock i).length) :
    Future (oldCenter lock i j) ∧ closeSq (2^110) unitK (oldCenter lock i j) := by
  have h:=List.all_eq_true.mp (old_guard_all lock i) j (List.mem_range.mpr hj)
  simp only [oldGuardChecked,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true] at h
  obtain ⟨⟨hn,hp⟩,hf⟩:=h
  have hF:=center_future hn hp
  refine ⟨hF,center_le_close unitK_future hF (by decide) hn (by decide) ?_⟩
  unfold Le
  rw [TailSeparation.dot_swap,dot_unit_right]
  exact nn_sub_from_not_greater (by cases h' : ((oldCenter lock i j).k.sub (Z (2^110))).positive <;> simp_all)

theorem cutoff_radius_div_sharp : ∃ T : Int,(2^120:Int)≤T ∧ lowR stages=512*T := by
  let T:=baseR*(2:Int)^(stages-7)
  have hT : (2^120:Int)≤T := by
    have h:=Int.mul_le_mul_of_nonneg_left (pow2_mono (i:=20) (j:=stages-7) (by unfold stages; omega)) (by decide : 0≤baseR)
    exact Int.le_trans (by decide : (2^120:Int)≤baseR*2^20) h
  refine ⟨T,hT,?_⟩
  unfold T lowR stageLow
  have he : stages+2=(stages-7)+9 := by unfold stages; omega
  rw [he,pow2_add,show (2:Int)^9=512 by decide]
  rw [←Int.mul_assoc,Int.mul_comm (baseR*(2:Int)^(stages-7)) 512]

theorem radial_extension_old_clear {T : Int} (hT : (2^120:Int)≤T)
    {z : Vec} (hz : Future z) (hZ : ¬closeSq T unitK z)
    (lock : Bool) (i : Fin 4) {j : Nat} (hj : j<(cutPrefix lock i).length) :
    ¬closeSq 256 z (oldCenter lock i j) := by
  intro h
  obtain ⟨hv,hn⟩:=old_guard_bound lock i hj
  have hh:=close_triangle unitK_future hv hz hn (close_symm h)
  exact hZ (close_mono unitK_future hz (by decide) (by omega) hh)

end HyperbolicBugma.OldPrefixRadiusBound

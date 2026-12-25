import InputPrepare
namespace HyperbolicBugma.InputResolve
set_option maxHeartbeats 50000
open HyperbolicBugma
open HyperbolicBugma.Physical HyperbolicBugma.RoomTransport HyperbolicBugma.CoefficientBound
open HyperbolicBugma.GramInverse HyperbolicBugma.FramePorts HyperbolicBugma.CanonicalFrame HyperbolicBugma.DecimalKey
open HyperbolicBugma.FullState HyperbolicBugma.FullRules HyperbolicBugma.FullGeometry HyperbolicBugma.FullSearch
open HyperbolicBugma.BaseAlgebra HyperbolicBugma.AddressCoefficients HyperbolicBugma.AddressBitBound
theorem solveInput_correct {n : Nat} (I : LevelInput n) (hv : legalCenters I.centers) :
    solveInput I=true ↔ sourceWinnable I := by
  unfold solveInput sourceWinnable
  rw [checkWin_sound_complete (build (prepare I.centers) (floorOf I)) I.start]
  constructor
  · intro h
    exact ⟨prepare I.centers,prepare_source I.centers hv,h⟩
  · rintro ⟨fs,hf,hw⟩
    have he := source_unique I.centers fs hf
    exact he.symm ▸ hw

theorem prepared_center {n : Nat} (cs : Vector Vec n) (hv : legalCenters cs) (i : Fin n) :
    (prepare cs)[i].c0=cs[i] := by
  obtain ⟨ds,hd⟩ := hv i
  rw [prepared_entry cs i ds hd,normalized_center,hd]

theorem prepared_good {n : Nat} (cs : Vector Vec n) (hv : legalCenters cs) :
    ∀ i : Fin n, gramValid (prepare cs)[i]=true ∧ det (prepare cs)[i]=Phi.one := by
  intro i
  obtain ⟨ds,hd⟩ := hv i
  rw [prepared_entry cs i ds hd]
  obtain ⟨hg,hdet⟩ := follow_frame_valid origin ds origin_gram origin_det
  exact ⟨normalized_gram decimalKey _ hg,normalized_det decimalKey _ hdet⟩

def inputBits {n : Nat} (I : LevelInput n) (B : Nat) : Prop :=
  ∀ i : Fin n, vn I.centers[i]≤2^B

theorem prepared_coeff_bits {n : Nat} (I : LevelInput n) (B : Nat)
    (hv : legalCenters I.centers) (hb : inputBits I B) (i : Fin n) :
    fn (prepare I.centers)[i]≤2^(4*B+17) := by
  have H := frame_from_center_bound (prepare I.centers)[i] (prepared_good I.centers hv i).1
  rw [prepared_center I.centers hv i] at H
  have hk : pn I.centers[i].k≤2^B := by
    have h := hb i
    exact Nat.le_trans (show pn I.centers[i].k≤vn I.centers[i] by unfold vn; omega) h
  have ht := tangentBudget_exp hk
  have hB : 2^B≤2^(4*B+15) := Nat.pow_le_pow_right (by decide) (by omega)
  have h := hb i
  rw [show 4*B+17=(4*B+15)+2 by omega,Nat.pow_add]
  rw [show (2:Nat)^2=4 by decide]
  omega

theorem prepared_base_gram {n : Nat} (I : LevelInput n) (hv : legalCenters I.centers)
    (p : Fin n) (d h : Facing) :
    gramValid (base (prepare I.centers)[p] d h)=true :=
  baseGram _ _ _ (prepared_good I.centers hv p).1

theorem prepared_base_bits {n : Nat} (I : LevelInput n) (B : Nat)
    (hv : legalCenters I.centers) (hb : inputBits I B) (p : Fin n) (d h : Facing) :
    fn (base (prepare I.centers)[p] d h)≤2^(4*B+20) := by
  have H := base_bound (prepare I.centers)[p] d h
  have H' := prepared_coeff_bits I B hv hb p
  rw [show 4*B+20=(4*B+17)+3 by omega,Nat.pow_add]
  rw [show (2:Nat)^3=8 by decide]
  omega

end HyperbolicBugma.InputResolve

import FermiRightEndpoint
import FermiGridSources
namespace HyperbolicBugma.FermiMarginMonotone
set_option maxRecDepth 10000
set_option maxHeartbeats 1500000
open HyperbolicBugma.Physical HyperbolicBugma.Periodic HyperbolicBugma.AddressCoefficients
open HyperbolicBugma.DistanceCoefficient HyperbolicBugma.ExactVoronoi HyperbolicBugma.QuadraticOrder
open HyperbolicBugma.FermiFieldOrder HyperbolicBugma.FermiStrip HyperbolicBugma.LorentzCone
open HyperbolicBugma.FermiAdvance HyperbolicBugma.FermiBoost HyperbolicBugma.FermiVerticalRoute
open HyperbolicBugma.FermiTemplateWindow HyperbolicBugma.FermiNearestRoute
open HyperbolicBugma.FermiRightEndpoint HyperbolicBugma.FermiIncident

def margin (B : Int) (t r : LinePoint) : Prop :=
  Lt ((Z (B*B)).mul (sq t.d)) (phi.mul (sq (t.s.mul r.c)))

theorem margin_mono {B : Int} {t u r : LinePoint}
    (ht : NN t.s) (hu : NN u.s)
    (h : Le (t.s.mul u.d) (u.s.mul t.d))
    (hmargin : margin B t r) : margin B u r := by
  have hc := le_mul_right h (Or.inr r.cpos)
  have hc' : Le ((t.s.mul r.c).mul u.d) ((u.s.mul r.c).mul t.d) := by
    simpa only [pmul_assoc,pmul_comm,pmul_left_comm] using hc
  have hsq := le_sq hc' (nn_mul (nn_mul ht (Or.inr r.cpos)) (Or.inr u.dpos))
    (nn_mul (nn_mul hu (Or.inr r.cpos)) (Or.inr t.dpos))
  rw [sq_mul,sq_mul] at hsq
  have h2 := le_mul_left hsq (Or.inr (by decide : phi.positive=true))
  have h2' : Le ((phi.mul (sq (t.s.mul r.c))).mul (sq u.d))
      ((phi.mul (sq (u.s.mul r.c))).mul (sq t.d)) := by simpa only [sq_mul,pmul_assoc,pmul_comm,pmul_left_comm] using h2
  have h3 := lt_mul_right hmargin (positive_mul u.dpos u.dpos)
  have h4:=lt_trans_le h3 h2'
  have h4' : Lt (((Z (B*B)).mul (sq u.d)).mul (sq t.d))
      ((phi.mul (sq (u.s.mul r.c))).mul (sq t.d)) :=
    by simpa only [sq,pmul_assoc,pmul_comm,pmul_left_comm] using h4
  exact lt_cancel_right h4' (positive_mul t.dpos t.dpos)

theorem left_sample_s_mono {n m l : Int} (hn : 0<n) (hm : 0≤m) (hl : m≤l) (hln : l≤n) :
    Le (boostSample n m hn hm (by omega)).s (boostSample n l hn (by omega) hln).s := by
  unfold boostSample parameter paramS
  exact le_mul_left (le_mul_right (le_mul_right (le_z hl) (Or.inr A_pos)) (integer_nn n (by omega)))
    (integer_nn 2 (by decide))

theorem left_sample_d_antimono {n m l : Int} (hn : 0<n) (hm : 0≤m) (hl : m≤l) (hln : l≤n) :
    Le (boostSample n l hn (by omega) hln).d (boostSample n m hn hm (by omega)).d := by
  unfold boostSample parameter paramD Le
  have h := le_mul_right (le_z hl) (Or.inr A_pos)
  have hsq:=le_sq h (nn_mul (integer_nn m hm) (Or.inr A_pos)) (nn_mul (integer_nn l (by omega)) (Or.inr A_pos))
  have hφ:=le_mul_left hsq (Or.inr (by decide : phi.positive=true))
  unfold Le at hφ
  have he : ((sq (Z n)).sub (phi.mul (sq ((Z m).mul A)))).sub
      ((sq (Z n)).sub (phi.mul (sq ((Z l).mul A)))) =
      (phi.mul (sq ((Z l).mul A))).sub (phi.mul (sq ((Z m).mul A))) := by
    apply phi_ext <;> simp [Phi.sub] <;> omega
  rwa [he]

theorem left_sample_cross_mono {n m l : Int} (hn : 0<n) (hm : 0≤m) (hl : m≤l) (hln : l≤n) :
    let t:=boostSample n m hn hm (by omega)
    let u:=boostSample n l hn (by omega) hln
    Le (t.s.mul u.d) (u.s.mul t.d) := by
  dsimp only
  have hs:=left_sample_s_mono hn hm hl hln
  have hd:=left_sample_d_antimono hn hm hl hln
  have h1 := le_mul_right hs (Or.inr (boostSample n l hn (by omega) hln).dpos)
  have h2 := le_mul_left hd (boostSample_s_nonneg hn (by omega : 0≤l) hln)
  exact le_trans h1 h2

theorem left_margin_mono {n m l : Int} (hn : 0<n) (hm : 0≤m) (hl : m≤l) (hln : l≤n)
    {B : Int} {r : LinePoint} (hMargin : margin B (boostSample n m hn hm (by omega)) r) :
    margin B (boostSample n l hn (by omega) hln) r :=
  margin_mono (boostSample_s_nonneg hn hm (by omega)) (boostSample_s_nonneg hn (by omega) hln)
    (left_sample_cross_mono hn hm hl hln) hMargin

theorem margin_vertical_far {B : Int} (t s : LinePoint) (j : Nat)
    (h : margin B t (axis j)) : farSq B (fermi t (axis j)) (fermi axisOrigin s) := by
  apply transverse_far (fermi_future t (axis j)) (fermi_future axisOrigin s)
  · unfold fermi axisOrigin
    dsimp only
    rw [pmul_comm Phi.zero,FermiStrip.pmul_zero]
  · unfold margin at h
    rw [fermi_norm]
    unfold denom
    rw [axis_d,pmul_one]
    exact h

def ratioDen (n x c : Phi) : Phi := (n.mul n).sub (c.mul (x.mul x))
def ratioRight (n x c : Phi) : Phi := (n.sub x).mul (n.sub (c.mul x))

theorem right_ratio_identity (n m l c : Phi) :
    ((ratioRight n m c).mul (ratioDen n l c)).sub
      ((ratioRight n l c).mul (ratioDen n m c)) =
    (n.mul (l.sub m)).mul
      (((Phi.one.sub c).mul ((n.mul n).sub (c.mul (m.mul l)))).add
       ((c.add c).mul ((n.sub m).mul (n.sub l)))) := by
  unfold ratioDen ratioRight
  simp only [pmul_add,padd_mul,pmul_sub,psub_mul,pmul_assoc,pmul_comm,pmul_left_comm,pone_mul,pmul_one]
  apply phi_ext <;> simp [Phi.sub,Phi.add] <;> omega

theorem ratio_den_form {n m : Int} (hn : 0<n) (hm : 0≤m) (hmn : m≤n) :
    (boostSample n m hn hm hmn).d=ratioDen (Z n) (Z m) (phi.mul (sq A)) := by
  unfold boostSample parameter paramD ratioDen
  dsimp only
  rw [sq_mul]
  unfold sq
  simp only [pmul_assoc,pmul_comm,pmul_left_comm]

theorem ratio_right_form {n m : Int} (hn : 0<n) (hm : 0≤m) (hmn : m≤n) :
    (mirrorLine (retreat (boostSample n m hn hm hmn))).s=ratioRight (Z n) (Z m) (phi.mul (sq A)) := by
  change pneg ((phi.mul (boostSample n m hn hm hmn).s).sub (boostSample n m hn hm hmn).c)=_
  have he : pneg ((phi.mul (boostSample n m hn hm hmn).s).sub (boostSample n m hn hm hmn).c)=
      (boostSample n m hn hm hmn).c.sub (phi.mul (boostSample n m hn hm hmn).s) := by
    unfold pneg
    apply phi_ext <;> simp [Phi.zero,Phi.sub] <;> omega
  rw [he]
  change (paramC ((Z m).mul A) (Z n)).sub (phi.mul (paramS ((Z m).mul A) (Z n)))=_
  rw [right_sample_factor,←z_sub]
  rfl

theorem right_cross_mono {n m l : Int} (hn : 0<n) (hm : 0≤m) (hml : m≤l) (hln : l≤n) :
    let t:=mirrorLine (retreat (boostSample n m hn hm (by omega)))
    let u:=mirrorLine (retreat (boostSample n l hn (by omega) hln))
    Le (u.s.mul t.d) (t.s.mul u.d) := by
  dsimp only
  change Le ((mirrorLine (retreat (boostSample n l hn (by omega) hln))).s.mul (boostSample n m hn hm (by omega)).d)
    ((mirrorLine (retreat (boostSample n m hn hm (by omega)))).s.mul (boostSample n l hn (by omega) hln).d)
  rw [ratio_right_form,ratio_right_form,ratio_den_form,ratio_den_form]
  unfold Le
  rw [right_ratio_identity]
  let c := phi.mul (sq A)
  have hc : NN c := nn_mul (Or.inr (by decide : phi.positive=true)) (nn_square A)
  have hc1 : NN (Phi.one.sub c) := by exact lt_le A_small
  have hNM : NN ((Z n).sub (Z m)) := le_z (by omega)
  have hNL : NN ((Z n).sub (Z l)) := le_z hln
  have hLM : NN ((Z l).sub (Z m)) := le_z hml
  have hml2 : Le ((Z m).mul (Z l)) ((Z n).mul (Z n)) :=
    le_mul (le_z (by omega : m≤n)) (le_z hln) (integer_nn l (by omega)) (integer_nn n (by omega))
  have hcml : Le (c.mul ((Z m).mul (Z l))) ((Z m).mul (Z l)) := by
    have h:=le_mul_right (lt_le A_small) (nn_mul (integer_nn m hm) (integer_nn l (by omega)))
    rw [show Z 1=Phi.one by rfl,pone_mul] at h
    exact h
  have hP:=le_trans hcml hml2
  exact nn_mul (nn_mul (integer_nn n (by omega)) hLM)
    (nn_add (nn_mul hc1 hP) (nn_mul (nn_add hc hc) (nn_mul hNM hNL)))

theorem right_sample_nonnegative {n m : Int} (hn : 0<n) (hm : 0≤m) (hmn : m≤n) :
    NN (mirrorLine (retreat (boostSample n m hn hm hmn))).s := by
  change NN (pneg (retreat (boostSample n m hn hm hmn)).s)
  exact HyperbolicBugma.FermiGridSources.retreat_sample_s_nonpos hn hm hmn

theorem right_margin_antimono {n m l : Int} (hn : 0<n) (hm : 0≤m) (hml : m≤l) (hln : l≤n)
    {B : Int} {r : LinePoint} (hMargin : margin B (mirrorLine (retreat (boostSample n l hn (by omega) hln))) r) :
    margin B (mirrorLine (retreat (boostSample n m hn hm (by omega)))) r :=
  margin_mono (right_sample_nonnegative hn (by omega) hln) (right_sample_nonnegative hn hm (by omega))
    (right_cross_mono hn hm hml hln) hMargin

end HyperbolicBugma.FermiMarginMonotone

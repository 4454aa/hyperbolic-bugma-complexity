import FermiTemplateWindow
import CoefficientBound

namespace HyperbolicBugma.FermiTemplateSize
set_option maxRecDepth 10000
set_option maxHeartbeats 5000000
open HyperbolicBugma.Physical HyperbolicBugma.Periodic HyperbolicBugma.AddressCoefficients
open HyperbolicBugma.DistanceCoefficient HyperbolicBugma.ExactVoronoi HyperbolicBugma.QuadraticOrder
open HyperbolicBugma.FermiFieldOrder HyperbolicBugma.FermiStrip HyperbolicBugma.LorentzCone
open HyperbolicBugma.FermiAdvance HyperbolicBugma.FermiTemplateWindow
open HyperbolicBugma.RoomTransport HyperbolicBugma.CoefficientBound

theorem east_growth (v : Vec) : vn (eastBoost v)≤4*vn v := by
  unfold eastBoost vn
  dsimp only
  have h1:=pn_mul phi (v.k.add v.x)
  have h2:=pn_add v.k v.x
  have h3:=pn_add v.k (phi.mul v.x)
  have h4:=pn_mul phi v.x
  have hp : pn phi=1 := by decide
  rw [hp] at h1 h4
  omega

theorem translate_growth (n : Nat) (v : Vec) : vn (xTranslate n v)≤4^n*vn v := by
  induction n with
  | zero=>simp [xTranslate]
  | succ n ih=>
    rw [xTranslate,Nat.pow_succ]
    have h:=Nat.mul_le_mul_left 4 ih
    rw [show 4*(4^n*vn v)=(4^n*4)*vn v by ac_rfl] at h
    exact Nat.le_trans (east_growth _) h

theorem translated_binary_size {m : Nat} {v : Vec} (hv : vn v≤2^m) (n : Nat) :
    vn (xTranslate n v)≤2^(2*n+m) := by
  have h:=Nat.mul_le_mul_left (4^n) hv
  have h' := Nat.le_trans (translate_growth n v) h
  rw [show 4^n*2^m=2^(2*n+m) by
    rw [Nat.pow_add,Nat.pow_mul]
  ] at h'
  exact h'

/-- No per-placement search; a template is transported once by each
    exact column translation. Its size and each coordinate bit bound
    are explicitly unchanged/linear respectively. -/
theorem translated_template_size (xs : List Vec) {m : Nat}
    (h : ∀ v∈xs,vn v≤2^m) (n : Nat) :
    (xs.map (xTranslate n)).length=xs.length ∧
      ∀ v∈xs.map (xTranslate n),vn v≤2^(2*n+m) := by
  constructor
  · simp
  · intro v hv
    obtain ⟨w,hw,rfl⟩:=List.mem_map.mp hv
    exact translated_binary_size (h w hw) n

theorem advance_c_nondec (a : LinePoint) (ha : NN a.s) : Le a.c (advance a).c := by
  have h0:=le_mul_right (Or.inr (by decide) : Le Phi.one phi) (Or.inr a.cpos)
  rw [pone_mul] at h0
  exact le_trans h0 (advance_c_lower a ha)

theorem advanceN_c_nondec (n : Nat) (a : LinePoint) (ha : NN a.s) :
    Le a.c (advanceN n a).c := by
  induction n with
  | zero=>exact le_refl _
  | succ n ih=>exact le_trans ih (advance_c_nondec _ (advanceN_s_nonneg n _ ha))

theorem advance_lower_long {k n : Nat} (hkn : 2*k≤n) (a : LinePoint) (ha : NN a.s) :
    Le ((Z ((2:Int)^k)).mul a.c) (advanceN n a).c := by
  have he : n=n-2*k+2*k := by omega
  rw [he,advanceN_add]
  exact le_trans (advance_even_lower k a ha) (advanceN_c_nondec _ _ (advanceN_s_nonneg _ _ ha))

theorem translated_anchor_far_ge {n k : Nat} (hkn : 2*k≤n) {K : Int} (hK : 0<K) (hk : K<(2:Int)^k) :
    farSq K unitK (xTranslate n unitK) := by
  have h:=advance_lower_long hkn axisOrigin (by left; rfl)
  change Le ((Z (2^k)).mul Phi.one) (advanceN n axisOrigin).c at h
  rw [pmul_one] at h
  have hh := lt_trans_le (lt_z hk) h
  have hd : dot unitK (xTranslate n unitK)=(advanceN n axisOrigin).c := by
    rw [translate_origin_eq,TailSeparation.dot_swap,dot_unitK]
    unfold fermi axisOrigin; dsimp only
    rw [pmul_one]
  have hn : dot (xTranslate n unitK) (xTranslate n unitK)=Phi.one := by
    rw [translate_dot]; decide
  have hs:=lt_sq hh (integer_pos K hK) (Or.inr (advanceN n axisOrigin).cpos)
  unfold farSq
  rw [hn,show dot unitK unitK=Phi.one by decide,pmul_one,pmul_one,hd,←z_sq]
  exact hs

theorem template_long_window {u v : Vec} {C B K : Int}
    (hu : Future u) (hv : Future v)
    (hcu : closeSq C unitK u) (hcv : closeSq C unitK v)
    (hC : 0≤C) (hB : 0≤B) (hK : 4*C*C*B≤K) (hKpos : 0<K)
    {k n : Nat} (hn : 2*k≤n) (hk : K<(2:Int)^k) :
    ¬closeSq B u (xTranslate n v) :=
  finite_window_exclusion hu hv hcu hcv hC hB hK (translated_anchor_far_ge hn hKpos hk)

end HyperbolicBugma.FermiTemplateSize

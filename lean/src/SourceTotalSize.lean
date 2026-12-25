import SourceTotalReduction
namespace HyperbolicBugma.SourceTotalReduction
open HyperbolicBugma.GadgetSource HyperbolicBugma.GadgetEncoding HyperbolicBugma.SourceValidityCheck
open HyperbolicBugma.SourceOrderRecovery HyperbolicBugma.InputResolve HyperbolicBugma.InputLength
set_option maxHeartbeats 300000
def length (I:AnyLevel) : Nat := inputLength I.2
def isLegal (I:AnyLevel) : Prop := legalCenters I.2.centers

theorem total_legal (w:Nat)
    (construct:(S:Instance)→Valid S→(endpointList S).Nodup→Bandwidth S w→AnyLevel)
    (HL:∀ S hV hN B,isLegal (construct S hV hN B)) (xs:List Bool) :
    isLegal (total w construct xs) := by
  unfold total
  cases h:decode xs with
  | none=>exact reject_legal
  | some S=>
    simp only [h]
    by_cases hv:sourceOK S=true
    · simp only [dif_pos hv]
      cases hb:recoverBandwidth S w with
      | none=>exact reject_legal
      | some B=>exact HL _ _ _ _
    · simp only [dif_neg hv]
      exact reject_legal

theorem total_polynomial_length (w K:Nat)
    (construct:(S:Instance)→Valid S→(endpointList S).Nodup→Bandwidth S w→AnyLevel)
    (HS:∀ S hV hN B,length (construct S hV hN B)≤K*((encode S).length+1)^2)
    (xs:List Bool) :
    length (total w construct xs)≤(K+length reject)*(xs.length+1)^2 := by
  have fallback : length reject≤(K+length reject)*(xs.length+1)^2 := by
    have H:1≤(xs.length+1)^2:=by rw [Nat.pow_two]; exact Nat.mul_le_mul (show 1≤xs.length+1 by omega) (show 1≤xs.length+1 by omega)
    have H':=Nat.mul_le_mul (show length reject≤K+length reject by omega) H
    simpa using H'
  unfold total
  cases h:decode xs with
  | none=>exact fallback
  | some S=>
    simp only [h]
    by_cases hv:sourceOK S=true
    · simp only [dif_pos hv]
      cases hb:recoverBandwidth S w with
      | none=>exact fallback
      | some B=>
        have he:=decode_sound h
        have H:=HS S ((sourceOK_spec S).mp hv).1 ((sourceOK_spec S).mp hv).2 B
        rw [←he] at H
        exact Nat.le_trans H (Nat.mul_le_mul_right _ (by omega))
    · simp only [dif_neg hv]
      exact fallback

#print axioms total_polynomial_length
end HyperbolicBugma.SourceTotalReduction

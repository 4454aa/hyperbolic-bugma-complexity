import SourceValidityCheck
import SourceDecodeExact
import EndpointFastReduction
import BandwidthSearchCost
namespace HyperbolicBugma.SourceTotalReduction
open HyperbolicBugma.GadgetSource HyperbolicBugma.GadgetEncoding HyperbolicBugma.SourceValidityCheck
open HyperbolicBugma.SourceOrderRecovery HyperbolicBugma.InputResolve HyperbolicBugma.FullState
open HyperbolicBugma.RoomTransport HyperbolicBugma.CoefficientBound HyperbolicBugma.FullRules
open HyperbolicBugma.FullSearch HyperbolicBugma.CanonicalGaugeGeometry
set_option maxHeartbeats 300000
set_option maxRecDepth 2000

abbrev AnyLevel := Σ n, LevelInput n
def accepts (I:AnyLevel) : Prop := solveInput I.2=true

def rejectInput : LevelInput 1 :=
  ⟨Vector.ofFn (fun _=>origin.c0),Vector.ofFn (fun _=>none),⟨.cons empty .nil,0,0,0,2⟩⟩

def reject : AnyLevel := ⟨1,rejectInput⟩

theorem reject_legal : legalCenters rejectInput.centers := by
  intro i
  exact ⟨[],by simp [rejectInput,follow]⟩

theorem reject_no : ¬accepts reject := by
  intro H
  have hw:sourceWinnable rejectInput:=(solveInput_correct rejectInput reject_legal).mp H
  obtain ⟨fs,_,t,ht,xs,P⟩:=hw
  cases P with
  | nil=>simp [rejectInput] at ht
  | cons ha _=>
    obtain ⟨d,hd⟩:=ha
    simp [transition,rejectInput] at hd

-- Given a constructive assembly on valid, bounded-bandwidth instances, this
-- function handles *every* source bitstring, including malformed inputs.
def total (w:Nat) (construct:(S:Instance)→Valid S→(endpointList S).Nodup→Bandwidth S w→AnyLevel)
    (xs:List Bool) : AnyLevel :=
  match decode xs with
  | none=>reject
  | some S=>
    if h:sourceOK S=true then
      match recoverBandwidth S w with
      | none=>reject
      | some B=>construct S ((sourceOK_spec S).mp h).1 ((sourceOK_spec S).mp h).2 B
    else reject

theorem total_correct (w:Nat) (hw:0<w)
    (construct:(S:Instance)→Valid S→(endpointList S).Nodup→Bandwidth S w→AnyLevel)
    (HC:∀ S hV hN B,accepts (construct S hV hN B)↔solvable S) (xs:List Bool) :
    accepts (total w construct xs)↔boundedSource w xs := by
  unfold total boundedSource
  cases h:decode xs with
  | none=>simp [h,reject_no]
  | some S=>
    simp only [h,Option.some.injEq]
    by_cases hv:sourceOK S=true
    · simp only [dif_pos hv]
      have Hvalid:Valid S ∧ (endpointList S).Nodup:=(sourceOK_spec S).mp hv
      cases hb:recoverBandwidth S w with
      | none=>
        simp only [hb]
        have Hno:¬Nonempty (Bandwidth S w):=fun hn=>by
          have he: (recoverBandwidth S w).isSome=true:=(recoverBandwidth_iff hw).mpr hn
          simp [hb] at he
        constructor
        · intro hr;exact False.elim (reject_no hr)
        · rintro ⟨T,he,_,_,HB,_⟩
          subst T
          exact False.elim (Hno HB)
      | some B=>
        simp only [hb,HC]
        constructor
        · intro hs
          exact ⟨S,rfl,Hvalid.1,Hvalid.2,⟨B⟩,hs⟩
        · rintro ⟨T,he,_,_,_,H⟩
          subst T
          exact H
    · simp only [dif_neg hv]
      constructor
      · intro hfalse;exact False.elim (reject_no hfalse)
      · rintro ⟨T,he,hV,hN,_,_⟩
        subst T
        exact False.elim (hv ((sourceOK_spec S).mpr ⟨hV,hN⟩))

#print axioms total_correct
end HyperbolicBugma.SourceTotalReduction

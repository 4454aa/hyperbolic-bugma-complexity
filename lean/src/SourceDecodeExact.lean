import GadgetEncoding
namespace HyperbolicBugma.SourceValidityCheck
open HyperbolicBugma.GadgetSource HyperbolicBugma.GadgetEncoding HyperbolicBugma.StripLayout
set_option maxHeartbeats 300000

theorem readPort_sound {xs rest:List Nat} {p:Port} (H:readPort xs=some (p,rest)) :
    xs=codePort p++rest := by
  cases xs with
  | nil=>simp [readPort] at H
  | cons a ys=>cases ys with
    | nil=>simp [readPort] at H
    | cons b zs=>
      by_cases hb:b<4
      · simp [readPort,hb] at H
        obtain ⟨rfl,rfl⟩:=H
        rfl
      · simp [readPort,hb] at H

theorem decodeDevice_sound {a:Nat} {d:Device} (H:decodeDevice a=some d) :
    a=codeDevice d := by
  unfold decodeDevice at H
  split at H <;> first | contradiction | (cases H; rfl)

theorem readDevice_sound {xs rest:List Nat} {d:Device} (H:readDevice xs=some (d,rest)) :
    xs=codeDeviceWord d++rest := by
  cases xs with
  | nil=>simp [readDevice] at H
  | cons a ys=>
    unfold readDevice at H
    cases h:decodeDevice a with
    | none=>simp [h] at H
    | some b=>
      simp [h] at H
      obtain ⟨rfl,rfl⟩:=H
      rw [decodeDevice_sound h]
      rfl

theorem readMatch_sound {xs rest:List Nat} {p:Port×Port} (H:readMatch xs=some (p,rest)) :
    xs=codeMatch p++rest := by
  unfold readMatch at H
  cases h:readPort xs with
  | none=>simp [h,bind,Option.bind] at H
  | some z=>
    rcases z with ⟨a,ys⟩
    simp only [h,bind,Option.bind] at H
    cases h':readPort ys with
    | none=>simp [h'] at H
    | some z=>
      rcases z with ⟨b,zs⟩
      simp [h',Pure.pure] at H
      obtain ⟨rfl,rfl⟩:=H
      rw [readPort_sound h,readPort_sound h',codeMatch,List.append_assoc]

theorem readMany_sound {A:Type} (read:List Nat→Option (A×List Nat)) (code:A→List Nat)
    (sound:∀ {xs rest a},read xs=some (a,rest)→xs=code a++rest)
    (n:Nat) {xs rest:List Nat} {as:List A} (H:readMany read n xs=some (as,rest)) :
    as.length=n ∧ xs=as.flatMap code++rest := by
  induction n generalizing xs rest as with
  | zero=>
    simp [readMany] at H
    obtain ⟨rfl,rfl⟩:=H
    simp
  | succ n ih=>
    unfold readMany at H
    cases h:read xs with
    | none=>simp [h,bind,Option.bind] at H
    | some z=>
      rcases z with ⟨a,ys⟩
      simp only [h,bind,Option.bind] at H
      cases h':readMany read n ys with
      | none=>simp [h'] at H
      | some z=>
        rcases z with ⟨bs,zs⟩
        simp [h',Pure.pure] at H
        obtain ⟨rfl,rfl⟩:=H
        obtain ⟨hl,he⟩:=ih h'
        exact ⟨by simp [hl],by rw [sound h,he];simp [List.append_assoc]⟩

theorem readWords_sound {xs:List Nat} {S:Instance} (H:readWords xs=some S) :
    xs=words S := by
  cases xs with
  | nil=>simp [readWords] at H
  | cons n xs=>
    unfold readWords at H
    cases h:readMany readDevice n xs with
    | none=>simp [h,bind,Option.bind] at H
    | some z=>
      rcases z with ⟨ds,ys⟩
      simp only [h,bind,Option.bind] at H
      cases ys with
      | nil=>simp at H
      | cons m ys=>
        cases h':readMany readMatch m ys with
        | none=>simp [h'] at H
        | some z=>
          rcases z with ⟨ms,zs⟩
          simp only [h',Option.bind] at H
          cases hx:readPort zs with
          | none=>simp [hx] at H
          | some z=>
            rcases z with ⟨s,ws⟩
            simp only [hx,Option.bind] at H
            cases hy:readPort ws with
            | none=>simp [hy] at H
            | some z=>
              rcases z with ⟨g,rest⟩
              simp only [hy,Option.bind] at H
              split at H
              · rename_i he
                have hr:rest=[]:=List.isEmpty_iff.mp he
                subst rest
                cases H
                obtain ⟨hdl,hd⟩:=readMany_sound readDevice codeDeviceWord (@readDevice_sound) n h
                obtain ⟨hml,hm⟩:=readMany_sound readMatch codeMatch (@readMatch_sound) m h'
                rw [hd,hm,readPort_sound hx,readPort_sound hy]
                simp [words,hdl,hml,List.append_assoc]
              · contradiction

theorem readNat_sound {xs rest:List Bool} {a:Nat} (H:readNat xs=some (a,rest)) :
    xs=writeNat a++rest := by
  induction xs generalizing a rest with
  | nil=>simp [readNat] at H
  | cons x xs ih=>
    cases x
    · simp [readNat] at H
      obtain ⟨rfl,rfl⟩:=H
      rfl
    · cases h:readNat xs with
      | none=>simp [readNat,h] at H
      | some z=>
        rcases z with ⟨n,ys⟩
        simp [readNat,h] at H
        obtain ⟨rfl,rfl⟩:=H
        rw [ih h]
        simp [writeNat,List.replicate_succ,List.cons_append]

theorem readAll_sound {xs:List Bool} {ns:List Nat} (H:readAll xs=some ns) :
    xs=writeWords ns := by
  cases xs with
  | nil=>
    simp [readAll] at H
    subst ns
    rfl
  | cons x xs=>
    rw [readAll] at H
    cases h:readNat (x::xs) with
    | none=>simp [h,bind,Option.bind] at H
    | some z=>
      rcases z with ⟨n,ys⟩
      simp only [h,bind,Option.bind] at H
      split at H
      · rename_i hlt
        cases hy:readAll ys with
        | none=>simp [hy] at H
        | some ms=>
          simp [hy,Pure.pure] at H
          subst ns
          rw [readNat_sound h,readAll_sound hy]
          rfl
      · contradiction
termination_by xs.length

theorem decode_sound {xs:List Bool} {S:Instance} (H:decode xs=some S) : xs=encode S := by
  unfold decode at H
  cases h:readAll xs with
  | none=>simp [h,bind,Option.bind] at H
  | some ns=>
    simp only [h,Option.bind] at H
    rw [readAll_sound h,readWords_sound H]
    rfl

end HyperbolicBugma.SourceValidityCheck

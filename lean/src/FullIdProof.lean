import FullRules

namespace HyperbolicBugma.FullIdProof
open HyperbolicBugma.FullRules HyperbolicBugma.FullState
open HyperbolicBugma

theorem validId_bounded {x : Nat} (h : validId x=true) : x<132 := by
  simp [validId,heart,enemy] at h
  omega

theorem fromId_legal (x : Nat) (h : Facing) (hx : validId x=true) :
    ∃ c, fromId x h=some c ∧ cellId c=x ∧ (x=0 ∨ cellHeading c=h) := by
  have hb := validId_bounded hx
  let q : Fin 132 := ⟨x,hb⟩
  have H : ∀ (i : Fin 132) (j : Facing),
      validId i.val=true →
      ∃ c : Cell, fromId i.val j=some c ∧ cellId c=i.val ∧ (i.val=0 ∨ cellHeading c=j) := by decide
  exact H q h hx

theorem writeId_id {n : Nat} (s : State n) (p : Fin n) (x : Nat) (h : Facing)
    (hx : validId x=true) : idAt (writeId s p x h) p=x := by
  obtain ⟨c,hc,hi,_⟩ := fromId_legal x h hx
  unfold idAt writeId
  rw [hc]
  simpa [get_writeCell_same] using hi

theorem writeId_heading {n : Nat} (s : State n) (p : Fin n) (x : Nat) (h : Facing)
    (hx : validId x=true) (h0 : x≠0) : heading (writeId s p x h) p=h := by
  obtain ⟨c,hc,_,hh⟩ := fromId_legal x h hx
  unfold heading writeId
  rw [hc]
  simp only [Option.getD_some,get_writeCell_same]
  exact hh.resolve_left h0

theorem heart_legal {x : Nat} (h : heart x=true) : validId x=true := by simp [validId,h]
theorem heart_bounded {x : Nat} (h : heart x=true) : x<132 :=
  validId_bounded (heart_legal h)

theorem heart_damage {x : Nat} (h : heart x=true) (hh : x%10>1) :
    heart (x-1)=true := by
  have hb := heart_bounded h
  have H : ∀ i : Fin 132, heart i.val=true → i.val%10>1 → heart (i.val-1)=true := by decide
  exact H ⟨x,hb⟩ h hh

theorem heart_heal {x : Nat} (h : heart x=true) (h0 : x≠131) (hh : x%10<3) :
    heart (x+1)=true := by
  have hb := heart_bounded h
  have H : ∀ i : Fin 132, heart i.val=true → i.val≠131 → i.val%10<3 → heart (i.val+1)=true := by decide
  exact H ⟨x,hb⟩ h h0 hh

theorem heart_next {x : Nat} (h : heart x=true) :
    heart (if x==131 then 131 else (x/10)*10+1)=true := by
  have hb := heart_bounded h
  have H : ∀ i : Fin 132, heart i.val=true →
      heart (if i.val==131 then 131 else (i.val/10)*10+1)=true := by decide
  exact H ⟨x,hb⟩ h

theorem heart_swap {x : Nat} (h : heart x=true) : heart (swapColor x)=true := by
  have hb := heart_bounded h
  have H : ∀ i : Fin 132, heart i.val=true → heart (swapColor i.val)=true := by decide
  exact H ⟨x,hb⟩ h

theorem heart_change {x : Nat} (h : heart x=true) (hx : x≠131) (right : Bool) :
    heart (changedColor x right)=true := by
  have hb := heart_bounded h
  have H : ∀ (i : Fin 132) (r : Bool), heart i.val=true → i.val≠131 → heart (changedColor i.val r)=true := by decide
  exact H ⟨x,hb⟩ right h hx

theorem scanAux_hearts {n : Nat} (s : State n) (xs : List (Fin n × Facing))
    (color : Option Nat) {p : Fin n} {h : Facing} {id : Nat}
    (hm : (p,h,id) ∈ scanAux s xs color) : heart id=true := by
  induction xs generalizing color with
  | nil => simp [scanAux] at hm
  | cons v xs ih =>
    obtain ⟨q,j⟩ := v
    simp only [scanAux] at hm
    split at hm
    · simp at hm
    · rename_i hn
      have hq : heart (idAt s q)=true := by
        cases he : heart (idAt s q) <;> simp [he] at hn ⊢
      rcases List.mem_cons.mp hm with heq|ht
      · have hi : id=idAt s q := congrArg Prod.snd (congrArg Prod.snd heq)
        simpa [hi] using hq
      · split at ht
        · exact ih _ ht
        · simp at ht

theorem scan_hearts {n : Nat} (g : Geometry n) (s : State n) (q : Fin n)
    {p : Fin n} {h : Facing} {id : Nat}
    (hm : (p,h,id) ∈ scan g s q) : heart id=true := by
  unfold scan at hm
  split at hm
  · exact scanAux_hearts s _ _ hm
  · simp at hm

theorem heartType {x : Nat} (h : heart x=true) : 10≤x/10 ∧ x/10≤13 := by
  have H : ∀ i : Fin 132, heart i.val=true → 10≤i.val/10 ∧ i.val/10≤13 := by decide
  exact H ⟨x,heart_bounded h⟩ h

theorem stackId_heart (color z : Nat) (hc : 10≤color ∧ color≤13) (hz : 1≤z ∧ z≤3) :
    heart (if color==13 then 131 else color*10+z)=true := by
  have hcl : color<14 := by omega
  have hzl : z<4 := by omega
  have H : ∀ (c : Fin 14) (v : Fin 4), 10≤c.val → 1≤v.val →
      heart (if c.val==13 then 131 else c.val*10+v.val)=true := by decide
  exact H ⟨color,hcl⟩ ⟨z,hzl⟩ hc.1 hz.1

theorem stackIdsAux_hearts (color fuel k : Nat) (hc : 10≤color ∧ color≤13) (x : Nat)
    (hx : x ∈ stackIdsAux color fuel k) : heart x=true := by
  induction fuel generalizing k with
  | zero => simp [stackIdsAux] at hx
  | succ f ih =>
    simp only [stackIdsAux] at hx
    split at hx
    · simp at hx
    · rename_i hk
      rcases List.mem_cons.mp hx with he|ht
      · rw [he]
        apply stackId_heart color _ hc
        split <;> omega
      · exact ih _ ht

theorem stackIds_hearts (color k : Nat) (hc : 10≤color ∧ color≤13) (x : Nat)
    (hx : x ∈ stackIds k color) : heart x=true :=
  stackIdsAux_hearts color k k hc x hx

end HyperbolicBugma.FullIdProof

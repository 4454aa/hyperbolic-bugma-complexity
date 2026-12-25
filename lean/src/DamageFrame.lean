import WriteFrame
import ScanFrame

namespace HyperbolicBugma.DamageFrame
open HyperbolicBugma.Game
open HyperbolicBugma.PushFrame (heading)
open HyperbolicBugma.ScanFrame (relabelHearts)
open HyperbolicBugma.WriteFrame

def related (R : Nat→Prop) (f off : Nat→Nat) (s t : State) : Prop :=
  agreeBoard R f off s t ∧ t.player=f s.player ∧ t.status=s.status

theorem related_write {R : Nat→Prop} {f off : Nat→Nat} {s t : State}
    (hm : related R f off s t) (hi : injectOn R f) {q id h : Nat} (hq : R q) :
    related R f off (write s q id h) (write t (f q) id (heading off q h)) :=
  ⟨write_commutes hm.1 hi hq,hm.2.1,hm.2.2⟩

theorem related_clear {R : Nat→Prop} {f off : Nat→Nat} {s t : State}
    (hm : related R f off s t) (hi : injectOn R f) {q : Nat} (hq : R q) :
    related R f off (clear s q) (clear t (f q)) :=
  ⟨clear_commutes hm.1 hi hq,hm.2.1,hm.2.2⟩

theorem related_status {R : Nat→Prop} {f off : Nat→Nat} {s t : State}
    (hm : related R f off s t) (status : Nat) :
    related R f off {s with status:=status} {t with status:=status} :=
  ⟨hm.1,hm.2.1,rfl⟩

def damageFrom (s : State) (p : Nat) (xs : List (Nat×Nat×Nat)) : State :=
  match xs.head?, xs.getLast? with
  | some (_,_,first), some (q,h,id) =>
    if first==131 then s
    else if id%10>1 then write s q (id-1) h
    else let t := clear s q
         if xs.length==1 then
           let t := clear t p
           if p==s.player then {t with status := 2} else t
         else t
  | _, _ => s

theorem damage_eq (g : Geometry) (s : State) (p : Nat) :
    damage g s p=damageFrom s p (scan g s p) := rfl

theorem head_relabel (f off : Nat→Nat) (xs : List (Nat×Nat×Nat)) :
    (relabelHearts f (heading off) xs).head? =
      xs.head?.map (fun (q,h,id) => (f q,heading off q h,id)) := by
  simp [relabelHearts,List.head?_map]

theorem last_relabel (f off : Nat→Nat) (xs : List (Nat×Nat×Nat)) :
    (relabelHearts f (heading off) xs).getLast? =
      xs.getLast?.map (fun (q,h,id) => (f q,heading off q h,id)) := by
  simp [relabelHearts,List.getLast?_map]

theorem damageFrom_commutes {R : Nat→Prop} {f off : Nat→Nat} {s t : State}
    (hm : related R f off s t) (hi : injectOn R f)
    {p : Nat} (hp : R p) (hplayer : R s.player)
    {xs : List (Nat×Nat×Nat)} (hc : ∀ x∈xs,R x.1) :
    related R f off (damageFrom s p xs) (damageFrom t (f p) (relabelHearts f (heading off) xs)) := by
  simp only [damageFrom,head_relabel,last_relabel]
  cases hh : xs.head? with
  | none => simp [hh]; exact hm
  | some first =>
    rcases first with ⟨a,b,fid⟩
    cases hl : xs.getLast? with
    | none => simp [hh,hl]; exact hm
    | some last =>
      rcases last with ⟨q,h,id⟩
      have hq : R q := hc (q,h,id) (List.mem_of_getLast?_eq_some hl)
      have hlen : (relabelHearts f (heading off) xs).length=xs.length := by simp [relabelHearts]
      have hpe : (f p==t.player)=(p==s.player) := by
        rw [hm.2.1]
        by_cases he : p=s.player
        · simp [he]
        · have hf : f p≠f s.player := fun he' => he (hi hp hplayer he')
          have h1 : (f p==f s.player)=false := by simpa [beq_iff_eq] using hf
          have h2 : (p==s.player)=false := by simpa [beq_iff_eq] using he
          rw [h1,h2]
      simp only [hh,hl,Option.map,Option.map_some,hlen,hpe]
      split
      · exact hm
      · split
        · exact related_write hm hi hq
        · split
          · split
            · exact related_status (related_clear (related_clear hm hi hq) hi hp) 2
            · exact related_clear (related_clear hm hi hq) hi hp
          · exact related_clear hm hi hq

/-- Once the consumed scan agrees, damaging a heart or removing a creature
    commutes with the same cell and heading embedding, including death. -/
theorem damage_commutes {R : Nat→Prop} {f off : Nat→Nat} {g g' : Geometry} {s t : State}
    (hm : related R f off s t) (hi : injectOn R f)
    {p : Nat} (hp : R p) (hplayer : R s.player)
    (hc : ∀ x∈scan g s p,R x.1)
    (hscan : scan g' t (f p)=relabelHearts f (heading off) (scan g s p)) :
    related R f off (damage g s p) (damage g' t (f p)) := by
  rw [damage_eq,damage_eq,hscan]
  exact damageFrom_commutes hm hi hp hplayer hc

end HyperbolicBugma.DamageFrame

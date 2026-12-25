import FullBridge
import FullIdProof
import BoardTransport
namespace HyperbolicBugma.RestrictedEncoding
open HyperbolicBugma.FullBridge HyperbolicBugma.FullState HyperbolicBugma
open HyperbolicBugma.Game

/-- Exact finite entity alphabet of the original genuine reduction.
No walls, floor switches, blue-enemy side effects or invincibility-state
changes are used by its actual locks and goal. -/
def allowedEntity (x:Game.Entity) : Prop :=
  (x.id=0∨x.id=1∨Game.heart x.id=true∨Game.enemy x.id=true) ∧
  x.h<4 ∧ (x.id=0→x.h=0)

def goodState (n:Nat) (s:Game.State) : Prop :=
  s.cells.size=n ∧ s.player<n ∧ s.status<3 ∧ ∀ p<n,allowedEntity s.cells[p]!

theorem allowed_kind {x:Game.Entity} (H:allowedEntity x) :
    x.id=0∨∃ k:Kind,kindOf x.id=some k := by
  rcases H.1 with h|h|h|h
  · exact Or.inl h
  · exact Or.inr ⟨0,by simpa [h] using (show kindOf 1=some (0:Kind) by decide)⟩
  · have hid : x.id=101∨x.id=102∨x.id=103∨x.id=111∨x.id=112∨x.id=113∨
       x.id=121∨x.id=122∨x.id=123∨x.id=131 := by
      unfold Game.heart at h
      simp only [Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
      omega
    rcases hid with hm|hm|hm|hm|hm|hm|hm|hm|hm|hm
    · exact Or.inr ⟨1,by rw [hm];decide⟩
    · exact Or.inr ⟨2,by rw [hm];decide⟩
    · exact Or.inr ⟨3,by rw [hm];decide⟩
    · exact Or.inr ⟨4,by rw [hm];decide⟩
    · exact Or.inr ⟨5,by rw [hm];decide⟩
    · exact Or.inr ⟨6,by rw [hm];decide⟩
    · exact Or.inr ⟨7,by rw [hm];decide⟩
    · exact Or.inr ⟨8,by rw [hm];decide⟩
    · exact Or.inr ⟨9,by rw [hm];decide⟩
    · exact Or.inr ⟨10,by rw [hm];decide⟩
  · simp only [Game.enemy,Bool.or_eq_true,beq_iff_eq] at h
    rcases h with hm|hm
    · exact Or.inr ⟨11,by rw [hm];decide⟩
    · exact Or.inr ⟨18,by rw [hm];decide⟩

theorem kindOf_id {x:Nat} {k:Kind} (H:kindOf x=some k) : kindId k=x := by
  unfold kindOf at H
  have h : (decide (kindId k=x))=true := List.find?_some (p:=fun j=>decide (kindId j=x)) H
  exact of_decide_eq_true h

def decodeEntity (c:Cell) : Game.Entity := ⟨cellId c,(cellHeading c).val⟩

theorem encode_allowed {x:Game.Entity} (H:allowedEntity x) :
    ∃ c,fromId x.id (face x.h)=some c ∧ decodeEntity c=x := by
  rcases allowed_kind H with hx|⟨k,hk⟩
  · refine ⟨empty,by simp [fromId,hx],?_⟩
    have hh:=H.2.2 hx
    cases x; simp_all [decodeEntity,cellId,cellHeading,decode,empty]
  · have hx : x.id≠0 := by
      intro he
      rw [he] at hk
      have hn:kindOf 0=none:=by decide
      rw [hn] at hk;contradiction
    refine ⟨pack k (face x.h),by simp [fromId,hx,hk],?_⟩
    have hid:=kindOf_id hk
    cases x with
    | mk id h =>
      have hlt:h<4:=H.2.1
      simp [decodeEntity,cellId,cellHeading,pack_decode,hid,face,Nat.mod_eq_of_lt hlt]

theorem boardOf_good {xs:List Game.Entity} {n:Nat} (Hlen:xs.length=n)
    (Hgood:∀ x∈xs,allowedEntity x) :
    ∃ b,boardOf n xs=some b ∧
      ∀ p<n, decodeEntity (boardGet b p)=xs[p]! := by
  induction xs generalizing n with
  | nil=>
    have he:n=0:=by simpa using Hlen.symm
    subst n
    exact ⟨.nil,rfl,by omega⟩
  | cons x xs ih=>
    cases n with
    | zero=>simp at Hlen
    | succ n=>
      have hn:xs.length=n:=by simpa using Hlen
      obtain ⟨c,hc,hx⟩:=encode_allowed (Hgood x (by simp))
      obtain ⟨b,hb,Hb⟩:=ih hn (fun q hq=>Hgood q (by simp [hq]))
      refine ⟨.cons c b,by simp [boardOf,hc,hb,bind,Option.bind,Pure.pure],?_⟩
      intro p hp
      cases p with
      | zero=>simpa [boardGet] using hx
      | succ p=>
        have hlt:p<n:=by omega
        simpa [boardGet,List.getElem!_cons_succ] using Hb p hlt

end HyperbolicBugma.RestrictedEncoding

namespace HyperbolicBugma.RestrictedEncoding
open HyperbolicBugma.FullBridge HyperbolicBugma.FullState HyperbolicBugma
open HyperbolicBugma.Game

theorem stateOf_good {n:Nat} {s:Game.State} (H:goodState n s) :
    ∃ t,stateOf n s=some t ∧ t.player.val=s.player ∧ t.terminal.val=s.status ∧
      t.theme=0 ∧ t.invincible=0 ∧ ∀ p:Fin n,decodeEntity (get t p)=s.cells[p.val]! := by
  obtain ⟨Hsz,Hp,Ht,Hcells⟩:=H
  have Hlen:s.cells.toList.length=n:=by simpa using Hsz
  have HL:∀ x∈s.cells.toList,allowedEntity x := by
    intro x hx
    obtain ⟨p,hp,he⟩:=List.mem_iff_getElem.mp hx
    have Hp':p<s.cells.size:=by simpa using hp
    have he' : s.cells[p]! =x := by
      rw [getElem!_pos s.cells p Hp']
      exact he
    have Hp'':p<n:=Hsz ▸ Hp'
    exact he' ▸ Hcells p Hp''
  obtain ⟨b,Hb,Hread⟩:=boardOf_good Hlen HL
  refine ⟨⟨b,⟨s.player,Hp⟩,0,0,⟨s.status,Ht⟩⟩,by simp [stateOf,Hp,Ht,Hb,bind,Option.bind,Pure.pure],rfl,rfl,rfl,rfl,?_⟩
  intro p
  have h:p.val<s.cells.size:=Hsz.symm ▸ p.isLt
  have hr :=Hread p.val p.isLt
  change decodeEntity (boardGet b p.val)=s.cells[p.val]!
  rw [hr,getElem!_pos s.cells.toList p.val (by simpa using h),getElem!_pos s.cells p.val h]
  rfl

/-- Reading typed cells agrees exactly with the untyped local proof
model on all valid physical states. The reduction can therefore emit
a real finite typed initial board rather than a function-valued oracle. -/
theorem stateOf_read {n:Nat} {s:Game.State} {t:FullState.State n}
    (Hg:goodState n s) (Hs:stateOf n s=some t) :
    t.player.val=s.player ∧ t.terminal.val=s.status ∧ t.theme=0 ∧ t.invincible=0 ∧
    ∀ p:Fin n,idAt t p=s.cells[p.val]!.id ∧ (heading t p).val=s.cells[p.val]!.h := by
  obtain ⟨t',h',hp,ht,htheme,hinv,hread⟩:=stateOf_good Hg
  have he:=Option.some.inj (h'.symm.trans Hs)
  subst t'
  exact ⟨hp,ht,htheme,hinv,fun p=>⟨congrArg Game.Entity.id (hread p),congrArg Game.Entity.h (hread p)⟩⟩

end HyperbolicBugma.RestrictedEncoding

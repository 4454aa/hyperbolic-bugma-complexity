import GapStepClassify
import NativeGapBall
import OuterGapTransport
namespace HyperbolicBugma.FourPointGap
open HyperbolicBugma.Game HyperbolicBugma.Physical HyperbolicBugma.RoomTransport HyperbolicBugma.NativeGapAudit
open HyperbolicBugma.GadgetSource HyperbolicBugma.StripStockCore HyperbolicBugma.RouteContraction
open HyperbolicBugma.GlobalNoError HyperbolicBugma.LongLock HyperbolicBugma.ConcreteStockNetwork
open HyperbolicBugma.NetworkBoardRep HyperbolicBugma.StockBoardCore HyperbolicBugma.LockedInventory
open HyperbolicBugma.RemoteSettlement HyperbolicBugma.CarrierActions HyperbolicBugma.BoardTransport
open HyperbolicBugma.FullAtlasFootprint HyperbolicBugma.FullAtlasGeometry HyperbolicBugma.LocalGeometry
open HyperbolicBugma.GramInverse HyperbolicBugma.StripRoutes HyperbolicBugma.OuterGapTransport
open HyperbolicBugma.GapStepClassify HyperbolicBugma.RegionalSnapshot HyperbolicBugma.HaloTransport
set_option maxHeartbeats 300000
attribute [local irreducible] fullG

/-- Only two unlabeled native cells are traversed between actual cuts. -/
def auxLabel (p0 p1 p2 p3:Nat) (a b:Node) (p _h:Nat):Option Node :=
  if p=p0∨p=p1∨p=p2 then some a else if p=p3 then some b else none

theorem aux_view {p0 p1 p2 p3 p h:Nat} {a b z:Node}
    (H:auxLabel p0 p1 p2 p3 a b p h=some z):
    ((p=p0∨p=p1∨p=p2)∧z=a)∨(p=p3∧z=b):=by
  unfold auxLabel at H
  split at H
  · exact Or.inl ⟨by assumption,(Option.some.inj H).symm⟩
  · split at H
    · exact Or.inr ⟨by assumption,(Option.some.inj H).symm⟩
    · contradiction

structure GapData {S:Instance} {w:Nat} (B:Bandwidth S w) (G:Geometry) (labels:Nat→Nat→Option Node)
    (p:Fin 4→Nat) (h:Fin 4→Nat) (a b:Node) : Prop where
  distinct:∀ {i j},p i=p j→i=j
  head:∀ k,h k<4
  out:∀ k:Fin 3,step G (p ⟨k.val,by omega⟩) ((h ⟨k.val,by omega⟩+2)%4)=
    some (p ⟨k.val+1,by omega⟩,(h ⟨k.val+1,by omega⟩+2)%4)
  back1:step G (p 1) (h 1)=some (p 0,h 0)
  back2:step G (p 2) (h 2)=some (p 1,h 1)
  left:∀ k:Fin 3,step G (p ⟨k.val,by omega⟩) ((h ⟨k.val,by omega⟩+1)%4)=none
  right:∀ k:Fin 3,step G (p ⟨k.val,by omega⟩) ((h ⟨k.val,by omega⟩+3)%4)=none
  label0:∀ d,labels (p 0) d=some a
  label1:∀ d,labels (p 1) d=none
  label2:∀ d,labels (p 2) d=none
  label3:∀ d,labels (p 3) d=some b
  link:∀ st:Nat→Stock,Reach (PhysicalStep actualLongContract B) ⟨a,st⟩ ⟨b,st⟩

theorem actual_four_gap {S:Instance} {w:Nat} (B:Bandwidth S w)
    {fs:Array Frame} {L:Layout} {labels:Nat→Nat→Option Node}
    {e eh v vh:Nat} {root:State} {c:Config Stock} {p h:Fin 4→Nat} {b:Node} {rev:Bool}
    (D:GapData B (fullG fs) labels p h c.pos b)
    (Hg:∀ i<fs.size,gramValid fs[i]! =true) (Hd:∀ i<fs.size,det fs[i]! =Phi.one)
    (laws:StepLaws (fullG fs)) (Hsize:L.size=(fullG fs).rows.size)
    (Hgoal:∀ stocks,(∀ i,stocks i∈inventory)→StockGoal (fullG fs) (stationary L Stock.entities stocks e eh v vh) e eh v vh)
    (Hclear:∀ stocks,(∀ i,stocks i∈inventory)→∀ k:Fin 3,∀ j,
      InBall fs (p ⟨k.val,by omega⟩) j→Vacant (fullG fs) (stationary L Stock.entities stocks e eh v vh) e v j)
    (Hroot:Rep (fullG fs) L labels e eh v vh root c)
    (Hp:root.player=p 0)
    (Hrev:root.cells[root.player]!.h=(h 0+(if rev then 2 else 0))%4) :
    SafeModule actualLongContract B (fullG fs) (cut labels) (Rep (fullG fs) L labels e eh v vh) root c (!rev) := by
  let aux:=auxLabel (p 0) (p 1) (p 2) (p 3) c.pos b
  have neq01:p 0≠p 1:=fun he=> (by decide : (0:Fin 4)≠1) (D.distinct he)
  have neq02:p 0≠p 2:=fun he=> (by decide : (0:Fin 4)≠2) (D.distinct he)
  have neq03:p 0≠p 3:=fun he=> (by decide : (0:Fin 4)≠3) (D.distinct he)
  have neq13:p 1≠p 3:=fun he=> (by decide : (1:Fin 4)≠3) (D.distinct he)
  have neq23:p 2≠p 3:=fun he=> (by decide : (2:Fin 4)≠3) (D.distinct he)
  have aux0:∀ d,aux (p 0) d=some c.pos:=by intro d;simp [aux,auxLabel]
  have aux1:∀ d,aux (p 1) d=some c.pos:=by intro d;simp [aux,auxLabel]
  have aux2:∀ d,aux (p 2) d=some c.pos:=by intro d;simp [aux,auxLabel]
  have aux3:∀ d,aux (p 3) d=some b:=by intro d;simp [aux,auxLabel,Ne.symm neq03,Ne.symm neq13,Ne.symm neq23]
  have halo {s:State} {z:Config Stock} {k:Fin 3} (Hinv:∀ i,z.inventory i∈inventory)
      (Hpk:s.player=p ⟨k.val,by omega⟩) :
      ∀ x hd a ah,Carrier (fullG fs) s x hd a ah→
        HaloGeometry (Vacant (fullG fs) (stationary L Stock.entities z.inventory e eh v vh) e v) (fullG fs) x hd a ah:=by
    intro x hh a ah C
    have he:x=p ⟨k.val,by omega⟩:=C.player.symm.trans Hpk
    have hxb:x<fs.size:=(full_step_semantics C.stepAhead).1
    apply full_vacant_halo Hg Hd laws hxb C.headingBound C.stepAhead
    rw [he]
    exact Hclear _ Hinv k
  have HauxRoot:Rep (fullG fs) L aux e eh v vh root c:=by
    obtain ⟨hw,x,hh,aa,ah,_,hs,C,hx,ha⟩:=Hroot
    have hx0:x=p 0:=C.player.symm.trans Hp
    exact ⟨hw,x,hh,aa,ah,hx0 ▸ aux0 hh,hs,C,hx,ha⟩
  apply outer_gap_safe B Hsize Hgoal HauxRoot
  · intro s z H Hcut
    obtain ⟨hw,x,hh,aa,ah,Hnode,Hs,C,Hx,Ha⟩:=H
    have hcut:(labels x hh).isSome=true:=by unfold cut at Hcut; rwa [C.player,C.hero] at Hcut
    have hnode':labels x hh=some z.pos:=by
      rcases aux_view Hnode with ⟨hx,hz⟩|⟨hx,hz⟩
      · rcases hx with rfl|rfl|rfl
        · rw [hz,D.label0]
        · simp [D.label1] at hcut
        · simp [D.label2] at hcut
      · rw [hx,hz,D.label3]
    exact ⟨hw,x,hh,aa,ah,hnode',Hs,C,Hx,Ha⟩
  · intro d hd hskip
    right
    refine ⟨halo (k:=0) Hroot.1 Hp,?_⟩
    intro x hh q nh Hx Hh Hz Hpose
    have Hx':x=p 0:=Hx.trans Hp
    have Hh':hh=(h 0+(if rev then 2 else 0))%4:=by rw [←Hh,Hx,Hrev]
    have Hq:=entry_gap_target (D.head 0) hd (D.out 0) (D.left 0) (D.right 0) Hh' hskip (Hx' ▸ Hpose)
    change q=p 1 at Hq
    exact ⟨c.pos,by rw [Hq,aux1],.refl _⟩
  · intro s z H Hcut
    obtain ⟨hw,x,hh,a,ah,Hnode,Hs,C,Hx,Ha⟩:=H
    have he:labels x hh=none:=by
      have hcut:(labels x hh).isSome=false:=by unfold cut at Hcut;rwa [C.player,C.hero] at Hcut
      cases he:labels x hh <;> simp [he] at hcut ⊢
    have hxz:(x=p 1∨x=p 2)∧z.pos=c.pos:=by
      rcases aux_view Hnode with ⟨hx,hz⟩|⟨hx,hz⟩
      · rcases hx with rfl|rfl|rfl
        · rw [D.label0] at he;contradiction
        · exact ⟨Or.inl rfl,hz⟩
        · exact ⟨Or.inr rfl,hz⟩
      · rw [hx,D.label3] at he;contradiction
    have hz:=hxz.2
    rcases hxz.1 with hx|hx
    · have hs:s.player=p 1:=C.player.trans hx
      refine ⟨halo (k:=1) hw hs,?_⟩
      intro d hd y hy q nh Hy Hhy Hz Hpose
      have Hq:=inside_gap_target (D.head 1) (D.out 1) D.back1 (D.left 1) (D.right 1) ((Hy.trans hs) ▸ Hpose)
      refine ⟨c.pos,?_,?_⟩
      · rcases Hq with hq|hq
        · rw [hq,aux0]
        · change q=p 2 at hq
          rw [hq,aux2]
      · cases z; simp_all; exact .refl _
    · have hs:s.player=p 2:=C.player.trans hx
      refine ⟨halo (k:=2) hw hs,?_⟩
      intro d hd y hy q nh Hy Hhy Hz Hpose
      have Hq:=inside_gap_target (D.head 2) (D.out 2) D.back2 (D.left 2) (D.right 2) ((Hy.trans hs) ▸ Hpose)
      rcases Hq with hq|hq
      · refine ⟨c.pos,by rw [hq,aux1],?_⟩
        cases z; simp_all; exact .refl _
      · change q=p 3 at hq
        refine ⟨b,by rw [hq,aux3],?_⟩
        cases z; simp_all; exact D.link _

#print axioms actual_four_gap
end HyperbolicBugma.FourPointGap

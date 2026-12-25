import CompactIndexCore
import GaugeContactCore
import BaseAlgebra
import EmptyFastBridge
namespace HyperbolicBugma.GlobalTransport
open HyperbolicBugma.Physical HyperbolicBugma.LocalGeometry HyperbolicBugma.Game
open HyperbolicBugma.Periodic HyperbolicBugma.GlobalGeometry HyperbolicBugma.RoomSweep
open HyperbolicBugma.RoomTransport
set_option maxRecDepth 10000
set_option maxHeartbeats 0
attribute [local irreducible] compactFrames

def contactsIndexed (T : Atlas) (es : List CanonicalEvent) (p d h : Nat) : List Contact :=
  es.map (fun e => let x:=baseTransform T.rows[p]! d h e.center; ⟨e,x,T.index.get? x⟩)

theorem compact_contacts_indexed (es : List CanonicalEvent) (p d h : Nat) :
    makeContacts (fromFrames compactFrames).rows es p d h =
      contactsIndexed (fromFrames compactFrames) es p d h := by
  unfold makeContacts contactsIndexed
  apply List.map_congr_left
  intro e he
  dsimp only
  rw [centerIndex_hash compact_frames_nodup]

def predCheck (fs : Array Frame) (cs : List Contact) (c : Contact) : Bool :=
  match c.cell with
  | none=>true
  | some i=>
    if c.e.start || decide (c.e.rankEnd≤c.e.rank) then true else
    match predecessors cs c with
    | [v]=>((neighborsOf fs[i]!).findIdx? (fun x=>x==v.center)).isSome
    | _=>true

def allPredCheck (T : Atlas) (es : List CanonicalEvent) (p d h : Nat) : Bool :=
  let cs:=contactsIndexed T es p d h
  cs.all (predCheck T.frames cs)

def compactPredChecked : Bool :=
  let T:=fromFrames compactFrames
  (List.range compactFrames.size).all (fun p=>
    if p==231 || p==232 then true else
    (List.range 4).all (fun h=>
      [1,3].all (fun a=>
        let d:=(h+a)%4
        allPredCheck T events1 p d h && allPredCheck T events2 p d h)))

theorem compact_pred_verified : compactPredChecked=true := by native_decide

theorem predCheck_sound {fs : Array Frame} {cs : List Contact} {c : Contact} {i : Nat} {v : Contact}
    (h : predCheck fs cs c=true) (hc : c.cell=some i) (hp : predecessors cs c=[v])
    (ha : (c.e.start || decide (c.e.rankEnd≤c.e.rank))=false) :
    ∃ d,(neighborsOf fs[i]!).findIdx? (fun x=>x==v.center)=some d := by
  simp only [predCheck,hc,ha,Bool.false_eq_true,if_false,hp] at h
  exact Option.isSome_iff_exists.mp h

theorem compact_pred_sound {p d h : Nat} (hp : p<compactFrames.size) (hpa : p≠231) (hpb : p≠232)
    (hd : d<4) (hh : h<4) (hodd : (h+d)%2=1) {es : List CanonicalEvent}
    (hes : es=events1 ∨ es=events2) {c : Contact}
    (hc : c∈makeContacts (fromFrames compactFrames).rows es p d h)
    {i : Nat} {v : Contact} (hcell : c.cell=some i)
    (hpred : predecessors (makeContacts (fromFrames compactFrames).rows es p d h) c=[v])
    (hstart : (c.e.start || decide (c.e.rankEnd≤c.e.rank))=false) :
    ∃ b,(neighborsOf compactFrames[i]!).findIdx? (fun x=>x==v.center)=some b := by
  have hpcheck:=List.all_eq_true.mp compact_pred_verified p (List.mem_range.mpr hp)
  simp [hpa,hpb] at hpcheck
  have h0:=hpcheck h hh
  let a:=(d+4-h)%4
  have ha : a=1 ∨ a=3 := by unfold a;omega
  have he : (h+a)%4=d := by unfold a;omega
  have h1 : allPredCheck (fromFrames compactFrames) events1 p d h=true ∧
      allPredCheck (fromFrames compactFrames) events2 p d h=true := by
    rcases ha with ha|ha
    · rw [ha] at he
      rw [←he]
      exact h0.1
    · rw [ha] at he
      rw [←he]
      exact h0.2
  have ht : allPredCheck (fromFrames compactFrames) es p d h=true := by
    rcases hes with rfl|rfl
    · exact h1.1
    · exact h1.2
  rw [compact_contacts_indexed] at hc hpred
  have hpC:=List.all_eq_true.mp ht c hc
  exact predCheck_sound hpC hcell hpred hstart

end HyperbolicBugma.GlobalTransport

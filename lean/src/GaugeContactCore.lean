import GaugeStepCore
import ProtectedSweep
namespace HyperbolicBugma.GlobalGeometry
open HyperbolicBugma.Physical HyperbolicBugma.LocalGeometry HyperbolicBugma.Game
open HyperbolicBugma.RoomSweep HyperbolicBugma.RoomTransport HyperbolicBugma.GlobalTransport
open HyperbolicBugma.Periodic HyperbolicBugma.GramInverse
set_option maxHeartbeats 0

theorem gauge_findIdx (F H : Frame) (j : Fin 4) (rev : Bool) (x : Vec)
    (hg : gramValid (compose (compose F H) (dihedralFrame j rev))=true)
    {d : Nat} (he : (neighborsOf H).findIdx? (fun v=>v==x)=some d) :
    (neighborsOf (compose (compose F H) (dihedralFrame j rev))).findIdx? (fun v=>v==shift F x)=
      some (inverseGauge j rev d) := by
  obtain ⟨hi,hpred,_⟩:=List.findIdx?_eq_some_iff_getElem.mp he
  have hd : d<4 := by simpa [neighborsOf] using hi
  have hx : (neighborsOf H)[d]! = x := by
    rw [getElem!_pos (neighborsOf H) d hi]
    exact beq_iff_eq.mp hpred
  apply neighbor_find_unique _ hg (inverseGauge_lt _ _ _)
  rw [gauge_neighbor_shift F H j rev hd,hx]

/-- A contact's input port is the outgoing direction opposite to its
unique predecessor. A reflected placement reverses its local labels,
not the event rank or collision time. -/
def gaugeEvent (f : Nat→Nat) (H : Nat→Nat→Nat) (e : Event) : Event :=
  ⟨e.cell.map f,match e.cell with
    | none => e.port
    | some q=>e.port.map (H q),e.rank,e.rankEnd⟩

theorem contact_event_gauge {F : Frame} (hF : ∀ x y,shift F x=shift F y→x=y)
    {fs ts : Array Frame} {f : Nat→Nat} {j : Nat→Fin 4} {rev : Bool}
    {cs : List Contact} {c : Contact}
    (hslot : ∀ i,c.cell=some i→i<fs.size ∧ f i<ts.size ∧
      ts[f i]! = compose (compose F fs[i]!) (dihedralFrame (j i) rev) ∧ gramValid ts[f i]! = true)
    (hpred : ∀ i v,c.cell=some i→predecessors cs c=[v]→
      (c.e.start || decide (c.e.rankEnd≤c.e.rank))=false →
      ∃ d,(neighborsOf fs[i]!).findIdx? (fun x=>x==v.center)=some d) :
    contactEvent (fromFrames ts).rows (cs.map (mapContact (chartShift F hF) f)) (mapContact (chartShift F hF) f c) =
      gaugeEvent f (fun q h=>inverseGauge (j q) rev h) (contactEvent (fromFrames fs).rows cs c) := by
  unfold contactEvent gaugeEvent
  simp only [mapContact,predecessor_map,mapContact]
  cases he : c.cell with
  | none=>rfl
  | some i=>
    simp only [Option.map_some,bind,Option.bind,he]
    by_cases hb : (c.e.start || decide (c.e.rankEnd≤c.e.rank))=true
    · simp [hb]
    · simp only [hb,Bool.false_eq_true,if_false]
      have hb' : (c.e.start || decide (c.e.rankEnd≤c.e.rank))=false := by cases h : c.e.start || decide (c.e.rankEnd≤c.e.rank) <;> simp_all
      have hm : (⟨c.e,(chartShift F hF).pt c.center,Option.map f (some i)⟩ : Contact)=mapContact (chartShift F hF) f c := by simp [mapContact,he]
      rw [hm,predecessor_map]
      cases hs : predecessors cs c with
      | nil=>rfl
      | cons v vs=>
        cases vs with
        | nil=>
          obtain ⟨hi,hti,hg,hgram⟩:=hslot i he
          obtain ⟨d,hd⟩:=hpred i v he hs hb'
          simp only [List.map_cons,List.map_nil,mapContact,Option.map_some,bind,Option.bind,Pure.pure,Option.map]
          rw [row_neighbors_eq fs i hi,row_neighbors_eq ts (f i) hti,hg]
          change (⟨some (f i),some ((((neighborsOf (compose (compose F fs[i]!) (dihedralFrame (j i) rev))).findIdx? (fun r=>r==shift F v.center)).getD 0+2)%4),c.e.rank,c.e.rankEnd⟩ : Event)=_
          have ht := gauge_findIdx F fs[i]! (j i) rev v.center (by rwa [←hg]) hd
          rw [ht,hd]
          simp only [Option.getD_some]
          rw [inverseGauge_reverse]
        | cons w ws=>rfl

end HyperbolicBugma.GlobalGeometry

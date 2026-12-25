import RefWireCore
import StockLabels
import ExpectedTransport
namespace HyperbolicBugma.GlobalTransport
open HyperbolicBugma.LockCheck HyperbolicBugma.RecursivePhysical HyperbolicBugma.Segments
open HyperbolicBugma.MacroTransport
open HyperbolicBugma.Physical HyperbolicBugma.LocalGeometry HyperbolicBugma.GlobalGeometry HyperbolicBugma.Periodic
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

def tripFactorCheck (t : Trip) : Bool :=
  match t.dst with
  | none=>t.src/2==5 && 10≤3*t.cost
  | some v=>if t.src/2==v/2 then true else
      match refWireOf (t.src/2) (v/2) with
      | none=>false
      | some w=>w.weight≤3*t.cost

theorem expected_factor_checked : expected.all tripFactorCheck=true := by native_decide
theorem trip_refWire {t : Trip} (ht : t∈expected) {v : Nat} (hv : t.dst=some v)
    (hne:t.src/2≠v/2) :
    ∃ w,w∈refWires ∧ w.src=t.src/2 ∧ w.dst=v/2 ∧ w.weight≤3*t.cost := by
  have h:=List.all_eq_true.mp expected_factor_checked t ht
  unfold tripFactorCheck at h
  rw [hv] at h
  simp only [beq_eq_false_iff_ne.mpr hne,if_false] at h
  cases he:refWireOf (t.src/2) (v/2) with
  | none=>simp [he] at h
  | some w=>
    obtain ⟨hw,hu,hv'⟩:=refWire_lookup he
    exact ⟨w,hw,hu,hv',by simpa [he] using h⟩

theorem trip_win_source {t : Trip} (ht : t∈expected) (hv : t.dst=none) :
    t.src/2=5 ∧ 10≤3*t.cost := by
  have h:=List.all_eq_true.mp expected_factor_checked t ht
  simpa [tripFactorCheck,hv,Bool.and_eq_true,beq_iff_eq] using h

theorem wire_parent_checked : ∀ b : Bool,(wires b).all (fun (p,q,_)=>p<8 || q<8)=true := by native_decide
theorem wire_parent {base : Bool} {p q c : Nat} (h : (p,q,c)∈wires base) :
    p<8 ∨ q<8 := by
  have hh:=List.all_eq_true.mp (wire_parent_checked base) (p,q,c) h
  simpa [Bool.or_eq_true,decide_eq_true_eq] using hh

theorem abstract_wire_edge {n l p q c : Nat} {get : Nat→Seed} (hl : l<n)
    (h : (p,q,c)∈wires (l+1==n)) :
    RecursivePhysical.Edge ⟨8*l+portCode p,stockLabels n get⟩
      ⟨8*l+portCode q,stockLabels n get⟩ c := by
  induction n generalizing l get with
  | zero=>omega
  | succ n ih=>
    cases l with
    | zero=>
      have h' : (p,q,c)∈wires (n==0) := by
        by_cases hn:n=0
        · subst n;simpa using h
        · have he : (1==n+1)=false:=beq_eq_false_iff_ne.mpr (by omega)
          rw [show (n==0)=false from beq_eq_false_iff_ne.mpr hn]
          simpa [he] using h
      simpa [stockLabels] using RecursivePhysical.Edge.wire (seedLock (get 0)) (seedLock (get 1)) (stockLabels n (fun i=>get (i+2))) h'
    | succ l=>
      have hl':l<n:=by omega
      have hb : (l+1+1==n+1)=(l+1==n) := by simp
      have h' : (p,q,c)∈wires (l+1==n) := by simpa only [hb] using h
      have he:=RecursivePhysical.Edge.child (seedLock (get 0)) (seedLock (get 1)) (ih (get:=fun i=>get (i+2)) hl' h')
      simpa [stockLabels,childLift,show 8*(l+1)+portCode p=8+(8*l+portCode p) by omega,
        show 8*(l+1)+portCode q=8+(8*l+portCode q) by omega] using he

def imagePort (kind : WindowKind) (n u : Nat) : Nat :=
    8*(kind.layerImage n (u/8))+u%8

theorem imagePort_code {kind : WindowKind} {n l p : Nat} (hl : kind.allowedLayer l) (hp : p<10) :
    imagePort kind n (8*l+portCode p) = 8*(kind.layerImage n l)+portCode p := by
  by_cases h8:p<8
  · rw [portCode_lt8 h8]
    simp [imagePort,show (8*l+p)/8=l by omega,show (8*l+p)%8=p by omega]
  · have hh:p=8∨p=9:=by omega
    rcases hh with rfl|rfl <;>
      cases kind <;> simp [imagePort,portCode,WindowKind.allowedLayer,WindowKind.layerImage] at * <;> omega

theorem parent_allowed {kind : WindowKind} {w : RefWire}
    (hw : w∈refWires) (hs : kind.allowedLayer (w.src/8)) (hd : kind.allowedLayer (w.dst/8)) :
    kind.allowedLayer w.layer := by
  have hmem:=(refWire_member hw).2
  rcases wire_parent hmem with h|h
  · simpa [RefWire.src,portCode_lt8 h,show (8*w.layer+w.p)/8=w.layer by omega] using hs
  · simpa [RefWire.dst,portCode_lt8 h,show (8*w.layer+w.q)/8=w.layer by omega] using hd

theorem image_bottom {kind : WindowKind} {n l : Nat} (hn : 3≤n) (hg : kind.good n)
    (hl : kind.allowedLayer l) :
    ((kind.layerImage n l+1)==n)=(l==3) := by
  cases kind <;> simp only [WindowKind.good,WindowKind.allowedLayer,WindowKind.layerImage] at *
  all_goals
    by_cases h:l=3
    · simp [h] at * <;> omega
    · have hn':(l==3)=false:=beq_eq_false_iff_ne.mpr h
      rw [hn']
      exact beq_eq_false_iff_ne.mpr (by omega)

theorem mapped_refWire_edge {n : Nat} {kind : WindowKind} {w : RefWire} {get : Nat→Seed}
    (hn : 3≤n) (hg : kind.good n) (hw : w∈refWires)
    (hs : kind.allowedLayer (w.src/8)) (hd : kind.allowedLayer (w.dst/8)) :
    RecursivePhysical.Edge ⟨imagePort kind n w.src,stockLabels n get⟩
      ⟨imagePort kind n w.dst,stockLabels n get⟩ w.weight := by
  have hmem:=(refWire_member hw).2
  have ha:=parent_allowed hw hs hd
  have hp:= (wire_ports hmem).1.1
  have hq:= (wire_ports hmem).2.1
  have hbot:=image_bottom hn hg ha
  have hmem' : (w.p,w.q,w.weight)∈wires ((kind.layerImage n w.layer+1)==n) := by
    rwa [hbot]
  have he:=abstract_wire_edge (get:=get) (WindowKind.layerImage_lt hn hg ha) hmem'
  simpa [RefWire.src,RefWire.dst,imagePort_code ha hp,imagePort_code ha hq] using he

end HyperbolicBugma.GlobalTransport

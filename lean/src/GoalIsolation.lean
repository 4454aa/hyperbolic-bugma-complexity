import PeriodicNetwork
import PeriodicStock
import DihedralFrame
namespace HyperbolicBugma.GlobalTransport
open HyperbolicBugma.Physical HyperbolicBugma.LocalGeometry HyperbolicBugma.Periodic HyperbolicBugma.GlobalGeometry
open HyperbolicBugma.RoomSweep

def goalHeartFrame : Frame := ⟨⟨⟨2852306920294977557441426720168,4615129543383810938664945506505⟩,⟨-568763380279041682177509696,-920278480847771094550584196⟩,⟨2242344943044455324487584109505,3628190332347375830655124509440⟩⟩,⟨⟨-38124272453178287695376476,-61686368625603803618947772⟩,⟨7602158770805201266303,12300551279035937473520⟩,⟨-29971448350934288644626364,-48494822123873665293203392⟩⟩,⟨⟨3628190448859869820908213011712,5870535463913006545390065532351⟩,⟨-723478195599042770898597948,-1170612310598695795247701344⟩,⟨2852306828383586115251781223896,4615129394668055631905883018055⟩⟩⟩

theorem goal_heart_frame : gramValid goalHeartFrame=true ∧ goalHeartFrame.c0=goalCells[1]! ∧
    (neighborsOf goalHeartFrame)[0]! = goalCells[0]! := by native_decide

theorem goal_heart_zone : nonpos (forward seam0.v goalCells[1]!) := by native_decide

theorem goal_neighbor_check : (neighborsOf goalHeartFrame).all (fun v=>
    decide (nonpos (forward seam0.v v)) && (A.contains v == (v==goalCells[0]!)))=true := by native_decide

theorem goal_heart_neighbors (n : Nat) {x : Vec} (hx : x∈neighborsOf goalHeartFrame) :
    x∈periodicMap n ↔ x=goalCells[0]! := by
  have h:=List.all_eq_true.mp goal_neighbor_check x hx
  simp only [Bool.and_eq_true,decide_eq_true_eq] at h
  rw [first_zone h.1]
  constructor
  · intro hm
    have he:=List.contains_iff_mem.mpr hm
    rw [he] at h
    exact beq_iff_eq.mp (beq_iff_eq.mp h.2).symm
  · intro he
    subst x
    exact goal_first_check.1

theorem first_core_goal_disjoint : (List.range 2).all (fun b=>
    (compactCore.map (shift (lockFrame 0 b))).all (fun x=>x != goalCells[0]! && x != goalCells[1]!))=true := by native_decide

theorem goal_disjoint_core {l b : Nat} (hb : b<2) {x : Vec} (hx : x∈compactCore) :
    shift (lockFrame l b) x≠goalCells[0]! ∧ shift (lockFrame l b) x≠goalCells[1]! := by
  by_cases hz : l=0
  · subst l
    have h:=List.all_eq_true.mp first_core_goal_disjoint b (List.mem_range.mpr hb)
    have hh:=List.all_eq_true.mp h _ (List.mem_map.mpr ⟨x,hx,rfl⟩)
    simpa [Bool.and_eq_true,bne,beq_iff_eq] using hh
  · have h:=later_core_pos (by omega : 1≤l) hb hx
    constructor <;> intro he <;> rw [he] at h
    · exact pos_not_nonpos h goal_first_zone
    · exact pos_not_nonpos h goal_heart_zone

theorem goal_disjoint_parked {n : Nat} : goalCells[0]!∉parkedN n ∧ goalCells[1]!∉parkedN n := by
  constructor <;> intro h
  · obtain ⟨l,hl,b,hb,hm⟩:=parkedN_members.mp h
    obtain ⟨x,hx,he⟩:=List.mem_map.mp hm
    exact (goal_disjoint_core hb (parked_core_mem hx)).1 he
  · obtain ⟨l,hl,b,hb,hm⟩:=parkedN_members.mp h
    obtain ⟨x,hx,he⟩:=List.mem_map.mp hm
    exact (goal_disjoint_core hb (parked_core_mem hx)).2 he

end HyperbolicBugma.GlobalTransport

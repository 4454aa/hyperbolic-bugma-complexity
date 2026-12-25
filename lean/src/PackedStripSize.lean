import PackedLegalCenters
import GridOutputLength
namespace HyperbolicBugma.PackedStripSize
open HyperbolicBugma.GadgetSource HyperbolicBugma.HubPacking HyperbolicBugma.PrivateHubExpansion
open HyperbolicBugma.PackedWireList HyperbolicBugma.PackedGridPlan HyperbolicBugma.ActualPackedAtlas
open HyperbolicBugma.MacroWireRoute HyperbolicBugma.StripLayout HyperbolicBugma.GridDirectedEdges
open HyperbolicBugma.FiniteRouteList
open HyperbolicBugma.AnnulusStageList (splice)
open HyperbolicBugma.FermiStrongGridScale HyperbolicBugma.FermiGridFamily
open HyperbolicBugma.Physical HyperbolicBugma.RoomTransport HyperbolicBugma.Periodic
open HyperbolicBugma.FermiMacroFrames HyperbolicBugma.CoefficientBound
open HyperbolicBugma.ReductionEncoding HyperbolicBugma.PriorityAtlas
set_option maxHeartbeats 100000

theorem splice_length_le {A : Type} (xs ys : List A) : (splice xs ys).length≤xs.length+ys.length := by
  induction xs with
  | nil=>simp [splice]
  | cons a xs ih=>cases xs <;> simp [splice] at * <;> omega

theorem splice_mem {A : Type} {xs ys : List A} {z : A} (h:z∈splice xs ys) : z∈xs∨z∈ys := by
  induction xs with
  | nil=>exact Or.inr h
  | cons a xs ih=>
    cases xs with
    | nil=>exact Or.inr h
    | cons b xs=>
      simp only [splice,List.mem_cons] at h
      rcases h with rfl|h
      · exact Or.inl (by simp)
      · rcases ih h with h|h
        · exact Or.inl (List.mem_cons_of_mem _ h)
        · exact Or.inr h

theorem stem_length_bound (p : Port) : (stem p).length≤9 := by
  unfold stem
  rw [List.length_map]
  exact (show ∀ s : Fin 4,(localStem s).length≤9 from by decide) p.side

theorem wire_path_length {b : Nat} (w : Wire b) : (wirePath w).length≤14*b+34 := by
  unfold wirePath
  have h1:=splice_length_le (stem w.lo) (vertical (x w.lo) 3 (row w-3))
  have h2:=splice_length_le (splice (stem w.lo) (vertical (x w.lo) 3 (row w-3)))
    (horizontal (x w.lo) (row w) (x w.hi-x w.lo))
  have h3:=splice_length_le (splice (splice (stem w.lo) (vertical (x w.lo) 3 (row w-3)))
    (horizontal (x w.lo) (row w) (x w.hi-x w.lo))) (vertical (x w.hi) 3 (row w-3)).reverse
  have h4:=splice_length_le (splice (splice (splice (stem w.lo) (vertical (x w.lo) 3 (row w-3)))
    (horizontal (x w.lo) (row w) (x w.hi-x w.lo))) (vertical (x w.hi) 3 (row w-3)).reverse) (stem w.hi).reverse
  simp only [vertical,horizontal,steps_length,List.length_reverse] at h1 h2 h3 h4 ⊢
  have ha:=stem_length_bound w.lo
  have hb:=stem_length_bound w.hi
  have hr:=(row_bounds w).2
  have hx:=horizontal_length w
  omega

theorem pairs_length_le {A : Type} (xs : List A) : (pairs xs).length≤xs.length := by
  induction xs with
  | nil=>simp [pairs]
  | cons a xs ih=>cases xs <;> simp [pairs] at * <;> omega

theorem flatMap_length_bound {A D : Type} (xs : List A) (f:A→List D) (C:Nat)
    (h : ∀ x∈xs,(f x).length≤C) : (xs.flatMap f).length≤C*xs.length := by
  induction xs with
  | nil=>simp
  | cons a xs ih=>
    have ha:=h a (by simp)
    have hb:=ih (fun x hx=>h x (List.mem_cons_of_mem _ hx))
    simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.mul_add,Nat.mul_one]
    omega

theorem unique_length_le {A : Type} [DecidableEq A] (xs : List A) : (unique xs).length≤xs.length := by
  induction xs with
  | nil=>simp [unique]
  | cons x xs ih=>unfold unique; split <;> simp_all <;> omega

theorem packed_wire_count {I : Instance} {w : Nat} (hI : Valid I) (B : Bandwidth I w) :
    (packedWires hI B).length≤4*(GadgetEncoding.encode I).length := by
  have hh:=(GadgetEncoding.encode_length_bounds hI).1
  rw [GadgetEncoding.words_length] at hh
  unfold packedWires
  rw [List.length_map,List.length_attach,wires_length]
  have hp:=ports_length I
  omega

def rowMax (w : Nat) := 4*(spanBound w+1)+3
def pathMax (w : Nat) := 14*spanBound w+34

theorem packed_sites_count {I : Instance} {w : Nat} (hI : Valid I) (B : Bandwidth I w) :
    (sites hI B).length≤(4*pathMax w)*(GadgetEncoding.encode I).length := by
  have h:=unique_length_le (allSites hI B)
  have hb:=flatMap_length_bound (packedWires hI B) (fun u=>wirePath u.val) (pathMax w)
    (fun u _=>wire_path_length u.val)
  unfold sites allSites at *
  exact Nat.le_trans h (Nat.le_trans hb (by
    rw [Nat.mul_comm 4 (pathMax w),Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (packed_wire_count hI B)))

theorem packed_edges_count {I : Instance} {w : Nat} (hI : Valid I) (B : Bandwidth I w) :
    (allEdges hI B).length≤(4*pathMax w)*(GadgetEncoding.encode I).length := by
  have hb:=flatMap_length_bound (packedWires hI B) ownedEdges (pathMax w)
    (fun u _=>by unfold ownedEdges; rw [List.length_map,List.length_attach]; exact Nat.le_trans (pairs_length_le _) (wire_path_length u.val))
  unfold allEdges
  exact Nat.le_trans hb (by
    rw [Nat.mul_comm 4 (pathMax w),Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (packed_wire_count hI B))

theorem stem_coords {p : Port} {z : Point} (hz : z∈stem p) : z.1<6*p.block+6 ∧ z.2≤3 := by
  obtain ⟨v,hv,rfl⟩:=List.mem_map.mp hz
  have h : ∀ s : Fin 4, (localStem s).all (fun v=>decide (v.1<6∧v.2≤3))=true := by decide
  have hh:=of_decide_eq_true (List.all_eq_true.mp (h p.side) v hv)
  exact ⟨by change 6*p.block+v.1<6*p.block+6; omega,hh.2⟩

theorem wire_coords {b : Nat} (w : Wire b) {z : Point} (hz : z∈wirePath w) :
    z.1<6*w.hi.block+6 ∧ z.2≤4*(b+1)+3 := by
  have hblock:=block_le_of_x_lt w.ordered
  have hrow:=row_bounds w
  have hhi:=offset_bound w.hi.side
  have hlo:=offset_bound w.lo.side
  unfold wirePath at hz
  rcases splice_mem hz with hz|hz
  · rcases splice_mem hz with hz|hz
    · rcases splice_mem hz with hz|hz
      · rcases splice_mem hz with hz|hz
        · obtain ⟨h1,h2⟩:=stem_coords hz; omega
        · obtain ⟨r,hr,hr',rfl⟩:=steps_member _ _ _ hz
          change x w.lo<6*w.hi.block+6 ∧ r≤4*(b+1)+3
          unfold x; omega
      · obtain ⟨r,hr,hr',rfl⟩:=steps_member _ _ _ hz
        change r<6*w.hi.block+6 ∧ row w≤4*(b+1)+3
        unfold x at *; have :=w.ordered; omega
    · rw [List.mem_reverse] at hz
      obtain ⟨r,hr,hr',rfl⟩:=steps_member _ _ _ hz
      change x w.hi<6*w.hi.block+6 ∧ r≤4*(b+1)+3
      unfold x; omega
  · rw [List.mem_reverse] at hz
    obtain ⟨h1,h2⟩:=stem_coords hz; omega

theorem packed_site_coords {I : Instance} {w : Nat} (hI : Valid I) (B : Bandwidth I w)
    {p : Point} (hp : p∈sites hI B) : p.1<168*I.devices.size ∧ p.2≤rowMax w := by
  obtain ⟨u,_,hu⟩:=List.mem_flatMap.mp (unique_mem.mp hp)
  obtain ⟨a,b,hab,ha,hb⟩:=u.property
  have hbound:=socketPort_bound B (connector_valid hI hab).2
  have hh:=wire_coords u.val hu
  rw [hb] at hh
  exact ⟨by omega,hh.2⟩

end HyperbolicBugma.PackedStripSize

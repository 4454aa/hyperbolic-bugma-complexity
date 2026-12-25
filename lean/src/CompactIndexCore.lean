import RowChart
import LockPlacementGeneral
import DihedralFrame
namespace HyperbolicBugma.GlobalTransport
set_option maxRecDepth 10000
open HyperbolicBugma.Physical HyperbolicBugma.LocalGeometry HyperbolicBugma.Periodic HyperbolicBugma.GlobalGeometry
open HyperbolicBugma.GramInverse HyperbolicBugma.RoomSweep

def compactFrames : Array Frame := lockRows.map frameOf
def compactQuery (x : Vec) : Prop := x∈compactCore ∨ x∈compactWalls

theorem compact_frames_nodup : (compactFrames.toList.map Frame.c0).Nodup := by native_decide
theorem compact_frames_gram : compactFrames.toList.all gramValid=true := by native_decide
theorem compact_core_available : compactCore.all (fun x=>(compactFrames.toList.map Frame.c0).contains x)=true := by native_decide
theorem compact_wall_unavailable : compactWalls.all (fun x=>!(compactFrames.toList.map Frame.c0).contains x)=true := by native_decide

theorem compact_query_membership {n l b : Nat} (hn : 3≤n) (hl : l<n) (hb : b<2) {x : Vec}
    (hx : compactQuery x) :
    x∈compactFrames.toList.map Frame.c0 ↔ shift (lockFrame l b) x∈periodicMap n := by
  rcases hx with hx|hx
  · have h0 := List.contains_iff_mem.mp (List.all_eq_true.mp compact_core_available x hx)
    exact ⟨fun _=>compact_lock_open hn hl hb hx,fun _=>h0⟩
  · have h0 := List.all_eq_true.mp compact_wall_unavailable x hx
    have h1 : x∉compactFrames.toList.map Frame.c0 := by
      intro h
      have he:=List.contains_iff_mem.mpr h
      rw [he] at h0
      contradiction
    exact ⟨fun h=>False.elim (h1 h),fun h=>False.elim (compact_lock_wall hn hl hb hx h)⟩

def compactIndex (n l b : Nat) : Nat→Nat := reindex compactFrames (pFrames n) (shift (lockFrame l b))

theorem compactIndex_inj {n l b : Nat} (hb : b<2) :
    ∀ i j,compactIndex n l b i=compactIndex n l b j→i=j :=
  reindex_injective compact_frames_nodup (fun _ _ h=>lockFrame_inj hb h)

theorem compact_index_query {n l b : Nat} (hn : 3≤n) (hl : l<n) (hb : b<2)
    {x : Vec} (hx : compactQuery x) :
    (periodicAtlas n).index.get? (shift (lockFrame l b) x)=
      ((fromFrames compactFrames).index.get? x).map (compactIndex n l b) := by
  apply reindex_query
  simpa [pFrames,periodic_centers] using compact_query_membership hn hl hb hx

theorem compact_slot_checked :
    (List.range compactFrames.size).all (fun p=>
      (compactCore.contains compactFrames[p]!.c0)==(p != 231 && p != 232))=true := by native_decide

theorem compact_slot_core {p : Nat} (hp : p<compactFrames.size) (ha : p≠231) (hb : p≠232) :
    compactFrames[p]!.c0∈compactCore := by
  have h:=List.all_eq_true.mp compact_slot_checked p (List.mem_range.mpr hp)
  have he : (p != 231 && p != 232)=true := by simp [bne,ha,hb]
  rw [he] at h
  exact List.contains_iff_mem.mp (by simpa using h)


end HyperbolicBugma.GlobalTransport

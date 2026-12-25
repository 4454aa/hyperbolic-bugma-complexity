import ProtectedRows
namespace HyperbolicBugma.GlobalGeometry
open HyperbolicBugma.Physical HyperbolicBugma.LocalGeometry HyperbolicBugma.Game
open HyperbolicBugma.GlobalTransport

theorem centerIndex_sound {fs : Array Frame} {x : Vec} {i : Nat}
    (h : centerIndex (fromFrames fs).rows x=some i) :
    i<fs.size ∧ fs[i]!.c0=x := by
  unfold centerIndex at h
  have hm:=List.mem_of_find?_eq_some h
  have hi:=List.mem_range.mp hm
  rw [atlas_row_size] at hi
  have hb := beq_iff_eq.mp (List.find?_some (p:=fun i : Nat=>(fromFrames fs).rows[i]!.center==x) h)
  rw [row_center_eq fs i hi] at hb
  exact ⟨hi,hb⟩

theorem centerIndex_complete {fs : Array Frame} (hn : (fs.toList.map Frame.c0).Nodup)
    {x : Vec} {i : Nat} (hi : i<fs.size) (hx : fs[i]!.c0=x) :
    centerIndex (fromFrames fs).rows x=some i := by
  cases he : centerIndex (fromFrames fs).rows x with
  | none =>
    unfold centerIndex at he
    have hf := List.find?_eq_none.mp he i (by rw [atlas_row_size]; exact List.mem_range.mpr hi)
    have ht : ((fromFrames fs).rows[i]!.center==x)=true := by rw [row_center_eq fs i hi,hx]; simp
    exact False.elim (hf ht)
  | some j =>
    have hj:=centerIndex_sound he
    rw [← hx] at hj
    have hji:=array_center_inj hn hj.1 hi hj.2
    subst j
    rfl

/-- The production linear center lookup and the exact hash-index atlas
are literally the same option value for every point, including walls. -/
theorem centerIndex_hash {fs : Array Frame} (hn : (fs.toList.map Frame.c0).Nodup)
    (x : Vec) : centerIndex (fromFrames fs).rows x=(fromFrames fs).index.get? x := by
  cases he : (fromFrames fs).index.get? x with
  | none =>
    cases hc : centerIndex (fromFrames fs).rows x with
    | none=>rfl
    | some i=>
      have hh:=centerIndex_sound hc
      have hm : fs[i]!∈fs.toList := by rw [getElem!_pos fs i hh.1]; exact Array.mem_toList.mpr (Array.getElem_mem hh.1)
      obtain ⟨j,hj,_⟩:=indexed_frame hn hm
      rw [hh.2,he] at hj
      contradiction
  | some i =>
    have hh:=indexed_center he
    exact centerIndex_complete hn hh.1 hh.2.1

theorem ProtectedEmbed.centerLookup {A : ChartMove} {fs ts : Array Frame} {Q : Vec→Prop}
    (h : ProtectedEmbed A fs ts Q) {x : Vec} (hx : Q x) :
    centerIndex (fromFrames ts).rows (A.pt x)=
      (centerIndex (fromFrames fs).rows x).map (ProtectedEmbed.slot A fs ts) := by
  rw [centerIndex_hash h.targetNodup,centerIndex_hash h.sourceNodup]
  exact h.query hx

end HyperbolicBugma.GlobalGeometry

import CompactIndexTail
import PeriodicOrientation
namespace HyperbolicBugma.GlobalTransport
set_option maxRecDepth 10000
open HyperbolicBugma.Physical HyperbolicBugma.LocalGeometry HyperbolicBugma.Periodic HyperbolicBugma.GlobalGeometry
open HyperbolicBugma.GramInverse HyperbolicBugma.RoomSweep HyperbolicBugma.AddressCoefficients

theorem compact_det_checked : compactFrames.toList.all posFrame=true := by native_decide

theorem compact_det {p : Nat} (hp : p<compactFrames.size) : det compactFrames[p]! = Phi.one := by
  have hm : compactFrames[p]!∈compactFrames.toList := by
    rw [getElem!_pos compactFrames p hp];exact Array.mem_toList.mpr (Array.getElem_mem hp)
  exact beq_iff_eq.mp (List.all_eq_true.mp compact_det_checked _ hm)

theorem lockFrame_det {l b : Nat} (hb : b<2) :
    det (lockFrame l b)=if b=0 then Phi.one else ⟨-1,0⟩ := by
  have h:=List.all_eq_true.mp lock_placement_checked b (List.mem_range.mpr (by omega))
  simp only [lockCheckPlacement,Bool.and_eq_true,beq_iff_eq] at h
  have hh:=h.1.1.1.1.1.2
  unfold lockFrame
  induction l with
  | zero=>
    change det lockPlacement[b]! = _
    rw [hh,show b%2=b by omega]
  | succ l ih=>
    change det (compose frame (movedFrame l lockPlacement[b]!))=_
    rw [det_mul,periodic_shift_det,ih,pmul_comm,pmul_one]

theorem dihedral_det : ∀ j : Fin 4,∀ rev : Bool,
    det (dihedralFrame j rev) = if rev then ⟨-1,0⟩ else Phi.one := by decide

theorem compact_frame_sign {n l b p : Nat} (hn : 3≤n) (hl : l<n) (hb : b<2)
    (hp : p<compactFrames.size) (hx : compactFrames[p]!.c0∈compactCore)
    (hd : slabOrientationChecked=true) :
    ∃ j : Fin 4,
      (pFrames n)[compactIndex n l b p]! =
        compose (compose (lockFrame l b) compactFrames[p]!) (dihedralFrame j (b==1)) := by
  have hh:=compact_frame_at hn hl hb hp hx
  have hsrc : gramValid compactFrames[p]! = true := by
    apply List.all_eq_true.mp compact_frames_gram
    rw [getElem!_pos compactFrames p hp]
    exact Array.mem_toList.mpr (Array.getElem_mem hp)
  have htgt : gramValid (pFrames n)[compactIndex n l b p]! = true := by
    apply List.all_eq_true.mp (periodic_gram n)
    rw [getElem!_pos (pFrames n) (compactIndex n l b p) hh.1]
    have h:=Array.mem_toList.mpr (Array.getElem_mem hh.1)
    simpa [pFrames] using h
  obtain ⟨j,rev,he⟩:=same_center_dihedral _ _ (compose_gram (F:=lockFrame l b) (H:=compactFrames[p]!) (lockFrame_gram (l:=l) hb) hsrc) htgt hh.2.symm
  have hdet := congrArg det he
  rw [periodic_index_orientation hd hh.1,det_mul,det_mul,lockFrame_det hb,compact_det hp,pmul_one,dihedral_det] at hdet
  have hb' : b=0∨b=1 := by omega
  have hs : rev=(b==1) := by
    rcases hb' with rfl|rfl <;> cases rev <;> simp [Phi.one,Phi.mul] at hdet ⊢
  exact ⟨j,hs ▸ he⟩

end HyperbolicBugma.GlobalTransport

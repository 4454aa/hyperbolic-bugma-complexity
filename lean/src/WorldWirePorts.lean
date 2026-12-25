import WorldWireLift
import CutPortPose
import NetworkPortIndex
namespace HyperbolicBugma.GlobalTransport
open HyperbolicBugma.Game HyperbolicBugma.LockCheck HyperbolicBugma.LocalGeometry
open HyperbolicBugma.Physical HyperbolicBugma.Periodic HyperbolicBugma.GlobalGeometry
open HyperbolicBugma.RoomSweep HyperbolicBugma.RoomTransport HyperbolicBugma.CanonicalFrame
open HyperbolicBugma.HaloTransport HyperbolicBugma.GramInverse HyperbolicBugma.FrameUniqueness
open HyperbolicBugma.CarrierActions HyperbolicBugma.ReadAudit
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
attribute [local irreducible] pFrames periodicAtlas compactIndex compactFrames lockFrame cuts

theorem worldWire_frame_data {i : Nat} (H : worldWireChecked=true) (hi:i<32) :
    gramValid (wireRefFrame i)=true ∧ det (wireRefFrame i)=Phi.one ∧
    (wireRefFrame i).c0=portPoint false (i/8) (i%8) ∧
    (nextFrame (wireRefFrame i) 0).c0=portPoint true (i/8) (i%8) := by
  simp only [worldWireChecked,Bool.and_eq_true] at H
  have ht:=List.all_eq_true.mp H.1 i (List.mem_range.mpr hi)
  simp only [wireRefFrameOK,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at ht
  exact ⟨ht.1.1.1,ht.1.1.2,ht.1.2,ht.2⟩

theorem moved_det_pos (k : Nat) {F : Frame} (h : det F=Phi.one) : det (movedFrame k F)=Phi.one := by
  induction k with
  | zero=>exact h
  | succ k ih=>
    change det (compose frame (movedFrame k F))=Phi.one
    rw [det_mul,periodic_shift_det,ih]
    rfl

theorem window_chart_positive {kind : WindowKind} (n : Nat) {F : Frame}
    (hg : gramValid F=true) (hd : det F=Phi.one) :
    gramValid ((kind.chart n).frm F)=true ∧ det ((kind.chart n).frm F)=Phi.one := by
  cases kind with
  | first=>exact ⟨hg,hd⟩
  | middle j=>
    change gramValid ((chartPower j).frm F)=true ∧ det ((chartPower j).frm F)=Phi.one
    rw [chartPower_frm]
    exact ⟨moved_gram j hg,moved_det_pos j hd⟩
  | single j=>
    change gramValid ((chartPower j).frm F)=true ∧ det ((chartPower j).frm F)=Phi.one
    rw [chartPower_frm]
    exact ⟨moved_gram j hg,moved_det_pos j hd⟩
  | last=>
    change gramValid ((chartPower (n-3)).frm (compose inverse F))=true ∧
      det ((chartPower (n-3)).frm (compose inverse F))=Phi.one
    rw [chartPower_frm]
    have hi:gramValid inverse=true:=by native_decide
    have hid:det inverse=Phi.one:=by native_decide
    refine ⟨moved_gram _ (compose_gram hi hg),moved_det_pos _ ?_⟩
    rw [det_mul,hid,hd]
    rfl

theorem framePose_of_real_port {n l b j : Nat} (hn : 3≤n) (hl : l<n) (hb : b<2) (hj : j<4)
    {F : Frame} (hg : gramValid F=true) (hd : det F=Phi.one)
    (hC : F.c0=portPoint false l (4*b+j)) (hA : (nextFrame F 0).c0=portPoint true l (4*b+j)) :
    FramePose n F (compactIndex n l b cuts[j]!.p) (compactHeading n l b cuts[j]!.p cuts[j]!.h) := by
  have hmem : F.c0∈periodicMap n := by rw [hC];exact port_open hn hl (by omega) false
  obtain ⟨p,h,P⟩:=framePose_exists hg hd hmem
  have hpS:=compactR_slot (cut_slots hj).1
  have hpB:compactIndex n l b cuts[j]!.p<(pFrames n).size:=(compact_frame_at hn hl hb hpS.1 hpS.2).1
  have hc:=compact_cut_centers hn hl hb hj
  have he:p=compactIndex n l b cuts[j]!.p:=array_center_inj (pFrames_nodup n) P.1 hpB
    ((framePose_center P).trans (hC.trans hc.1.symm))
  subst p
  have hPort:=framePose_ports P (0:Fin 4)
  have hBound:=framePose_bound P
  simp only [Fin.val_zero,Nat.add_zero,Nat.mod_eq_of_lt hBound,hA] at hPort
  have hh:= (cut_slots hj).2.2.1
  have hN:=compact_neigh_at hn hl hb hpS hh
  rw [cut_neighbor hj,←(compact_frame_at hn hl hb (compactR_slot (cut_slots hj).2.1).1 (compactR_slot (cut_slots hj).2.1).2).2,hc.2] at hN
  have h1 := neighbor_find_unique (pFrames n)[compactIndex n l b cuts[j]!.p]!
    (periodic_frame_gram_at hpB) hBound hPort
  have h2 := neighbor_find_unique (pFrames n)[compactIndex n l b cuts[j]!.p]!
    (periodic_frame_gram_at hpB) (inverseGauge_lt _ _ _) hN
  have hEq := Option.some.inj (h1.symm.trans h2)
  change h=compactHeading n l b cuts[j]!.p cuts[j]!.h at hEq
  rw [←hEq]
  exact P

theorem worldWire_chart_port {n : Nat} (hn : 3≤n) {kind : WindowKind} (hg : kind.good n)
    {l k : Nat} (hl : l<4) (hk : k<8) (ha : kind.allowedLayer l)
    (hc : worldWireChecked=true) :
    let F:=(kind.chart n).frm (wireRefFrame (8*l+k))
    let m:=kind.layerImage n l
    gramValid F=true ∧ det F=Phi.one ∧
    FramePose n F (compactIndex n m (k/4) cuts[k%4]!.p)
      (compactHeading n m (k/4) cuts[k%4]!.p cuts[k%4]!.h) := by
  have H := worldWire_frame_data hc (show 8*l+k<32 by omega)
  rw [show (8*l+k)/8=l by omega,show (8*l+k)%8=k by omega] at H
  have hpos:=window_chart_positive n H.1 H.2.1 (kind:=kind)
  have hC : ((kind.chart n).frm (wireRefFrame (8*l+k))).c0=portPoint false (kind.layerImage n l) k := by
    rw [(kind.chart n).center,H.2.2.1,kind.port_image ha false]
  have hA : (nextFrame ((kind.chart n).frm (wireRefFrame (8*l+k))) 0).c0=portPoint true (kind.layerImage n l) k := by
    rw [←chart_nextFrame,(kind.chart n).center,H.2.2.2,kind.port_image ha true]
  have hm : kind.layerImage n l<n:=by
    cases kind <;> simp [WindowKind.good,WindowKind.layerImage,WindowKind.allowedLayer] at * <;> omega
  have H0:=framePose_of_real_port hn hm (by omega : k/4<2) (by omega : k%4<4) hpos.1 hpos.2
    (by rwa [show 4*(k/4)+k%4=k by omega])
    (by rwa [show 4*(k/4)+k%4=k by omega])
  exact ⟨hpos.1,hpos.2,H0⟩

end HyperbolicBugma.GlobalTransport

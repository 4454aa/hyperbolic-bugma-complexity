import PackedDispatchAssembly
import PackedCutModules
import PackedGapAudit
import PackedModuleSizeLower
import PackedGoalStock
namespace HyperbolicBugma.PackedReduction
open HyperbolicBugma.Game HyperbolicBugma.Physical HyperbolicBugma.RoomTransport HyperbolicBugma.RoomSweep
open HyperbolicBugma.GadgetSource HyperbolicBugma.StripStockCore HyperbolicBugma.RouteContraction
open HyperbolicBugma.ConcreteStockNetwork HyperbolicBugma.LongLock HyperbolicBugma.RealFirstCompose
open HyperbolicBugma.GlobalNoError HyperbolicBugma.NetworkBoardRep HyperbolicBugma.StockBoardCore
open HyperbolicBugma.FullAtlasGeometry HyperbolicBugma.GlobalGeometry HyperbolicBugma.GramInverse
open HyperbolicBugma.ActualPackedAtlas HyperbolicBugma.PackedLabels HyperbolicBugma.PackedGridPlan
open HyperbolicBugma.FermiGridFamily HyperbolicBugma.FermiStrongGridScale HyperbolicBugma.FermiGridSources
open HyperbolicBugma.FermiMacroFrames HyperbolicBugma.FermiStrip HyperbolicBugma.FermiFieldOrder HyperbolicBugma.LorentzCone
open HyperbolicBugma.PackedGoalLocal HyperbolicBugma.PackedGoalStock
open HyperbolicBugma.PackedProtectedEmbed HyperbolicBugma.PackedQueryExact HyperbolicBugma.PackedNoncutNoTags
open HyperbolicBugma.PackedCutModules HyperbolicBugma.PackedCutLabels HyperbolicBugma.PackedOpenClassification
open HyperbolicBugma.PackedTransportDispatch HyperbolicBugma.PackedModuleSizeLower
open HyperbolicBugma.PackedGapAudit HyperbolicBugma.NativeGapAudit HyperbolicBugma.PackedDeviceTagSide
open HyperbolicBugma.NativePrefixFrames HyperbolicBugma.CutArmRay HyperbolicBugma.CutEndpointBridge
open HyperbolicBugma.PackedLockRegions HyperbolicBugma.PackedNativeSeparation HyperbolicBugma.PriorityAtlas
open HyperbolicBugma.HubPacking HyperbolicBugma.PrivateHubExpansion HyperbolicBugma.MacroWireRoute
open HyperbolicBugma.LockedInventory HyperbolicBugma.CrossingTransport HyperbolicBugma.StripCrossingView
open HyperbolicBugma.GuardGeometry HyperbolicBugma.FermiStrip HyperbolicBugma.ActualRouteFrames
open HyperbolicBugma.LocalGeometry HyperbolicBugma.Periodic
open HyperbolicBugma.CenteredBalls
set_option maxHeartbeats 200000
set_option maxRecDepth 4000
attribute [local irreducible] packedAtlas lockFrames crossFrames cutPoses normalCutPoses fullG

def cutPose (lock:Bool) (j:Fin 4):Nat×Nat:=(if lock then cutPoses else normalCutPoses)[j.val]!
theorem cut_pose_audit : ∀ lock:Bool,∀ j:Fin 4,
    gapOf lock j.val 0=cutPose lock j ∧ (cutPose lock j).2<4 ∧
    (nextFrame (sourceFrames lock)[(cutPose lock j).1]! (((cutPose lock j).2+2)%4)).c0
      =(prefixFrame lock (cutIndex lock j) 17).c0 ∧
    (prefixFrame lock (cutIndex lock j) 17).c0≠(prefixFrame lock (cutIndex lock j) 15).c0:=by native_decide

theorem cut_index_invol : ∀ lock:Bool,∀ i:Fin 4,cutIndex lock (cutIndex lock i)=i:=by decide
theorem cut_index_surj (lock:Bool) (i:Fin 4):∃ j:Fin 4,cutIndex lock j=i:=⟨cutIndex lock i,cut_index_invol lock i⟩

theorem cut_player_frame {S:GridScale} (G:GridFamily S)
    (hFar:∀ j lock i,∀ u∈(G.device j lock).arms i,¬closeSq (2^88) unitK u)
    {I:Instance} {w:Nat} (hI:Valid I) (B:Bandwidth I w)
    {p:Point} (hp:p∈sites hI B) {lock:Bool} (hr:siteRole hI B p=roleOf lock)
    (j:Fin 4) {a:Nat} (ha:a<(packedAtlas G hI B).size)
    (hc:(packedAtlas G hI B)[a]!.c0=shift (macroFrame p.1 (S.row p.2)) (prefixFrame lock (cutIndex lock j) 16).c0):
    a=ProtectedEmbed.slot (queryChart S p) (sourceFrames lock) (packedAtlas G hI B) (cutPose lock j).1 ∧
    (packedAtlas G hI B)[a]! = (queryChart S p).frm (sourceFrames lock)[(cutPose lock j).1]!:=by
  have hmid:=gap_mid_active lock j (0:Fin 4) (by decide)
  change activeR19 lock (gapOf lock j.val 0).1=true at hmid
  rw [cut_pose_audit lock j |>.1] at hmid
  have E:=packed_protected_embed G hFar hI B hp hr
  obtain ⟨hbound,hfr⟩:=E.frame (active_in hmid) (active_query hmid)
  have hEq:(sourceFrames lock)[(cutPose lock j).1]!.c0=(prefixFrame lock (cutIndex lock j) 16).c0:=by
    have h:=gap_prefix lock j (0:Fin 4)
    change (sourceFrames lock)[(gapOf lock j.val 0).1]!.c0=(prefixFrame lock (cutIndex lock j) 16).c0 at h
    rw [cut_pose_audit lock j |>.1] at h
    exact h
  have Hnd:((packedAtlas G hI B).toList.map Frame.c0).Nodup:=by
    unfold packedAtlas;exact priority_nodup (native_base_nodup S hI B)
  have hw:a=ProtectedEmbed.slot (queryChart S p) (sourceFrames lock) (packedAtlas G hI B) (cutPose lock j).1:=by
    apply array_center_inj Hnd ha hbound
    rw [hc,hfr]
    exact congrArg (shift (macroFrame p.1 (S.row p.2))) hEq.symm
  exact ⟨hw,hw.symm ▸ hfr⟩

theorem inward_skip {S:GridScale} {fs:Array Frame} {s:State} {p:Point} {lock:Bool}
    {j:Fin 4} {q td d:Nat} {rev:Bool} (hd:d<4)
    (Hf:fs[s.player]! = (queryChart S p).frm (sourceFrames lock)[(cutPose lock j).1]!)
    (Hh:s.cells[s.player]!.h=((cutPose lock j).2+if rev then 2 else 0)%4)
    (Hstep:step (fullG fs) s.player ((s.cells[s.player]!.h+d)%4)=some (q,td))
    (Hq:fs[q]!.c0=shift (macroFrame p.1 (S.row p.2)) (prefixFrame lock (cutIndex lock j) 15).c0):
    d≠(if rev then 0 else 2):=by
  intro hbad
  have hh:((s.cells[s.player]!.h+d)%4)=((cutPose lock j).2+2)%4:=by
    rw [Hh,hbad]
    cases rev <;> simp <;> omega
  have hsem:fs[q]!.c0=(nextFrame fs[s.player]! ((s.cells[s.player]!.h+d)%4)).c0:=
    (full_step_semantics Hstep).2.2.2.2.2
  rw [Hq,Hf,hh] at hsem
  change shift (macroFrame p.1 (S.row p.2)) (prefixFrame lock (cutIndex lock j) 15).c0=
    (nextFrame (compose (macroFrame p.1 (S.row p.2)) (sourceFrames lock)[(cutPose lock j).1]!)
      (((cutPose lock j).2+2)%4)).c0 at hsem
  rw [nextFrame_shift] at hsem
  change shift (macroFrame p.1 (S.row p.2)) (prefixFrame lock (cutIndex lock j) 15).c0=shift (macroFrame p.1 (S.row p.2)) (nextFrame (sourceFrames lock)[(cutPose lock j).1]! (((cutPose lock j).2+2)%4)).c0 at hsem
  rw [cut_pose_audit lock j |>.2.2.1] at hsem
  exact (cut_pose_audit lock j).2.2.2 (shift_inj_frame _ (macro_valid p.1 (S.row p.2)).1 hsem.symm)

theorem packed_inward_case {S:GridScale} (G:GridFamily S)
    (hFar:∀ j lock i,∀ u∈(G.device j lock).arms i,¬closeSq (2^88) unitK u)
    {I:Instance} {w:Nat} (hI:Valid I) (B:Bandwidth I w)
    {s:State} {c:Config Stock} {e eh v vh d q td:Nat}
    (Hrep:NetworkBoardRep.Rep (fullG (packedAtlas G hI B)) (lockFamily G hFar hI B).layout (nodeAt G hI B) e eh v vh s c)
    (he:(fromFrames (packedAtlas G hI B)).index.get?
      (shift (macroFrame (socketSite B .goal).1 (S.row (socketSite B .goal).2)) goalEnemyFrame.c0)=some e)
    (hv:(fromFrames (packedAtlas G hI B)).index.get?
      (shift (macroFrame (socketSite B .goal).1 (S.row (socketSite B .goal).2)) goalSupportFrame.c0)=some v)
    (Hgoal:StockGoal (fullG (packedAtlas G hI B))
      (stationary (lockFamily G hFar hI B).layout Stock.entities c.inventory e eh v vh) e eh v vh)
    {p:Point} (hp:p∈sites hI B) {lock:Bool} (hr:siteRole hI B p=roleOf lock)
    (i:Fin 4) (Hz:sideLabel hI B p (cutSector lock i)=some c.pos)
    (Hf:(packedAtlas G hI B)[s.player]!.c0=shift (macroFrame p.1 (S.row p.2)) (prefixFrame lock i 16).c0)
    (Hq:(packedAtlas G hI B)[q]!.c0=shift (macroFrame p.1 (S.row p.2)) (prefixFrame lock i 15).c0)
    (hd:d<4)
    (Hstep:step (fullG (packedAtlas G hI B)) s.player ((s.cells[s.player]!.h+d)%4)=some (q,td)):
    LocalUntil B (fullG (packedAtlas G hI B)) (lockFamily G hFar hI B).layout (nodeAt G hI B) e eh v vh s c d:=by
  obtain ⟨j,rfl⟩:=cut_index_surj lock i
  obtain ⟨Hplayer,Hframe⟩:=cut_player_frame G hFar hI B hp hr j (full_step_semantics Hstep).1 Hf
  cases lock
  · have hr':siteRole hI B p=.cross:=hr
    have hpos:c.pos=channelNode p j:=Option.some.inj (Hz.symm.trans (cross_side_label hI B hr' j))
    obtain ⟨rev,Hrev,M⟩:=packed_cross_module G hFar hI B hp hr' (cross_module_size G hI B hp hr')
      Hgoal he hv Hrep hpos Hplayer
    exact .module rev (inward_skip hd Hframe Hrev Hstep Hq) M
  · have hr':siteRole hI B p=.lock:=hr
    obtain ⟨b,Hb,rfl⟩:=lock_role_exists hI B hr'
    have hpos:c.pos=loc B (.device ⟨b,j⟩):=Option.some.inj (Hz.symm.trans (lock_side_label hI B Hb j))
    obtain ⟨rev,Hrev,M⟩:=packed_lock_module G hFar hI B
      (lock_module_size G hI B hp hr') Hgoal (goal_index_no_owner G hFar hI B goalSmall.1 he)
      (goal_index_no_owner G hFar hI B goalSmall.2.1 hv) Hrep hpos Hb Hplayer
    exact .module rev (inward_skip hd Hframe Hrev Hstep Hq) M

#print axioms packed_inward_case
end HyperbolicBugma.PackedReduction

import PackedRegionVacancy
import NativeGapReverse
import PackedGoalNativeGap
namespace HyperbolicBugma.PackedGapVacant
open HyperbolicBugma.Game HyperbolicBugma.Physical HyperbolicBugma.RoomTransport HyperbolicBugma.RoomSweep
open HyperbolicBugma.GlobalGeometry HyperbolicBugma.GuardGeometry HyperbolicBugma.GadgetSource
open HyperbolicBugma.HubPacking HyperbolicBugma.PrivateHubExpansion HyperbolicBugma.StripLayout
open HyperbolicBugma.PackedWireList HyperbolicBugma.PackedGridPlan HyperbolicBugma.ActualPackedAtlas
open HyperbolicBugma.MacroWireRoute HyperbolicBugma.FermiGridFamily HyperbolicBugma.FermiStrongGridScale
open HyperbolicBugma.PackedProtectedEmbed HyperbolicBugma.PackedQueryExact HyperbolicBugma.PackedLockRegions
open HyperbolicBugma.PackedSiteBox HyperbolicBugma.LongLock HyperbolicBugma.SampleMargins
open HyperbolicBugma.PackedRegionVacancy HyperbolicBugma.NativeGapBall HyperbolicBugma.NativeGapReverse
open HyperbolicBugma.NativeGapAudit HyperbolicBugma.NativeFourPointGap HyperbolicBugma.PackedGoalNativeGap
open HyperbolicBugma.FullAtlasFootprint HyperbolicBugma.FullAtlasGeometry HyperbolicBugma.BoardTransport
open HyperbolicBugma.LockedInventory HyperbolicBugma.StockBoardCore HyperbolicBugma.ModuleTailFacts
open HyperbolicBugma.AtlasRegionRecords HyperbolicBugma.RegionalSnapshot HyperbolicBugma.PackedCutLabels
open HyperbolicBugma.LocalGeometry HyperbolicBugma.FermiMacroFrames HyperbolicBugma.PackedGoalPlacement HyperbolicBugma.PackedGoalLocal
set_option maxHeartbeats 500000
attribute [local irreducible] packedAtlas lockFrames crossFrames siteRole lockFamily fullG

theorem lock_site_exists {I:Instance} {w:Nat} (hI:Valid I) (B:Bandwidth I w) {p:Point}
    (H:siteRole hI B p=.lock):∃ i,isLock I i∧p=lockSite B i:=by
  have ht:lockSiteB B p=true:=by
    by_cases ht:lockSiteB B p=true
    · exact ht
    · unfold siteRole at H
      rw [if_neg ht] at H
      split at H <;> contradiction
  obtain ⟨a,ha,hh⟩:=List.any_eq_true.mp ht
  obtain ⟨he,hkind⟩:=Bool.and_eq_true_iff.mp hh
  have hsite:=of_decide_eq_true he
  cases hval:I.devices[a.block]? with
  | none=>simp [hval] at hkind
  | some val=>
    cases val with
    | branch=>simp [hval] at hkind
    | lock b=>
      exact ⟨a.block,⟨b,hval⟩,hsite.symm.trans (device_site_same B a.block a.side)⟩

theorem native_safe_vacant {S:GridScale} (G:GridFamily S)
    (hFar:∀ j lock i,∀ u∈(G.device j lock).arms i,¬closeSq (2^88) unitK u)
    {I:Instance} {w:Nat} (hI:Valid I) (B:Bandwidth I w) {p:Point} {lock:Bool}
    (hp:p∈sites hI B) (hr:siteRole hI B p=roleOf lock)
    {q e eh v vh:Nat} (hq:q<(sourceFrames lock).size) (hquery:queryLocal lock (sourceFrames lock)[q]!.c0)
    (hsmall:lock=true→255≤q)
    {stocks:Nat→Stock} (Hw:∀ i,stocks i∈inventory)
    (he:(fromFrames (packedAtlas G hI B)).index.get?
      (shift (macroFrame (socketSite B .goal).1 (S.row (socketSite B .goal).2)) goalEnemyFrame.c0)=some e)
    (hv:(fromFrames (packedAtlas G hI B)).index.get?
      (shift (macroFrame (socketSite B .goal).1 (S.row (socketSite B .goal).2)) goalSupportFrame.c0)=some v):
    let f:=ProtectedEmbed.slot (queryChart S p) (sourceFrames lock) (packedAtlas G hI B)
    Vacant (fullG (packedAtlas G hI B)) (stationary (lockFamily G hFar hI B).layout Stock.entities stocks e eh v vh) e v (f q):=by
  let L:Layout:=(lockFamily G hFar hI B).layout
  let f:=ProtectedEmbed.slot (queryChart S p) (sourceFrames lock) (packedAtlas G hI B)
  have E:=packed_protected_embed G hFar hI B hp hr
  have hF:=query_slot_native G hFar hI B hp hr hq hquery
  have hFm:(packedAtlas G hI B)[f q]!∈install S p (nativeLocal (siteRole hI B p)):=by rw [hr];exact hF.2
  obtain ⟨hneqE,hneqV⟩:=native_centers_no_goal G hI B hFm rfl he hv
  refine ⟨by rw [full_rows,atlas_row_size];exact hF.1,hneqE,hneqV,?_⟩
  cases lock with
  | false=>
    have hn:∀ i,isLock I i→p≠lockSite B i:=by
      intro i hi he
      rw [he,lockSite_role hI B hi] at hr
      exact (by decide : SiteRole.lock ≠ SiteRole.cross) hr
    have Hown:=native_foreign_no_owner G hFar hI B hFm hn
    change stationary L Stock.entities stocks e eh v vh (f q)=none
    change L.owner (f q)=none at Hown
    simp [stationary,Hown,goalStock,hneqE,hneqV]
  | true=>
    have hrr : siteRole hI B p=.lock:=hr
    obtain ⟨i,hi,heq⟩:=lock_site_exists hI B hrr
    subst p
    have hb:q<lockFrames.size:=hq
    have hQ:lockQ19 lockFrames[q]!.c0:=hquery
    have Hown:=lock_slot_owner G hFar hI B hi hb hQ
    change L.owner (lockAddress G hI B i q)=none∨L.owner (lockAddress G hI B i q)=some (i,q) at Hown
    change stationary L Stock.entities stocks e eh v vh (lockAddress G hI B i q)=none
    have hEa : lockAddress G hI B i q≠e:=hneqE
    have hVa : lockAddress G hI B i q≠v:=hneqV
    rcases Hown with h|h
    · simp [stationary,h,goalStock,hEa,hVa]
    · simp [stationary,h,parked_tail_empty (Hw i) (hsmall rfl),normalizedOption]
      rfl

end HyperbolicBugma.PackedGapVacant

import PackedAtlasValidity
import FermiGridSeparation
namespace HyperbolicBugma.PackedNativeSeparation
open HyperbolicBugma.Physical HyperbolicBugma.Periodic HyperbolicBugma.RoomTransport
open HyperbolicBugma.RoomSweep HyperbolicBugma.GramInverse HyperbolicBugma.FramePorts
open HyperbolicBugma.ActualRouteFrames HyperbolicBugma.LorentzCone HyperbolicBugma.FieldMetric
open HyperbolicBugma.HaloFrameAtlas HyperbolicBugma.NativePrefixFrames HyperbolicBugma.PackedAtlasValidity
open HyperbolicBugma.ActualPackedAtlas HyperbolicBugma.PackedGridPlan HyperbolicBugma.FermiGridSeparation
open HyperbolicBugma.FermiStrongGridScale HyperbolicBugma.FermiMacroFrames HyperbolicBugma.FermiVerticalRoute
open HyperbolicBugma.GadgetSource HyperbolicBugma.HubPacking HyperbolicBugma.MacroWireRoute
open HyperbolicBugma.FermiStrip HyperbolicBugma.ActualArmTransport HyperbolicBugma.SampleMargins
open HyperbolicBugma.QuadraticOrder HyperbolicBugma.ActualRoomSeparation
open HyperbolicBugma.OldPrefixRadiusBound HyperbolicBugma.PhiInequalities
open HyperbolicBugma.ActualNearest
open HyperbolicBugma.FieldSampleApprox HyperbolicBugma.DistanceCoefficient
open HyperbolicBugma.ExactVoronoi
open HyperbolicBugma.SweepBound
set_option maxRecDepth 10000
set_option maxHeartbeats 0

theorem native_bound_checked : ∀ lock : Bool,(nativeFrames lock).all (fun F=>oldGuardChecked F.c0)=true := by native_decide

theorem native_bound {lock : Bool} {F : Frame} (h : F∈nativeFrames lock) :
    Future F.c0 ∧ closeSq (2^110) unitK F.c0 := by
  have hv:=List.all_eq_true.mp (native_bound_checked lock) F h
  simp only [oldGuardChecked,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true] at hv
  obtain ⟨⟨hn,hp⟩,hf⟩:=hv
  have hF:=center_future hn hp
  refine ⟨hF,center_le_close unitK_future hF (by decide) hn (by decide) ?_⟩
  unfold PhiInequalities.Le
  rw [TailSeparation.dot_swap,dot_unit_right]
  exact nn_sub_from_not_greater (by cases h' : (F.c0.k.sub (Z (2^110))).positive <;> simp_all)

theorem nativeLocal_bound {r : SiteRole} {F : Frame} (h : F∈nativeLocal r) :
    Future F.c0 ∧ closeSq (2^110) unitK F.c0 := by
  cases r
  · exact native_bound h
  · exact native_bound h
  · simp [nativeLocal] at h

theorem native_local_nodup (r : SiteRole) : ((nativeLocal r).map Frame.c0).Nodup := by
  cases r <;> native_decide

theorem installed_native_box {S : GridScale} {p : Point} {r : SiteRole}
    {F : Frame} (h : F∈install S p (nativeLocal r)) :
    BoxTube S p.1 p.2 F.c0 := by
  obtain ⟨H,hH,rfl⟩:=List.mem_map.mp h
  let T:=macroFrame p.1 (S.row p.2)
  have hT:=macro_valid p.1 (S.row p.2)
  obtain ⟨hF,hb⟩:=nativeLocal_bound hH
  refine ⟨shift_future T hT.1 hT.2.2 hF,?_⟩
  have hP : (2^110:Int)≤(2^64)*S.R:=by have :=S.hRT; have :=S.hT; omega
  have hr:=close_mono unitK_future hF (by decide) hP hb
  have hh:=(shift_close T hT.1 unitK H.c0 _).mpr hr
  change closeSq ((2^64)*S.R) (anchor p.1 (S.row p.2)) (shift T H.c0)
  rw [shift_unit_center,macro_center] at hh
  exact hh

theorem installed_native_disjoint {S : GridScale} {p q : Point} (hpq:p≠q)
    {r t : SiteRole} {a b : Frame}
    (ha : a∈install S p (nativeLocal r)) (hb : b∈install S q (nativeLocal t)) : a.c0≠b.c0 := by
  have hgap :=box_pair_clear (show p.1≠q.1∨p.2≠q.2 from by
      rcases p with ⟨p1,p2⟩;rcases q with ⟨q1,q2⟩; simp_all [Prod.mk.injEq]; omega)
      (installed_native_box ha) (installed_native_box hb)
  intro he
  have hf:=(installed_native_box ha).1
  have hn : dot a.c0 a.c0=Phi.one := (of_decide_eq_true (installed_valid (fun _ h=>nativeLocal_valid h) ha).1).1
  have hc : closeSq (4^9) a.c0 a.c0:=center_le_close hf hf hn hn (by decide : (0:Int)≤4^9)
    (by rw [hn]; exact PhiInequalities.le_z (by decide : (1:Int)≤4^9))
  exact hgap (by rw [←he]; exact hc)

theorem installed_native_nodup (S : GridScale) (p : Point) (r : SiteRole) :
    ((install S p (nativeLocal r)).map Frame.c0).Nodup := by
  have h := native_local_nodup r
  unfold install
  rw [List.map_map]
  change List.Pairwise (fun a b=>a≠b) _
  apply List.pairwise_map.mpr
  have h' := List.pairwise_map.mp h
  apply List.Pairwise.imp (l:=nativeLocal r) _ h'
  intro a b hab he
  apply hab
  change shift (macroFrame p.1 (S.row p.2)) a.c0=shift (macroFrame p.1 (S.row p.2)) b.c0 at he
  have hh:=congrArg (inverseShift (macroFrame p.1 (S.row p.2))) he
  simpa only [inverseShift_shift_general _ _ (macro_valid p.1 (S.row p.2)).1] using hh

theorem native_base_nodup (S : GridScale) {I : Instance} {w : Nat}
    (hI : Valid I) (B : Bandwidth I w) : ((nativeBase S hI B).map Frame.c0).Nodup := by
  have h : (sites hI B).Nodup := unique_nodup _
  unfold nativeBase
  generalize sites hI B=ps at h ⊢
  induction ps with
  | nil=>simp
  | cons p ps ih=>
    obtain ⟨hp,ht⟩:=List.nodup_cons.mp h
    simp only [List.flatMap_cons,List.map_append]
    change List.Pairwise (fun a b=>a≠b) _
    apply List.pairwise_append.mpr
    refine ⟨installed_native_nodup S p _,ih ht,?_⟩
    intro a ha b hb
    obtain ⟨A,hA,rfl⟩:=List.mem_map.mp ha
    obtain ⟨B,hB,rfl⟩:=List.mem_map.mp hb
    obtain ⟨q,hq,hqB⟩:=List.mem_flatMap.mp hB
    exact installed_native_disjoint (S:=S) (p:=p) (q:=q) (fun he=>hp (he.symm ▸ hq)) hA hqB

end HyperbolicBugma.PackedNativeSeparation

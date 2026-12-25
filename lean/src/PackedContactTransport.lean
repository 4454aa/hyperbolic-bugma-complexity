import PackedSameSiteGap
namespace HyperbolicBugma.PackedContactTransport
open HyperbolicBugma.Physical HyperbolicBugma.RoomTransport HyperbolicBugma.RoomSweep HyperbolicBugma.Periodic
open HyperbolicBugma.ActualRouteFrames HyperbolicBugma.ActualArmTransport HyperbolicBugma.ActualCenterRoute
open HyperbolicBugma.SweepBound HyperbolicBugma.FermiStrongGridScale HyperbolicBugma.FermiMacroFrames
open HyperbolicBugma.MacroWireRoute
open HyperbolicBugma.PackedSameSiteGap HyperbolicBugma.PackedRouteGap
open HyperbolicBugma.PackedNativeSeparation HyperbolicBugma.PackedSiteBox
open HyperbolicBugma.FermiGridFamily HyperbolicBugma.ActualPackedAtlas HyperbolicBugma.NativePrefixFrames
open HyperbolicBugma.CompleteCutArms HyperbolicBugma.TailData HyperbolicBugma.GuardGeometry
open HyperbolicBugma.PackedGridPlan HyperbolicBugma.FermiDeviceTemplates HyperbolicBugma.FermiEmptyModule
open HyperbolicBugma.PackedAtlasValidity HyperbolicBugma.WideHaloSeparation HyperbolicBugma.ComputedEdges
set_option maxHeartbeats 100000

theorem transport_no_contact {F : Frame} (hF:frameValid F) {u v : Vec}
    (h:u≠v∧¬originalEdge u v) :
    shift F u≠shift F v∧¬originalEdge (shift F u) (shift F v) := by
  constructor
  · intro he
    have hh:=congrArg (inverseShift F) he
    exact h.1 (by simpa only [inverseShift_shift_general _ _ hF.1] using hh)
  · intro he
    have hh:=inverse_edge F hF.1 hF.2.2 he
    rw [inverseShift_shift_general _ _ hF.1,inverseShift_shift_general _ _ hF.1] at hh
    exact h.2 hh

theorem same_site_arms_no_contact {S : GridScale} (G : GridFamily S) (p : Point)
    (lock : Bool) {i k : Fin 4} (hd:i≠k) {A B : Frame}
    (ha:A∈widen ((G.device p.2 lock).arms i)) (hb:B∈widen ((G.device p.2 lock).arms k)) :
    shift (macroFrame p.1 (S.row p.2)) A.c0≠shift (macroFrame p.1 (S.row p.2)) B.c0 ∧
      ¬originalEdge (shift (macroFrame p.1 (S.row p.2)) A.c0) (shift (macroFrame p.1 (S.row p.2)) B.c0) :=
  transport_no_contact (macro_valid _ _) (different_arm_halos G p.2 lock hd ha hb)

theorem same_site_arm_prefix_no_contact {S : GridScale} (G : GridFamily S) (p : Point)
    (lock : Bool) {i k : Fin 4} (hd:i≠k) {A : Frame}
    (ha : A∈widen ((G.device p.2 lock).arms k)) {v : Vec} (hv:v∈nativePrefixCenters lock i) :
    shift (macroFrame p.1 (S.row p.2)) A.c0≠shift (macroFrame p.1 (S.row p.2)) v ∧
      ¬originalEdge (shift (macroFrame p.1 (S.row p.2)) A.c0) (shift (macroFrame p.1 (S.row p.2)) v) :=
  transport_no_contact (macro_valid _ _) (arm_foreign_prefix_no_contact G p.2 lock hd ha hv)

theorem same_site_arm_core_no_contact {S : GridScale} (G : GridFamily S) (p : Point)
    (lock : Bool) (i : Fin 4) {A : Frame}
    (ha:A∈widen ((G.device p.2 lock).arms i)) {v : Vec} (hv:v∈coreLocal lock) :
    shift (macroFrame p.1 (S.row p.2)) A.c0≠shift (macroFrame p.1 (S.row p.2)) v ∧
      ¬originalEdge (shift (macroFrame p.1 (S.row p.2)) A.c0) (shift (macroFrame p.1 (S.row p.2)) v) :=
  transport_no_contact (macro_valid _ _) (arm_core_no_contact G p.2 lock i ha hv)

end HyperbolicBugma.PackedContactTransport

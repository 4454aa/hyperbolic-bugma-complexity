import PackedContactTransport
import PackedNativeCover
namespace HyperbolicBugma.PackedArmQueryGap
open HyperbolicBugma.Physical HyperbolicBugma.RoomTransport HyperbolicBugma.RoomSweep HyperbolicBugma.Periodic
open HyperbolicBugma.ActualRouteFrames HyperbolicBugma.ActualArmTransport HyperbolicBugma.ActualCenterRoute
open HyperbolicBugma.FermiStrongGridScale HyperbolicBugma.FermiMacroFrames HyperbolicBugma.FermiGridFamily
open HyperbolicBugma.FermiDeviceTemplates HyperbolicBugma.FermiQueryFamily HyperbolicBugma.GuardGeometry
open HyperbolicBugma.PackedSiteBox HyperbolicBugma.PackedContactTransport HyperbolicBugma.PackedNativeCover
open HyperbolicBugma.ProtectedQueryCoverage HyperbolicBugma.WideHaloSeparation HyperbolicBugma.ComputedEdges
open HyperbolicBugma.ActualPackedAtlas HyperbolicBugma.NativePrefixFrames HyperbolicBugma.HaloFrameAtlas
open HyperbolicBugma.CompleteCutArms HyperbolicBugma.SampleMargins HyperbolicBugma.LorentzCone
open HyperbolicBugma.PackedSameSiteGap HyperbolicBugma.MacroWireRoute
set_option maxHeartbeats 100000
set_option maxRecDepth 10000

theorem own_arm_query_no_contact {S : GridScale} (G : GridFamily S)
    (hFar : ∀ j lock i,∀ u∈(G.device j lock).arms i,¬closeSq (2^88) unitK u)
    (j : Nat) (lock : Bool) (i : Fin 4) {A : Frame} (ha:A∈widen ((G.device j lock).arms i))
    {q : Vec} (hq:queryLocal lock q) : A.c0≠q∧¬originalEdge A.c0 q := by
  let D:=G.device j lock
  obtain ⟨v,hv,n,hn,hw⟩:=widen_near (fun v h=>⟨(D.armBound i v h).1,(D.armBound i v h).2.1⟩) ha
  have hg:=query_clear_of_radial (query_local_bound hq) (D.armBound i v hv).1 (hFar j lock i v hv)
  constructor
  · intro he
    exact no_query_open hg hw (by omega) he.symm
  · intro he
    have h:=walk_trans hw (Walk.cons he (Walk.nil (query_local_bound hq).1))
    have h':=walk_reverse h
    obtain ⟨hqf,hvf,hc⟩:=walk_close h'
    have hpow:∀ k:Fin 6,(0:Int)≤4^k.val∧(4:Int)^k.val≤4^5:=by decide
    exact hg (HyperbolicBugma.FieldMetric.close_mono hqf hvf (hpow ⟨n+1,by omega⟩).1 (hpow ⟨n+1,by omega⟩).2 hc)

theorem same_site_arm_query_no_contact {S : GridScale} (G : GridFamily S)
    (hFar : ∀ j lock i,∀ u∈(G.device j lock).arms i,¬closeSq (2^88) unitK u)
    (p : Point) (lock : Bool) (i : Fin 4) {A : Frame} (ha:A∈widen ((G.device p.2 lock).arms i))
    {q : Vec} (hq:queryLocal lock q) :
    shift (macroFrame p.1 (S.row p.2)) A.c0≠shift (macroFrame p.1 (S.row p.2)) q ∧
      ¬originalEdge (shift (macroFrame p.1 (S.row p.2)) A.c0) (shift (macroFrame p.1 (S.row p.2)) q) :=
  transport_no_contact (macro_valid _ _) (own_arm_query_no_contact G hFar p.2 lock i ha hq)

end HyperbolicBugma.PackedArmQueryGap

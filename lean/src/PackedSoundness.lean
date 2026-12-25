import PackedUniversalDispatch
import PackedExecutableCompiler
import PackedLegalCenters
namespace HyperbolicBugma.PackedReduction
open HyperbolicBugma.GadgetSource HyperbolicBugma.GadgetEncoding HyperbolicBugma.SourceTotalReduction
open HyperbolicBugma.FermiGridFamily HyperbolicBugma.FermiStrongGridScale HyperbolicBugma.FermiGridSources
open HyperbolicBugma.Physical HyperbolicBugma.RoomTransport HyperbolicBugma.Periodic HyperbolicBugma.GramInverse
open HyperbolicBugma.ActualPackedAtlas HyperbolicBugma.Game HyperbolicBugma.CanonicalGaugeGeometry
open HyperbolicBugma.InputLength HyperbolicBugma.FullAtlasGeometry HyperbolicBugma.InputResolve
open HyperbolicBugma.FullGeometry HyperbolicBugma.RawGauge HyperbolicBugma.ActualInputStep
open HyperbolicBugma.PackedLegalCenters HyperbolicBugma.PackedAtlasValidity HyperbolicBugma.PackedNativeSeparation
open HyperbolicBugma.ActualRouteFrames HyperbolicBugma.PriorityAtlas HyperbolicBugma.PackedStartPose
open HyperbolicBugma.BoardGoodInitial HyperbolicBugma.NetworkBoardRep HyperbolicBugma.SafeUntilGoal
open HyperbolicBugma.GlobalNoError HyperbolicBugma.RealFirstCompose HyperbolicBugma.SourceValidityCheck
open HyperbolicBugma.SourceOrderRecovery HyperbolicBugma.PackedLockRegions
set_option maxHeartbeats 150000
set_option maxRecDepth 4000
attribute [local irreducible] packedAtlas lockFamily fullG fastPreparedArray centerVector

/-- Exact source-to-game soundness, without any completeness or route-lift
assumption. In a no-instance, the constructed original-game input cannot win.
The compiler is executable on supplied fixed tables. -/
theorem table_construct_sound {S:GridScale} (G:GridFamily S)
    (hFar:∀ j lock i,∀ u∈(G.device j lock).arms i,¬closeSq (2^88) unitK u)
    {I:Instance} {w:Nat} (hI:Valid I) (hn:(endpointList I).Nodup) (B:Bandwidth I w):
    accepts (tableConstruct S (constantTable G w) hI hn B)→solvable I:=by
  classical
  intro Hwin
  by_cases Hyes:solvable I
  · exact Hyes
  exfalso
  obtain ⟨e,v,r,eh,vh,rd,ed,init,he,hv,hr,hd,Hhe,Hhv,Hstep,_,_,Hgoal,Hrep,hero,heart,h,ah,Hp,Ha,C⟩:=
    endpoint_initial G hFar hI B
  have D:=packed_universal_dispatch G hFar hI B he hv Hgoal
  have HS:=packed_seed_correct G hFar hI B he hv Hstep Hp Ha C Hrep
  have Hsafe:NoError (fullG (packedAtlas G hI B)) init:=by
    intro x n P d
    exact unsolvable_noerror B hI Hyes D (fun _ _ h=>rep_live h) Hrep x n P d.val d.isLt
  obtain ⟨st,_,_,Hgood⟩:=rep_initial_typed (packed_layout_size G hFar hI B) Hhe Hhv Hrep
  have HL:LiveHero init:=by
    intro _
    rw [C.player,C.hero]
    change (1:Nat)≠0
    decide
  have Hnd:((packedAtlas G hI B).toList.map Frame.c0).Nodup:=by
    unfold packedAtlas;exact priority_nodup (native_base_nodup S hI B)
  have hvalid:∀ i<(packedAtlas G hI B).size,frameValid (packedAtlas G hI B)[i]!:=by
    intro i hi;apply packed_frame_valid G hI B
    rw [getElem!_pos (packedAtlas G hI B) i hi];exact Array.mem_toList.mpr (Array.getElem_mem hi)
  obtain ⟨J,Hj,_,Hlegal,HW⟩:=fastLevel_spec (packedAtlas G hI B) (packed_centers_legal G hI B) Hnd
    (fun i hi=>(hvalid i hi).1) (fun i hi=>(hvalid i hi).2.1) init Hgood HL Hsafe
  unfold tableConstruct at Hwin
  dsimp only at Hwin
  rw [packed_table_correct G hI B,HS] at Hwin
  dsimp only at Hwin
  rw [Hj] at Hwin
  have Haccepted:solveInput J=true:=Hwin
  exact unsolvable_nowin B hI Hyes D (fun _ _ h=>rep_live h) Hrep
    (HW.mpr ((solveInput_correct J Hlegal).mp Haccepted))

theorem table_compile_sound {S:GridScale} (G:GridFamily S)
    (hFar:∀ j lock i,∀ u∈(G.device j lock).arms i,¬closeSq (2^88) unitK u)
    {w:Nat} (hw:0<w) (xs:List Bool):
    accepts (tableCompile S (constantTable G w) w xs)→boundedSource w xs:=by
  unfold tableCompile total boundedSource
  cases h:decode xs with
  | none=>simp [h,reject_no]
  | some I=>
    simp only [h,Option.some.injEq]
    by_cases hv:sourceOK I=true
    · simp only [dif_pos hv]
      have Hvalid:Valid I∧(endpointList I).Nodup:=(sourceOK_spec I).mp hv
      cases hb:recoverBandwidth I w with
      | none=>simp [hb,reject_no]
      | some B=>
        simp only [hb]
        intro hwin
        exact ⟨I,rfl,Hvalid.1,Hvalid.2,⟨B⟩,table_construct_sound G hFar Hvalid.1 Hvalid.2 B hwin⟩
    · simp [dif_neg hv,reject_no]
#print axioms table_compile_sound
end HyperbolicBugma.PackedReduction

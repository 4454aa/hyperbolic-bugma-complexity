import OuterWindow
import OuterCaseWindow
import OuterGeometryAudit
import ExtendedQueryAudit
import WorldFootprint
namespace HyperbolicBugma.GlobalTransport
open HyperbolicBugma.Game HyperbolicBugma.Physical HyperbolicBugma.LocalGeometry
open HyperbolicBugma.Periodic HyperbolicBugma.GlobalGeometry HyperbolicBugma.RoomTransport
open HyperbolicBugma.RoomSweep HyperbolicBugma.CanonicalFrame HyperbolicBugma.FramePorts
open HyperbolicBugma.HaloTransport HyperbolicBugma.GramInverse HyperbolicBugma.FrameUniqueness
open HyperbolicBugma.NearTransport HyperbolicBugma.FastDistances
set_option maxHeartbeats 1000000
/-- The certified classification at a reference pose transports exactly
to the real mapped pose. This is shared by cut exits and ordinary steps. -/
theorem transfer_classified_action {n : Nat} {T U : Network} (hn : 3≤n)
    (hT : periodicReference=some T) {kind : WindowKind} (hg : kind.good n)
    {code p h : Nat} (hc : code<special T) (hh : h<4)
    (hx : kind.query (pFrames 4)[code/4]!.c0)
    (hm : networkMap kind n T U code=4*p+h)
    {ds : List Nat} {d : Fin 4} (hd : d.val∈ds)
    (hchecked : directionClassAt T.atlas parkedCells code ds=true)
    (hqueries : ∀ x∈extendedQueries T.atlas code ds,kind.query x) :
    WorldActionCase n (localBase (periodicAtlas n) p h) d := by
  have hAt:=periodic_network_atlas (buildPeriodic_reference hT)
  have hp:code/4<(pFrames 4).size:= (ordinary_pose_parts (buildPeriodic_reference hT) hc).1
  have H:=directionClassAt_sound hchecked hd
  rw [hAt,←parked_reference] at H
  have HR:=directionClass_sound H
  have hq : ∀ x∈wordPoints (localBase refAtlas (code/4) (code%4)) d.val,kind.query x := by
    intro x hx
    apply hqueries
    rw [hAt]
    exact extendedQueries_mem hd hx
  have Hmap:=worldActionCase_chart hn hg HR hq
  rw [networkMap_ordinary hc] at hm
  unfold mapPose at hm
  have he : p=windowIndex kind n (code/4) ∧ h=code%4 := by omega
  obtain ⟨rfl,rfl⟩:=he
  rw [window_localBase hg hp hx]
  exact Hmap

/-- The outward direction at any real port is covered by the exact
reference geometry and query certificates. -/
theorem outer_root_case_of_port {n l k r p h : Nat} (hn : 3≤n)
    {T U : Network} (hT : periodicReference=some T) (hU : buildPeriodic n=some U)
    (hcheck : checkReference T=true) (hsingle : singleReferenceChecked=true)
    (hDiag : periodicDirectionsChecked=true) (hExt : extendedPeriodicChecked=true)
    (hl : l<n) (hk : k<8) (hr : r<2) (hh : h<4)
    (hp : U.ports[2*(8*l+k)+r]! = 4*p+h) :
    WorldActionCase n (localBase (periodicAtlas n) p h)
      ⟨if r=0 then 2 else 0,by split <;> decide⟩ := by
  let rep:=rootRep n l k
  let root:=2*(8*rep.layer+k)+r
  have hR:=rootRep_geometry hn hl (k:=k)
  have hready:=all_root_ready hT hcheck hsingle hn hl hk hr
  have hclass:=rootRep_class (n:=n) (l:=l) hk hr
  have hroot : root<64:=by have hRep : rep.layer<4:=hR.1;dsimp [root];omega
  have hrootSize : root<T.ports.size:=by rw [periodic_ports_size (buildPeriodic_reference hT)];omega
  have hct:=normal_root_query hT hR.1 hk hr hR.2.2.1
  have hsp:=checked_present_root hready.1
  have Hext:=extended_ready_root hT hExt hR.1 hk hr hclass hsp
  have Hdiag:=ref_directions_first hT hDiag hrootSize
  have hdir : (if root%2=0 then 2 else 0)=(if r=0 then 2 else 0) := by
    dsimp [root]
    rw [show (2*(8*rep.layer+k)+r)%2=r by omega]
  have hd : (if r=0 then 2 else 0)∈([if root%2=0 then 2 else 0]:List Nat) := by simp [hdir]
  have hmap:=networkMap_port hT hU hn hR.2.1 hR.1 hk hr hR.2.2.1
  rw [hR.2.2.2,hp] at hmap
  exact transfer_classified_action hn hT hR.2.1 hct.1 hh hct.2 hmap.symm hd Hdiag Hext

/-- Any ordinary prefix reachable from the special root maps back to a
certified reference pose; the selected direction case holds exactly. -/
theorem outer_ordinary_case_of_walk {n l k r : Nat} (hn : 3≤n)
    {T U : Network} (hT : periodicReference=some T) (hU : buildPeriodic n=some U)
    (hcheck : checkReference T=true) (hsingle : singleReferenceChecked=true)
    (hDiag : periodicDirectionsChecked=true) (hExt : extendedPeriodicChecked=true)
    (hl : l<n) (hk : k<8) (hr : r<2)
    {p h i : Nat} (hp : p<(pFrames n).size) (hh : h<4)
    (hcut : U.cut[p]!.isSome=false)
    (w : Walk (next U (2*(8*l+k)+r)) (special U) (4*p+h) i) (d : Fin 4) :
    WorldActionCase n (localBase (periodicAtlas n) p h) d := by
  let rep:=rootRep n l k
  let root:=2*(8*rep.layer+k)+r
  have hR:=rootRep_geometry hn hl (k:=k)
  have hclass:=rootRep_class (n:=n) (l:=l) hk hr
  have hready:=all_root_ready hT hcheck hsingle hn hl hk hr
  have hroot : root<64 := by have hRep : rep.layer<4:=hR.1;dsimp [root];omega
  have hrootSize : root<T.ports.size := by rw [periodic_ports_size (buildPeriodic_reference hT)];omega
  obtain ⟨u,hw',hreadyU,he⟩:=all_prefix_chart hT hU hcheck hsingle hn hl hk hr w
  have huActual : 4*p+h<special U := by rw [periodic_special hU];omega
  obtain ⟨hu,hx,_⟩:=ready_ordinary hreadyU he huActual
  have hpu: u/4<(pFrames 4).size:=(ordinary_pose_parts (buildPeriodic_reference hT) hu).1
  have hmap:=he
  rw [networkMap_ordinary hu] at hmap
  have hp' : p=windowIndex rep.kind n (u/4) := by
    change 4*windowIndex rep.kind n (u/4)+u%4=4*p+h at hmap
    omega
  have hnc : T.cut[u/4]!.isSome=false := by
    rw [←periodic_cut_chart hT hU hn hR.2.1 hpu hx,←hp']
    exact hcut
  have hpres : present (table T root) u=true := by
    have hrootPresent:=checked_present_root hready.1
    obtain ⟨a,ha⟩:=Option.isSome_iff_exists.mp hrootPresent
    obtain ⟨b,hb,_⟩:=walk_bound hready.1 hw' ha
    exact Option.isSome_iff_exists.mpr ⟨b,hb⟩
  have Hext:=extended_ready_ordinary hT hExt hR.1 hk hr hclass hpres hu hnc
  have Hdiag:=ref_directions_reached hT hDiag hrootSize hw' hu hnc
  have hd : d.val∈([0,1,2,3]:List Nat) := by simp;have:=d.isLt;omega
  exact transfer_classified_action hn hT hR.2.1 hu hh hx he hd Hdiag Hext
end HyperbolicBugma.GlobalTransport

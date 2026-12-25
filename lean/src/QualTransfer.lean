import QualClass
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
/-- The outward direction at any real port is covered by the exact
reference geometry and query certificates. -/
theorem qual_outer_root_case_of_port {n l k r p h : Nat} (hn : 3≤n)
    {T U : Network} (hT : periodicReference=some T) (hU : buildPeriodic n=some U)
    (hQ : QualAll)
    (hl : l<n) (hk : k<8) (hr : r<2) (hh : h<4)
    (hp : U.ports[2*(8*l+k)+r]! = 4*p+h) :
    WorldActionCase n (localBase (periodicAtlas n) p h)
      ⟨if r=0 then 2 else 0,by split <;> decide⟩ := by
  let rep:=rootRep n l k
  let root:=2*(8*rep.layer+k)+r
  have hR:=rootRep_geometry hn hl (k:=k)
  have hclass:=rootRep_class (n:=n) (l:=l) hk hr
  have hroot : root<64:=by have hRep : rep.layer<4:=hR.1;dsimp [root];omega
  have hrootSize : root<T.ports.size:=by rw [periodic_ports_size (buildPeriodic_reference hT)];omega
  have hct:=normal_root_query hT hR.1 hk hr hR.2.2.1
  obtain ⟨gi,hgi,hcl⟩:=classOK_extract hclass
  obtain ⟨Hdiag,Hext⟩:=qual_first_class hT hQ hroot hgi hcl
  have hdir : (if root%2=0 then 2 else 0)=(if r=0 then 2 else 0) := by
    dsimp [root]
    rw [show (2*(8*rep.layer+k)+r)%2=r by omega]
  have hd : (if r=0 then 2 else 0)∈([if root%2=0 then 2 else 0]:List Nat) := by simp [hdir]
  have hmap:=networkMap_port hT hU hn hR.2.1 hR.1 hk hr hR.2.2.1
  rw [hR.2.2.2,hp] at hmap
  exact transfer_classified_action hn hT hR.2.1 hct.1 hh hct.2 hmap.symm hd Hdiag Hext

/-- Any ordinary prefix reachable from the special root maps back to a
certified reference pose; the selected direction case holds exactly. -/
theorem qual_outer_ordinary_case_of_walk {n l k r : Nat} (hn : 3≤n)
    {T U : Network} (hT : periodicReference=some T) (hU : buildPeriodic n=some U)
    (hQ : QualAll)
    (hl : l<n) (hk : k<8) (hr : r<2)
    {p h i : Nat} (hp : p<(pFrames n).size) (hh : h<4)
    (hcut : U.cut[p]!.isSome=false)
    (w : FastDistances.Walk (next U (2*(8*l+k)+r)) (special U) (4*p+h) i) (d : Fin 4) :
    WorldActionCase n (localBase (periodicAtlas n) p h) d := by
  let rep:=rootRep n l k
  let root:=2*(8*rep.layer+k)+r
  have hR:=rootRep_geometry hn hl (k:=k)
  have hclass:=rootRep_class (n:=n) (l:=l) hk hr
  have hroot : root<64 := by have hRep : rep.layer<4:=hR.1;dsimp [root];omega
  have hrootSize : root<T.ports.size := by rw [periodic_ports_size (buildPeriodic_reference hT)];omega
  obtain ⟨u,hw',hreadyU,he⟩:=qual_prefix hT hU hQ hn hl hk hr w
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
  obtain ⟨gi,hgi,hcl⟩:=classOK_extract hclass
  obtain ⟨Hdiag,Hext⟩:=qual_ordinary_class hT hQ hroot hgi hcl hw' hu hnc
  have hd : d.val∈([0,1,2,3]:List Nat) := by simp;have:=d.isLt;omega
  exact transfer_classified_action hn hT hR.2.1 hu hh hx he hd Hdiag Hext
end HyperbolicBugma.GlobalTransport

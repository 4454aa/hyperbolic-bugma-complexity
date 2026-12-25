import QualTransfer
import OuterTerminalCore
namespace HyperbolicBugma.GlobalTransport
open HyperbolicBugma.Game HyperbolicBugma.Physical HyperbolicBugma.LocalGeometry
open HyperbolicBugma.Periodic HyperbolicBugma.GlobalGeometry HyperbolicBugma.FastDistances
set_option maxHeartbeats 2000000
/-- A reached cut must be an exact legal port pose, not merely a
position. Its reference port lies in the source's allowed chart and
maps to a legal port of the actual arbitrary-depth map. -/
theorem qual_outer_reached_port_of_walk {n l k r : Nat} (hn : 3≤n)
    {T U : Network} (hT : periodicReference=some T) (hU : buildPeriodic n=some U)
    (hQ : QualAll)
    (hl : l<n) (hk : k<8) (hr : r<2)
    {p h i : Nat} (hp : p<(pFrames n).size) (hh : h<4)
    (hc : U.cut[p]!.isSome=true)
    (w : FastDistances.Walk (next U (2*(8*l+k)+r)) (special U) (4*p+h) i) :
    ∃ l'<n,∃ k'<8,∃ r'<2,U.ports[2*(8*l'+k')+r']! = 4*p+h := by
  let rep:=rootRep n l k
  let root:=2*(8*rep.layer+k)+r
  have hR:=rootRep_geometry hn hl (k:=k)
  have hclass:=rootRep_class (n:=n) (l:=l) hk hr
  have hroot : root<64 := by have hRep:rep.layer<4:=hR.1;dsimp [root];omega
  obtain ⟨u,hw',hrdy,hm⟩:=qual_prefix hT hU hQ hn hl hk hr w
  have huActual:4*p+h<special U:=by rw [periodic_special hU];omega
  obtain ⟨hu,hx,_⟩:=ready_ordinary hrdy hm huActual
  have hpu:u/4<(pFrames 4).size:=(ordinary_pose_parts (buildPeriodic_reference hT) hu).1
  have hm':=hm
  rw [networkMap_ordinary hu] at hm'
  have hp':p=windowIndex rep.kind n (u/4):=by
    change 4*windowIndex rep.kind n (u/4)+u%4=4*p+h at hm'
    omega
  have hcu:T.cut[u/4]!.isSome=true:=by
    rw [←periodic_cut_chart hT hU hn hR.2.1 hpu hx,←hp'];exact hc
  obtain ⟨gi,hgi,hcl⟩:=classOK_extract hclass
  obtain ⟨z,hf,hmem⟩:=qual_cut_find hT hQ hroot hgi hw' hu hcu
  have hgroup:=class_group_allowed hcl _ hmem
  obtain ⟨hj,hju,_⟩:=List.findIdx?_eq_some_iff_getElem.mp hf
  have hb:z<T.ports.size:=by simpa using hj
  have hz:z<64:=by rw [periodic_ports_size (buildPeriodic_reference hT)] at hb;omega
  have hzu:T.ports[z]! =u:=by
    rw [getElem!_pos T.ports z hb]
    simpa using beq_iff_eq.mp hju
  have hallow:rep.kind.allowedLayer (z/16):=by
    rw [show z/16=z/2/8 by omega];exact hgroup.2
  let l':=rep.kind.layerImage n (z/16)
  let k':=z/2%8
  let r':=z%2
  have hl':l'<n:=WindowKind.layerImage_lt hn hR.2.1 hallow
  have hk':k'<8:=by dsimp [k'];omega
  have hr':r'<2:=by dsimp [r'];omega
  have hz':2*(8*(z/16)+k')+r'=z:=by dsimp [k',r'];omega
  have hmap:=networkMap_port hT hU hn hR.2.1 (show z/16<4 by omega) hk' hr' hallow
  rw [hz',hzu,hm] at hmap
  exact ⟨l',hl',k',hk',r',hr',hmap⟩
end HyperbolicBugma.GlobalTransport

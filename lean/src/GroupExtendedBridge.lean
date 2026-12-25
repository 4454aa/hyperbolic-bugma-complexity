import GroupExtendedAudit
import NetworkPortIndex
namespace HyperbolicBugma.GlobalTransport
open HyperbolicBugma.Physical HyperbolicBugma.GlobalGeometry HyperbolicBugma.FastDistances
open HyperbolicBugma.GlobalTransport.Thin
set_option maxHeartbeats 1000000

theorem owner_group_lt {r gi : Nat} (h : ownerGroup r=some gi) : gi<13 := by
  unfold ownerGroup at h
  obtain ⟨hi,_,_⟩:=List.findIdx?_eq_some_iff_getElem.mp h
  exact hi

/-- Recover the old per-root extended certificate from a checked reference
distance table and the much cheaper 13-group sparse closure certificate.
No new assumptions about BFS implementation are needed: parent_witness
extracts an actual walk from each present label. -/
theorem group_extended_implies_compute (hg : groupExtendedChecked=true)
    (hr : periodicReferenceChecked=true) : computeExtendedPeriodicChecked=true := by
  unfold groupExtendedChecked at hg
  cases hB : buildThin (periodicAtlas 4) with
  | none=>simp [hB] at hg
  | some N=>
    have hP : periodicReference=some (thick N) := by
      unfold periodicReference
      rw [buildNetwork_thin,hB]
      rfl
    have hc : checkReference (thick N)=true := by simpa [periodicReferenceChecked,hP] using hr
    have hgroups : (List.range 13).all (groupQueryAudit N)=true := by simpa only [hB] using hg
    unfold computeExtendedPeriodicChecked
    rw [quickPeriodicReference_eq,hP]
    change computeExtendedReferenceCheck (thick N)=true
    unfold computeExtendedReferenceCheck
    apply List.all_eq_true.mpr
    intro r hrr
    have hrl : r<64:=List.mem_range.mp hrr
    obtain ⟨gi,hgi,hck,hsz,_⟩:=root_window_group (root_window_test hc hrl).1
    have hgiB:=owner_group_lt hgi
    have hgroup:=List.all_eq_true.mp hgroups gi (List.mem_range.mpr hgiB)
    have hsize : N.ports.size=64:=periodic_ports_size (buildPeriodic_reference hP)
    have hrN : r<N.ports.size:=by omega
    have hmem:=group_root_mem hrN hgi
    unfold computeExtendedRootCheck
    rw [hgi]
    apply List.all_eq_true.mpr
    intro u hu
    have hub:=List.mem_range.mp hu
    by_cases hp:present (table (thick N) r) u=true
    · by_cases hwin : u=win (thick N)
      · simp [computeExtendedAt,hp,hwin]
      · by_cases hsp : u=special (thick N)
        · subst u
          have H:=group_first_queries hgroup hmem
          exact by simpa [computeExtendedAt,hp,hwin] using H
        · by_cases hcut : (thick N).cut[u/4]!.isSome=true
          · simp [computeExtendedAt,hp,hwin,hsp,hcut]
          · have hcut' : (thick N).cut[u/4]!.isSome=false:=by cases hC:(thick N).cut[u/4]!.isSome <;> simp_all
            have huOrd : u<special (thick N) := by unfold win at hwin;omega
            obtain ⟨a,ha⟩:=Option.isSome_iff_exists.mp hp
            have W:=parent_witness hck ha
            rw [←nextThin_eq] at W
            have H:=group_reached_queries hgroup hmem W huOrd hcut'
            exact by simpa [computeExtendedAt,hp,hwin,hsp,hcut'] using H
    · have hp' : present (table (thick N) r) u=false:=by cases hC:present (table (thick N) r) u <;> simp_all
      simp [computeExtendedAt,hp']
end HyperbolicBugma.GlobalTransport

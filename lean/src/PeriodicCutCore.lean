import PeriodicNetwork
namespace HyperbolicBugma.GlobalTransport
open HyperbolicBugma.Physical HyperbolicBugma.LocalGeometry HyperbolicBugma.Periodic HyperbolicBugma.GlobalGeometry

theorem periodic_rows_size (n : Nat) : (periodicAtlas n).rows.size=(pFrames n).size := by
  simp [periodicAtlas,fromFrames,pFrames]

theorem periodic_cut {n : Nat} {T : Network} (h : buildPeriodic n=some T) {p : Nat}
    (hp : p<(pFrames n).size) : T.cut[p]!.isSome=true ↔ (pFrames n)[p]!.c0∈portsN false n := by
  obtain ⟨ps,go,ht,hps,hg,hh,rfl⟩:=buildPeriodic_witness h
  change (cutArray (periodicAtlas n).rows.size ps)[p]!.isSome=true ↔ _
  rw [periodic_rows_size,cutArray_present _ _ hp]
  constructor
  · rintro ⟨a,ha,he⟩
    obtain ⟨q,hq,hpose⟩ := (mapM_members hps a).mp ha
    obtain ⟨l,hl,k,hk,rfl⟩:=portPairs_mem.mp hq
    rcases a with ⟨a,b⟩
    obtain ⟨i,j,hi,hi',hc,hj,_,ha',_⟩:=
      posesOf_sound (fs:=pFrames n) hpose
    dsimp only at he
    rw [ha'] at he
    have hip : i=p := by omega
    rw [← hip,hc]
    exact ports_mem_iff.mpr ⟨l,hl,k,hk,rfl⟩
  · intro hc
    obtain ⟨l,hl,k,hk,he⟩:=ports_mem_iff.mp hc
    have hq := portPairs_mem.mpr ⟨l,hl,k,hk,rfl⟩
    obtain ⟨a,ha⟩ := list_mapM_success hps _ hq
    have ham := (mapM_members hps a).mpr ⟨_,hq,ha⟩
    rcases a with ⟨a,b⟩
    obtain ⟨i,j,hi,hi',hc',hj,_,ha',_⟩:=
      posesOf_sound (fs:=pFrames n) ha
    have hip := array_center_inj (pFrames_nodup n) hi' hp (hc'.trans he.symm)
    exact ⟨(a,b),ham,by dsimp only;rw [ha',hip];omega⟩


end HyperbolicBugma.GlobalTransport

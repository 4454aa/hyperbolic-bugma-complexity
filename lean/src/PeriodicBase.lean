import PeriodicCutCore
namespace HyperbolicBugma.GlobalTransport
open HyperbolicBugma.Physical HyperbolicBugma.LocalGeometry HyperbolicBugma.Periodic HyperbolicBugma.GlobalGeometry

theorem periodic_network_atlas {n : Nat} {T : Network} (h : buildPeriodic n=some T) : T.atlas=periodicAtlas n := by
  obtain ⟨ps,go,ht,hps,hg,hh,rfl⟩:=buildPeriodic_witness h
  rfl

theorem baseArray_apply (A : Atlas) (go p d : Nat) (hp : p<A.rows.size) (hd : d<4) :
    (baseArray A go)[4*p+d]! = moveChoices A go p d (4*A.rows.size+1) := by
  unfold baseArray
  have hi : 4*p+d < ((Array.range (4*A.rows.size)).map
      (fun i=>moveChoices A go (i/4) (i%4) (4*A.rows.size+1))).size := by
    simp; omega
  rw [getElem!_pos ((Array.range (4*A.rows.size)).map (fun i=>moveChoices A go (i/4) (i%4) (4*A.rows.size+1))) (4*p+d) hi,Array.getElem_map,Array.getElem_range]
  rw [show (4*p+d)/4=p by omega,show (4*p+d)%4=d by omega]

theorem periodic_base {n : Nat} {T : Network} (h : buildPeriodic n=some T) {p : Nat}
    (hp : p<(pFrames n).size) {d : Nat} (hd : d<4) :
    T.base[4*p+d]! = moveChoices (periodicAtlas n) T.goals.1 p d (win T) := by
  obtain ⟨ps,go,ht,hps,hg,hh,rfl⟩:=buildPeriodic_witness h
  exact baseArray_apply _ _ _ _ (by rwa [periodic_rows_size]) hd

end HyperbolicBugma.GlobalTransport

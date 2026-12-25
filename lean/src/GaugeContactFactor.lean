import MirrorRotationAlgebra
namespace HyperbolicBugma.GlobalGeometry
open HyperbolicBugma.Game HyperbolicBugma.LocalGeometry HyperbolicBugma.RoomSweep
open HyperbolicBugma.RoomTransport HyperbolicBugma.SweepFrame

theorem contacts_factor (f : Nat→Nat) (j : Nat→Fin 4) (rev : Bool) (rs : Array Row)
    (es : List CanonicalEvent) (p d h : Nat) :
    (HyperbolicBugma.LongLock.contacts rs es p d h).map (gaugeEvent f (fun q h=>inverseGauge (j q) rev h)) =
      ((HyperbolicBugma.LongLock.contacts rs es p d h).map (normalizeEvent rev)).map
        (mapEvent f (fun q=>rotationOffset (j q) rev)) := by
  rw [long_contacts_eq,List.map_map,List.map_map,List.map_map]
  apply List.map_congr_left
  intro c hc
  simp only [Function.comp_apply]
  have hh := contactEvent_port_bounds rs (makeContacts rs es p d h) c
  exact gaugeEvent_factor f j rev _ hh.1 hh.2

theorem normalizedHeading_parity (rev : Bool) {d h : Nat} (hd : d<4) (hh : h<4) :
    (normalizedHeading rev d+normalizedHeading rev h)%2=(d+h)%2 := by
  cases rev <;> simp [normalizedHeading,HyperbolicBugma.MirrorTemplate.mirrorHeading,HyperbolicBugma.MirrorPorts.mirrorAction,hd,hh] <;> omega

end HyperbolicBugma.GlobalGeometry

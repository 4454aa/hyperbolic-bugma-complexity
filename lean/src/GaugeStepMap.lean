import GaugeStepCore
namespace HyperbolicBugma.GlobalGeometry
open HyperbolicBugma.Physical HyperbolicBugma.LocalGeometry HyperbolicBugma.Game
open HyperbolicBugma.Periodic HyperbolicBugma.RoomSweep

theorem gauge_atlas_step_none {F : Frame} {fs ts : Array Frame} {i p d : Nat}
    (j : Fin 4) (rev : Bool) (sw : Nat→Nat→Nat→Nat→Option (List Event))
    (hi : i<ts.size) (hd : d<4)
    (hf : ts[i]! =compose (compose F fs[p]!) (dihedralFrame j rev))
    (hq : (fromFrames ts).index.get? (shift F ((neighborsOf fs[p]!)[d]!))=none) :
    step ⟨(fromFrames ts).rows,sw⟩ i (inverseGauge j rev d)=none := by
  apply atlas_step_none _ _ hi (inverseGauge_lt _ _ _)
  rw [hf,gauge_neighbor_shift _ _ _ _ hd,hq]

theorem gauge_atlas_step_some {F : Frame} {fs ts : Array Frame} {i u p q d h : Nat}
    (j k : Fin 4) (rev : Bool) (sw : Nat→Nat→Nat→Nat→Option (List Event))
    (hi : i<ts.size) (hd : d<4) (hh : h<4)
    (hf : ts[i]! =compose (compose F fs[p]!) (dihedralFrame j rev))
    (hg : ts[u]! =compose (compose F fs[q]!) (dihedralFrame k rev))
    (hq : (fromFrames ts).index.get? (shift F ((neighborsOf fs[p]!)[d]!))=some u)
    (hcenter : ts[i]!.c0=shift F fs[p]!.c0)
    (hback : (neighborsOf fs[q]!)[(h+2)%4]! =fs[p]!.c0)
    (hgram : gramValid ts[u]! = true) :
    step ⟨(fromFrames ts).rows,sw⟩ i (inverseGauge j rev d)=some (u,inverseGauge k rev h) := by
  have hq' : (fromFrames ts).index.get? ((neighborsOf ts[i]!)[inverseGauge j rev d]!)=some u := by
    rw [hf,gauge_neighbor_shift _ _ _ _ hd,hq]
  have hb : (neighborsOf ts[u]!)[inverseGauge k rev ((h+2)%4)]! =ts[i]!.c0 := by
    rw [hg,gauge_neighbor_shift _ _ _ _ (by omega),hback,hcenter]
  have H := atlas_step_some ts sw hi (inverseGauge_lt j rev d) (inverseGauge_lt k rev ((h+2)%4)) hq' hgram hb
  rw [H,inverseGauge_reverse]
  have hu:=inverseGauge_lt k rev h
  have hm : (((inverseGauge k rev h+2)%4)+2)%4=inverseGauge k rev h := by omega
  rw [hm]

end HyperbolicBugma.GlobalGeometry

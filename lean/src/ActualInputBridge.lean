import ActualInputSweep
import SweepExtension
import RestrictedTransitionMain
namespace HyperbolicBugma.ActualInputStep
open HyperbolicBugma.Physical HyperbolicBugma.RoomTransport HyperbolicBugma.RoomSweep
open HyperbolicBugma.LocalGeometry HyperbolicBugma.GlobalGeometry HyperbolicBugma.FullAtlasGeometry
open HyperbolicBugma.Game HyperbolicBugma.FullState HyperbolicBugma.FullGeometry
open HyperbolicBugma.FullBridge HyperbolicBugma.RestrictedEvents
open HyperbolicBugma.RestrictedGroup HyperbolicBugma.RestrictedScanBridge
open HyperbolicBugma.RestrictedTransitionMain HyperbolicBugma.RestrictedStateRel
open HyperbolicBugma.RestrictedEncoding HyperbolicBugma.SweepExtension
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

def extended (fs : Array Frame) : Game.Geometry :=
  ⟨(fullG fs).rows,fun p d h k =>
    if hp:p<(fullG fs).rows.size then
      if hd:d<4 then
        if hh:h<4 then
          some ((exactSweep (framesVector fs) ⟨p,hp⟩ ⟨d,hd⟩ ⟨h,hh⟩ k).map forgetEvent)
        else (fullG fs).sweep p d h k
      else (fullG fs).sweep p d h k
    else (fullG fs).sweep p d h k⟩

theorem extended_sweep_safe (fs : Array Frame) : SweepSafe (extended fs) := by
  intro p d h k es H
  unfold extended at H
  dsimp only at H
  split at H
  · split at H
    · split at H
      · injection H with he
        subst es
        intro ev hev
        obtain ⟨e,_,rfl⟩:=List.mem_map.mp hev
        rcases e with ⟨c,o,r,z⟩
        constructor
        · intro q hq
          cases c with
          | none=>simp [forgetEvent] at hq
          | some a=>
            have hq':a.val=q:=by simpa [forgetEvent] using hq
            rw [←hq'];exact a.isLt
        · intro q hq
          cases o with
          | none=>simp [forgetEvent] at hq
          | some a=>
            have hq':a.val=q:=by simpa [forgetEvent] using hq
            rw [←hq'];exact a.isLt
      · exact full_sweep_safe fs _ _ _ _ es H
    · exact full_sweep_safe fs _ _ _ _ es H
  · exact full_sweep_safe fs _ _ _ _ es H

theorem extended_sweep_extension (fs : Array Frame) (hn : (fs.toList.map Frame.c0).Nodup)
    (hg : ∀ p<fs.size,gramValid fs[p]! =true) :
    Extends (fullG fs) (extended fs) := by
  refine ⟨rfl,?_⟩
  intro p d h k es H
  unfold extended
  dsimp only
  split
  · rename_i hP
    split
    · rename_i hD
      split
      · rename_i hH
        exact congrArg some (sweep_short_roundtrip fs hn hg ⟨p,hP⟩ ⟨d,hD⟩ ⟨h,hH⟩ k H)
      · exact H
    · exact H
  · exact H

theorem full_forget_roundtrip {n : Nat} (e : FullRules.Event n) :
    fullEvent n (forgetEvent e)=e := by
  rcases e with ⟨c,o,r,z⟩
  cases c <;> cases o <;> simp [fullEvent,forgetEvent,Option.bind,face]
  all_goals (try (rename_i a; rw [dif_pos a.isLt]))
  all_goals (try (rename_i a b; rw [dif_pos a.isLt]))
  all_goals try rfl
  all_goals apply Fin.ext
  all_goals exact Nat.mod_eq_of_lt (by omega)

theorem extended_adapt_step (fs : Array Frame) (p : Fin (fullG fs).rows.size) (d : Facing) :
    (adaptGeometry (extended fs)).step p d=(adaptGeometry (fullG fs)).step p d := rfl

theorem extended_adapt (fs : Array Frame) (hn : (fs.toList.map Frame.c0).Nodup)
    (hg : ∀ p<fs.size,gramValid fs[p]! =true)
    (ho : ∀ p<fs.size,GramInverse.det fs[p]! =Phi.one) :
    adaptGeometry (extended fs)=build (framesVector fs) (fun _=>none) := by
  have HS: (adaptGeometry (extended fs)).step=(build (framesVector fs) (fun _=>none)).step := by
    funext p d
    rw [extended_adapt_step]
    exact (actual_step_exact fs hn hg ho p d).symm
  have HW: (adaptGeometry (extended fs)).sweep=(build (framesVector fs) (fun _=>none)).sweep := by
    funext p d h k
    change (((extended fs).sweep p.val d.val h.val k).getD []).map (fullEvent (fullG fs).rows.size)=exactSweep (framesVector fs) p d h k
    have hp : p.val < (fullG fs).rows.size := p.isLt
    simp only [extended,hp,d.isLt,h.isLt,dif_pos,Option.getD_some,List.map_map]
    simp only [Function.comp_def,full_forget_roundtrip]
    simp
  change FullRules.Geometry.mk (adaptGeometry (extended fs)).step (adaptGeometry (extended fs)).sweep (fun _=>none) = FullRules.Geometry.mk (build (framesVector fs) (fun _=>none)).step (build (framesVector fs) (fun _=>none)).sweep (fun _=>none)
  rw [HS,HW]
  rfl
end HyperbolicBugma.ActualInputStep

import ActualInputStep
import RaySteps
import RestrictedScanBridge
namespace HyperbolicBugma.ActualInputStep
open HyperbolicBugma.Physical HyperbolicBugma.RoomTransport HyperbolicBugma.RoomSweep
open HyperbolicBugma.LocalGeometry HyperbolicBugma.GlobalGeometry HyperbolicBugma.FullAtlasGeometry
open HyperbolicBugma.Game HyperbolicBugma.FullState HyperbolicBugma.FullGeometry
open HyperbolicBugma.HaloTransport HyperbolicBugma.GramInverse HyperbolicBugma.FrameUniqueness
open HyperbolicBugma.FullBridge HyperbolicBugma.RayPaths HyperbolicBugma.StraightFrames
open HyperbolicBugma.RestrictedScanBridge
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

theorem typed_step_to_raw (fs : Array Frame) (hn : (fs.toList.map Frame.c0).Nodup)
    (hg : ∀ p<fs.size,gramValid fs[p]! =true)
    (p q : Fin (fullG fs).rows.size) (d a : Facing)
    (H : stepOf (framesVector fs) p d=some (q,a)) :
    Game.step (fullG fs) p.val d.val=some (q.val,a.val) := by
  have hp:p.val<fs.size:=by simpa [full_rows,atlas_row_size] using p.isLt
  have hq:q.val<fs.size:=by simpa [full_rows,atlas_row_size] using q.isLt
  obtain ⟨hc,b,ha,hb⟩:=step_semantics (framesVector fs) p q d a H
  rw [framesVector_get,framesVector_get] at hc hb
  have hidx:=centerIndex_complete hn hq hc
  rw [centerIndex_hash hn] at hidx
  have hlink:(fromFrames fs).index.get? ((neighborsOf fs[p.val]!)[d.val]!)=some q.val:=by
    rw [neighbor_index fs[p.val]! d];exact hidx
  have hback:(neighborsOf fs[q.val]!)[b.val]! =fs[p.val]!.c0:=by
    rw [neighbor_index fs[q.val]! b];exact hb
  have hs:=atlas_step_some fs (fullG fs).sweep hp d.isLt b.isLt hlink (hg _ hq) hback
  rw [ha]
  exact hs

theorem raw_step_to_typed (fs : Array Frame) (hn : (fs.toList.map Frame.c0).Nodup)
    (hg : ∀ p<fs.size,gramValid fs[p]! =true)
    (ho : ∀ p<fs.size,det fs[p]! =Phi.one)
    (p : Fin (fullG fs).rows.size) (d : Facing) {q a : Nat}
    (H:Game.step (fullG fs) p.val d.val=some (q,a)) :
    ∃ Q : Fin (fullG fs).rows.size, ∃ A : Facing,
      Q.val=q ∧ A.val=a ∧ stepOf (framesVector fs) p d=some (Q,A) := by
  obtain ⟨hp,hd,hq,ha,hlink,hc⟩:=full_step_semantics H
  have hq':q<(fullG fs).rows.size:=by simpa [full_rows,atlas_row_size] using hq
  let Q:Fin (fullG fs).rows.size:=⟨q,hq'⟩
  let A:Facing:=⟨a,ha⟩
  refine ⟨Q,A,rfl,rfl,?_⟩
  obtain ⟨z,hr⟩:=atlas_reciprocal hn hg ho ((full_step fs p.val d.val).symm.trans H)
  obtain ⟨_,hb,_,_,_,hback⟩:=atlas_step_semantics hr
  have hi:findIndex (framesVector fs) (nextFrame (framesVector fs)[p] d.val).c0=some Q:=by
    apply findIndex_complete fs hn
    rw [framesVector_get]
    exact hc
  have hb':(neighborsOf fs[q]!)[(a+2)%4]! =fs[p.val]!.c0:=by
    change (neighborsOf fs[q]!)[(face (a+2)).val]! = fs[p.val]!.c0
    rw [neighbor_index fs[q]! (face (a+2))]
    exact hback.symm
  have hfind:=neighbor_find_unique fs[q]! (hg _ hq) hb hb'
  unfold stepOf
  rw [hi]
  change ((neighborsOf (framesVector fs)[Q]).findIdx? (fun c=>c==(framesVector fs)[p].c0)).bind
    (fun b=>some (Q,face (b+2)))=some (Q,A)
  rw [framesVector_get,framesVector_get]
  change ((neighborsOf fs[q]!).findIdx? (fun c=>c==fs[p.val]!.c0)).bind
    (fun b=>some (Q,face (b+2)))=some (Q,A)
  rw [hfind]
  have he : face ((a+2)%4+2)=A := by
    apply Fin.ext
    change (((a+2)%4+2)%4)=a
    omega
  change some (Q,face ((a+2)%4+2))=some (Q,A)
  rw [he]

theorem actual_step_exact (fs : Array Frame) (hn : (fs.toList.map Frame.c0).Nodup)
    (hg : ∀ p<fs.size,gramValid fs[p]! =true)
    (ho : ∀ p<fs.size,det fs[p]! =Phi.one)
    (p : Fin (fullG fs).rows.size) (d : Facing) :
    stepOf (framesVector fs) p d=(adaptGeometry (fullG fs)).step p d := by
  have he:=step_exact (full_step_safe fs) p d
  cases ht:stepOf (framesVector fs) p d with
  | none =>
    cases hr:(adaptGeometry (fullG fs)).step p d with
    | none=>rfl
    | some z=>
      rcases z with ⟨q,a⟩
      rw [hr] at he
      have hs:Game.step (fullG fs) p.val d.val=some (q.val,a.val):=he.symm
      obtain ⟨Q,A,_,_,H⟩:=raw_step_to_typed fs hn hg ho p d hs
      rw [ht] at H
      contradiction
  | some z =>
    rcases z with ⟨q,a⟩
    have hs:=typed_step_to_raw fs hn hg p q d a ht
    rw [hs] at he
    cases hr:(adaptGeometry (fullG fs)).step p d with
    | none=>simp [hr] at he
    | some w=>
      rcases w with ⟨Q,A⟩
      simp [hr,forgetPose] at he
      obtain ⟨hq,ha⟩:=he
      have hq':Q=q:=Fin.ext hq
      have ha':A=a:=Fin.ext ha
      subst Q;subst A
      rfl
end HyperbolicBugma.ActualInputStep

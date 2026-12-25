import RestrictedStateRel
import FullAtlasGeometry
namespace HyperbolicBugma.RestrictedScanBridge
open HyperbolicBugma.FullState HyperbolicBugma.RestrictedEncoding HyperbolicBugma.RestrictedStateRel
open HyperbolicBugma.FullBridge HyperbolicBugma.FullAtlasGeometry HyperbolicBugma

def StepSafe (g:Game.Geometry) : Prop :=
  ∀ p d q h,Game.step g p d=some (q,h)→q<g.rows.size ∧ h<4

theorem full_step_safe (fs:Array Physical.Frame) : StepSafe (fullG fs) := by
  intro p d q h H
  obtain ⟨_,_,hq,hh,_,_⟩:=full_step_semantics H
  exact ⟨by simpa [full_rows,GlobalGeometry.fromFrames] using hq,hh⟩

def forgetPose {n:Nat} (p:Fin n×Facing) : Nat×Nat := (p.1.val,p.2.val)

theorem step_exact {g:Game.Geometry} (Hg:StepSafe g) (p:Fin g.rows.size) (h:Facing) :
    ((adaptGeometry g).step p h).map forgetPose=Game.step g p.val h.val := by
  unfold adaptGeometry
  dsimp only
  cases H:Game.step g p.val h.val with
  | none=>rfl
  | some z=>
    obtain ⟨q,r⟩:=z
    obtain ⟨hq,hr⟩:=Hg _ _ _ _ H
    simp [bind,Option.bind,hq,Pure.pure,forgetPose,face,Nat.mod_eq_of_lt hr]

theorem ray_exact {g:Game.Geometry} (Hg:StepSafe g) (fuel:Nat) (p:Fin g.rows.size) (h:Facing) :
    (FullRules.rayAux (adaptGeometry g) fuel p h).map forgetPose=Game.rayAux g fuel p.val h.val := by
  induction fuel generalizing p h with
  | zero=>rfl
  | succ k ih=>
    have H:=step_exact Hg p h
    cases he:(adaptGeometry g).step p h with
    | none=>
      simp only [he,Option.map_none] at H
      simp [FullRules.rayAux,Game.rayAux,he,←H]
    | some z=>
      obtain ⟨q,hh⟩:=z
      simp only [he,Option.map_some,forgetPose] at H
      simp [FullRules.rayAux,Game.rayAux,he,←H,ih,forgetPose]

def forgetHeart {n:Nat} (p:FullRules.HeartEntry n) : Nat×Nat×Nat := (p.1.val,p.2.1.val,p.2.2)

theorem heart_eq (id:Nat) : FullState.heart id=Game.heart id := rfl

theorem enemy_eq {x:Game.Entity} (H:allowedEntity x) : FullState.enemy x.id=Game.enemy x.id := by
  rcases H.1 with hm|hm|hm|hm
  · simp [FullState.enemy,Game.enemy,hm]
  · simp [FullState.enemy,Game.enemy,hm]
  · unfold Game.heart at hm
    simp only [Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at hm
    apply Bool.eq_iff_iff.mpr
    simp only [FullState.enemy,Game.enemy,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq]
    omega
  · unfold Game.enemy at hm
    simp only [Bool.or_eq_true,beq_iff_eq] at hm
    rcases hm with hm|hm <;> simp [FullState.enemy,Game.enemy,hm]

theorem scanAux_exact {n:Nat} {s:Game.State} {t:FullState.State n} (H:Rel s t)
    (ray:List (Fin n×Facing)) (color:Option Nat) :
    (FullRules.scanAux t ray color).map forgetHeart=Game.scanAux s (ray.map forgetPose) color := by
  induction ray generalizing color with
  | nil=>rfl
  | cons x xs ih=>
    obtain ⟨q,h⟩:=x
    simp only [FullRules.scanAux,List.map_cons,forgetPose,Game.scanAux,heart_eq,RestrictedStateRel.id_eq H]
    have he : (heading t q != h) = (s.cells[q.val]!.h != h.val) := by
      apply Bool.eq_iff_iff.mpr
      simp only [bne_iff_ne,ne_eq,Fin.ext_iff,heading_eq H]
    rw [he]
    split
    · rfl
    · simp only [List.map_cons,forgetHeart]
      split
      · rw [ih]
      · rfl

theorem scan_exact {g:Game.Geometry} (Hg:StepSafe g)
    {s:Game.State} {t:FullState.State g.rows.size} (H:Rel s t)
    (Hgood:goodState g.rows.size s) (p:Fin g.rows.size) :
    (FullRules.scan (adaptGeometry g) t p).map forgetHeart=Game.scan g s p.val := by
  unfold FullRules.scan Game.scan
  dsimp only
  rw [RestrictedStateRel.id_eq H,enemy_eq (Hgood.2.2.2 p.val p.isLt)]
  split
  · rw [scanAux_exact H,←heading_eq H p]
    exact congrArg (fun xs=>Game.scanAux s xs none) (ray_exact Hg g.rows.size p (heading t p))
  · rfl

end HyperbolicBugma.RestrictedScanBridge

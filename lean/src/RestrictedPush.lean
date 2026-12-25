import RestrictedDamage
namespace HyperbolicBugma.RestrictedPush
open HyperbolicBugma.FullState HyperbolicBugma.RestrictedEncoding HyperbolicBugma.RestrictedStateRel
open HyperbolicBugma.RestrictedScanBridge HyperbolicBugma.RestrictedDamage HyperbolicBugma.FullBridge HyperbolicBugma

def forgetPush {n:Nat} (p:FullRules.Push n) : Nat×Nat×Nat := (p.1.val,p.2.1.val,p.2.2.val)

theorem pushPlanAux_exact {g:Game.Geometry} (Hg:StepSafe g)
    {s:Game.State} {t:FullState.State g.rows.size} (H:Rel s t)
    (protect:Option (Fin g.rows.size)) (fuel:Nat) (q:Fin g.rows.size) (d:Facing) :
    (FullRules.pushPlanAux (adaptGeometry g) t protect fuel q d).map (List.map forgetPush)=
      Game.pushPlanAux g s (protect.map Fin.val) fuel q.val d.val := by
  induction fuel generalizing q d with
  | zero=>rfl
  | succ fuel ih=>
    simp only [FullRules.pushPlanAux,Game.pushPlanAux,RestrictedStateRel.id_eq H,heart_eq]
    by_cases he:s.cells[q.val]!.id=0
    · simp [he,Pure.pure]
    · simp [he]
      by_cases hh:Game.heart s.cells[q.val]!.id=true
      · simp [hh]
        by_cases hp:protect=some q
        · simp [hp]
        · have Hguard:∀ x:Fin g.rows.size,protect=some x→¬x.val=q.val := by
            intro x hx he
            have Hx:x=q:=Fin.ext he
            exact hp (Hx ▸ hx)
          simp [hp,Hguard]
          have hs:=step_exact Hg q d
          cases ht:(adaptGeometry g).step q d with
          | none=>
            simp [ht] at hs
            simp [ht,←hs,bind,Option.bind]
          | some z=>
            rcases z with ⟨r,hd⟩
            simp only [ht,Option.map_some,forgetPose] at hs
            simp [ht,←hs,bind,Option.bind]
            have hrest:=ih r hd
            cases Hrest:FullRules.pushPlanAux (adaptGeometry g) t protect fuel r hd with
            | none=>
              simp [Hrest] at hrest
              simp [Hrest,forgetPose,Option.map]
              rw [if_pos Hguard]
              change none = (Game.pushPlanAux g s (protect.map Fin.val) fuel r.val hd.val).bind _
              rw [←hrest];rfl
            | some xs=>
              simp only [Hrest,Option.map_some] at hrest
              simp [Hrest,Pure.pure,forgetPush,face,heading_eq H,forgetPose,Option.map]
              refine ⟨Hguard,?_⟩
              change some _ = (Game.pushPlanAux g s (protect.map Fin.val) fuel r.val hd.val).bind _
              rw [←hrest];rfl
      · simp [Bool.eq_false_iff.mpr hh]

theorem pushPlan_exact {g:Game.Geometry} (Hg:StepSafe g)
    {s:Game.State} {t:FullState.State g.rows.size} (H:Rel s t)
    (protect:Option (Fin g.rows.size)) (q:Fin g.rows.size) (d:Facing) :
    (FullRules.pushPlan (adaptGeometry g) t q d protect).map (List.map forgetPush)=
      Game.pushPlan g s q.val d.val (protect.map Fin.val) :=
  pushPlanAux_exact Hg H protect (g.rows.size+1) q d

theorem allowed_from_good {n:Nat} {s:Game.State} (H:goodState n s) (q:Fin n) (h:Facing) :
    allowedEntity ⟨s.cells[q.val]!.id,if s.cells[q.val]!.id=0 then 0 else h.val⟩ :=
  allowed_write (H.2.2.2 q.val q.isLt).1

theorem commitPush_exact {n:Nat} {s:Game.State} {t:FullState.State n} (H:Rel s t)
    (Hgood:goodState n s) (ps:List (FullRules.Push n)) :
    Rel (Game.commitPush s (ps.map forgetPush)) (FullRules.commitPush t ps) ∧
      goodState n (Game.commitPush s (ps.map forgetPush)) := by
  unfold Game.commitPush FullRules.commitPush
  rw [←List.map_reverse]
  generalize hr:ps.reverse=xs
  clear hr
  induction xs generalizing s t with
  | nil=>exact ⟨H,Hgood⟩
  | cons x xs ih=>
    rcases x with ⟨q,r,h⟩
    simp only [List.map_cons,List.foldl_cons,forgetPush]
    have ha:=allowed_from_good Hgood q h
    have Hw:=state_write H r s.cells[q.val]!.id h ha
    have Gw:=good_write Hgood r s.cells[q.val]!.id h ha
    have Hw':Rel (Game.write s r.val s.cells[q.val]!.id h.val)
      (writeId t r (idAt t q) h):=by rwa [RestrictedStateRel.id_eq H]
    exact ih (state_clear Hw' q) (good_clear Gw q)

end HyperbolicBugma.RestrictedPush

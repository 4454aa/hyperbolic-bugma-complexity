import DirectionalScanSound
namespace HyperbolicBugma.GuardedScan
open HyperbolicBugma.Game HyperbolicBugma.ScanFrame
open HyperbolicBugma.PushFrame (heading)
open HyperbolicBugma.WriteFrame HyperbolicBugma.DamageFrame

/-- An orientation-preserving local chart may have a different additive
heading offset at each cell, but the relative input direction is unchanged. -/
def DirectionMatchOff (D : Nat→Nat→Bool) (R : Nat→Prop)
    (f off : Nat→Nat) (g g' : Geometry) : Prop :=
  ∀ p d,R p→D p d=true→d<4→step g' (f p) (heading off p d)=
      (step g p d).map (fun (q,h)=>(f q,heading off q h))

theorem heading_lt4 (off : Nat→Nat) (p h : Nat) : heading off p h<4 := by unfold heading; omega

theorem heading_eq_iff (off : Nat→Nat) (p : Nat) {h k : Nat} (hh : h<4) (hk : k<4) :
    heading off p h=heading off p k ↔ h=k := by
  unfold heading
  omega

theorem related_id {R : Nat→Prop} {f off : Nat→Nat} {s t : State}
    (hm : related R f off s t) {p : Nat} (hp : R p) :
    t.cells[f p]!.id=s.cells[p]!.id := by simp [(hm.1 p hp).2.2,mapEntity]

theorem related_heading_nonempty {R : Nat→Prop} {f off : Nat→Nat} {s t : State}
    (hm : related R f off s t) {p : Nat} (hp : R p) (hn : s.cells[p]!.id≠0) :
    t.cells[f p]!.h=heading off p s.cells[p]!.h := by
  simp [(hm.1 p hp).2.2,mapEntity,hn]

theorem related_accepts {R : Nat→Prop} {f off : Nat→Nat} {s t : State}
    (hm : related R f off s t) {p h : Nat} (hp : R p)
    (hc : canonical s.cells[p]! = true) (hh : h<4) (color : Option Nat) :
    accepted t.cells[f p]! (heading off p h) color=accepted s.cells[p]! h color := by
  have hi:=related_id hm hp
  by_cases he : heart s.cells[p]!.id=true
  · have hn : s.cells[p]!.id≠0 := by intro h0; simp [heart,h0] at he
    have th:=related_heading_nonempty hm hp hn
    have hh0 : s.cells[p]!.h<4 := (of_decide_eq_true hc).1
    have hb : (heading off p s.cells[p]!.h != heading off p h)=(s.cells[p]!.h != h) := by
      by_cases ht : s.cells[p]!.h=h
      · simp [ht]
      · have ht' : heading off p s.cells[p]!.h≠heading off p h :=
          fun hq=>ht ((heading_eq_iff off p hh0 hh).mp hq)
        have h1 : (heading off p s.cells[p]!.h != heading off p h)=true := bne_iff_ne.mpr ht'
        have h2 : (s.cells[p]!.h != h)=true := bne_iff_ne.mpr ht
        rw [h1,h2]
    simp [accepted,hi,th,hb]
  · have hf : heart s.cells[p]!.id=false := by cases he' : heart s.cells[p]!.id <;> simp_all
    simp [accepted,hi,hf]

theorem directionScanAux_off {D : Nat→Nat→Bool} {R : Nat→Bool} {g g' : Geometry}
    {f off : Nat→Nat} {s t : State}
    (hm : related (fun q=>R q=true) f off s t)
    (hstep : DirectionMatchOff D (fun q=>R q=true) f off g g')
    {fuel fuel' p h : Nat} {color : Option Nat}
    (hr : directionScanCheck D R g s fuel p h color=true) (hle : fuel≤fuel') :
    scanAux t (rayAux g' fuel' (f p) (heading off p h)) color=
      relabelHearts f (heading off) (scanAux s (rayAux g fuel p h) color) := by
  induction fuel generalizing fuel' p h color with
  | zero=>simp [directionScanCheck] at hr
  | succ fuel ih =>
    cases fuel' with
    | zero=>omega
    | succ fuel' =>
      simp only [directionScanCheck,Bool.and_eq_true,decide_eq_true_eq] at hr
      have hg := hstep p h hr.1.1.1 hr.1.1.2 hr.1.2
      cases he : step g p h with
      | none=>simp [rayAux,he,hg,scanAux,relabelHearts]
      | some v=>
        rcases v with ⟨q,th⟩
        simp only [he,Bool.and_eq_true] at hr
        have hth:=step_heading_lt he
        have hacc:=related_accepts hm hr.2.1.1 hr.2.1.2 hth color
        have hid:=related_id hm hr.2.1.1
        have hcon : continues t.cells[f q]! = continues s.cells[q]! := by simp [continues,hid]
        rw [rayAux,rayAux,hg,he]
        change scanAux t ((f q,heading off q th)::rayAux g' fuel' (f q) (heading off q th)) color=
          relabelHearts f (heading off) (scanAux s ((q,th)::rayAux g fuel q th) color)
        rw [scanAux_unfold,scanAux_unfold,hacc,hcon,hid]
        by_cases ha : accepted s.cells[q]! th color=true
        · simp only [ha,if_true,relabelHearts,List.map_cons]
          by_cases hc : continues s.cells[q]! = true
          · simp only [hc,if_true]
            have hrec : directionScanCheck D R g s fuel q th (some (s.cells[q]!.id/10))=true := by
              simpa [ha,hc] using hr.2.2
            have hh:=ih hrec (show fuel≤fuel' by omega)
            congr 1
          · simp [hc]
        · simp [ha,relabelHearts]

theorem directionScan_off {D : Nat→Nat→Bool} {R : Nat→Bool} {g g' : Geometry} {f off : Nat→Nat}
    {s t : State} (hm : related (fun q=>R q=true) f off s t)
    (hstep : DirectionMatchOff D (fun q=>R q=true) f off g g')
    {p : Nat} (hr : directionTopScanCheck D R g s p=true) (hs : g.rows.size≤g'.rows.size) :
    scan g' t (f p)=relabelHearts f (heading off) (scan g s p) := by
  simp only [directionTopScanCheck,Bool.and_eq_true] at hr
  have hi:=related_id hm hr.1.1
  unfold scan
  dsimp only
  rw [hi]
  by_cases he : (s.cells[p]!.id==1 || enemy s.cells[p]!.id)=true
  · simp only [he,if_true]
    have hn : s.cells[p]!.id≠0 := by intro h; simp [h,enemy] at he
    rw [related_heading_nonempty hm hr.1.1 hn]
    exact directionScanAux_off hm hstep (by simpa [he] using hr.2) hs
  · simp [he,relabelHearts]

theorem damage_checkedOff {D : Nat→Nat→Bool} {R : Nat→Bool} {g g' : Geometry}
    {f off : Nat→Nat} {s t : State}
    (hm : related (fun q=>R q=true) f off s t)
    (hstep : DirectionMatchOff D (fun q=>R q=true) f off g g')
    (hf : ∀ x y,f x=f y→x=y)
    {p : Nat} (hr : directionTopScanCheck D R g s p=true) (hs : g.rows.size≤g'.rows.size)
    (hp : R s.player=true) :
    related (fun q=>R q=true) f off (damage g s p) (damage g' t (f p)) := by
  have hOld:=directionTopScan_old hr
  have hq : R p=true := by
    simp only [topScanCheck,Bool.and_eq_true] at hOld
    exact hOld.1.1
  exact damage_commutes hm (fun _ _ he=>hf _ _ he) hq hp
    (fun z hz=>(top_support hOld z hz).1) (directionScan_off hm hstep hr hs)

end HyperbolicBugma.GuardedScan

import GuardedScan
namespace HyperbolicBugma.GuardedScan
open HyperbolicBugma.Game HyperbolicBugma.ScanFrame
open HyperbolicBugma.WriteFrame HyperbolicBugma.DamageFrame
open HyperbolicBugma.PushFrame (heading)

/-- Compact-cut outer directions need not be protected when never consumed. -/
def DirectionMatch (D : Nat→Nat→Bool) (R : Nat→Prop) (f : Nat→Nat) (g g' : Geometry) : Prop :=
  ∀ p d,R p→D p d=true→d<4→step g' (f p) d=(step g p d).map (fun (q,h)=>(f q,h))
/-- Audits only consumed ray entries. The first failed step or failed
    acceptance/continuation ends the check; no ray suffix is read. -/
def directionScanCheck (D : Nat→Nat→Bool) (R : Nat→Bool) (g : Geometry) (s : State) :
    Nat→Nat→Nat→Option Nat→Bool
  | 0,_,_,_=>false
  | fuel+1,p,h,color=>
    R p && D p h && decide (h<4) &&
    match step g p h with
    | none=>true
    | some (q,th)=>
      R q && canonical s.cells[q]! &&
      if !accepted s.cells[q]! th color || !continues s.cells[q]! then true
      else directionScanCheck D R g s fuel q th (some (s.cells[q]!.id/10))

theorem directionScanAux_checked {D : Nat→Nat→Bool} {R : Nat→Bool} {g g' : Geometry} {f : Nat→Nat} {s t : State}
    (hm : related (fun q=>R q=true) f (fun _=>0) s t)
    (hstep : DirectionMatch D (fun q=>R q=true) f g g')
    {fuel fuel' p h : Nat} {color : Option Nat}
    (hr : directionScanCheck D R g s fuel p h color=true) (hle : fuel≤fuel') :
    scanAux t (rayAux g' fuel' (f p) h) color=
      flatRelabel f (scanAux s (rayAux g fuel p h) color) := by
  induction fuel generalizing fuel' p h color with
  | zero=>simp [directionScanCheck] at hr
  | succ fuel ih =>
    cases fuel' with
    | zero=>omega
    | succ fuel' =>
      simp only [directionScanCheck,Bool.and_eq_true,decide_eq_true_eq] at hr
      have hg := hstep p h hr.1.1.1 hr.1.1.2 hr.1.2
      cases he : step g p h with
      | none =>
        simp [rayAux,he,hg,scanAux,flatRelabel,relabelHearts]
      | some v =>
        rcases v with ⟨q,th⟩
        simp only [he,Option.map_some] at hr hg
        obtain ⟨⟨_,_⟩,hq⟩:=hr
        simp only [Bool.and_eq_true] at hq
        have ha:=same_entity hm hq.1.1 hq.1.2
        rw [rayAux,rayAux,hg,he]
        change scanAux t ((f q,th)::rayAux g' fuel' (f q) th) color = flatRelabel f (scanAux s ((q,th)::rayAux g fuel q th) color)
        rw [scanAux_unfold,scanAux_unfold,ha]
        unfold flatRelabel
        by_cases hacc : accepted s.cells[q]! th color=true
        · simp only [hacc,if_true,relabelHearts,List.map_cons]
          by_cases hcon : continues s.cells[q]! =true
          · simp only [hcon,if_true]
            have hrec : directionScanCheck D R g s fuel q th (some (s.cells[q]!.id/10))=true := by simpa [hacc,hcon] using hq.2
            have hh:=ih hrec (show fuel≤fuel' by omega)
            congr 1
          · have hf : continues s.cells[q]! =false := by cases h : continues s.cells[q]! <;> simp_all
            simp [hf]
        · have hf : accepted s.cells[q]! th color=false := by cases h : accepted s.cells[q]! th color <;> simp_all
          simp [hf,relabelHearts]

def directionTopScanCheck (D : Nat→Nat→Bool) (R : Nat→Bool) (g : Geometry) (s : State) (p : Nat) : Bool :=
  R p && canonical s.cells[p]! &&
  if s.cells[p]!.id==1 || enemy s.cells[p]!.id then directionScanCheck D R g s g.rows.size p s.cells[p]!.h none else true

theorem directionScan_checked {D : Nat→Nat→Bool} {R : Nat→Bool} {g g' : Geometry} {f : Nat→Nat} {s t : State}
    (hm : related (fun q=>R q=true) f (fun _=>0) s t)
    (hstep : DirectionMatch D (fun q=>R q=true) f g g')
    {p : Nat} (hr : directionTopScanCheck D R g s p=true) (hs : g.rows.size≤g'.rows.size) :
    scan g' t (f p)=flatRelabel f (scan g s p) := by
  simp only [directionTopScanCheck,Bool.and_eq_true] at hr
  have hh:=same_entity hm hr.1.1 hr.1.2
  unfold scan
  rw [hh]
  dsimp only
  split
  · rename_i he
    apply directionScanAux_checked hm hstep _ hs
    simpa [he] using hr.2
  · rfl


end HyperbolicBugma.GuardedScan

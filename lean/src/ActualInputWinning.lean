import ActualInputBridge
import RestrictedPathBridge
namespace HyperbolicBugma.SweepExtension
open HyperbolicBugma.Game HyperbolicBugma.RealFirstCompose HyperbolicBugma.FullState
open HyperbolicBugma.Segments
set_option maxHeartbeats 2000000

theorem lift_raw {g h : Geometry} (E : Extends g h) {s t:State} {n:Nat}
    (P:HyperbolicBugma.Segments.Path (RawAction g) s t n) : HyperbolicBugma.Segments.Path (RawAction h) s t n := by
  induction P with
  | nil=>exact .nil _
  | cons ha _ ih=>
    obtain ⟨d,hd,H⟩:=ha
    exact .cons ⟨d,hd,transition_ok E _ _ _ H⟩ ih

theorem reflect_raw {g h : Geometry} (E : Extends g h) {s t:State} {n:Nat}
    (P:HyperbolicBugma.Segments.Path (RawAction h) s t n)
    (Hsafe:∀ x k,HyperbolicBugma.Segments.Path (RawAction g) s x k→∀ d:Facing,∃ ans,transition g x d.val=.ok ans) :
    HyperbolicBugma.Segments.Path (RawAction g) s t n := by
  induction P with
  | nil => exact .nil _
  | cons ha P ih =>
    obtain ⟨d,hd,H⟩:=ha
    obtain ⟨ans,hs⟩:=Hsafe _ 0 (.nil _) ⟨d,hd⟩
    have he:=transition_ok E _ _ _ hs
    rw [H] at he
    have he':ans=some _:=(Except.ok.inj he).symm
    subst ans
    have ha':RawAction g _ _:=⟨d,hd,hs⟩
    exact .cons ha' (ih (fun x k hp d=>Hsafe x (k+1) (.cons ha' hp) d))

theorem extended_safe {g h:Geometry} (E:Extends g h) {s:State}
    (Hsafe:∀ x k,HyperbolicBugma.Segments.Path (RawAction g) s x k→∀ d:Facing,∃ ans,transition g x d.val=.ok ans) :
    ∀ x k,HyperbolicBugma.Segments.Path (RawAction h) s x k→∀ d:Facing,∃ ans,transition h x d.val=.ok ans := by
  intro x k P d
  obtain ⟨ans,hs⟩:=Hsafe x k (reflect_raw E P Hsafe) d
  exact ⟨ans,transition_ok E _ _ _ hs⟩

end HyperbolicBugma.SweepExtension

namespace HyperbolicBugma.ActualInputStep
open HyperbolicBugma.Physical HyperbolicBugma.RoomTransport HyperbolicBugma.RoomSweep
open HyperbolicBugma.LocalGeometry HyperbolicBugma.GlobalGeometry HyperbolicBugma.FullAtlasGeometry
open HyperbolicBugma.Game HyperbolicBugma.FullState HyperbolicBugma.FullGeometry
open HyperbolicBugma.FullBridge HyperbolicBugma.RestrictedStateRel HyperbolicBugma.RestrictedEncoding
open HyperbolicBugma.RestrictedScanBridge HyperbolicBugma.RestrictedPathBridge
open HyperbolicBugma.RealFirstCompose HyperbolicBugma.SweepExtension HyperbolicBugma.Segments
set_option maxHeartbeats 2000000

/-- No-error legacy reachability is equivalent to reachability under the actual
complete typed geometry, including all sweep depths.  Short audited sweeps
suffice because a successful legacy computation consumes no missing table. -/
theorem actual_input_win_iff (fs : Array Frame) (hn : (fs.toList.map Frame.c0).Nodup)
    (hg : ∀ p<fs.size,gramValid fs[p]! =true)
    (ho : ∀ p<fs.size,GramInverse.det fs[p]! =Phi.one)
    {s:Game.State} {t:FullState.State (fullG fs).rows.size}
    (H:Rel s t) (Hgood:goodState (fullG fs).rows.size s)
    (Hsafe:∀ x k,HyperbolicBugma.Segments.Path (RawAction (fullG fs)) s x k→∀ d:Facing,
      ∃ ans,Game.transition (fullG fs) x d.val=.ok ans) :
    (∃ u n,HyperbolicBugma.Segments.Path (RawAction (fullG fs)) s u n∧u.status=1)↔
    (∃ v n,HyperbolicBugma.Segments.Path (FullAction (build (framesVector fs) (fun _=>none))) t v n∧v.terminal=1) := by
  let E:=extended_sweep_extension fs hn hg
  have hstep:StepSafe (extended fs):=full_step_safe fs
  have HE:=win_iff hstep (extended_sweep_safe fs) H Hgood (extended_safe E Hsafe)
  rw [extended_adapt fs hn hg ho] at HE
  constructor
  · rintro ⟨u,n,P,hu⟩
    exact HE.mp ⟨u,n,lift_raw E P,hu⟩
  · intro hv
    obtain ⟨u,n,P,hu⟩:=HE.mpr hv
    exact ⟨u,n,reflect_raw E P Hsafe,hu⟩

#print axioms actual_input_win_iff
end HyperbolicBugma.ActualInputStep

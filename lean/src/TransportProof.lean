import TransportAudit
import Init.Data.Range.Lemmas
namespace HyperbolicBugma.GlobalTransport
open HyperbolicBugma.FastDistances
abbrev AuditResult := Option (List Trip×Array (Option Nat))
abbrev AuditAcc := MProd (Option AuditResult) (MProd (Array (Option Nat)) (List Trip))

def auditEntry (T : Network) (root : Nat) (r : AuditAcc) : ForInStep AuditAcc :=
  match rootAudit T root (table T root) r.snd.fst with
  | none => .done ⟨some none,r.snd⟩
  | some own => .yield ⟨none,own,result T root (table T root)++r.snd.snd⟩

def auditLoop (T : Network) : List Nat→AuditAcc→AuditAcc
  | [],r=>r
  | k::ks,r=>match auditEntry T k r with
    | .done r' => r'
    | .yield r' => auditLoop T ks r'

theorem auditLoop_eq (T : Network) (ks : List Nat) (r : AuditAcc) :
    forIn (m:=Id) ks r (auditEntry T)=auditLoop T ks r := by
  induction ks generalizing r with
  | nil => rfl
  | cons k ks ih =>
    rw [List.forIn_cons,auditLoop]
    cases h : auditEntry T k r with
    | done a => rfl
    | yield a => exact ih a

def auditInit (T : Network) : AuditAcc := ⟨none,Array.replicate (special T) none,[]⟩
def auditOut (r : AuditAcc) : AuditResult := r.fst.getD (some (r.snd.snd,r.snd.fst))

def auditAllRecursive (T : Network) : AuditResult :=
  auditOut (auditLoop T (List.range' 0 64) (auditInit T))

theorem rootAudit_check {T : Network} {root : Nat} {ls : Table} {owner own : Array (Option Nat)}
    (h : rootAudit T root ls owner = some own) : check ls (special T) (next T root)=true := by
  cases he : check ls (special T) (next T root) with
  | true => rfl
  | false => simp [rootAudit,he,Id.run,bind,Pure.pure] at h

theorem auditLoop_checks {T : Network} {ks : List Nat} {r : AuditAcc}
    {rs : List Trip} {own : Array (Option Nat)} (h : auditOut (auditLoop T ks r)=some (rs,own)) :
    ∀ k∈ks, check (table T k) (special T) (next T k)=true := by
  induction ks generalizing r with
  | nil => simp
  | cons a ks ih =>
    cases ha : rootAudit T a (table T a) r.snd.fst with
    | none => simp [auditLoop,auditEntry,ha,auditOut] at h
    | some b =>
      have ht : auditOut (auditLoop T ks ⟨none,b,result T a (table T a)++r.snd.snd⟩)=some (rs,own) := by
        simpa [auditLoop,auditEntry,ha] using h
      intro k hk
      rcases List.mem_cons.mp hk with rfl|hk
      · exact rootAudit_check ha
      · exact ih ht k hk

theorem auditAll_checks {T : Network} {rs : List Trip} {own : Array (Option Nat)}
    (h : auditAllRecursive T=some (rs,own)) {root : Nat} (hr : root<64) :
    check (table T root) (special T) (next T root)=true := by
  unfold auditAllRecursive at h
  exact auditLoop_checks h root (by simp; omega)

theorem transport_exact_of_audit {T : Network} {rs : List Trip} {own : Array (Option Nat)}
    (h : auditAllRecursive T=some (rs,own)) {root u : Nat} (hr : root<64) {a : Label}
    (ha : lookup (table T root) u=some a) :
    Walk (next T root) (special T) u a.cost ∧
      ∀ n,Walk (next T root) (special T) u n→a.cost≤n :=
  exact_distance (auditAll_checks h hr) ha

theorem transport_unreachable_of_audit {T : Network} {rs : List Trip} {own : Array (Option Nat)}
    (h : auditAllRecursive T=some (rs,own)) {root u : Nat} (hr : root<64)
    (ha : lookup (table T root) u=none) : ∀ n,¬Walk (next T root) (special T) u n :=
  unreachable (auditAll_checks h hr) ha

end HyperbolicBugma.GlobalTransport

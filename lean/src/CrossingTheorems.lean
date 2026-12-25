import InputSemantics
import CrossingTransport

namespace HyperbolicBugma.CrossingTheorems
open HyperbolicBugma.Game
open HyperbolicBugma.FirstReturn

/-- General first-cut graph, reusing the narrow-lock edge enumerator. -/
def next (g : Geometry) (root : State) (rev : Bool) (cut : State → Bool) (v : Vertex) :
    Except String (List Vertex) :=
  if v.any cut then .ok [] else collect g root rev v [0,1,2,3] []

inductive Run (g : Geometry) (root : State) (rev : Bool) (cut : State → Bool) : Vertex → Nat → Prop where
  | nil : Run g root rev cut none 0
  | snoc {v : Vertex} {n d : Nat} {t : State} :
    Run g root rev cut v n → (v.any cut)=false → d<4 →
      (v.isNone && d == (if rev then 0 else 2))=false →
      transition g (v.getD root) d = .ok (some t) → t.status=0 →
      Run g root rev cut (some t) (n+1)

theorem edge_iff {g : Geometry} {root : State} {rev : Bool} {cut : State → Bool}
    {v : Vertex} {vs : List Vertex} (h : next g root rev cut v = .ok vs) (w : Vertex) :
    w ∈ vs ↔ (v.any cut)=false ∧ ∃ d t, d<4 ∧ w=some t ∧
      (v.isNone && d == (if rev then 0 else 2))=false ∧
      transition g (v.getD root) d = .ok (some t) ∧ t.status=0 := by
  unfold next at h
  by_cases hv : v.any cut=true
  · simp [hv] at h
    subst vs
    simp [hv]
  · have hv' : v.any cut=false := by cases hh : v.any cut <;> simp_all
    simp [hv'] at h
    rw [collect_members h]
    simp only [List.not_mem_nil,false_or,hv',true_and]
    constructor
    · rintro ⟨d,hd,xs,hx,hw⟩
      obtain ⟨t,he,hsk,ht,hst⟩ := (action_member hx w).mp hw
      have hd' : d<4 := by simp at hd; omega
      exact ⟨d,t,hd',he,hsk,ht,hst⟩
    · rintro ⟨d,t,hd,he,hsk,ht,hst⟩
      have hd' : d ∈ ([0,1,2,3] : List Nat) := by simp; omega
      obtain ⟨xs,hx⟩ := collect_success h hd'
      exact ⟨d,hd',xs,hx,(action_member hx w).mpr ⟨t,he,hsk,ht,hst⟩⟩

theorem run_to_walk {g : Geometry} {root : State} {rev : Bool} {cut : State → Bool}
    {ls : List Label} (hc : closed (next g root rev cut) ls = true)
    (hr : FirstReturn.checkRoot ls = true) {v : Vertex} {n : Nat}
    (run : Run g root rev cut v n) : Walk (next g root rev cut) none v n := by
  induction run with
  | nil => exact Walk.nil _
  | snoc _ ht hd hs he h0 ih =>
    obtain ⟨vs,hv⟩ := reachable_next_ok hc hr ih
    have hm := (edge_iff hv _).mpr ⟨ht,_,_,hd,rfl,hs,he,h0⟩
    exact walk_append ih (Walk.cons hv hm (Walk.nil _))

theorem walk_to_run_aux {g : Geometry} {root : State} {rev : Bool} {cut : State → Bool}
    {u v : Vertex} {n : Nat} (w : Walk (next g root rev cut) u v n)
    {m : Nat} (r : Run g root rev cut u m) :
    Run g root rev cut v (m+n) := by
  induction w generalizing m with
  | nil => simpa using r
  | cons he hm _ ih =>
    obtain ⟨ht,d,t,hd,hv,hs,htr,h0⟩ := (edge_iff he _).mp hm
    have st := Run.snoc r ht hd hs htr h0
    rw [← hv] at st
    simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ih st

theorem walk_to_run {g : Geometry} {root : State} {rev : Bool} {cut : State → Bool}
    {v : Vertex} {n : Nat} (w : Walk (next g root rev cut) none v n) :
    Run g root rev cut v n := by simpa using walk_to_run_aux w (Run.nil (g:=g) (root:=root) (rev:=rev) (cut:=cut))

open HyperbolicBugma.CrossingTransport
open HyperbolicBugma.Physical HyperbolicBugma.LocalGeometry

def exitIndex (s : State) : Option Nat := normalCutPoses.findIdx? (fun (p,_) => p==s.player)
def isCut (s : State) : Bool := (exitIndex s).isSome

def initial (i : Nat) (rev : Bool) : Option State :=
  let (p,h) := normalCutPoses[i]!
  mkState crossingGeometry p ((h+if rev then 2 else 0)%4)

def labelOK (i : Nat) (rev : Bool) (a : Label) : Bool :=
  match a.vertex with
  | none => true
  | some s =>
    let h := s.cells[s.player]!.h
    checkLive crossingGeometry s s.player h &&
    !(tails.any (fun fs => fs.drop 17 |>.any (fun f => f.c0==crossingGeometry.rows[s.player]!.center))) &&
    match exitIndex s with
      | none => true
      | some j =>
        (h+4-normalCutPoses[j]!.2)%2 == 0 &&
        (j==i || (!rev && j==(i+2)%4))

def witnessOK (i : Nat) (a : Label) : Bool :=
  match a.vertex with
  | none => false
  | some s => exitIndex s == some ((i+2)%4) &&
    s.cells[s.player]!.h == normalCutPoses[(i+2)%4]!.2

def verify (i : Nat) (rev : Bool) : Bool :=
  match initial i rev with
  | none => false
  | some root =>
    let out := next crossingGeometry root rev isCut
    match generate out with
    | .error _ => false
    | .ok ls =>
      FirstReturn.checkRoot ls && closed out ls && parents out ls &&
      ls.all (labelOK i rev) && (rev || ls.any (witnessOK i))

-- All eight roots and all true first returns, including returning to the
-- distinguished original root, receive independent potential certificates.
def verifiedAll : Bool := (List.range 4).all (fun i => verify i false && verify i true)

theorem verified_crossing : verifiedAll = true := by native_decide

theorem verify_i {i : Nat} (hi : i<4) (rev : Bool) : verify i rev = true := by
  have h := List.all_eq_true.mp verified_crossing i (List.mem_range.mpr hi)
  cases rev <;> simp_all

theorem verified_cert {i : Nat} (hi : i<4) {rev : Bool} {root : State}
    (hinit : initial i rev = some root) :
    ∃ ls, FirstReturn.checkRoot ls=true ∧ closed (next crossingGeometry root rev isCut) ls=true ∧
      parents (next crossingGeometry root rev isCut) ls=true ∧ ls.all (labelOK i rev)=true ∧
      (rev=false → ls.any (witnessOK i)=true) := by
  have h := verify_i hi rev
  unfold verify at h
  rw [hinit] at h
  cases he : generate (next crossingGeometry root rev isCut) with
  | error e => simp [he] at h
  | ok ls =>
    simp only [he,Bool.and_eq_true,Bool.or_eq_true] at h
    refine ⟨ls,h.1.1.1.1,h.1.1.1.2,h.1.1.2,h.1.2,?_⟩
    intro hr
    rcases h.2 with htrue|hw
    · simp [hr] at htrue
    · exact hw

theorem crossing_return {i : Nat} (hi : i<4) {rev : Bool} {root s : State}
    (hinit : initial i rev = some root) {n j : Nat}
    (r : Run crossingGeometry root rev isCut (some s) n) (hj : exitIndex s=some j) :
    checkLive crossingGeometry s s.player s.cells[s.player]!.h=true ∧
    (s.cells[s.player]!.h+4-normalCutPoses[j]!.2)%2=0 ∧
    (j=i ∨ (rev=false ∧ j=(i+2)%4)) := by
  obtain ⟨ls,hr,hc,_,hl,_⟩ := verified_cert hi hinit
  have hroot : lookup ls none=some ⟨none,0,none⟩ := of_decide_eq_true hr
  obtain ⟨a,ha,_⟩ := walk_bound hc (run_to_walk hc hr r) hroot
  obtain ⟨hm,hv⟩ := lookup_mem ha
  have h := List.all_eq_true.mp hl a hm
  simp [labelOK,hv,hj] at h
  exact ⟨h.1.1,by simpa using h.2.1,h.2.2⟩

theorem crossing_witness {i : Nat} (hi : i<4) {root : State}
    (hinit : initial i false=some root) :
    ∃ s n, exitIndex s=some ((i+2)%4) ∧
      s.cells[s.player]!.h=normalCutPoses[(i+2)%4]!.2 ∧
      Run crossingGeometry root false isCut (some s) n := by
  obtain ⟨ls,_,_,hp,_,hw⟩ := verified_cert hi hinit
  obtain ⟨a,ha,hw'⟩ := List.any_eq_true.mp (hw rfl)
  cases hv : a.vertex with
  | none => simp [witnessOK,hv] at hw'
  | some s =>
    simp [witnessOK,hv] at hw'
    have w := parent_witness hp ha
    rw [hv] at w
    exact ⟨s,a.cost,hw'.1,by simpa using hw'.2,walk_to_run w⟩



theorem crossing_initial_exists {i : Nat} (hi : i<4) (rev : Bool) :
    ∃ root, initial i rev=some root := by
  have h := verify_i hi rev
  cases he : initial i rev with
  | none => simp [verify,he] at h
  | some root => exact ⟨root,rfl⟩

theorem crossing_confined {i : Nat} (hi : i<4) {rev : Bool} {root s : State}
    (hinit : initial i rev=some root) {n : Nat}
    (r : Run crossingGeometry root rev isCut (some s) n) :
    checkLive crossingGeometry s s.player s.cells[s.player]!.h=true ∧
    (tails.any fun fs => fs.drop 17 |>.any
      (fun f => f.c0==crossingGeometry.rows[s.player]!.center))=false := by
  obtain ⟨ls,hr,hc,_,hl,_⟩ := verified_cert hi hinit
  have hroot : lookup ls none=some ⟨none,0,none⟩ := of_decide_eq_true hr
  obtain ⟨a,ha,_⟩ := walk_bound hc (run_to_walk hc hr r) hroot
  obtain ⟨hm,hv⟩ := lookup_mem ha
  have h := List.all_eq_true.mp hl a hm
  simp only [labelOK,hv,Bool.and_eq_true,Bool.not_eq_true] at h
  exact ⟨h.1.1,by simpa using h.1.2⟩

end HyperbolicBugma.CrossingTheorems

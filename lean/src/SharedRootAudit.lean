import CompactCombinedDefs
namespace HyperbolicBugma.ReadAudit
open HyperbolicBugma.Game HyperbolicBugma.FirstReturn HyperbolicBugma.CrossingTheorems
open HyperbolicBugma.FastAudit

abbrev RootCase := State×Bool
def emptyRoot : State := ⟨#[],0,0⟩

/-- Subsequent vertices have a state of their own. Root-specific entry
exclusions apply only at the distinguished none vertex. -/
theorem action_some_indep (g : Geometry) (root other s : State) (rev rev' : Bool) (d : Nat) :
    FirstReturn.action g root rev (some s) d=FirstReturn.action g other rev' (some s) d := rfl

theorem collect_some_indep (g : Geometry) (root other s : State) (rev rev' : Bool)
    (ds : List Nat) (acc : List Vertex) :
    collect g root rev (some s) ds acc=collect g other rev' (some s) ds acc := by
  induction ds generalizing acc with
  | nil=>rfl
  | cons d ds ih=>
    rw [collect,collect,action_some_indep g root other s rev rev' d]
    congr 1
    funext x
    exact ih (x++acc)

theorem next_some_indep (g : Geometry) (root other s : State) (rev rev' : Bool) (cut : State→Bool) :
    CrossingTheorems.next g root rev cut (some s)=CrossingTheorems.next g other rev' cut (some s) := by
  unfold CrossingTheorems.next
  rw [collect_some_indep g root other s rev rev']

theorem combined_some_indep (D : Nat→Nat→Bool) (Q : Nat→Nat→Nat→Nat→Bool) (R : Nat→Bool)
    (g : Geometry) (root other s : State) (rev rev' : Bool) (cut : State→Bool) :
    combinedVertex D Q R g root rev cut (some s)=combinedVertex D Q R g other rev' cut (some s) := rfl

/-- Discover one shared graph. This algorithm is only a candidate
generator; a separate native check verifies all root and internal edges. -/
def generateShared (g : Geometry) (cut : State→Bool) (roots : List RootCase) : Except String (Array Vertex) := do
  let mut seen : Std.HashSet Vertex := {}
  let mut queue : Array Vertex := #[]
  for (root,rev) in roots do
    let ns ← CrossingTheorems.next g root rev cut none
    for u in ns do
      if !seen.contains u then
        seen:=seen.insert u
        queue:=queue.push u
  let mut processed:=0
  for i in [:100000] do
    if i≥queue.size then break
    let v:=queue[i]!
    let ns ← CrossingTheorems.next g emptyRoot false cut v
    for u in ns do
      if !seen.contains u then
        seen:=seen.insert u
        queue:=queue.push u
    processed:=processed+1
  if processed != queue.size then throw "shared queue exhausted"
  return queue

def sharedRootOK (D : Nat→Nat→Bool) (Q : Nat→Nat→Nat→Nat→Bool) (R : Nat→Bool)
    (g : Geometry) (cut : State→Bool) (ix : Std.HashSet Vertex) (r : RootCase) : Bool :=
  combinedVertex D Q R g r.1 r.2 cut none &&
  match CrossingTheorems.next g r.1 r.2 cut none with
  | .error _=>false
  | .ok vs=>vs.all (fun v=>ix.contains v)

def sharedBodyOK (D : Nat→Nat→Bool) (Q : Nat→Nat→Nat→Nat→Bool) (R : Nat→Bool)
    (g : Geometry) (cut : State→Bool) (ix : Std.HashSet Vertex) (v : Vertex) : Bool :=
  v.isSome && combinedVertex D Q R g emptyRoot false cut v &&
  match CrossingTheorems.next g emptyRoot false cut v with
  | .error _=>false
  | .ok vs=>vs.all (fun w=>ix.contains w)

def sharedCheck (D : Nat→Nat→Bool) (Q : Nat→Nat→Nat→Nat→Bool) (R : Nat→Bool)
    (g : Geometry) (cut : State→Bool) (roots : List RootCase) (xs : Array Vertex) : Bool :=
  let ix:=vertexSet xs
  roots.all (sharedRootOK D Q R g cut ix) && xs.toList.all (sharedBodyOK D Q R g cut ix)

def sharedAudit (D : Nat→Nat→Bool) (Q : Nat→Nat→Nat→Nat→Bool) (R : Nat→Bool)
    (g : Geometry) (cut : State→Bool) (roots : List RootCase) : Bool :=
  match generateShared g cut roots with
  | .error _=>false
  | .ok xs=>sharedCheck D Q R g cut roots xs

def CertifiedActions (D : Nat→Nat→Bool) (Q : Nat→Nat→Nat→Nat→Bool) (R : Nat→Bool)
    (g : Geometry) (root : State) (rev : Bool) (cut : State→Bool) : Prop :=
  ∀ {v n d},Run g root rev cut v n→v.any cut=false→d<4→
    (v.isNone && d==(if rev then 0 else 2))=false→
    actionReadsD D Q R g (v.getD root) d=true ∧
    axialActionCheck g (v.getD root) d=true ∧
    actionNoEnemyB R g (v.getD root) d=true

theorem combinedVertex_action {D : Nat→Nat→Bool} {Q : Nat→Nat→Nat→Nat→Bool} {R : Nat→Bool}
    {g : Geometry} {root : State} {rev : Bool} {cut : State→Bool} {v : Vertex} {d : Nat}
    (h : combinedVertex D Q R g root rev cut v=true)
    (hc : v.any cut=false) (hd : d<4)
    (hskip : (v.isNone && d==(if rev then 0 else 2))=false) :
    actionReadsD D Q R g (v.getD root) d=true ∧
    axialActionCheck g (v.getD root) d=true ∧
    actionNoEnemyB R g (v.getD root) d=true := by
  simp only [combinedVertex,Bool.and_eq_true] at h
  have h1:=h.1.1
  have h2:=h.1.2
  have h3:=h.2
  simp only [vertexReadsD,axialVertexCheck,noEnemyVertex,hc,Bool.false_eq_true,if_false] at h1 h2 h3
  exact ⟨by simpa [hskip] using List.all_eq_true.mp h1 d (List.mem_range.mpr hd),
    by simpa [hskip] using List.all_eq_true.mp h2 d (List.mem_range.mpr hd),
    by simpa [hskip] using List.all_eq_true.mp h3 d (List.mem_range.mpr hd)⟩

theorem shared_reachable {D : Nat→Nat→Bool} {Q : Nat→Nat→Nat→Nat→Bool} {R : Nat→Bool}
    {g : Geometry} {root : State} {rev : Bool} {cut : State→Bool}
    {roots : List RootCase} {xs : Array Vertex}
    (ha : sharedCheck D Q R g cut roots xs=true) (hr : (root,rev)∈roots)
    {v : Vertex} {n : Nat} (run : Run g root rev cut v n) :
    v=none ∨ v∈xs.toList := by
  simp only [sharedCheck,Bool.and_eq_true] at ha
  induction run with
  | nil=>exact Or.inl rfl
  | @snoc v n d t rr hc hd hskip he hs ih=>
    apply Or.inr
    rcases ih with hv|hv
    · subst v
      have hh:=List.all_eq_true.mp ha.1 (root,rev) hr
      simp only [sharedRootOK,Bool.and_eq_true] at hh
      cases hn : CrossingTheorems.next g root rev cut none with
      | error e=>simp [hn] at hh
      | ok vs=>
        have hm := (edge_iff hn (some t)).mpr ⟨hc,d,t,hd,rfl,hskip,he,hs⟩
        have hx:=List.all_eq_true.mp (by simpa [hn] using hh.2) (some t) hm
        exact (vertexSet_contains xs (some t)).mp hx
    · cases v with
      | none=>
        have hh:=List.all_eq_true.mp ha.2 none hv
        simp [sharedBodyOK] at hh
      | some s=>
        have hh:=List.all_eq_true.mp ha.2 (some s) hv
        simp only [sharedBodyOK,Bool.and_eq_true] at hh
        cases hn : CrossingTheorems.next g emptyRoot false cut (some s) with
        | error e=>simp [hn] at hh
        | ok vs=>
          have hn' : CrossingTheorems.next g root rev cut (some s)=.ok vs :=
            (next_some_indep g root emptyRoot s rev false cut).trans hn
          have hm := (edge_iff hn' (some t)).mpr ⟨hc,d,t,hd,rfl,hskip,he,hs⟩
          have hx:=List.all_eq_true.mp (by simpa [hn] using hh.2) (some t) hm
          exact (vertexSet_contains xs (some t)).mp hx

theorem shared_certified {D : Nat→Nat→Bool} {Q : Nat→Nat→Nat→Nat→Bool} {R : Nat→Bool}
    {g : Geometry} {root : State} {rev : Bool} {cut : State→Bool} {roots : List RootCase}
    (ha : sharedAudit D Q R g cut roots=true) (hr : (root,rev)∈roots) :
    CertifiedActions D Q R g root rev cut := by
  intro v n d run hc hd hskip
  unfold sharedAudit at ha
  cases hs : generateShared g cut roots with
  | error e=>simp [hs] at ha
  | ok xs=>
    have hh:=shared_reachable (by simpa [hs] using ha) hr run
    have hcheck : sharedCheck D Q R g cut roots xs=true := by simpa [hs] using ha
    simp only [sharedCheck,Bool.and_eq_true] at hcheck
    rcases hh with hv|hv
    · subst v
      have hroot:=List.all_eq_true.mp hcheck.1 (root,rev) hr
      simp only [sharedRootOK,Bool.and_eq_true] at hroot
      exact combinedVertex_action hroot.1 hc hd hskip
    · cases v with
      | none=>
        have hh:=List.all_eq_true.mp hcheck.2 none hv
        simp [sharedBodyOK] at hh
      | some s=>
        have hb:=List.all_eq_true.mp hcheck.2 (some s) hv
        simp only [sharedBodyOK,Bool.and_eq_true] at hb
        exact combinedVertex_action ((combined_some_indep D Q R g root emptyRoot s rev false cut).trans hb.1.2) hc hd hskip

theorem combined_certified {D : Nat→Nat→Bool} {Q : Nat→Nat→Nat→Nat→Bool} {R : Nat→Bool}
    {g : Geometry} {root : State} {rev : Bool} {cut : State→Bool}
    (h : combinedAudit D Q R g root rev cut=true) :
    CertifiedActions D Q R g root rev cut := fun hr hc hd hs=>combined_action h hr hc hd hs
end HyperbolicBugma.ReadAudit

import CachedQuickWire
namespace HyperbolicBugma.GlobalTransport
open HyperbolicBugma.Physical HyperbolicBugma.LocalGeometry HyperbolicBugma.GlobalGeometry
open HyperbolicBugma.Periodic HyperbolicBugma.RoomTransport HyperbolicBugma.RoomSweep
open HyperbolicBugma.GlobalTransport.Thin HyperbolicBugma.MemoLookup
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

/-- Every query is the same as the original one; transform each of the
sixteen direction templates only once per queried row and heading. -/
def quickQueryPoints (A : Atlas) (u : Nat) : List Vec :=
  let p:=u/4
  let h:=u%4
  let r:=A.rows[p]!
  [r.center]++r.adjacent++(r.links.flatMap fun q=>match q with
    | none=>[]
    | some i=>A.rows[i]!.adjacent)++
    ([1,3].flatMap fun d=>(contactTemplates[4*((h+d)%4)+h]!).map (shift (frameOf r)))

theorem quickQueryPoints_eq (A : Atlas) (u : Nat) : quickQueryPoints A u=queries A u := by
  unfold quickQueryPoints queries
  dsimp only
  congr 2
  funext d
  rw [template_at (by omega) (by omega),List.map_map]
  rfl

def quickQueryEval (A : Atlas) (k : Nat×Nat) : Bool :=
  (quickQueryPoints A k.2).all (wordAllowed k.1)

theorem quickQueryEval_eq (A : Atlas) : quickQueryEval A=queryEval A := by
  funext k
  unfold quickQueryEval queryEval
  rw [quickQueryPoints_eq]

def fastQueryStep (A : Atlas) (m : QueryMemo) (gi u d : Nat) : Option Nat×QueryMemo :=
  let (ok,m'):=MemoLookup.get (quickQueryEval A) m (gi,u)
  let b := decide (u<4*A.rows.size ∧ d<4) && ok &&
    (quickWordPoints A u d).all (fun x=>wordAllowed gi x && !parkedCells.contains x && x != goalCells[0]! && x != goalCells[1]!)
  (if b then quickFastStep A (u/4) (u%4) d else none,m')

theorem fastQueryStep_eq (A : Atlas) (m : QueryMemo) (gi u d : Nat) :
    fastQueryStep A m gi u d=cachedQuickStep A m gi u d := by
  unfold fastQueryStep cachedQuickStep
  rw [quickQueryEval_eq]

def fastQueryRun (A : Atlas) (gi : Nat) : Nat→List Nat→QueryMemo→Option Nat×QueryMemo
  | u,[],m=>(some u,m)
  | u,d::ds,m=>
    let (v,m'):=fastQueryStep A m gi u d
    match v with
    | none=>(none,m')
    | some q=>fastQueryRun A gi q ds m'

theorem fastQueryRun_eq (A : Atlas) (gi u : Nat) (ds : List Nat) (m : QueryMemo) :
    fastQueryRun A gi u ds m=cachedQuickRun A gi u ds m := by
  induction ds generalizing u m with
  | nil=>rfl
  | cons d ds ih=>
    simp only [fastQueryRun,cachedQuickRun,fastQueryStep_eq]
    cases hs:cachedQuickStep A m gi u d with
    | mk v m'=>
      cases v <;> simp [hs,ih]

def fastQueryWord (A : Atlas) (P : Array Nat) (c : SafeWireWord) (m : QueryMemo) : Bool×QueryMemo :=
  match ownerGroup c.src with
  | none=>(false,m)
  | some gi=>let (v,m'):=fastQueryRun A gi P[c.src]! c.dirs m; (v==some P[c.dst]!,m')

theorem fastQueryWord_eq (A : Atlas) (P : Array Nat) (c : SafeWireWord) (m : QueryMemo) :
    fastQueryWord A P c m=cachedQuickWord A P c m := by
  unfold fastQueryWord cachedQuickWord
  cases h:ownerGroup c.src <;> simp [h,fastQueryRun_eq]

def fastQueryWords (A : Atlas) (P : Array Nat) : List SafeWireWord→QueryMemo→Bool
  | [],_=>true
  | c::cs,m=>let (ok,m'):=fastQueryWord A P c m; ok && fastQueryWords A P cs m'

theorem fastQueryWords_eq (A : Atlas) (P : Array Nat) (cs : List SafeWireWord) (m : QueryMemo) :
    fastQueryWords A P cs m=cachedQuickWords A P cs m := by
  induction cs generalizing m with
  | nil=>rfl
  | cons c cs ih=>
    simp only [fastQueryWords,cachedQuickWords,fastQueryWord_eq]
    cases h:cachedQuickWord A P c m with
    | mk ok m'=>simp [h,ih]

def fastQueryWireChecked : Bool :=
  let A:=directPeriodicAtlas 4
  match directPorts A with
  | none=>false
  | some P=>fastQueryWords A P safeWireWords ∅

theorem fastQueryWire_eq : fastQueryWireChecked=directWireCertificateChecked := by
  rw [←cached_quick_wire_eq]
  unfold cachedQuickWireChecked fastQueryWireChecked
  dsimp only
  cases h:directPorts (directPeriodicAtlas 4) <;> simp [h,fastQueryWords_eq]

end HyperbolicBugma.GlobalTransport

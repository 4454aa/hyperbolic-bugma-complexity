import CarrierRest
import RegionalSnapshot

namespace HyperbolicBugma.StockBoardCore
open HyperbolicBugma.Game HyperbolicBugma.HaloTransport HyperbolicBugma.CarrierActions
open HyperbolicBugma.RemoteSettlement

/-- Canonical representation of arbitrary dormant stock, independent of the
particular clock or lock layout. Every dormant Some value is a real object. -/
def WellStock (stock : Nat→Option Entity) : Prop :=
  ∀ q a,stock q=some a→a.id≠0

def stockCell (stock : Nat→Option Entity) (p h a ah q : Nat) : Entity :=
  if q=p then ⟨1,h⟩ else if q=a then ⟨103,ah⟩ else (stock q).getD default

def make (n : Nat) (stock : Nat→Option Entity) (p h a ah : Nat) : State :=
  ⟨Array.ofFn (fun q : Fin n=>stockCell stock p h a ah q.val),p,0⟩

theorem make_size (n : Nat) (stock : Nat→Option Entity) (p h a ah : Nat) :
    (make n stock p h a ah).cells.size=n := by simp [make]

theorem read_make {n p h a ah q : Nat} {stock : Nat→Option Entity} (hq : q<n) :
    (make n stock p h a ah).cells[q]! = stockCell stock p h a ah q := by
  have hi : q < (make n stock p h a ah).cells.size := by simpa [make_size] using hq
  rw [getElem!_pos (make n stock p h a ah).cells q hi]
  simp [make]

theorem hero_make {n p h a ah : Nat} {stock : Nat→Option Entity} (hp:p<n) :
    (make n stock p h a ah).cells[p]! = ⟨1,h⟩ := by simp [read_make hp,stockCell]

theorem heart_make {n p h a ah : Nat} {stock : Nat→Option Entity}
    (ha:a<n) (hpa:p≠a) :
    (make n stock p h a ah).cells[a]! =⟨103,ah⟩ := by simp [read_make ha,stockCell,Ne.symm hpa]

/-- A single geometry step and stock clearance certify the complete
carrier. The stationary stock at the third ray neighbor must be empty. -/
theorem carrier_make {g : Geometry} {stock : Nat→Option Entity} {p h a ah : Nat}
    (hpos:0<g.rows.size) (hp:p<g.rows.size) (ha:a<g.rows.size)
    (hpa:p≠a) (hh:h<4) (hah:ah<4) (hs:step g p h=some (a,ah))
    (hc : ∀ b bh,step g a ah=some (b,bh)→b<g.rows.size ∧ b≠p ∧ b≠a ∧ stock b=none) :
    Carrier g (make g.rows.size stock p h a ah) p h a ah := by
  have hhero:=hero_make (stock:=stock) (h:=h) (a:=a) (ah:=ah) hp
  have hheart:=heart_make (stock:=stock) (h:=h) (ah:=ah) ha hpa
  refine ⟨rfl,rfl,by simpa [make_size] using hp,by simpa [make_size] using ha,hpa,hhero,hheart,hh,hah,hs,?_⟩
  apply scan103_local hpos hhero hheart hs
  intro b bh hb
  obtain ⟨hb',hnp,hna,hstock⟩:=hc b bh hb
  simp [read_make hb',stockCell,hnp,hna,hstock]
  rfl

theorem rest_make {n p h a ah q : Nat} {stock : Nat→Option Entity}
    (hw : WellStock stock) (hp : stock p=none) (ha : stock a=none) (hq:q<n):
    restCell (make n stock p h a ah) p a q=stock q := by
  unfold restCell
  by_cases hqp:q=p
  · subst q; simp [hp]
  · by_cases hqa:q=a
    · subst q; simp [ha]
    · rw [read_make hq]
      simp only [hqp,hqa,false_or,stockCell,if_false]
      cases he : stock q with
      | none=>simp; rfl
      | some b=>simp [hw q b he]

theorem empty_make {n p h a ah q : Nat} {stock : Nat→Option Entity}
    (hw : WellStock stock) (hq:q<n)
    (hz : (make n stock p h a ah).cells[q]!.id=0) :
    (make n stock p h a ah).cells[q]!.h=0 := by
  rw [read_make hq] at hz ⊢
  unfold stockCell at hz ⊢
  split at hz <;> rename_i hqP
  · simp at hz
  · rw [if_neg hqP]
    split at hz <;> rename_i hqA
    · simp at hz
    · rw [if_neg hqA]
      cases he : stock q with
      | none=>rfl
      | some b=>simp [he,hw q b he] at hz

/-- The destination enemy/support pair is a true fixed sentinel, with
no enemy hidden anywhere in another module's dormant stock. -/
structure StockGoal (g : Geometry) (stock : Nat→Option Entity) (e eh v vh : Nat) : Prop where
  positive : 0<g.rows.size
  eBound : e<g.rows.size
  vBound : v<g.rows.size
  distinct : e≠v
  enemyAt : stock e=some ⟨11,eh⟩
  supportAt : stock v=some ⟨101,vh⟩
  stepSupport : step g e eh=some (v,vh)
  uniqueEnemy : ∀ q b,stock q=some b→enemy b.id=true→q=e

theorem make_sentinel {g : Geometry} {stock : Nat→Option Entity} {p h a ah e eh v vh : Nat}
    (G : StockGoal g stock e eh v vh) (hp : stock p=none) (ha : stock a=none) :
    Sentinel g (make g.rows.size stock p h a ah) e eh v vh := by
  have hep:e≠p:=by intro H; have hE:=G.enemyAt; rw [H,hp] at hE; contradiction
  have hea:e≠a:=by intro H; have hE:=G.enemyAt; rw [H,ha] at hE; contradiction
  have hvp:v≠p:=by intro H; have hE:=G.supportAt; rw [H,hp] at hE; contradiction
  have hva:v≠a:=by intro H; have hE:=G.supportAt; rw [H,ha] at hE; contradiction
  refine ⟨G.positive,by simpa [make_size] using G.eBound,by simpa [make_size] using G.vBound,
    G.distinct,?_,?_,G.stepSupport,?_⟩
  · simp [read_make G.eBound,stockCell,hep,hea,G.enemyAt]
  · simp [read_make G.vBound,stockCell,hvp,hva,G.supportAt]
  · intro q hq hEn
    have hq' : q<g.rows.size := by simpa [make_size] using hq
    rw [read_make hq'] at hEn
    unfold stockCell at hEn
    split at hEn <;> rename_i he
    · simp [enemy] at hEn
    · split at hEn <;> rename_i he'
      · simp [enemy] at hEn
      · cases hs : stock q with
        | none=>simp [hs,enemy] at hEn
        | some b=>exact G.uniqueEnemy q b hs (by simpa [hs] using hEn)

end HyperbolicBugma.StockBoardCore

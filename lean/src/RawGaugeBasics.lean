import GaugeAction
import RestrictedEncoding
import FinishFrame
namespace HyperbolicBugma.RawGauge
open HyperbolicBugma.Game HyperbolicBugma.GuardedScan HyperbolicBugma.PushFrame
open HyperbolicBugma.WriteFrame HyperbolicBugma.DamageFrame HyperbolicBugma.ScanFrame
open HyperbolicBugma.SweepFrame HyperbolicBugma.FinishFrame
set_option maxHeartbeats 2000000

def Canon (n:Nat) (s:State) : Prop :=
  s.cells.size=n ∧ s.player<n ∧ ∀ p<n,canonical s.cells[p]! =true

def Rel (n:Nat) (off:Nat→Nat) (s t:State) : Prop :=
  Canon n s ∧ t.cells.size=n ∧ related (fun p=>p<n) id off s t

def GeometryMatch (n:Nat) (off:Nat→Nat) (g g':Geometry) : Prop :=
  g.rows.size=n ∧ g'.rows.size=n ∧
  (∀ p<n,∀ d<4,∀ q h,step g p d=some (q,h)→q<n ∧ h<4) ∧
  (∀ p<n,∀ d<4,step g' p (heading off p d)=(step g p d).map (fun (q,h)=>(q,heading off q h)))

theorem rel_init {n:Nat} {off:Nat→Nat} {s t:State}
    (hs:RestrictedEncoding.goodState n s) (ht:RestrictedEncoding.goodState n t)
    (h:related (fun p=>p<n) id off s t) : Rel n off s t := by
  refine ⟨⟨hs.1,hs.2.1,?_⟩,ht.1,h⟩
  intro p hp
  exact decide_eq_true (hs.2.2.2 p hp).2

theorem canon_write {n:Nat} {s:State} (hs:Canon n s) {p id h:Nat} (hp:p<n) (hh:h<4) :
    Canon n (write s p id h) := by
  refine ⟨by simpa [write_size] using hs.1,hs.2.1,?_⟩
  intro q hq
  rw [write_read (show q<s.cells.size by rw [hs.1];exact hq)]
  by_cases he:p=q
  · by_cases hid:id=0 <;> simp [he,canonical,hh,hid]
  · simpa [he] using hs.2.2 q hq

theorem rel_write {n:Nat} {off:Nat→Nat} {s t:State} (H:Rel n off s t)
    {p id h:Nat} (hp:p<n) (hh:h<4) :
    Rel n off (write s p id h) (write t p id (heading off p h)) :=
  ⟨canon_write H.1 hp hh,by simpa [write_size] using H.2.1,
    related_write H.2.2 (fun _ _ h=>h) hp⟩

theorem rel_clear {n:Nat} {off:Nat→Nat} {s t:State} (H:Rel n off s t)
    {p:Nat} (hp:p<n) : Rel n off (clear s p) (clear t p) := by
  simpa [clear,write] using rel_write H (id:=0) (h:=0) hp (by decide)

theorem rel_status {n:Nat} {off:Nat→Nat} {s t:State} (H:Rel n off s t)
    (k:Nat) : Rel n off {s with status:=k} {t with status:=k} :=
  ⟨H.1,H.2.1,related_status H.2.2 k⟩

theorem rel_player {n:Nat} {off:Nat→Nat} {s t:State} (H:Rel n off s t)
    {p:Nat} (hp:p<n) : Rel n off {s with player:=p} {t with player:=p} :=
  ⟨⟨H.1.1,hp,H.1.2.2⟩,H.2.1,⟨H.2.2.1,rfl,H.2.2.2.2⟩⟩

theorem rayAux_global {n:Nat} {off:Nat→Nat} {g g':Geometry} (G:GeometryMatch n off g g')
    (fuel:Nat) {p h:Nat} (hp:p<n) (hh:h<4) :
    rayAux g' fuel p (heading off p h)=
      (rayAux g fuel p h).map (fun (q,h')=>(q,heading off q h')) := by
  induction fuel generalizing p h with
  | zero=>rfl
  | succ f ih=>
    rw [rayAux,rayAux,G.2.2.2 p hp h hh]
    cases he:step g p h with
    | none=>rfl
    | some qh=>
      rcases qh with ⟨q,h'⟩
      have H:=G.2.2.1 p hp h hh q h' he
      simp only [Option.map_some,List.map_cons]
      change (q,heading off q h')::rayAux g' f q (heading off q h')=_
      rw [ih H.1 H.2]

theorem rayAux_valid {n:Nat} {off:Nat→Nat} {g g':Geometry} (G:GeometryMatch n off g g')
    (fuel:Nat) {p h:Nat} (hp:p<n) (hh:h<4) :
    ∀ a∈rayAux g fuel p h,a.1<n ∧ a.2<4 := by
  induction fuel generalizing p h with
  | zero=>simp [rayAux]
  | succ f ih=>
    rw [rayAux]
    cases he:step g p h with
    | none=>simp
    | some z=>
      rcases z with ⟨q,h'⟩
      have H:=G.2.2.1 p hp h hh q h' he
      intro a ha
      rcases List.mem_cons.mp ha with rfl|ha
      · exact H
      · exact ih H.1 H.2 a ha

theorem scanAux_global {n:Nat} {off:Nat→Nat} {s t:State} (H:Rel n off s t)
    {xs:List (Nat×Nat)} (hx:∀ a∈xs,a.1<n ∧ a.2<4) (color:Option Nat) :
    scanAux t (xs.map (fun (q,h)=>(q,heading off q h))) color=
      relabelHearts id (heading off) (scanAux s xs color) := by
  induction xs generalizing color with
  | nil=>rfl
  | cons z zs ih=>
    rcases z with ⟨q,h⟩
    have hz:=hx (q,h) (by simp)
    have ha:=related_accepts H.2.2 hz.1 (H.1.2.2 q hz.1) hz.2 color
    have hid:=related_id H.2.2 hz.1
    have hc:continues t.cells[q]! =continues s.cells[q]! := by simp [continues,show t.cells[q]!.id=s.cells[q]!.id from hid]
    change scanAux t ((q,heading off q h)::zs.map (fun (q,h)=>(q,heading off q h))) color=_
    rw [scanAux_unfold,scanAux_unfold]
    change (if accepted t.cells[q]! (heading off q h) color then _ else _) = _
    change accepted t.cells[q]! (heading off q h) color=accepted s.cells[q]! h color at ha
    rw [ha,hc,show t.cells[q]!.id=s.cells[q]!.id from hid]
    by_cases he:accepted s.cells[q]! h color=true
    · simp only [he,if_true,relabelHearts,List.map_cons,id_eq]
      by_cases hcont:continues s.cells[q]! =true
      · simp only [hcont,if_true]
        rw [ih (fun a ha=>hx a (by simp [ha]))]
        rfl
      · simp [hcont]
    · simp [he,relabelHearts]

theorem scan_global {n:Nat} {off:Nat→Nat} {s t:State} (H:Rel n off s t)
    {g g':Geometry} (G:GeometryMatch n off g g') {p:Nat} (hp:p<n) :
    scan g' t p=relabelHearts id (heading off) (scan g s p) := by
  have hid: t.cells[p]!.id=s.cells[p]!.id:=related_id H.2.2 hp
  unfold scan
  simp only [hid]
  by_cases he:(s.cells[p]!.id==1 || enemy s.cells[p]!.id)=true
  · simp only [he,if_true]
    have hn:s.cells[p]!.id≠0:=by intro h;simp [h,enemy] at he
    have hh:=related_heading_nonempty H.2.2 hp hn
    change t.cells[p]!.h=heading off p s.cells[p]!.h at hh
    rw [hh]
    have hcan: s.cells[p]!.h<4 := (of_decide_eq_true (H.1.2.2 p hp)).1
    unfold ray
    rw [G.1,G.2.1,rayAux_global G n hp hcan]
    exact scanAux_global H (rayAux_valid G n hp hcan) none
  · have hf:(s.cells[p]!.id==1 || enemy s.cells[p]!.id)=false:=by simpa using he
    simp [hf,relabelHearts]

theorem scanAux_valid {n:Nat} {s:State} {xs:List (Nat×Nat)}
    (hx:∀ a∈xs,a.1<n ∧ a.2<4) (color:Option Nat) :
    ∀ a∈scanAux s xs color,a.1<n ∧ a.2.1<4 ∧ heart a.2.2=true := by
  induction xs generalizing color with
  | nil=>simp [scanAux]
  | cons z zs ih=>
    rcases z with ⟨q,h⟩
    rw [scanAux_unfold]
    by_cases he:accepted s.cells[q]! h color=true
    · simp only [he,if_true,List.mem_cons]
      intro a ha
      rcases ha with rfl|ha
      · have H:=hx (q,h) (by simp)
        refine ⟨H.1,H.2,?_⟩
        simp [accepted,Bool.or_eq_true] at he
        exact he.1.1
      · by_cases hcon:continues s.cells[q]! =true
        · exact ih (fun a ha=>hx a (by simp [ha])) _ a (by simpa [hcon] using ha)
        · simp [hcon] at ha
    · simp [he]

theorem scan_valid {n:Nat} {off:Nat→Nat} {g g':Geometry} (G:GeometryMatch n off g g')
    {s:State} (hs:Canon n s) {p:Nat} (hp:p<n) :
    ∀ a∈scan g s p,a.1<n ∧ a.2.1<4 ∧ heart a.2.2=true := by
  unfold scan
  dsimp only
  split
  · exact scanAux_valid (rayAux_valid G _ hp (of_decide_eq_true (hs.2.2 p hp)).1) none
  · simp

end HyperbolicBugma.RawGauge

import GadgetSource
import RankToOrder
import ComponentChooseOrder

namespace HyperbolicBugma.SourceGraph
open HyperbolicBugma.GadgetSource HyperbolicBugma.StripLayout
open HyperbolicBugma.RankToOrder HyperbolicBugma.ComponentFlood HyperbolicBugma.BandwidthDP

def code (p : Port) : Nat := 4*p.block+p.side.val

def ofCode (u : Nat) : Port := ⟨u/4,⟨u%4,Nat.mod_lt _ (by decide)⟩⟩

theorem code_ofCode (u : Nat) : code (ofCode u)=u := by
  unfold code ofCode
  simp only [Port.block,Port.side]
  omega

theorem ofCode_code (p : Port) : ofCode (code p)=p := by
  rcases p with ⟨b,s⟩
  have hs:=s.isLt
  unfold ofCode code
  simp only [Port.block,Port.side]
  have he:(4*b+s.val)/4=b:=by omega
  have hm:(4*b+s.val)%4=s.val:=by omega
  cases s
  simp_all

theorem code_inj {p q : Port} (h:code p=code q) : p=q := by
  rw [←ofCode_code p,←ofCode_code q,h]

def portFin (S : Instance) (p : Port) (hp:validPort S p) : Fin (4*S.devices.size) :=
  ⟨code p,by have h:=valid_block hp;have hs:=p.side.isLt;unfold code;omega⟩

theorem decode_portFin (S : Instance) (p : Port) (hp:validPort S p) :
    ofCode (portFin S p hp).val=p := ofCode_code p

def validB (S : Instance) (p : Port) : Bool :=
  match S.devices[p.block]? with
  | none=>false
  | some (.lock _)=>true
  | some .branch=>decide (p.side.val<3)

theorem validB_spec (S : Instance) (p : Port) : validB S p=true ↔ validPort S p := by
  unfold validB validPort isLock isBranch
  cases he:S.devices[p.block]? with
  | none=>simp
  | some a=>
    cases a <;> simp

def adj (S : Instance) (u v : Fin (4*S.devices.size)) : Bool :=
  let p:=ofCode u.val
  let q:=ofCode v.val
  validB S p && validB S q && decide (p≠q) &&
   (decide (p.block=q.block) || S.matching.contains (p,q) || S.matching.contains (q,p))

theorem adj_spec (S : Instance) (u v : Fin (4*S.devices.size)) :
    adj S u v=true ↔ structural S (ofCode u.val) (ofCode v.val) := by
  simp only [adj,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,validB_spec,
    List.contains_iff_mem,structural,matched]
  constructor
  · rintro ⟨⟨⟨hp,hq⟩,hne⟩,(he|hm)|hm⟩
    · exact ⟨hp,hq,hne,Or.inl he⟩
    · exact ⟨hp,hq,hne,Or.inr (Or.inl hm)⟩
    · exact ⟨hp,hq,hne,Or.inr (Or.inr hm)⟩
  · rintro ⟨hp,hq,hne,he|hm|hm⟩
    · exact ⟨⟨⟨hp,hq⟩,hne⟩,Or.inl (Or.inl he)⟩
    · exact ⟨⟨⟨hp,hq⟩,hne⟩,Or.inl (Or.inr hm)⟩
    · exact ⟨⟨⟨hp,hq⟩,hne⟩,Or.inr hm⟩

theorem adj_sym {S : Instance} {u v : Fin (4*S.devices.size)}
    (h:adj S u v=true) : adj S v u=true := by
  obtain ⟨hp,hq,hne,he⟩:=(adj_spec S u v).mp h
  exact (adj_spec S v u).mpr ⟨hq,hp,Ne.symm hne,he.elim (fun h=>Or.inl h.symm) (fun h=>Or.inr (matched_symm h))⟩

theorem adj_irr (S : Instance) (u : Fin (4*S.devices.size)) : adj S u u=false := by
  cases h:adj S u u
  · rfl
  · exact False.elim (((adj_spec S u u).mp h).2.2.1 rfl)

/-- Invalid padding locations are isolated vertices. Rank them after
all true locations; their insertion cannot increase genuine spans. -/
def paddedRank {S : Instance} {w : Nat} (B : Bandwidth S w)
    (u : Fin (4*S.devices.size)) : Nat :=
  if validB S (ofCode u.val) then B.rank (ofCode u.val) else 4*S.devices.size+u.val

theorem decode_inj {N : Nat} {u v : Fin N} (h:ofCode u.val=ofCode v.val) : u=v := by
  apply Fin.ext
  simpa [code_ofCode] using congrArg code h

theorem paddedRank_inj {S : Instance} {w : Nat} (B : Bandwidth S w)
    {u v : Fin (4*S.devices.size)} (he:paddedRank B u=paddedRank B v) : u=v := by
  unfold paddedRank at he
  split at he <;> rename_i hu
  · split at he <;> rename_i hv
    · exact decode_inj (B.injective ((validB_spec _ _).mp hu) ((validB_spec _ _).mp hv) he)
    · have H:=B.bounded _ ((validB_spec _ _).mp hu);omega
  · split at he <;> rename_i hv
    · have H:=B.bounded _ ((validB_spec _ _).mp hv);omega
    · exact Fin.ext (by omega)

theorem paddedRank_span {S : Instance} {w : Nat} (B : Bandwidth S w)
    {u v : Fin (4*S.devices.size)} (he:adj S u v=true) :
    paddedRank B u≤paddedRank B v+w := by
  have hs:=(adj_spec S u v).mp he
  simpa [paddedRank,(validB_spec _ _).mpr hs.1,(validB_spec _ _).mpr hs.2.1] using (B.span hs).1

theorem source_order_exists {S : Instance} {w : Nat} (B : Bandwidth S w) :
    ∃ xs : List (Fin (4*S.devices.size)),xs.Nodup ∧ (∀ v,v∈xs) ∧
      (∀ u v,adj S u v=true→xs.idxOf u≤xs.idxOf v+w) :=
  ⟨rankOrder (paddedRank B),rankOrder_nodup _,rankOrder_full _,
    fun _ _ h=>rankOrder_span _ (paddedRank_inj B) (paddedRank_span B h)⟩

/-- A width-ordered finite source graph yields the exact original
GadgetSource certificate, including invalid padding treatment. -/
def bandwidthFromOrder {S : Instance} {w : Nat} (xs : List (Fin (4*S.devices.size)))
    (hn:xs.Nodup) (hall:∀ u,u∈xs)
    (hspan:∀ u v,adj S u v=true→xs.idxOf u≤xs.idxOf v+w) : Bandwidth S w where
  rank p:=if hp:validB S p then xs.idxOf (portFin S p ((validB_spec _ _).mp hp)) else 0
  bounded:=by
    intro p hp
    have hb:validB S p=true:=(validB_spec _ _).mpr hp
    simp only [hb,dif_pos]
    have H:=List.idxOf_lt_length (hall (portFin S p hp))
    have hlen:=nodup_subset_len hn (fun u _=>finRange_mem u)
    simpa using Nat.lt_of_lt_of_le H (by simpa using hlen)
  injective:=by
    intro p q hp hq he
    have hb:validB S p=true:=(validB_spec _ _).mpr hp
    have hc:validB S q=true:=(validB_spec _ _).mpr hq
    simp only [hb,hc,dif_pos] at he
    have H:=idxOf_inj_on (hall (portFin S p hp)) (hall (portFin S q hq)) he
    exact code_inj (congrArg Fin.val H)
  span:=by
    intro p q he
    have hb:validB S p=true:=(validB_spec _ _).mpr he.1
    have hc:validB S q=true:=(validB_spec _ _).mpr he.2.1
    simp only [hb,hc,dif_pos]
    have hA:adj S (portFin S p he.1) (portFin S q he.2.1)=true:=
      (adj_spec S _ _).mpr (by simpa [decode_portFin] using he)
    exact ⟨hspan _ _ hA,hspan _ _ (adj_sym hA)⟩

end HyperbolicBugma.SourceGraph

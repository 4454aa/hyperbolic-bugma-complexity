import RegionalSnapshot

namespace HyperbolicBugma.AtlasRegionRecords
open HyperbolicBugma.RegionalSnapshot

/-- Finite deterministic enumeration of protected lock cells. Empty
non-lock block indices have the false region predicate, with no records. -/
def records (m : Nat) (bounds : Nat→Nat) (R : Nat→Nat→Bool) (f : Nat→Nat→Nat) :
    List CellRecord :=
  (List.range m).flatMap (fun i=>((List.range (bounds i)).filter (R i)).map fun p=>(f i p,i,p))

theorem records_mem {m : Nat} {bounds : Nat→Nat} {R : Nat→Nat→Bool} {f : Nat→Nat→Nat}
    {q i p : Nat} :
    (q,i,p)∈records m bounds R f ↔ i<m ∧ p<bounds i ∧ R i p=true ∧ f i p=q := by
  constructor
  · intro h
    obtain ⟨j,hj,hjr⟩:=List.mem_flatMap.mp h
    obtain ⟨k,hk,he⟩:=List.mem_map.mp hjr
    simp only [Prod.mk.injEq] at he
    obtain ⟨hq,hi,hp⟩:=he
    subst j;subst k
    have hkm:=List.mem_filter.mp hk
    exact ⟨List.mem_range.mp hj,List.mem_range.mp hkm.1,hkm.2,hq⟩
  · rintro ⟨hi,hp,hR,hf⟩
    exact List.mem_flatMap.mpr ⟨i,List.mem_range.mpr hi,List.mem_map.mpr
      ⟨p,List.mem_filter.mpr ⟨List.mem_range.mpr hp,hR⟩,by rw [hf]⟩⟩

/-- The map builder needs only the exact protected-chart bounds and
pairwise disjoint addresses. The owner function is then computed,
rather than an existential inverse assumed for the reduction. -/
structure RegionFamily where
  mapSize : Nat
  blockCount : Nat
  bounds : Nat→Nat
  R : Nat→Nat→Bool
  f : Nat→Nat→Nat
  R_bound : ∀ {i p},R i p=true→i<blockCount ∧ p<bounds i ∧ f i p<mapSize
  charts_disjoint : ∀ {i p j q},R i p=true→R j q=true→f i p=f j q→i=j ∧ p=q

def RegionFamily.data (D : RegionFamily) : List CellRecord :=
  records D.blockCount D.bounds D.R D.f

theorem RegionFamily.sound (D : RegionFamily) {q i p : Nat}
    (h:(q,i,p)∈D.data) : q<D.mapSize ∧ D.R i p=true ∧ D.f i p=q := by
  have H:=records_mem.mp h
  exact ⟨H.2.2.2 ▸ (D.R_bound H.2.2.1).2.2,H.2.2.1,H.2.2.2⟩

theorem RegionFamily.complete (D : RegionFamily) {i p : Nat}
    (h:D.R i p=true) : (D.f i p,i,p)∈D.data :=
  records_mem.mpr ⟨(D.R_bound h).1,(D.R_bound h).2.1,h,rfl⟩

theorem RegionFamily.unique (D : RegionFamily) {a b : CellRecord}
    (ha:a∈D.data) (hb:b∈D.data) (he:a.1=b.1) : a=b := by
  rcases a with ⟨u,i,p⟩
  rcases b with ⟨v,j,q⟩
  have hA:=D.sound ha
  have hB:=D.sound hb
  have h:=D.charts_disjoint hA.2.1 hB.2.1 (hA.2.2.trans (he.trans hB.2.2.symm))
  obtain ⟨rfl,rfl⟩:=h
  exact congrArg (fun x=>(x,i,p)) he

def RegionFamily.layout (D : RegionFamily) : Layout :=
  fromRecords D.mapSize D.R D.f D.data D.sound D.complete D.unique

theorem RegionFamily.layout_owner (D : RegionFamily) (q : Nat) :
    D.layout.owner q=ownerFromList D.data q := rfl

theorem RegionFamily.no_owner (D : RegionFamily) {q : Nat}
    (h:∀ i p,D.R i p=true→D.f i p≠q) :
    D.layout.owner q=none := by
  cases he:D.layout.owner q with
  | none=>rfl
  | some a=>
    rcases a with ⟨i,p⟩
    have hh:=D.layout.owner_sound he
    exact False.elim (h i p hh.2.1 hh.2.2)

end HyperbolicBugma.AtlasRegionRecords

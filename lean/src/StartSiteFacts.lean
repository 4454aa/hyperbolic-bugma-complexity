import PackedCutLabels
namespace HyperbolicBugma.StartSiteFacts
open HyperbolicBugma.GadgetSource HyperbolicBugma.HubPacking HyperbolicBugma.PrivateHubExpansion
open HyperbolicBugma.StripLayout HyperbolicBugma.PackedWireList HyperbolicBugma.PackedGridPlan
open HyperbolicBugma.ActualPackedAtlas HyperbolicBugma.MacroWireRoute HyperbolicBugma.GridDirectedEdges
open HyperbolicBugma.StripRoutes HyperbolicBugma.PackedLockRegions HyperbolicBugma.PlainSiteLabels
open HyperbolicBugma.WirePathTopology HyperbolicBugma.StripCrossingView HyperbolicBugma.FermiHalfspaceRoute
open HyperbolicBugma.CutArmRay
set_option maxHeartbeats 500000
attribute [local irreducible] wirePath connectorWire

theorem start_site_mem {I:Instance} {w:Nat} (hI:Valid I) (B:Bandwidth I w):
    socketSite B .start∈sites hI B:=by
  let h:Connector I .start (.hub I.start 2):=.startOut
  let u:PackedWire B:=⟨connectorWire hI B h,connectorWire_witness hI B h⟩
  apply unique_mem.mpr
  unfold allSites
  refine List.mem_flatMap.mpr ⟨u,packed_mem hI B u,?_⟩
  rcases connectorWire_endpoints hI B h with ⟨hl,hh⟩|⟨hl,hh⟩
  · have he:socketSite B .start=center u.val.lo:=by simp [socketSite,u,hl]
    rw [he]
    exact route_head_mem (wire_route u.val)
  · have he:socketSite B .start=center u.val.hi:=by simp [socketSite,u,hh]
    rw [he]
    exact endpoint_mem (wire_route u.val)

theorem start_site_no_lock {I:Instance} {w:Nat} (hI:Valid I) (B:Bandwidth I w):
    lockSiteB B (socketSite B .start)=false:=by
  cases he:lockSiteB B (socketSite B .start)
  · rfl
  · obtain ⟨p,hp,H⟩:=List.any_eq_true.mp he
    have hs:=of_decide_eq_true (Bool.and_eq_true_iff.mp H).1
    have hx:=congrArg Prod.fst hs
    change 6*(socketPort B (.device p)).block+2=6*(socketPort B .start).block+2 at hx
    have hb:(socketPort B (.device p)).block=(socketPort B .start).block:=by omega
    have desc:=same_block_descriptor B (show (Socket.device p).valid I from ports_spec.mp hp)
      (show Socket.start.valid I from hI.start) hb
    simp [slotOffset] at desc

theorem start_site_plain {I:Instance} {w:Nat} (hI:Valid I) (B:Bandwidth I w):
    siteRole hI B (socketSite B .start)=.plain:=by
  have H:crossSiteB hI B (socketSite B .start)=false:=by
    cases he:crossSiteB hI B (socketSite B .start)
    · rfl
    · obtain ⟨C⟩:=crossSiteB_sound hI B he
      have hh:3<(socketSite B .start).2:=(crossing_strict hI C).2.2.1
      change 3<2 at hh
      omega
  simp [siteRole,start_site_no_lock hI B,H]


theorem start_block_socket {I:Instance} {w:Nat} (hI:Valid I) (B:Bandwidth I w)
    {a:Socket} (ha:a.valid I) (he:(socketPort B a).block=(socketPort B .start).block):a=.start:=by
  have hh:=same_block_descriptor B ha (show Socket.start.valid I from hI.start) he
  cases a <;> simp [slotOffset] at hh ⊢
  omega

theorem start_block_endpoint {I:Instance} {w:Nat} (hI:Valid I) (B:Bandwidth I w)
    {u:PackedWire B} {a:Port} (ha:End u.val a) (he:a.block=(socketPort B .start).block):
    a=socketPort B .start:=by
  obtain ⟨r,s,H,hr,hs⟩:=u.property
  obtain ⟨hvr,hvs⟩:=connector_valid hI H
  rcases ha with rfl|rfl
  · have h: r=.start:=start_block_socket hI B hvr (by rw [←hr];exact he)
    rw [hr,h]
  · have h:s=.start:=start_block_socket hI B hvs (by rw [←hs];exact he)
    rw [hs,h]

theorem start_neighbor {I:Instance} {w:Nat} (hI:Valid I) (B:Bandwidth I w) {u:PackedWire B} {q:Point}
    (hq:q∈wirePath u.val) (H:GridEdge (socketSite B .start) q):
    q=((socketSite B .start).1,3):=by
  let a:=socketPort B Socket.start
  have hside:a.side=0:=rfl
  change GridEdge (center a) q at H
  have hx1:6*a.block≤q.1:=by unfold GridEdge center at H;rcases H with H|H|H|H <;> omega
  have hx2:q.1<6*a.block+6:=by unfold GridEdge center at H;rcases H with H|H|H|H <;> omega
  have hy:q.2≤3:=by unfold GridEdge center at H;rcases H with H|H|H|H <;> omega
  rcases wire_path_member hq with ⟨b,hb,hs⟩|hh|hv
  · have hx:=stem_block_bounds hs
    have hb':b.block=a.block:=by omega
    have hbA:b=a:=start_block_endpoint hI B hb hb'
    subst b
    obtain ⟨r,hr,he⟩:=List.mem_map.mp hs
    have hloc:r∈localStem 0:=by rwa [hside] at hr
    have hr':r=(2,2)∨r=(2,3):=by simpa [localStem] using hloc
    rcases hr' with rfl|rfl
    · have eq:q=center a:=he.symm
      rw [eq] at H
      unfold GridEdge at H
      omega
    · exact he.symm
  · have hr:= (row_bounds u.val).1
    have he:=hh.1
    omega
  · have hy3:q.2=3:=by have :=hv.2.1;omega
    have hxx:q.1=(center a).1:=by unfold GridEdge at H; rcases H with H|H|H|H <;> simp [center] at H ⊢ <;> omega
    exact Prod.ext hxx hy3

theorem start_side_only {I:Instance} {w:Nat} (hI:Valid I) (B:Bandwidth I w)
    {d:Fin 4} (H:d∈activeSides hI B (socketSite B .start)):d=1:=by
  have H1:=List.mem_filter.mp H
  obtain ⟨e,he,H2⟩:=List.any_eq_true.mp H1.2
  obtain ⟨u,hu,he'⟩:=List.mem_flatMap.mp he
  obtain ⟨hw,hsrc,hdst⟩:=owned_edge_mem he'
  simp only [Bool.or_eq_true] at H2
  rcases H2 with h|h
  · obtain ⟨hp,hd⟩:=of_decide_eq_true h
    have Hedge:e.src=socketSite B .start:=hp
    have hq:=start_neighbor hI B hdst (Hedge ▸ e.adjacent)
    subst d
    rw [hp,hq]
    simp [dirOf,socketSite,center]
  · obtain ⟨hp,hd⟩:=of_decide_eq_true h
    have hq:=start_neighbor hI B hsrc (hp ▸ grid_edge_symm e.adjacent)
    have hdir:=dirOf_reverse e.adjacent
    subst d
    rw [←hdir,hp,hq]
    simp [dirOf,socketSite,center]


theorem incidentHead {A:Type} {E:A→A→Prop} {a b:A} {xs:List A}
    (R:HyperbolicBugma.MetricDiscretization.Route E a b xs) (h:a≠b):∃ q,(a,q)∈pairs xs:=by
  cases R with
  | single=>exact False.elim (h rfl)
  | @cons x y z ys he hr=>
    cases hr with
    | single=>exact ⟨b,by simp [pairs]⟩
    | cons=>exact ⟨y,by simp [pairs]⟩


theorem incidentEnd {A:Type} {E:A→A→Prop} {a b:A} {xs:List A}
    (R:HyperbolicBugma.MetricDiscretization.Route E a b xs) (h:xs.length≥2):∃ q,(q,b)∈pairs xs:=by
  induction R with
  | single=>simp at h
  | @cons x y z ys he hr ih=>
    cases hr with
    | single=>exact ⟨x,by simp [pairs]⟩
    | @cons y v z zs hrh hrt=>
      have hnon:zs≠[]:=by intro he;rw [he] at hrt;cases hrt
      obtain ⟨q,hq⟩:=ih (by cases zs <;> simp_all)
      exact ⟨q,List.mem_cons_of_mem _ hq⟩


theorem start_active {I:Instance} {w:Nat} (hI:Valid I) (B:Bandwidth I w):
    (1:Fin 4)∈activeSides hI B (socketSite B .start):=by
  let h:Connector I .start (.hub I.start 2):=.startOut
  let u:PackedWire B:=⟨connectorWire hI B h,connectorWire_witness hI B h⟩
  have hgneq:socketSite B .start≠socketSite B (.hub I.start 2):=by
    intro he
    have hh:=congrArg Prod.fst he
    change 6*(socketPort B .start).block+2=6*(socketPort B (.hub I.start 2)).block+2 at hh
    have hb:(socketPort B .start).block=(socketPort B (.hub I.start 2)).block:=by omega
    have hd:=same_block_descriptor B (show Socket.start.valid I from hI.start)
      (show (Socket.hub I.start 2).valid I from hI.start) hb
    have hv:=I.start.side.isLt
    simp [slotOffset] at hd
    omega
  have Hends:=connectorWire_endpoints hI B h
  have Hu: center u.val.lo≠center u.val.hi:=by
    change center (connectorWire hI B h).lo≠center (connectorWire hI B h).hi
    rcases Hends with ⟨hl,hh⟩|⟨hl,hh⟩
    · rw [hl,hh];exact hgneq
    · rw [hl,hh];exact Ne.symm hgneq
  let R:=wire_route u.val
  have fromPair (a b:Point) (hp:(a,b)∈pairs (wirePath u.val)):
      ∃ e:OwnedEdge B,e∈allEdges hI B∧e.src=a∧e.dst=b:=by
    let pr:{x // x∈pairs (wirePath u.val)}:=⟨(a,b),hp⟩
    let e:OwnedEdge B:=⟨u,a,b,pair_route_edge R hp⟩
    refine ⟨e,List.mem_flatMap.mpr ⟨u,packed_mem hI B u,?_⟩,rfl,rfl⟩
    exact List.mem_map.mpr ⟨pr,by simp,rfl⟩
  rcases Hends with ⟨hl,hh⟩|⟨hl,hh⟩
  · obtain ⟨q,hq⟩:=incidentHead R Hu
    obtain ⟨e,he,ha,hb⟩:=fromPair _ _ hq
    have hs:e.src=socketSite B .start:=by rw [ha];exact congrArg center hl
    have hd:dirOf e.src e.dst∈activeSides hI B (socketSite B .start):=hs ▸ (edge_incidence hI B he).1
    rwa [start_side_only hI B hd] at hd
  · have route_len {A:Type} {E:A→A→Prop} {a b:A} {xs:List A}
          (R:HyperbolicBugma.MetricDiscretization.Route E a b xs) (h:a≠b):xs.length≥2:=by
        cases R with
        | single=>exact False.elim (h rfl)
        | @cons x y z ys he hr=>cases hr <;> simp
    have hlen:=route_len R Hu
    obtain ⟨q,hq⟩:=incidentEnd R hlen
    obtain ⟨e,he,ha,hb⟩:=fromPair _ _ hq
    have hs:e.dst=socketSite B .start:=by rw [hb];exact congrArg center hh
    have hd:reverseDir (dirOf e.src e.dst)∈activeSides hI B (socketSite B .start):=hs ▸ (edge_incidence hI B he).2
    rwa [start_side_only hI B hd] at hd


theorem start_active_exact {I:Instance} {w:Nat} (hI:Valid I) (B:Bandwidth I w):
    activeSides hI B (socketSite B .start)=[1]:=by
  have h1:incidentB hI B (socketSite B .start) 1=true:=(List.mem_filter.mp (start_active hI B)).2
  have hf (d:Fin 4) (hd:d≠1):incidentB hI B (socketSite B .start) d=false:=by
    cases he:incidentB hI B (socketSite B .start) d
    · rfl
    · have hmem:d∈activeSides hI B (socketSite B .start):=
        List.mem_filter.mpr ⟨(by decide : ∀ x:Fin 4,x∈List.finRange 4) d,he⟩
      exact False.elim (hd (start_side_only hI B hmem))
  have h0:=hf 0 (by decide)
  have h2:=hf 2 (by decide)
  have h3:=hf 3 (by decide)
  unfold activeSides
  change ([0,1,2,3]:List (Fin 4)).filter (incidentB hI B (socketSite B .start))=[1]
  simp [h0,h1,h2,h3]

end HyperbolicBugma.StartSiteFacts

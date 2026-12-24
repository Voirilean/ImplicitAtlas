import ImplicitAtlas.Specs.Full.DM.ForgetStabilize
import ImplicitAtlas.Impl.Full.GW.MarkedNodes.Topology

/-!
# Contracting one unstable rational component (Pardon, Definition 9.1.1)

In the stable range `2g + n > 2`, let `K` be an unstable rational component of the normalization of
a marked nodal curve `A`, and `E ⊆ C̃` its preimage.  Then `E` is not everything, `K` carries no
self-node, and some branch point of `E` has its partner outside `E`.  Removing `E` from the
normalization and collapsing `ν(E)` to a point of `C` gives a marked curve `B` of the same type:
a rational tail becomes a smooth point, a rational bridge becomes a node.
-/

noncomputable section
open scoped Manifold ContDiff Topology
open ImplicitAtlas.Full.GW

namespace ImplicitAtlas.Full.DM.Impl.ElementaryContraction

/-! ### Collapsing a closed set to a point -/

section Collapse

variable {X : Type} [TopologicalSpace X] (S : Set X)

/-- Identify all points of `S`. -/
def collapseSetoid : Setoid X where
  r x y := x = y ∨ (x ∈ S ∧ y ∈ S)
  iseqv :=
    { refl := fun _ => Or.inl rfl
      symm := by
        rintro x y (rfl | ⟨hx, hy⟩)
        · exact Or.inl rfl
        · exact Or.inr ⟨hy, hx⟩
      trans := by
        rintro x y z (rfl | ⟨hx, hy⟩) h
        · exact h
        · rcases h with rfl | ⟨_, hz⟩
          · exact Or.inr ⟨hx, hy⟩
          · exact Or.inr ⟨hx, hz⟩ }

/-- The space with `S` collapsed. -/
abbrev Collapse := Quotient (collapseSetoid S)

/-- The collapsing map. -/
def mkC (x : X) : Collapse S := Quotient.mk (collapseSetoid S) x

theorem mkC_eq_iff {x y : X} : mkC S x = mkC S y ↔ x = y ∨ (x ∈ S ∧ y ∈ S) :=
  ⟨fun h => Quotient.exact h, fun h => Quotient.sound (s := collapseSetoid S) h⟩

theorem mkC_surjective : Function.Surjective (mkC S) := fun c =>
  Quotient.inductionOn c fun x => ⟨x, rfl⟩

theorem isQuotientMap_mkC : Topology.IsQuotientMap (mkC S) := isQuotientMap_quot_mk

theorem isClosedMap_mkC (hS : IsClosed S) : IsClosedMap (mkC S) := by
  intro F hF
  refine (isQuotientMap_mkC S).isClosed_preimage.1 ?_
  by_cases h : (F ∩ S).Nonempty
  · have he : mkC S ⁻¹' (mkC S '' F) = F ∪ S := by
      ext x
      constructor
      · rintro ⟨y, hy, hyx⟩
        rcases (mkC_eq_iff S).1 hyx with rfl | ⟨_, hx⟩
        · exact Or.inl hy
        · exact Or.inr hx
      · rintro (hx | hx)
        · exact ⟨x, hx, rfl⟩
        · obtain ⟨y, hyF, hyS⟩ := h
          exact ⟨y, hyF, (mkC_eq_iff S).2 (Or.inr ⟨hyS, hx⟩)⟩
    rw [he]
    exact hF.union hS
  · have he : mkC S ⁻¹' (mkC S '' F) = F := by
      ext x
      constructor
      · rintro ⟨y, hy, hyx⟩
        rcases (mkC_eq_iff S).1 hyx with rfl | ⟨hyS, _⟩
        · exact hy
        · exact absurd ⟨y, hy, hyS⟩ h
      · exact fun hx => ⟨x, hx, rfl⟩
    rw [he]
    exact hF

end Collapse

theorem finite_connectedComponents (N : Type) [TopologicalSpace N] [CompactSpace N]
    [LocallyConnectedSpace N] : Finite (ConnectedComponents N) := by
  have : CompactSpace (ConnectedComponents N) := Quotient.compactSpace
  have : DiscreteTopology (ConnectedComponents N) := by
    refine singletons_open_iff_discrete.1 fun L => ?_
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe L
    rw [← ConnectedComponents.isQuotientMap_coe.isOpen_preimage,
      connectedComponents_preimage_singleton]
    exact isOpen_connectedComponent
  exact finite_of_compact_of_discrete

/-! ### The unstable component -/

variable {g n : ℕ} (A : MarkedCurve g n) (K : ConnectedComponents A.curve.N)

/-- The preimage of the component `K` in the normalization. -/
def E : Set A.curve.N := {x | ConnectedComponents.mk x = K}

theorem locallyConnected : LocallyConnectedSpace A.curve.N :=
  ChartedSpace.locallyConnectedSpace ℂ A.curve.N

theorem E_eq_component {x : A.curve.N} (hx : x ∈ E A K) : E A K = connectedComponent x := by
  ext y
  show ConnectedComponents.mk y = K ↔ y ∈ connectedComponent x
  rw [← (show ConnectedComponents.mk x = K from hx)]
  exact ConnectedComponents.coe_eq_coe'

theorem E_nonempty : (E A K).Nonempty := by
  obtain ⟨x, hx⟩ := ConnectedComponents.surjective_coe K
  exact ⟨x, hx⟩

theorem isClopen_E : IsClopen (E A K) := by
  have := locallyConnected A
  obtain ⟨x, hx⟩ := E_nonempty A K
  rw [E_eq_component A K hx]
  exact ⟨isClosed_connectedComponent, isOpen_connectedComponent⟩

/-- At most two special points lie on an unstable component. -/
theorem no_three (hK : unstableRational A K) {x y z : A.curve.N} (hx : x ∈ specialOn A K)
    (hy : y ∈ specialOn A K) (hz : z ∈ specialOn A K) (hxy : x ≠ y) (hxz : x ≠ z)
    (hyz : y ≠ z) : False := by
  have h : 2 < (specialOn A K).ncard :=
    (Set.two_lt_ncard hK.2.1).2 ⟨x, hx, y, hy, z, hz, hxy, hxz, hyz⟩
  exact absurd hK.2.2 (not_le.2 h)

theorem branch_special {x y : A.curve.N} (hx : x ∈ E A K) (hne : x ≠ y)
    (h : A.curve.ν x = A.curve.ν y) : x ∈ specialOn A K :=
  ⟨hx, Or.inl ⟨y, hne, h⟩⟩

/-- In the stable range the unstable component is not the whole curve. -/
theorem compl_nonempty (hg : stableRange g n) (hK : unstableRational A K) :
    ((E A K)ᶜ).Nonempty := by
  by_contra hcon
  have hall : ∀ x : A.curve.N, x ∈ E A K := fun x => by
    by_contra hx
    exact hcon ⟨x, hx⟩
  have hsub : ∀ L : ConnectedComponents A.curve.N, L = K := fun L => by
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe L
    exact hall x
  have huniq : Unique (ConnectedComponents A.curve.N) := ⟨⟨K⟩, hsub⟩
  have hgen : (∑ᶠ L : ConnectedComponents A.curve.N, (A.curve.componentGenus L : ℤ)) = 0 := by
    rw [finsum_unique, hsub default, hK.1]
    rfl
  have hcard : A.curve.numComponents = 1 := by
    unfold NodalCurve.numComponents
    exact Nat.card_unique
  have hN : (A.curve.numNodes : ℤ) = g := by
    have h := A.genus_eq
    unfold NodalCurve.arithmeticGenus at h
    rw [hgen, hcard] at h
    omega
  have hfin : A.curve.nodes.Finite := A.curve.nodes_finite
  have htwo : ∀ c : A.curve.nodes, ∃ p : A.curve.N × A.curve.N,
      p.1 ≠ p.2 ∧ A.curve.ν p.1 = c.val ∧ A.curve.ν p.2 = c.val := fun c => by
    obtain ⟨a, b, h1, h2, h3⟩ := c.property
    exact ⟨(a, b), h1, h2, h3⟩
  choose br hbr using htwo
  choose mk hmk using fun i : Fin n => A.curve.ν_surjective (A.mark i)
  let pt : A.curve.nodes × Bool → A.curve.N := fun q => cond q.2 (br q.1).1 (br q.1).2
  have hpt : ∀ q, A.curve.ν (pt q) = q.1.val := by
    rintro ⟨c, b⟩
    cases b
    · exact (hbr c).2.2
    · exact (hbr c).2.1
  have hpts : ∀ q, pt q ∈ specialOn A K := by
    rintro ⟨c, b⟩
    cases b
    · exact branch_special A K (hall _) (hbr c).1.symm ((hbr c).2.2.trans (hbr c).2.1.symm)
    · exact branch_special A K (hall _) (hbr c).1 ((hbr c).2.1.trans (hbr c).2.2.symm)
  have hms : ∀ i, mk i ∈ specialOn A K := fun i => ⟨hall _, Or.inr ⟨i, (hmk i).symm⟩⟩
  let f : (A.curve.nodes × Bool) ⊕ Fin n → specialOn A K :=
    Sum.elim (fun q => ⟨pt q, hpts q⟩) (fun i => ⟨mk i, hms i⟩)
  have hmix : ∀ q i, pt q ≠ mk i := by
    intro q i h
    have : q.1.val = A.mark i := by rw [← hpt q, h, hmk i]
    exact A.mark_not_mem_nodes i (this ▸ q.1.property)
  have hf : Function.Injective f := by
    rintro (q | i) (q' | j) h
    · have h' : pt q = pt q' := congrArg Subtype.val h
      have h1 : q.1 = q'.1 := Subtype.ext (by rw [← hpt q, ← hpt q', h'])
      obtain ⟨c, b⟩ := q
      obtain ⟨c', b'⟩ := q'
      dsimp only at h1
      subst h1
      have h2 : b = b' := by
        cases b <;> cases b'
        · rfl
        · exact absurd h' (hbr c).1.symm
        · exact absurd h' (hbr c).1
        · rfl
      rw [h2]
    · exact absurd (congrArg Subtype.val h) (hmix q j)
    · exact absurd (congrArg Subtype.val h).symm (hmix q' i)
    · have h' : mk i = mk j := congrArg Subtype.val h
      have : A.mark i = A.mark j := by rw [← hmk i, ← hmk j, h']
      rw [A.legal.1 this]
  have : Finite (specialOn A K) := hK.2.1.to_subtype
  have : Finite A.curve.nodes := hfin.to_subtype
  have hle := Nat.card_le_card_of_injective f hf
  rw [Nat.card_sum, Nat.card_prod, Set.Nat.card_coe_set_eq, Set.Nat.card_coe_set_eq,
    Nat.card_eq_fintype_card (α := Bool), Nat.card_eq_fintype_card (α := Fin n),
    Fintype.card_bool, Fintype.card_fin] at hle
  have h2 := hK.2.2
  unfold NodalCurve.numNodes at hN
  unfold stableRange at hg
  omega

/-- Connectedness of the curve: some point of `E` is glued to a point outside `E`. -/
theorem exists_exit (hg : stableRange g n) (hK : unstableRational A K) :
    ∃ a b : A.curve.N, a ∈ E A K ∧ b ∉ E A K ∧ A.curve.ν a = A.curve.ν b := by
  by_contra hcon
  have hsat : A.curve.ν ⁻¹' (A.curve.ν '' E A K) = E A K := by
    ext x
    constructor
    · rintro ⟨e, he, hex⟩
      by_contra hx
      exact hcon ⟨e, x, he, hx, hex⟩
    · exact fun hx => ⟨x, hx, rfl⟩
  have hclopen : IsClopen (A.curve.ν '' E A K) := by
    constructor
    · exact A.curve.isQuotientMap.isClosed_preimage.1 (by rw [hsat]; exact (isClopen_E A K).1)
    · exact A.curve.isQuotientMap.isOpen_preimage.1 (by rw [hsat]; exact (isClopen_E A K).2)
  have := A.curve.connected
  have huniv := hclopen.eq_univ ((E_nonempty A K).image _)
  obtain ⟨x, hx⟩ := compl_nonempty A K hg hK
  apply hx
  rw [← hsat]
  show A.curve.ν x ∈ A.curve.ν '' E A K
  rw [huniv]
  trivial

/-- The unstable component has no self-node. -/
theorem no_self (hg : stableRange g n) (hK : unstableRational A K) {a b : A.curve.N}
    (ha : a ∈ E A K) (hb : b ∈ E A K) (hne : a ≠ b) (h : A.curve.ν a = A.curve.ν b) : False := by
  obtain ⟨c, d, hc, hd, hcd⟩ := exists_exit A K hg hK
  have hcdne : c ≠ d := fun e => hd (e ▸ hc)
  have key : ∀ {a b : A.curve.N}, a ∈ E A K → b ∈ E A K → a ≠ b →
      A.curve.ν a = A.curve.ν b → c ≠ a := by
    intro a b _ hb hne h hca
    subst hca
    rcases A.curve.fibre_le_two c b d h hcd with h1 | h1 | h1
    · exact hne h1
    · exact hcdne h1
    · exact hd (h1 ▸ hb)
  have hca := key ha hb hne h
  have hcb := key hb ha hne.symm h.symm
  exact no_three A K hK (branch_special A K ha hne h) (branch_special A K hb hne.symm h.symm)
    (branch_special A K hc hcdne hcd) hne hca.symm hcb.symm

/-! ### The contracted curve -/

/-- The image of the contracted component in the curve. -/
def S : Set A.curve.C := A.curve.ν '' E A K

/-- The points of the surviving normalization that are attached to the contracted component. -/
def T : Set A.curve.N := {t | t ∉ E A K ∧ A.curve.ν t ∈ S A K}

/-- The surviving part of the normalization. -/
def U : TopologicalSpace.Opens A.curve.N := ⟨(E A K)ᶜ, (isClopen_E A K).1.isOpen_compl⟩

theorem isClosed_S : IsClosed (S A K) := A.curve.isClosedMap_ν _ (isClopen_E A K).1

/-- The new normalization map. -/
def νB (u : U A K) : Collapse (S A K) := mkC (S A K) (A.curve.ν u.val)

theorem attach {t : A.curve.N} (ht : t ∈ T A K) :
    ∃ e ∈ E A K, e ≠ t ∧ A.curve.ν e = A.curve.ν t := by
  obtain ⟨e, he, h⟩ := ht.2
  exact ⟨e, he, fun het => ht.1 (het ▸ he), h⟩

theorem T_le (hK : unstableRational A K) {x y z : A.curve.N} (hx : x ∈ T A K) (hy : y ∈ T A K)
    (hz : z ∈ T A K) : x = y ∨ x = z ∨ y = z := by
  by_contra hcon
  push_neg at hcon
  obtain ⟨hxy, hxz, hyz⟩ := hcon
  obtain ⟨ex, hex, nx, vx⟩ := attach A K hx
  obtain ⟨ey, hey, ny, vy⟩ := attach A K hy
  obtain ⟨ez, hez, nz, vz⟩ := attach A K hz
  have inj : ∀ {e s t : A.curve.N}, s ∈ T A K → t ∈ T A K → e ∈ E A K → e ≠ s → e ≠ t →
      A.curve.ν e = A.curve.ν s → A.curve.ν e = A.curve.ν t → s = t := by
    intro e s t _ _ _ h1 h2 h3 h4
    rcases A.curve.fibre_le_two e s t h3 h4 with h | h | h
    · exact absurd h h1
    · exact absurd h h2
    · exact h
  refine no_three A K hK (branch_special A K hex nx vx) (branch_special A K hey ny vy)
    (branch_special A K hez nz vz) ?_ ?_ ?_
  · intro h
    exact hxy (inj hx hy hex nx (h ▸ ny) vx (h ▸ vy))
  · intro h
    exact hxz (inj hx hz hex nx (h ▸ nz) vx (h ▸ vz))
  · intro h
    exact hyz (inj hy hz hey ny (h ▸ nz) vy (h ▸ vz))

theorem νB_surjective (hg : stableRange g n) (hK : unstableRational A K) :
    Function.Surjective (νB A K) := by
  intro c
  obtain ⟨x, rfl⟩ := mkC_surjective (S A K) c
  obtain ⟨a, rfl⟩ := A.curve.ν_surjective x
  by_cases ha : a ∈ E A K
  · obtain ⟨c, d, hc, hd, hcd⟩ := exists_exit A K hg hK
    refine ⟨⟨d, hd⟩, (mkC_eq_iff (S A K)).2 (Or.inr ⟨?_, ⟨a, ha, rfl⟩⟩)⟩
    exact ⟨c, hc, hcd⟩
  · exact ⟨⟨a, ha⟩, rfl⟩

theorem νB_continuous : Continuous (νB A K) :=
  (isQuotientMap_mkC (S A K)).continuous.comp
    (A.curve.isQuotientMap.continuous.comp continuous_subtype_val)

theorem νB_closed : IsClosedMap (νB A K) := by
  have h1 : IsClosedMap (fun u : U A K => u.val) :=
    (show IsClosed ((E A K)ᶜ) from (isClopen_E A K).2.isClosed_compl).isClosedMap_subtype_val
  exact ((isClosedMap_mkC (S A K) (isClosed_S A K)).comp A.curve.isClosedMap_ν).comp h1

theorem compactU : CompactSpace (U A K) :=
  isCompact_iff_compactSpace.1
    (show IsClosed ((E A K)ᶜ) from (isClopen_E A K).2.isClosed_compl).isCompact

/-- The contracted nodal curve. -/
def curveB (hg : stableRange g n) (hK : unstableRational A K) : NodalCurve where
  N := U A K
  instCompactN := compactU A K
  C := Collapse (S A K)
  ν := νB A K
  isQuotientMap :=
    (νB_closed A K).isQuotientMap (νB_continuous A K) (νB_surjective A K hg hK)
  fibre_le_two := by
    intro a b c hab hac
    by_cases ha : A.curve.ν a.val ∈ S A K
    · have mem : ∀ d : U A K, νB A K a = νB A K d → d.val ∈ T A K := by
        intro d h
        refine ⟨d.property, ?_⟩
        rcases (mkC_eq_iff (S A K)).1 h with h | ⟨_, h⟩
        · exact h ▸ ha
        · exact h
      rcases T_le A K hK (show a.val ∈ T A K from ⟨a.property, ha⟩) (mem b hab) (mem c hac)
        with h | h | h
      · exact Or.inl (Subtype.ext h)
      · exact Or.inr (Or.inl (Subtype.ext h))
      · exact Or.inr (Or.inr (Subtype.ext h))
    · have lit : ∀ d : U A K, νB A K a = νB A K d → A.curve.ν a.val = A.curve.ν d.val := by
        intro d h
        rcases (mkC_eq_iff (S A K)).1 h with h | ⟨h, _⟩
        · exact h
        · exact absurd h ha
      rcases A.curve.fibre_le_two a.val b.val c.val (lit b hab) (lit c hac) with h | h | h
      · exact Or.inl (Subtype.ext h)
      · exact Or.inr (Or.inl (Subtype.ext h))
      · exact Or.inr (Or.inr (Subtype.ext h))
  nodes_finite := by
    obtain ⟨c0, d0, hc0, _, hcd0⟩ := exists_exit A K hg hK
    have hfin : A.curve.nodes.Finite := A.curve.nodes_finite
    refine Set.Finite.subset
      ((hfin.image (mkC (S A K))).union (Set.finite_singleton (mkC (S A K) (A.curve.ν c0)))) ?_
    rintro c ⟨a, b, hne, ha, hb⟩
    rcases (mkC_eq_iff (S A K)).1 (ha.trans hb.symm) with h | ⟨h, _⟩
    · exact Or.inl ⟨A.curve.ν a.val, ⟨a.val, b.val, fun e => hne (Subtype.ext e), rfl, h.symm⟩, ha⟩
    · exact Or.inr (ha.symm.trans ((mkC_eq_iff (S A K)).2 (Or.inr ⟨h, ⟨c0, hc0, rfl⟩⟩)))
  connected := by
    have := A.curve.connected
    exact (mkC_surjective (S A K)).connectedSpace (isQuotientMap_mkC (S A K)).continuous

/-! ### Components -/

/-- The components of the surviving normalization inside the old ones. -/
def φ : ConnectedComponents (U A K) → ConnectedComponents A.curve.N :=
  (continuous_subtype_val (p := fun x => x ∈ U A K)).connectedComponentsMap

theorem φ_mk (u : U A K) : φ A K (ConnectedComponents.mk u) = ConnectedComponents.mk u.val := rfl

theorem φ_injective : Function.Injective (φ A K) := by
  intro L L' h
  obtain ⟨u, rfl⟩ := ConnectedComponents.surjective_coe L
  obtain ⟨v, rfl⟩ := ConnectedComponents.surjective_coe L'
  rw [φ_mk, φ_mk] at h
  refine ConnectedComponents.coe_eq_coe'.2 ?_
  have hsub : connectedComponent v.val ⊆ (U A K : Set A.curve.N) := by
    intro w hw hwE
    have h1 : ConnectedComponents.mk w = ConnectedComponents.mk v.val :=
      ConnectedComponents.coe_eq_coe'.2 hw
    exact v.property (show ConnectedComponents.mk v.val = K from h1.symm.trans hwE)
  have hmem : u.val ∈ connectedComponentIn (U A K : Set A.curve.N) v.val :=
    isPreconnected_connectedComponent.subset_connectedComponentIn mem_connectedComponent hsub
      (ConnectedComponents.coe_eq_coe'.1 h)
  rw [connectedComponentIn_eq_image v.property] at hmem
  obtain ⟨w, hw, hwu⟩ := hmem
  have : w = u := Subtype.ext hwu
  exact this ▸ hw

theorem range_φ : Set.range (φ A K) = {K}ᶜ := by
  ext L
  constructor
  · rintro ⟨M, rfl⟩
    obtain ⟨u, rfl⟩ := ConnectedComponents.surjective_coe M
    exact fun h => u.property h
  · intro hL
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe L
    exact ⟨ConnectedComponents.mk (⟨x, fun hx => hL hx⟩ : U A K), rfl⟩

/-- Fibres of the component maps correspond. -/
def fibreHomeo (L : ConnectedComponents (U A K)) :
    (ConnectedComponents.mk ⁻¹' {L} : Set (U A K)) ≃ₜ
      (ConnectedComponents.mk ⁻¹' {φ A K L} : Set A.curve.N) where
  toFun x := ⟨x.val.val, congrArg (φ A K) (x.property : ConnectedComponents.mk x.val = L)⟩
  invFun y :=
    have hy : y.val ∈ U A K := fun h => by
      have h1 : φ A K L = K := (show ConnectedComponents.mk y.val = φ A K L from y.property).symm.trans h
      have h2 : φ A K L ∈ Set.range (φ A K) := ⟨L, rfl⟩
      rw [range_φ] at h2
      exact h2 h1
    ⟨⟨y.val, hy⟩, φ_injective A K
      (show φ A K (ConnectedComponents.mk (⟨y.val, hy⟩ : U A K)) = φ A K L from y.property)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _

theorem genus_φ (hg : stableRange g n) (hK : unstableRational A K)
    (L : ConnectedComponents (curveB A K hg hK).N) :
    (curveB A K hg hK).componentGenus L = A.curve.componentGenus (φ A K L) := by
  unfold NodalCurve.componentGenus
  congr 1
  exact ((VFC.rationalH 1).mapIso
    (TopCat.isoOfHomeo (fibreHomeo A K L))).toLinearEquiv.finrank_eq

theorem card_components :
    Nat.card (ConnectedComponents (U A K)) + 1 = Nat.card (ConnectedComponents A.curve.N) := by
  have := locallyConnected A
  have := finite_connectedComponents A.curve.N
  rw [← Nat.card_range_of_injective (φ_injective A K), Set.Nat.card_coe_set_eq, range_φ, add_comm,
    ← Set.ncard_singleton K]
  exact Set.ncard_add_ncard_compl {K}

theorem sum_genus (hg : stableRange g n) (hK : unstableRational A K) :
    (∑ᶠ L : ConnectedComponents (curveB A K hg hK).N,
      ((curveB A K hg hK).componentGenus L : ℤ)) =
      ∑ᶠ L : ConnectedComponents A.curve.N, (A.curve.componentGenus L : ℤ) := by
  have h1 : (∑ᶠ L : ConnectedComponents (curveB A K hg hK).N,
      ((curveB A K hg hK).componentGenus L : ℤ)) =
      ∑ᶠ L : ConnectedComponents (U A K), (A.curve.componentGenus (φ A K L) : ℤ) :=
    finsum_congr fun L => by rw [genus_φ A K hg hK L]
  rw [h1, ← finsum_mem_range (f := fun L => (A.curve.componentGenus L : ℤ)) (φ_injective A K),
    finsum_mem_def]
  refine finsum_congr fun L => ?_
  by_cases hL : L ∈ Set.range (φ A K)
  · rw [Set.indicator_of_mem hL]
  · rw [Set.indicator_of_not_mem hL]
    rw [range_φ] at hL
    have : L = K := not_not.1 hL
    rw [this, hK.1]
    rfl

/-! ### Nodes -/

theorem card_nodes (hg : stableRange g n) (hK : unstableRational A K) :
    (curveB A K hg hK).nodes.ncard + 1 = A.curve.nodes.ncard := by
  obtain ⟨c0, d0, hc0, hd0, hcd0⟩ := exists_exit A K hg hK
  have hfin : A.curve.nodes.Finite := A.curve.nodes_finite
  have hfinB : (curveB A K hg hK).nodes.Finite := (curveB A K hg hK).nodes_finite
  have hd0T : d0 ∈ T A K := ⟨hd0, ⟨c0, hc0, hcd0⟩⟩
  have hTfin : (T A K).Finite := by
    refine (A.curve.branchPoints_finite).subset fun t ht => ?_
    obtain ⟨e, _, hne, h⟩ := attach A K ht
    exact ⟨e, hne.symm, h.symm⟩
  have hTpos : 0 < (T A K).ncard := (Set.ncard_pos hTfin).2 ⟨d0, hd0T⟩
  have hTle : (T A K).ncard ≤ 2 := by
    by_contra h
    obtain ⟨x, hx, y, hy, z, hz, hxy, hxz, hyz⟩ := (Set.two_lt_ncard hTfin).1 (not_le.1 h)
    rcases T_le A K hK hx hy hz with h | h | h
    · exact hxy h
    · exact hxz h
    · exact hyz h
  -- nodes on the contracted component correspond to attaching points
  have himg : A.curve.ν '' T A K = A.curve.nodes ∩ S A K := by
    ext c
    constructor
    · rintro ⟨t, ht, rfl⟩
      obtain ⟨e, _, hne, h⟩ := attach A K ht
      exact ⟨⟨e, t, hne, h, rfl⟩, ht.2⟩
    · rintro ⟨⟨a, b, hne, ha, hb⟩, e, he, hec⟩
      have : ∃ t, t ≠ e ∧ A.curve.ν t = c := by
        by_cases hae : a = e
        · exact ⟨b, fun h => hne (hae.trans h.symm), hb⟩
        · exact ⟨a, hae, ha⟩
      obtain ⟨t, hte, htc⟩ := this
      have htE : t ∉ E A K := fun htE =>
        no_self A K hg hK htE he hte (htc.trans hec.symm)
      exact ⟨t, ⟨htE, ⟨e, he, hec.trans htc.symm⟩⟩, htc⟩
  have hinj : Set.InjOn A.curve.ν (T A K) := by
    intro s hs t ht h
    obtain ⟨e, _, hne, hes⟩ := attach A K hs
    have hne' : e ≠ t := fun het => ht.1 (by
      obtain ⟨e', he', _, _⟩ := attach A K hs
      rw [← het]
      assumption)
    rcases A.curve.fibre_le_two e s t hes (hes.trans h) with h1 | h1 | h1
    · exact absurd h1 hne
    · exact absurd h1 hne'
    · exact h1
  have hsplit := Set.ncard_inter_add_ncard_diff_eq_ncard A.curve.nodes (S A K) hfin
  rw [← himg, Set.ncard_image_of_injOn hinj] at hsplit
  set q : Collapse (S A K) := mkC (S A K) (A.curve.ν d0) with hq
  -- the nodes of the new curve
  have hnodes : (curveB A K hg hK).nodes \ {q} = mkC (S A K) '' (A.curve.nodes \ S A K) := by
    ext c
    constructor
    · rintro ⟨⟨a, b, hne, ha, hb⟩, hcq⟩
      rcases (mkC_eq_iff (S A K)).1 (ha.trans hb.symm) with h | ⟨h, _⟩
      · refine ⟨A.curve.ν a.val, ⟨⟨a.val, b.val, fun e => hne (Subtype.ext e), rfl, h.symm⟩,
          fun hS => hcq ?_⟩, ha⟩
        exact ha.symm.trans ((mkC_eq_iff (S A K)).2 (Or.inr ⟨hS, hd0T.2⟩))
      · exact absurd (ha.symm.trans ((mkC_eq_iff (S A K)).2 (Or.inr ⟨h, hd0T.2⟩))) hcq
    · rintro ⟨x, ⟨⟨a, b, hne, ha, hb⟩, hxS⟩, rfl⟩
      have haE : a ∉ E A K := fun h => hxS ⟨a, h, ha⟩
      have hbE : b ∉ E A K := fun h => hxS ⟨b, h, hb⟩
      refine ⟨⟨⟨a, haE⟩, ⟨b, hbE⟩, fun h => hne (congrArg Subtype.val h),
        congrArg (mkC (S A K)) ha, congrArg (mkC (S A K)) hb⟩, fun h => ?_⟩
      rcases (mkC_eq_iff (S A K)).1 h with h | ⟨h, _⟩
      · exact hxS (h ▸ hd0T.2)
      · exact hxS h
  have hinj2 : Set.InjOn (mkC (S A K)) (A.curve.nodes \ S A K) := by
    intro x hx y _ h
    rcases (mkC_eq_iff (S A K)).1 h with h | ⟨h, _⟩
    · exact h
    · exact absurd h hx.2
  have hBsplit : ((curveB A K hg hK).nodes \ {q}).ncard = (A.curve.nodes \ S A K).ncard := by
    rw [hnodes, Set.ncard_image_of_injOn hinj2]
  have hqiff : q ∈ (curveB A K hg hK).nodes ↔ 1 < (T A K).ncard := by
    rw [Set.one_lt_ncard hTfin]
    constructor
    · rintro ⟨a, b, hne, ha, hb⟩
      have mem : ∀ u : U A K, νB A K u = q → u.val ∈ T A K := by
        intro u hu
        refine ⟨u.property, ?_⟩
        rcases (mkC_eq_iff (S A K)).1 hu with h | ⟨h, _⟩
        · rw [h]
          exact hd0T.2
        · exact h
      exact ⟨a.val, mem a ha, b.val, mem b hb, fun e => hne (Subtype.ext e)⟩
    · rintro ⟨a, ha, b, hb, hne⟩
      exact ⟨⟨a, ha.1⟩, ⟨b, hb.1⟩, fun h => hne (congrArg Subtype.val h),
        (mkC_eq_iff (S A K)).2 (Or.inr ⟨ha.2, hd0T.2⟩),
        (mkC_eq_iff (S A K)).2 (Or.inr ⟨hb.2, hd0T.2⟩)⟩
  by_cases h2 : 1 < (T A K).ncard
  · have := Set.ncard_diff_singleton_add_one (hqiff.2 h2) hfinB
    omega
  · have hq' : q ∉ (curveB A K hg hK).nodes := fun h => h2 (hqiff.1 h)
    rw [Set.diff_singleton_eq_self hq'] at hBsplit
    omega

/-! ### The contraction -/

/-- The contracted marked curve. -/
def markedB (hg : stableRange g n) (hK : unstableRational A K) : MarkedCurve g n where
  curve := curveB A K hg hK
  mark i := mkC (S A K) (A.mark i)
  legal := by
    obtain ⟨c0, d0, hc0, hd0, hcd0⟩ := exists_exit A K hg hK
    have hc0d0 : c0 ≠ d0 := fun e => hd0 (e ▸ hc0)
    have hc0s := branch_special A K hc0 hc0d0 hcd0
    -- a mark on the contracted component
    have onE : ∀ i, A.mark i ∈ S A K → ∃ e ∈ E A K, A.curve.ν e = A.mark i ∧
        e ∈ specialOn A K ∧ ∀ x y : A.curve.N, x ≠ y → A.curve.ν x = A.curve.ν y → e ≠ x := by
      rintro i ⟨e, he, h⟩
      refine ⟨e, he, h, ⟨he, Or.inr ⟨i, h.symm⟩⟩, fun x y hxy hv hex => ?_⟩
      exact A.legal.2 i ⟨x, y, hxy, by rw [← hex, h], by rw [← hv, ← hex, h]⟩
    refine ⟨fun i j h => ?_, ?_⟩
    · rcases (mkC_eq_iff (S A K)).1 h with h | ⟨hi, hj⟩
      · exact A.legal.1 h
      · by_contra hij
        obtain ⟨ei, _, hei, hsi, nbi⟩ := onE i hi
        obtain ⟨ej, _, hej, hsj, nbj⟩ := onE j hj
        refine no_three A K hK hsi hsj hc0s ?_ (nbi c0 d0 hc0d0 hcd0) (nbj c0 d0 hc0d0 hcd0)
        intro e
        exact hij (A.legal.1 (by rw [← hei, ← hej, e]))
    · rintro i ⟨a, b, hne, ha, hb⟩
      by_cases hi : A.mark i ∈ S A K
      · have mem : ∀ u : U A K, νB A K u = mkC (S A K) (A.mark i) → u.val ∈ T A K := by
          intro u hu
          refine ⟨u.property, ?_⟩
          rcases (mkC_eq_iff (S A K)).1 hu with h | ⟨h, _⟩
          · rw [h]
            exact hi
          · exact h
        have ha' := mem a ha
        have hb' := mem b hb
        obtain ⟨ea, hea, na, va⟩ := attach A K ha'
        obtain ⟨eb, heb, nb, vb⟩ := attach A K hb'
        obtain ⟨ei, _, _, hsi, nbi⟩ := onE i hi
        refine no_three A K hK hsi (branch_special A K hea na va) (branch_special A K heb nb vb)
          (nbi ea a.val na va) (nbi eb b.val nb vb) ?_
        intro e
        rcases A.curve.fibre_le_two ea a.val b.val va (e ▸ vb) with h | h | h
        · exact na h
        · exact nb (e ▸ h)
        · exact hne (Subtype.ext h)
      · have lit : ∀ u : U A K, νB A K u = mkC (S A K) (A.mark i) → A.curve.ν u.val = A.mark i := by
          intro u hu
          rcases (mkC_eq_iff (S A K)).1 hu with h | ⟨_, h⟩
          · exact h
          · exact absurd h hi
        exact A.legal.2 i ⟨a.val, b.val, fun e => hne (Subtype.ext e), lit a ha, lit b hb⟩
  genus_eq := by
    have h1 := sum_genus A K hg hK
    have h2 := card_nodes A K hg hK
    have h3 := card_components A K
    have h := A.genus_eq
    unfold NodalCurve.arithmeticGenus NodalCurve.numNodes NodalCurve.numComponents at h ⊢
    have h3' : Nat.card (ConnectedComponents (curveB A K hg hK).N) + 1 =
        Nat.card (ConnectedComponents A.curve.N) := h3
    rw [h1]
    omega

/-- An unstable rational component can be contracted in the stable range, and this removes one
component of the normalization. -/
theorem contractUnstableComponent (g n : ℕ) (hg : stableRange g n) (A : MarkedCurve g n)
    (K : ConnectedComponents A.curve.N) (hK : unstableRational A K) :
    ∃ (B : MarkedCurve g n) (p : A.curve.C → B.curve.C), ContractsOne A B p ∧
      Nat.card (ConnectedComponents B.curve.N) < Nat.card (ConnectedComponents A.curve.N) := by
  refine ⟨markedB A K hg hK, mkC (S A K), ?_, ?_⟩
  swap
  · have h : Nat.card (ConnectedComponents (markedB A K hg hK).curve.N) + 1 =
        Nat.card (ConnectedComponents A.curve.N) := card_components A K
    omega
  obtain ⟨c0, d0, _, hd0, _⟩ := exists_exit A K hg hK
  let u0 : U A K := ⟨d0, hd0⟩
  classical
  let f : A.curve.N → U A K := fun x => if h : x ∈ U A K then ⟨x, h⟩ else u0
  have hf : ∀ u : U A K, f u.val = u := fun u => dif_pos u.property
  refine ⟨isQuotientMap_mkC (S A K), fun _ => rfl, K, hK, ?_, ?_⟩
  · intro x y
    exact mkC_eq_iff (S A K)
  refine ⟨f, fun u : U A K => u.val, ?_, ?_, ?_, ?_⟩
  · intro x hx
    have h1 : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (fun u : U A K => f u.val) ⟨x, hx⟩ := by
      have he : (fun u : U A K => f u.val) = id := funext hf
      rw [he]
      exact contMDiffAt_id
    exact (contMDiffAt_subtype_iff.1 h1).contMDiffWithinAt
  · exact contMDiff_subtype_val
  · exact fun u => ⟨u.property, hf u⟩
  · intro x hx
    have hfx : f x = ⟨x, hx⟩ := dif_pos hx
    change (f x).val = x ∧ νB A K (f x) = mkC (S A K) (A.curve.ν x)
    rw [hfx]
    exact ⟨rfl, rfl⟩

end ImplicitAtlas.Full.DM.Impl.ElementaryContraction
end

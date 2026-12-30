import ImplicitAtlas.Impl.Full.DM.Uniformization.Basic
import ImplicitAtlas.Impl.Full.DM.StableComponents.Basic
import ImplicitAtlas.Impl.Full.DM.UniversalProjection.Surjectivity.SphereRigidity.Basic
import ImplicitAtlas.Impl.Full.GW.MarkedNodes.Topology

/-!
# Genus-0 Nodal Curve Dual Tree and 3-Mark Stabilization Map

For any connected compact nodal Riemann surface `Γ : GW.NodalCurve` of arithmetic genus `0`:
- every connected component `K` of `Γ.N` has genus `0`, hence is biholomorphic to `AN.RiemannSphere`;
- the dual graph on `V := ConnectedComponents Γ.N` with edge set `Γ.nodes` is a tree:
  `|V| = |Γ.nodes| + 1`, there are no self-loops, and removing any node `c` splits `V` into two
  disjoint complementary half-trees `side hgen ha` and `side hgen hpa` (and splits `Γ.C \ {c}` into
  two disjoint open subsets);
- any three vertices have a unique median component `K₀`, yielding the canonical 3-mark
  stabilization map `threeMarkMap : Γ.C → AN.RiemannSphere` sending three distinct marks
  `(m_i, m_j, m_k)` to `(0, 1, ∞)`, which is continuous, holomorphic on the normalization,
  isomorphism-invariant, monotone (connected preimages of connected sets), injective on `K₀`,
  and constant on every other component.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Filter
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.DM ImplicitAtlas.Full.AN
open ImplicitAtlas.Full.DM.Impl.Uniformization
open ImplicitAtlas.Full.DM.Impl.StableComponents
open ImplicitAtlas.Full.DM.Impl.ElementaryContraction
open ImplicitAtlas.Full.DM.Impl.UniversalProjection.SphereRigidity

namespace ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajDMUnique

/-! ### Section 1: Moving three distinct points on `RiemannSphere` to `(0, 1, ∞)` -/

/-- Any three pairwise distinct points `p, q, r` on `RiemannSphere` can be sent by a unique
biholomorphism to `(0, 1, ∞)`. -/
theorem existsUnique_sphere_normalize_three (p q r : RiemannSphere)
    (hpq : p ≠ q) (hqr : q ≠ r) (hpr : p ≠ r) :
    ∃! ψ : RiemannSphere ≃ₘ^ω⟮𝓘(ℂ, ℂ), 𝓘(ℂ, ℂ)⟯ RiemannSphere,
      ψ p = OnePoint.some 0 ∧ ψ q = OnePoint.some 1 ∧ ψ r = OnePoint.infty := by
  obtain ⟨χ, hχr, hχp⟩ := exists_normalize r p hpr.symm
  have hχq_ne_inf : χ q ≠ OnePoint.infty := fun h =>
    hqr (χ.toEquiv.injective (h.trans hχr.symm))
  obtain ⟨z, hz⟩ := OnePoint.ne_infty_iff_exists.1 hχq_ne_inf
  have hz0 : z ≠ 0 := fun h =>
    hpq (χ.toEquiv.injective (hχp.trans (by rw [h] at hz; exact hz)))
  let ψ : RiemannSphere ≃ₘ^ω⟮𝓘(ℂ, ℂ), 𝓘(ℂ, ℂ)⟯ RiemannSphere :=
    χ.trans (scaleDiffeo z⁻¹ (inv_ne_zero hz0))
  have hψp : ψ p = OnePoint.some 0 := by
    show scaleMap z⁻¹ (χ p) = OnePoint.some 0
    rw [hχp, scaleMap_coe, mul_zero]
  have hψq : ψ q = OnePoint.some 1 := by
    show scaleMap z⁻¹ (χ q) = OnePoint.some 1
    rw [← hz, scaleMap_coe, inv_mul_cancel₀ hz0]
  have hψr : ψ r = OnePoint.infty := by
    show scaleMap z⁻¹ (χ r) = OnePoint.infty
    rw [hχr, scaleMap_infty]
  refine ⟨ψ, ⟨hψp, hψq, hψr⟩, ?_⟩
  intro ψ' ⟨h'p, h'q, h'r⟩
  ext x
  have hfix := riemannSphere_aut_fix_three (ψ.symm.trans ψ')
    (OnePoint.some 0) (OnePoint.some 1) OnePoint.infty
    (fun h => zero_ne_one (OnePoint.coe_injective h))
    (OnePoint.coe_ne_infty 1) (OnePoint.coe_ne_infty 0)
    (by
      change ψ' (ψ.symm (OnePoint.some 0)) = OnePoint.some 0
      calc ψ' (ψ.symm (OnePoint.some 0)) = ψ' (ψ.symm (ψ p)) := by rw [hψp]
        _ = ψ' p := by rw [ψ.symm_apply_apply]
        _ = OnePoint.some 0 := h'p)
    (by
      change ψ' (ψ.symm (OnePoint.some 1)) = OnePoint.some 1
      calc ψ' (ψ.symm (OnePoint.some 1)) = ψ' (ψ.symm (ψ q)) := by rw [hψq]
        _ = ψ' q := by rw [ψ.symm_apply_apply]
        _ = OnePoint.some 1 := h'q)
    (by
      change ψ' (ψ.symm OnePoint.infty) = OnePoint.infty
      calc ψ' (ψ.symm OnePoint.infty) = ψ' (ψ.symm (ψ r)) := by rw [hψr]
        _ = ψ' r := by rw [ψ.symm_apply_apply]
        _ = OnePoint.infty := h'r)
    (ψ x)
  change ψ' (ψ.symm (ψ x)) = ψ x at hfix
  rwa [ψ.symm_apply_apply] at hfix

/-! ### Section 2: Component topology and dual graph combinatorics -/

section DualTree

variable (Γ : NodalCurve)

/-- Every connected component of the normalization `Γ.N` is open. -/
lemma isOpen_connectedComponent_N (x : Γ.N) : IsOpen (connectedComponent x) := by
  rw [isOpen_iff_mem_nhds]
  intro y hy
  let e := chartAt ℂ y
  have hy_src : y ∈ e.source := mem_chart_source ℂ y
  have hy_tgt : e y ∈ e.target := e.map_source hy_src
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.1 e.open_target (e y) hy_tgt
  let U : Set Γ.N := e.source ∩ e ⁻¹' Metric.ball (e y) r
  have hU_open : IsOpen U :=
    e.continuousOn_toFun.isOpen_inter_preimage e.open_source Metric.isOpen_ball
  have hyU : y ∈ U := ⟨hy_src, Metric.mem_ball_self hr_pos⟩
  have hU_eq : U = e.symm '' Metric.ball (e y) r := by
    ext z
    constructor
    · rintro ⟨hz_src, hz_ball⟩
      exact ⟨e z, hz_ball, e.left_inv hz_src⟩
    · rintro ⟨w, hw_ball, rfl⟩
      have hw_tgt : w ∈ e.target := hr_sub hw_ball
      exact ⟨e.map_target hw_tgt, Set.mem_preimage.2 (by rwa [e.right_inv hw_tgt])⟩
  have hU_conn : IsPreconnected U := by
    rw [hU_eq]
    exact (convex_ball (e y) r).isPreconnected.image e.symm
      (e.continuousOn_invFun.mono hr_sub)
  have hU_sub : U ⊆ connectedComponent x := by
    have h1 : U ⊆ connectedComponent y := hU_conn.subset_connectedComponent hyU
    have h2 : connectedComponent x = connectedComponent y := connectedComponent_eq hy
    rwa [← h2] at h1
  exact Filter.mem_of_superset (hU_open.mem_nhds hyU) hU_sub

/-- The set of points of `Γ.N` belonging to connected component `K`. -/
def compSet (K : ConnectedComponents Γ.N) : Set Γ.N :=
  ConnectedComponents.mk ⁻¹' {K}

lemma mem_compSet_iff (K : ConnectedComponents Γ.N) (x : Γ.N) :
    x ∈ compSet Γ K ↔ ConnectedComponents.mk x = K := Iff.rfl

lemma compSet_eq_connectedComponent (x : Γ.N) :
    compSet Γ (ConnectedComponents.mk x) = connectedComponent x := by
  ext y
  simp only [mem_compSet_iff, ConnectedComponents.coe_eq_coe, connectedComponent_eq_iff_mem]

lemma isClopen_compSet (K : ConnectedComponents Γ.N) : IsClopen (compSet Γ K) := by
  obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe K
  rw [compSet_eq_connectedComponent]
  exact ⟨isClosed_connectedComponent, isOpen_connectedComponent_N Γ x⟩

lemma compSet_nonempty (K : ConnectedComponents Γ.N) : (compSet Γ K).Nonempty := by
  obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe K
  exact ⟨x, rfl⟩

lemma isConnected_compSet (K : ConnectedComponents Γ.N) : IsConnected (compSet Γ K) := by
  obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe K
  rw [compSet_eq_connectedComponent]
  exact isConnected_connectedComponent

lemma finite_connectedComponents_N : Finite (ConnectedComponents Γ.N) := by
  have hopen : ∀ K : ConnectedComponents Γ.N, IsOpen (compSet Γ K) := fun K =>
    (isClopen_compSet Γ K).2
  have hcov : (Set.univ : Set Γ.N) ⊆ ⋃ K : ConnectedComponents Γ.N, compSet Γ K :=
    fun x _ => Set.mem_iUnion.2 ⟨ConnectedComponents.mk x, rfl⟩
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover _ hopen hcov
  have hall : ∀ K : ConnectedComponents Γ.N, K ∈ t := by
    intro K
    obtain ⟨x, hx⟩ := ConnectedComponents.surjective_coe K
    obtain ⟨K', hK't, hK'x⟩ := Set.mem_iUnion₂.1 (ht (Set.mem_univ x))
    rwa [hx.symm.trans hK'x]
  letI : Fintype (ConnectedComponents Γ.N) := ⟨t, hall⟩
  infer_instance

/-- Every nonempty proper cut `S` of `ConnectedComponents Γ.N` is crossed by a node of `Γ`. -/
lemma exists_node_crossing_cut (S : Set (ConnectedComponents Γ.N))
    (hSne : S.Nonempty) (hScne : Sᶜ.Nonempty) :
    ∃ a : Γ.N, a ∈ Γ.branchPoints ∧
      ConnectedComponents.mk a ∈ S ∧ ConnectedComponents.mk (Γ.partner a) ∉ S := by
  haveI : Finite (ConnectedComponents Γ.N) := finite_connectedComponents_N Γ
  let A0 : Set Γ.N := ⋃ K ∈ S, compSet Γ K
  let B0 : Set Γ.N := ⋃ K ∈ Sᶜ, compSet Γ K
  have hclosed_union : ∀ T : Set (ConnectedComponents Γ.N),
      IsClosed (⋃ K ∈ T, compSet Γ K) := fun T =>
    T.toFinite.isClosed_biUnion fun K _ => (isClopen_compSet Γ K).1
  have hA_closed : IsClosed (Γ.ν '' A0) := Γ.isClosedMap_ν A0 (hclosed_union S)
  have hB_closed : IsClosed (Γ.ν '' B0) := Γ.isClosedMap_ν B0 (hclosed_union Sᶜ)
  have hA_ne : (Γ.ν '' A0).Nonempty := by
    obtain ⟨K, hKS⟩ := hSne
    obtain ⟨a, ha⟩ := compSet_nonempty Γ K
    exact ⟨Γ.ν a, a, Set.mem_iUnion₂.2 ⟨K, hKS, ha⟩, rfl⟩
  have hB_ne : (Γ.ν '' B0).Nonempty := by
    obtain ⟨K, hKS⟩ := hScne
    obtain ⟨b, hb⟩ := compSet_nonempty Γ K
    exact ⟨Γ.ν b, b, Set.mem_iUnion₂.2 ⟨K, hKS, hb⟩, rfl⟩
  have hAB_univ : (Set.univ : Set Γ.C) ⊆ (Γ.ν '' A0) ∪ (Γ.ν '' B0) := by
    intro c _
    obtain ⟨x, rfl⟩ := Γ.ν_surjective c
    by_cases hx : ConnectedComponents.mk x ∈ S
    · exact Or.inl ⟨x, Set.mem_iUnion₂.2 ⟨ConnectedComponents.mk x, hx, rfl⟩, rfl⟩
    · exact Or.inr ⟨x, Set.mem_iUnion₂.2 ⟨ConnectedComponents.mk x, hx, rfl⟩, rfl⟩
  have hAB_inter : ((Γ.ν '' A0) ∩ (Γ.ν '' B0)).Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    have hcov : (Set.univ : Set Γ.C) ⊆ (Γ.ν '' A0)ᶜ ∪ (Γ.ν '' B0)ᶜ := by
      intro c _
      by_contra hc
      simp only [Set.mem_union, Set.mem_compl_iff, not_or, not_not] at hc
      have : c ∈ (∅ : Set Γ.C) := hempty ▸ hc
      exact this
    have hAc_ne : (Set.univ ∩ (Γ.ν '' A0)ᶜ).Nonempty := by
      obtain ⟨b, hb⟩ := hB_ne
      exact ⟨b, trivial, fun h => by have : b ∈ (∅ : Set Γ.C) := hempty ▸ ⟨h, hb⟩; exact this⟩
    have hBc_ne : (Set.univ ∩ (Γ.ν '' B0)ᶜ).Nonempty := by
      obtain ⟨a, ha⟩ := hA_ne
      exact ⟨a, trivial, fun h => by have : a ∈ (∅ : Set Γ.C) := hempty ▸ ⟨ha, h⟩; exact this⟩
    obtain ⟨c, _, hcA, hcB⟩ := Γ.connected.isPreconnected_univ (Γ.ν '' A0)ᶜ (Γ.ν '' B0)ᶜ
      hA_closed.isOpen_compl hB_closed.isOpen_compl hcov hAc_ne hBc_ne
    rcases hAB_univ (Set.mem_univ c) with hA | hB
    · exact hcA hA
    · exact hcB hB
  obtain ⟨_, ⟨a, haA0, rfl⟩, ⟨b, hbB0, hba⟩⟩ := hAB_inter
  obtain ⟨Ka, hKaS, haKa⟩ := Set.mem_iUnion₂.1 haA0
  obtain ⟨Kb, hKbSc, hbKb⟩ := Set.mem_iUnion₂.1 hbB0
  have haS : ConnectedComponents.mk a ∈ S := by
    change ConnectedComponents.mk a = Ka at haKa
    rwa [haKa]
  have hbSc : ConnectedComponents.mk b ∉ S := by
    change ConnectedComponents.mk b = Kb at hbKb
    rwa [hbKb]
  have hab : a ≠ b := fun h => hbSc (h ▸ haS)
  have hpair : Γ.Paired a b := ⟨hab, hba.symm⟩
  refine ⟨a, ⟨b, hpair⟩, haS, ?_⟩
  rwa [Γ.partner_eq hpair]

/-- Prim-style graph lemma: if every nonempty proper cut of a finite nonempty vertex set `V`
is crossed by some edge in `edges`, then `|V| ≤ edges.card + 1`. -/
lemma card_le_edges_add_one {V E : Type*} [Fintype V] [DecidableEq V] [DecidableEq E]
    [Nonempty V] (edges : Finset E) (u v : E → V)
    (hcut : ∀ S : Finset V, S.Nonempty → Sᶜ.Nonempty →
      ∃ e ∈ edges, (u e ∈ S ∧ v e ∉ S) ∨ (v e ∈ S ∧ u e ∉ S)) :
    Fintype.card V ≤ edges.card + 1 := by
  have hstep : ∀ k : ℕ, 1 ≤ k → k ≤ Fintype.card V →
      ∃ (S : Finset V) (F : Finset E),
        S.card = k ∧ F ⊆ edges ∧ F.card + 1 = k ∧ ∀ e ∈ F, u e ∈ S ∧ v e ∈ S := by
    intro k hk1 hkle
    induction k with
    | zero => omega
    | succ m ih =>
      by_cases hm : m = 0
      · subst hm
        obtain ⟨v0⟩ := ‹Nonempty V›
        exact ⟨{v0}, ∅, Finset.card_singleton v0, Finset.empty_subset _, rfl,
          fun _ h => False.elim (Finset.not_mem_empty _ h)⟩
      · obtain ⟨S, F, hScard, hFsub, hFcard, hFinv⟩ := ih (by omega) (by omega)
        have hSne : S.Nonempty := Finset.card_pos.1 (by omega)
        have hScne : Sᶜ.Nonempty := by
          rw [← Finset.card_pos, Finset.card_compl]; omega
        obtain ⟨e, he_edges, he_cut⟩ := hcut S hSne hScne
        have he_notF : e ∉ F := by
          intro heF
          have ⟨huS, hvS⟩ := hFinv e heF
          rcases he_cut with ⟨_, hv⟩ | ⟨_, hu⟩
          · exact hv hvS
          · exact hu huS
        rcases he_cut with ⟨huS, hvS⟩ | ⟨hvS, huS⟩
        · refine ⟨insert (v e) S, insert e F, ?_, Finset.insert_subset he_edges hFsub, ?_, ?_⟩
          · rw [Finset.card_insert_of_not_mem hvS, hScard]
          · rw [Finset.card_insert_of_not_mem he_notF]; omega
          · intro e' he'
            rcases Finset.mem_insert.1 he' with rfl | he'F
            · exact ⟨Finset.mem_insert_of_mem huS, Finset.mem_insert_self _ _⟩
            · exact ⟨Finset.mem_insert_of_mem (hFinv e' he'F).1,
                Finset.mem_insert_of_mem (hFinv e' he'F).2⟩
        · refine ⟨insert (u e) S, insert e F, ?_, Finset.insert_subset he_edges hFsub, ?_, ?_⟩
          · rw [Finset.card_insert_of_not_mem huS, hScard]
          · rw [Finset.card_insert_of_not_mem he_notF]; omega
          · intro e' he'
            rcases Finset.mem_insert.1 he' with rfl | he'F
            · exact ⟨Finset.mem_insert_self _ _, Finset.mem_insert_of_mem hvS⟩
            · exact ⟨Finset.mem_insert_of_mem (hFinv e' he'F).1,
                Finset.mem_insert_of_mem (hFinv e' he'F).2⟩
  obtain ⟨_, F, _, hFsub, hFcard, _⟩ := hstep (Fintype.card V) Fintype.card_pos le_rfl
  have hFle : F.card ≤ edges.card := Finset.card_le_card hFsub
  omega

lemma numComponents_le_numNodes_add_one : Γ.numComponents ≤ Γ.numNodes + 1 := by
  classical
  haveI : Finite (ConnectedComponents Γ.N) := finite_connectedComponents_N Γ
  letI : Fintype (ConnectedComponents Γ.N) := Fintype.ofFinite _
  haveI : Nonempty Γ.C := Γ.connected.toNonempty
  haveI : Nonempty Γ.N := by
    obtain ⟨c⟩ := ‹Nonempty Γ.C›
    exact ⟨(Γ.ν_surjective c).choose⟩
  haveI : Nonempty (ConnectedComponents Γ.N) := ⟨ConnectedComponents.mk (Classical.arbitrary Γ.N)⟩
  let edges : Finset Γ.C := Γ.nodes_finite.toFinset
  let u : Γ.C → ConnectedComponents Γ.N := fun c =>
    if h : c ∈ Γ.nodes then ConnectedComponents.mk (Classical.choose h) else Classical.arbitrary _
  let v : Γ.C → ConnectedComponents Γ.N := fun c =>
    if h : c ∈ Γ.nodes then ConnectedComponents.mk (Γ.partner (Classical.choose h))
    else Classical.arbitrary _
  have hcut : ∀ S : Finset (ConnectedComponents Γ.N), S.Nonempty → Sᶜ.Nonempty →
      ∃ c ∈ edges, (u c ∈ S ∧ v c ∉ S) ∨ (v c ∈ S ∧ u c ∉ S) := by
    intro S hSne hScne
    have hSne' : (S : Set (ConnectedComponents Γ.N)).Nonempty := Finset.coe_nonempty.2 hSne
    have hScne' : (S : Set (ConnectedComponents Γ.N))ᶜ.Nonempty := by
      obtain ⟨K, hK⟩ := hScne
      exact ⟨K, Finset.mem_compl.1 hK⟩
    obtain ⟨a, ha_br, haS, hpaS⟩ := exists_node_crossing_cut Γ (S : Set _) hSne' hScne'
    have hc_node : Γ.ν a ∈ Γ.nodes :=
      ⟨a, Γ.partner a, (Γ.paired_partner ha_br).1, rfl, (Γ.paired_partner ha_br).2.symm⟩
    refine ⟨Γ.ν a, (Set.Finite.mem_toFinset Γ.nodes_finite).2 hc_node, ?_⟩
    set a0 : Γ.N := Classical.choose hc_node
    obtain ⟨b0, hab0, ha0ν, hb0ν⟩ := Classical.choose_spec hc_node
    have hu : u (Γ.ν a) = ConnectedComponents.mk a0 := dif_pos hc_node
    have hv : v (Γ.ν a) = ConnectedComponents.mk (Γ.partner a0) := dif_pos hc_node
    have ha0_br : a0 ∈ Γ.branchPoints := ⟨b0, hab0, ha0ν.trans hb0ν.symm⟩
    rw [hu, hv]
    rcases Γ.fibre_le_two a0 (Γ.partner a0) a (Γ.paired_partner ha0_br).2 ha0ν with h1 | h2 | h3
    · exact absurd h1 (Γ.paired_partner ha0_br).1
    · rw [h2]; exact Or.inl ⟨haS, hpaS⟩
    · have hpa' : Γ.partner a = a0 := by rw [← h3, Γ.partner_partner]
      rw [h3, ← hpa']
      exact Or.inr ⟨haS, hpaS⟩
  have hbound := card_le_edges_add_one edges u v hcut
  have hcomp : Γ.numComponents = Fintype.card (ConnectedComponents Γ.N) := Nat.card_eq_fintype_card
  have hnodes : Γ.numNodes = edges.card := Set.ncard_eq_toFinset_card Γ.nodes Γ.nodes_finite
  rw [hcomp, hnodes]
  exact hbound

/-! ### Section 3: Genus-0 dual tree and half-trees `side` -/

variable {Γ}

lemma genus0_componentGenus_eq_zero (hgen : Γ.arithmeticGenus = 0)
    (K : ConnectedComponents Γ.N) : Γ.componentGenus K = 0 := by
  haveI : Finite (ConnectedComponents Γ.N) := finite_connectedComponents_N Γ
  letI : Fintype (ConnectedComponents Γ.N) := Fintype.ofFinite _
  unfold NodalCurve.arithmeticGenus at hgen
  have hgraph : (Γ.numComponents : ℤ) ≤ (Γ.numNodes : ℤ) + 1 := by
    exact_mod_cast numComponents_le_numNodes_add_one Γ
  have hsum_le : (∑ᶠ L : ConnectedComponents Γ.N, (Γ.componentGenus L : ℤ)) ≤ 0 := by
    linarith only [hgen, hgraph]
  have hterm_le : (Γ.componentGenus K : ℤ) ≤
      ∑ᶠ L : ConnectedComponents Γ.N, (Γ.componentGenus L : ℤ) := by
    rw [finsum_eq_sum_of_fintype]
    exact Finset.single_le_sum (fun L _ => Int.natCast_nonneg (Γ.componentGenus L)) (Finset.mem_univ K)
  have h0 : (Γ.componentGenus K : ℤ) = 0 := le_antisymm (hterm_le.trans hsum_le) (Int.natCast_nonneg _)
  exact_mod_cast h0

lemma genus0_numComponents_eq (hgen : Γ.arithmeticGenus = 0) :
    Γ.numComponents = Γ.numNodes + 1 := by
  haveI : Finite (ConnectedComponents Γ.N) := finite_connectedComponents_N Γ
  letI : Fintype (ConnectedComponents Γ.N) := Fintype.ofFinite _
  have hsum : (∑ᶠ L : ConnectedComponents Γ.N, (Γ.componentGenus L : ℤ)) = 0 := by
    rw [finsum_eq_sum_of_fintype]
    exact Finset.sum_eq_zero fun L _ => by rw [genus0_componentGenus_eq_zero hgen L]; rfl
  unfold NodalCurve.arithmeticGenus at hgen
  rw [hsum, zero_add] at hgen
  have h : (Γ.numComponents : ℤ) = (Γ.numNodes : ℤ) + 1 := by linarith only [hgen]
  exact_mod_cast h

/-- Every connected component of a genus-0 nodal curve is biholomorphic to `RiemannSphere`. -/
lemma genus0_component_uniformization (hgen : Γ.arithmeticGenus = 0)
    (K : ConnectedComponents Γ.N) :
    let U : TopologicalSpace.Opens Γ.N := ⟨compSet Γ K, (isClopen_compSet Γ K).2⟩
    Nonempty (U ≃ₘ^ω⟮𝓘(ℂ, ℂ), 𝓘(ℂ, ℂ)⟯ AN.RiemannSphere) := by
  intro U
  haveI : CompactSpace U := isCompact_iff_compactSpace.1 (isClopen_compSet Γ K).1.isCompact
  haveI : ConnectedSpace U := isConnected_iff_connectedSpace.1 (isConnected_compSet Γ K)
  exact genusZeroUniformization U (genus0_componentGenus_eq_zero hgen K)

/-- For a genus-0 nodal curve, removing any single node `Γ.ν a` disconnects the dual graph into
two complementary half-trees. -/
lemma genus0_exists_unique_cut (hgen : Γ.arithmeticGenus = 0)
    {a : Γ.N} (ha : a ∈ Γ.branchPoints) :
    ∃ S : Set (ConnectedComponents Γ.N),
      ConnectedComponents.mk a ∉ S ∧
      ConnectedComponents.mk (Γ.partner a) ∈ S ∧
      ∀ x : Γ.N, x ∈ Γ.branchPoints →
        ConnectedComponents.mk x ∈ S → ConnectedComponents.mk (Γ.partner x) ∉ S →
        x = Γ.partner a := by
  classical
  haveI : Finite (ConnectedComponents Γ.N) := finite_connectedComponents_N Γ
  letI : Fintype (ConnectedComponents Γ.N) := Fintype.ofFinite _
  haveI : Nonempty Γ.C := Γ.connected.toNonempty
  haveI : Nonempty Γ.N := ⟨a⟩
  haveI : Nonempty (ConnectedComponents Γ.N) := ⟨ConnectedComponents.mk a⟩
  let c : Γ.C := Γ.ν a
  have hc : c ∈ Γ.nodes := ⟨a, Γ.partner a, (Γ.paired_partner ha).1, rfl, (Γ.paired_partner ha).2.symm⟩
  let edges : Finset Γ.C := Γ.nodes_finite.toFinset
  have hc_mem : c ∈ edges := (Set.Finite.mem_toFinset Γ.nodes_finite).2 hc
  let edges' : Finset Γ.C := edges.erase c
  let u : Γ.C → ConnectedComponents Γ.N := fun d =>
    if h : d ∈ Γ.nodes then ConnectedComponents.mk (Classical.choose h) else Classical.arbitrary _
  let v : Γ.C → ConnectedComponents Γ.N := fun d =>
    if h : d ∈ Γ.nodes then ConnectedComponents.mk (Γ.partner (Classical.choose h))
    else Classical.arbitrary _
  have hnot_cut : ¬ ∀ S : Finset (ConnectedComponents Γ.N), S.Nonempty → Sᶜ.Nonempty →
      ∃ d ∈ edges', (u d ∈ S ∧ v d ∉ S) ∨ (v d ∈ S ∧ u d ∉ S) := by
    intro hcut'
    have hle := card_le_edges_add_one edges' u v hcut'
    have hcard_e' : edges'.card + 1 = edges.card := Finset.card_erase_add_one hc_mem
    have hcomp : Γ.numComponents = Fintype.card (ConnectedComponents Γ.N) := Nat.card_eq_fintype_card
    have hnodes : Γ.numNodes = edges.card := Set.ncard_eq_toFinset_card Γ.nodes Γ.nodes_finite
    have heq := genus0_numComponents_eq hgen
    omega
  push_neg at hnot_cut
  obtain ⟨S0, hS0ne, hS0cne, hS0nocross⟩ := hnot_cut
  have honly_c : ∀ x : Γ.N, x ∈ Γ.branchPoints →
      (ConnectedComponents.mk x ∈ S0 ∧ ConnectedComponents.mk (Γ.partner x) ∉ S0) →
      Γ.ν x = c := by
    intro x hx ⟨hxS, hpxS⟩
    by_contra hne
    have hxn : Γ.ν x ∈ Γ.nodes :=
      ⟨x, Γ.partner x, (Γ.paired_partner hx).1, rfl, (Γ.paired_partner hx).2.symm⟩
    have hx_mem : Γ.ν x ∈ edges' :=
      Finset.mem_erase.2 ⟨hne, (Set.Finite.mem_toFinset Γ.nodes_finite).2 hxn⟩
    have hno := hS0nocross (Γ.ν x) hx_mem
    set x0 : Γ.N := Classical.choose hxn
    obtain ⟨y0, hxy0, hx0ν, hy0ν⟩ := Classical.choose_spec hxn
    have hu : u (Γ.ν x) = ConnectedComponents.mk x0 := dif_pos hxn
    have hv : v (Γ.ν x) = ConnectedComponents.mk (Γ.partner x0) := dif_pos hxn
    have hx0_br : x0 ∈ Γ.branchPoints := ⟨y0, hxy0, hx0ν.trans hy0ν.symm⟩
    rw [hu, hv] at hno
    rcases Γ.fibre_le_two x0 (Γ.partner x0) x (Γ.paired_partner hx0_br).2 hx0ν with h1 | h2 | h3
    · exact absurd h1 (Γ.paired_partner hx0_br).1
    · rw [h2] at hno; exact hpxS (hno.1 hxS)
    · have hpx : Γ.partner x = x0 := by rw [← h3, Γ.partner_partner]
      rw [h3, ← hpx] at hno
      exact hpxS (hno.2 hxS)
  obtain ⟨x, hx_br, hxS, hpxS⟩ := exists_node_crossing_cut Γ (S0 : Set _)
    (Finset.coe_nonempty.2 hS0ne)
    (by obtain ⟨K, hK⟩ := hS0cne; exact ⟨K, Finset.mem_compl.1 hK⟩)
  have hxc : Γ.ν x = c := honly_c x hx_br ⟨hxS, hpxS⟩
  rcases Γ.fibre_le_two a (Γ.partner a) x (Γ.paired_partner ha).2 hxc.symm with h1 | h2 | h3
  · exact absurd h1 (Γ.paired_partner ha).1
  · subst h2
    refine ⟨(S0 : Set _)ᶜ, by simp only [Set.mem_compl_iff, not_not]; exact hxS, hpxS, ?_⟩
    intro y hy hyS hpyS
    have hpyS0 : ConnectedComponents.mk (Γ.partner y) ∈ S0 := by
      simpa only [Set.mem_compl_iff, not_not] using hpyS
    have hpy_br : Γ.partner y ∈ Γ.branchPoints := ⟨y, (Γ.paired_partner hy).symm⟩
    have hy_eq : Γ.ν (Γ.partner y) = c :=
      honly_c (Γ.partner y) hpy_br ⟨hpyS0, by rwa [Γ.partner_partner]⟩
    rw [Γ.ν_partner] at hy_eq
    rcases Γ.fibre_le_two a (Γ.partner a) y (Γ.paired_partner ha).2 hy_eq.symm with h4 | h5 | h6
    · exact absurd h4 (Γ.paired_partner ha).1
    · subst h5; exact absurd hxS hyS
    · exact h6.symm
  · have hpa : Γ.partner x = a := by rw [← h3, Γ.partner_partner]
    refine ⟨(S0 : Set _), hpa ▸ hpxS, h3 ▸ hxS, ?_⟩
    intro y hy hyS hpyS
    have hy_eq : Γ.ν y = c := honly_c y hy ⟨hyS, hpyS⟩
    rcases Γ.fibre_le_two a (Γ.partner a) y (Γ.paired_partner ha).2 hy_eq.symm with h4 | h5 | h6
    · exact absurd h4 (Γ.paired_partner ha).1
    · subst h5; exact absurd hyS (hpa ▸ hpxS)
    · exact h6.symm

lemma genus0_no_self_loop (hgen : Γ.arithmeticGenus = 0)
    {a : Γ.N} (ha : a ∈ Γ.branchPoints) :
    ConnectedComponents.mk a ≠ ConnectedComponents.mk (Γ.partner a) := by
  obtain ⟨S, haS, hpaS, _⟩ := genus0_exists_unique_cut hgen ha
  intro heq
  exact haS (heq ▸ hpaS)

lemma genus0_cut_unique (_hgen : Γ.arithmeticGenus = 0)
    {a : Γ.N} (_ha : a ∈ Γ.branchPoints)
    {S₁ S₂ : Set (ConnectedComponents Γ.N)}
    (h1a : ConnectedComponents.mk a ∉ S₁) (h1p : ConnectedComponents.mk (Γ.partner a) ∈ S₁)
    (h1u : ∀ x ∈ Γ.branchPoints, ConnectedComponents.mk x ∈ S₁ →
      ConnectedComponents.mk (Γ.partner x) ∉ S₁ → x = Γ.partner a)
    (h2a : ConnectedComponents.mk a ∉ S₂) (h2p : ConnectedComponents.mk (Γ.partner a) ∈ S₂)
    (h2u : ∀ x ∈ Γ.branchPoints, ConnectedComponents.mk x ∈ S₂ →
      ConnectedComponents.mk (Γ.partner x) ∉ S₂ → x = Γ.partner a) :
    S₁ = S₂ := by
  have hsub : ∀ (A B : Set (ConnectedComponents Γ.N)),
      ConnectedComponents.mk a ∉ A → ConnectedComponents.mk (Γ.partner a) ∈ A →
      (∀ x ∈ Γ.branchPoints, ConnectedComponents.mk x ∈ A →
        ConnectedComponents.mk (Γ.partner x) ∉ A → x = Γ.partner a) →
      ConnectedComponents.mk a ∉ B → ConnectedComponents.mk (Γ.partner a) ∈ B →
      (∀ x ∈ Γ.branchPoints, ConnectedComponents.mk x ∈ B →
        ConnectedComponents.mk (Γ.partner x) ∉ B → x = Γ.partner a) →
      A ⊆ B := by
    intro A B hAa hAp hAu hBa hBp hBu
    by_contra hnot
    obtain ⟨K, hKA, hKB⟩ := Set.not_subset.1 hnot
    let D : Set (ConnectedComponents Γ.N) := A \ B
    have hDne : D.Nonempty := ⟨K, hKA, hKB⟩
    have hDcne : Dᶜ.Nonempty := ⟨ConnectedComponents.mk (Γ.partner a), fun h => h.2 hBp⟩
    obtain ⟨x, hx_br, hxD, hpxD⟩ := exists_node_crossing_cut Γ D hDne hDcne
    by_cases hpxA : ConnectedComponents.mk (Γ.partner x) ∈ A
    · have hpxB : ConnectedComponents.mk (Γ.partner x) ∈ B := by
        by_contra hnotB; exact hpxD ⟨hpxA, hnotB⟩
      have hpx_br : Γ.partner x ∈ Γ.branchPoints := ⟨x, (Γ.paired_partner hx_br).symm⟩
      have hpx_eq : Γ.partner x = Γ.partner a :=
        hBu (Γ.partner x) hpx_br hpxB (by rw [Γ.partner_partner]; exact hxD.2)
      have hx_eq : x = a := by
        have := congrArg Γ.partner hpx_eq
        rwa [Γ.partner_partner, Γ.partner_partner] at this
      exact hAa (hx_eq ▸ hxD.1)
    · have hx_eq : x = Γ.partner a := hAu x hx_br hxD.1 hpxA
      exact hxD.2 (hx_eq ▸ hBp)
  exact Set.Subset.antisymm (hsub S₁ S₂ h1a h1p h1u h2a h2p h2u)
    (hsub S₂ S₁ h2a h2p h2u h1a h1p h1u)

/-- The canonical half-tree `side hgen ha` of components strictly beyond branch point `a`. -/
def side (hgen : Γ.arithmeticGenus = 0) {a : Γ.N} (ha : a ∈ Γ.branchPoints) :
    Set (ConnectedComponents Γ.N) :=
  Classical.choose (genus0_exists_unique_cut hgen ha)

lemma side_spec (hgen : Γ.arithmeticGenus = 0) {a : Γ.N} (ha : a ∈ Γ.branchPoints) :
    ConnectedComponents.mk a ∉ side hgen ha ∧
    ConnectedComponents.mk (Γ.partner a) ∈ side hgen ha ∧
    ∀ x : Γ.N, x ∈ Γ.branchPoints →
      ConnectedComponents.mk x ∈ side hgen ha →
      ConnectedComponents.mk (Γ.partner x) ∉ side hgen ha →
      x = Γ.partner a :=
  Classical.choose_spec (genus0_exists_unique_cut hgen ha)

lemma partner_mem_branchPoints {a : Γ.N} (ha : a ∈ Γ.branchPoints) :
    Γ.partner a ∈ Γ.branchPoints := ⟨a, (Γ.paired_partner ha).symm⟩

lemma side_partner (hgen : Γ.arithmeticGenus = 0) {a : Γ.N} (ha : a ∈ Γ.branchPoints) :
    side hgen (partner_mem_branchPoints ha) = (side hgen ha)ᶜ := by
  have hpa := partner_mem_branchPoints ha
  have hs := side_spec hgen ha
  have hsp := side_spec hgen hpa
  refine genus0_cut_unique hgen hpa hsp.1 hsp.2.1 hsp.2.2 ?_ ?_ ?_
  · simp only [Set.mem_compl_iff, not_not]; exact hs.2.1
  · rw [Γ.partner_partner]; exact hs.1
  · intro x hx hxS hpxS
    have hpx_mem : ConnectedComponents.mk (Γ.partner x) ∈ side hgen ha := by
      simpa only [Set.mem_compl_iff, not_not] using hpxS
    have hpx_eq : Γ.partner x = Γ.partner a :=
      hs.2.2 (Γ.partner x) (partner_mem_branchPoints hx) hpx_mem (by rw [Γ.partner_partner]; exact hxS)
    have := congrArg Γ.partner hpx_eq
    rwa [Γ.partner_partner] at this

/-- Two distinct branch points on the same component have disjoint half-trees. -/
lemma side_disjoint_of_same_comp (hgen : Γ.arithmeticGenus = 0)
    {a b : Γ.N} (ha : a ∈ Γ.branchPoints) (hb : b ∈ Γ.branchPoints)
    (hcomp : ConnectedComponents.mk a = ConnectedComponents.mk b) (hne : a ≠ b) :
    Disjoint (side hgen ha) (side hgen hb) := by
  have hpa_ne_pb : Γ.partner a ≠ Γ.partner b := fun h => by
    have := congrArg Γ.partner h
    rw [Γ.partner_partner, Γ.partner_partner] at this
    exact hne this
  have hD_empty : (side hgen ha ∩ side hgen hb) = ∅ := by
    by_contra hneD
    have hDne : (side hgen ha ∩ side hgen hb).Nonempty := Set.nonempty_iff_ne_empty.2 hneD
    have hDcne : (side hgen ha ∩ side hgen hb)ᶜ.Nonempty :=
      ⟨ConnectedComponents.mk a, fun h => (side_spec hgen ha).1 h.1⟩
    obtain ⟨x, hx_br, hxD, hpxD⟩ :=
      exists_node_crossing_cut Γ (side hgen ha ∩ side hgen hb) hDne hDcne
    by_cases hpxa : ConnectedComponents.mk (Γ.partner x) ∈ side hgen ha
    · have hpxb : ConnectedComponents.mk (Γ.partner x) ∉ side hgen hb := fun h => hpxD ⟨hpxa, h⟩
      have hx_eq : x = Γ.partner b := (side_spec hgen hb).2.2 x hx_br hxD.2 hpxb
      have hpx_eq : Γ.partner x = b := by rw [hx_eq, Γ.partner_partner]
      rw [hpx_eq, ← hcomp] at hpxa
      exact (side_spec hgen ha).1 hpxa
    · have hx_eq : x = Γ.partner a := (side_spec hgen ha).2.2 x hx_br hxD.1 hpxa
      have hpx_eq : Γ.partner x = a := by rw [hx_eq, Γ.partner_partner]
      have hpxb : ConnectedComponents.mk (Γ.partner x) ∉ side hgen hb := by
        rw [hpx_eq, hcomp]; exact (side_spec hgen hb).1
      exact hpa_ne_pb (hx_eq.symm.trans ((side_spec hgen hb).2.2 x hx_br hxD.2 hpxb))
  exact Set.disjoint_iff_inter_eq_empty.2 hD_empty

/-- If `b` sits on the adjacent component `mk (partner a)` and `b ≠ partner a`, then
`side hb ⊂ side ha`. -/
lemma side_ssubset_of_adjacent (hgen : Γ.arithmeticGenus = 0)
    {a b : Γ.N} (ha : a ∈ Γ.branchPoints) (hb : b ∈ Γ.branchPoints)
    (hcomp : ConnectedComponents.mk b = ConnectedComponents.mk (Γ.partner a))
    (hne : b ≠ Γ.partner a) :
    side hgen hb ⊂ side hgen ha := by
  have hdisj := side_disjoint_of_same_comp hgen (partner_mem_branchPoints ha) hb hcomp.symm hne.symm
  rw [side_partner hgen ha] at hdisj
  have hsub : side hgen hb ⊆ side hgen ha := by
    intro K hK
    by_contra hnot
    exact Set.disjoint_left.1 hdisj hnot hK
  exact ⟨hsub, fun hge => (side_spec hgen hb).1 (hge (hcomp ▸ (side_spec hgen ha).2.1))⟩

/-- General laminarity: if `mk b ∈ side ha` and `mk a ∉ side hb`, then `side hb ⊂ side ha`. -/
lemma side_ssubset_of_mem_of_not_mem (hgen : Γ.arithmeticGenus = 0)
    {a b : Γ.N} (ha : a ∈ Γ.branchPoints) (hb : b ∈ Γ.branchPoints)
    (hb_in : ConnectedComponents.mk b ∈ side hgen ha)
    (ha_out : ConnectedComponents.mk a ∉ side hgen hb) :
    side hgen hb ⊂ side hgen ha := by
  have hsub : side hgen hb ⊆ side hgen ha := by
    by_contra hnot
    obtain ⟨K, hKb, hKa⟩ := Set.not_subset.1 hnot
    let D : Set (ConnectedComponents Γ.N) := side hgen hb \ side hgen ha
    have hDne : D.Nonempty := ⟨K, hKb, hKa⟩
    have hDcne : Dᶜ.Nonempty := ⟨ConnectedComponents.mk b, fun h => (side_spec hgen hb).1 h.1⟩
    obtain ⟨x, hx_br, hxD, hpxD⟩ := exists_node_crossing_cut Γ D hDne hDcne
    by_cases hpxb : ConnectedComponents.mk (Γ.partner x) ∈ side hgen hb
    · have hpxa : ConnectedComponents.mk (Γ.partner x) ∈ side hgen ha := by
        by_contra hnotA; exact hpxD ⟨hpxb, hnotA⟩
      have hpx_eq : Γ.partner x = Γ.partner a :=
        (side_spec hgen ha).2.2 (Γ.partner x) (partner_mem_branchPoints hx_br) hpxa
          (by rw [Γ.partner_partner]; exact hxD.2)
      have hx_eq : x = a := by
        have := congrArg Γ.partner hpx_eq
        rwa [Γ.partner_partner, Γ.partner_partner] at this
      exact ha_out (hx_eq ▸ hxD.1)
    · have hx_eq : x = Γ.partner b := (side_spec hgen hb).2.2 x hx_br hxD.1 hpxb
      have hpx_eq : Γ.partner x = b := by rw [hx_eq, Γ.partner_partner]
      have hpx_in_a : ConnectedComponents.mk (Γ.partner x) ∈ side hgen ha := hpx_eq ▸ hb_in
      have hpx_eq' : Γ.partner x = Γ.partner a :=
        (side_spec hgen ha).2.2 (Γ.partner x) (partner_mem_branchPoints hx_br) hpx_in_a
          (by rw [Γ.partner_partner]; exact hxD.2)
      have hba : b = Γ.partner a := hpx_eq.symm.trans hpx_eq'
      have hpba : Γ.partner b = a := by rw [hba, Γ.partner_partner]
      exact ha_out (hpba ▸ (side_spec hgen hb).2.1)
  exact ⟨hsub, fun hge => (side_spec hgen hb).1 (hge hb_in)⟩

/-- From any component `K` toward any distinct component `L`, there is a unique branch point
`a ∈ K` whose half-tree `side a` contains `L`. -/
lemma existsUnique_dir (hgen : Γ.arithmeticGenus = 0)
    (K L : ConnectedComponents Γ.N) (hKL : K ≠ L) :
    ∃! a : Γ.N, ∃ ha : a ∈ Γ.branchPoints,
      ConnectedComponents.mk a = K ∧ L ∈ side hgen ha := by
  let S : Set (ConnectedComponents Γ.N) :=
    {M | M = K ∨ ∃ (a : Γ.N) (ha : a ∈ Γ.branchPoints),
      ConnectedComponents.mk a = K ∧ M ∈ side hgen ha}
  have hL_mem : L ∈ S := by
    by_contra hLnot
    have hSne : S.Nonempty := ⟨K, Or.inl rfl⟩
    have hScne : Sᶜ.Nonempty := ⟨L, hLnot⟩
    obtain ⟨x, hx_br, hxS, hpxS⟩ := exists_node_crossing_cut Γ S hSne hScne
    rcases hxS with hxK | ⟨a, ha_br, haK, hxa⟩
    · exact hpxS (Or.inr ⟨x, hx_br, hxK, (side_spec hgen hx_br).2.1⟩)
    · have hpx_not_side : ConnectedComponents.mk (Γ.partner x) ∉ side hgen ha_br := fun h =>
        hpxS (Or.inr ⟨a, ha_br, haK, h⟩)
      have hx_eq : x = Γ.partner a := (side_spec hgen ha_br).2.2 x hx_br hxa hpx_not_side
      have hpx_eq : Γ.partner x = a := by rw [hx_eq, Γ.partner_partner]
      exact hpxS (Or.inl (hpx_eq ▸ haK))
  rcases hL_mem with hLK | ⟨a, ha_br, haK, hLa⟩
  · exact absurd hLK.symm hKL
  · refine ⟨a, ⟨ha_br, haK, hLa⟩, ?_⟩
    rintro b ⟨hb_br, hbK, hLb⟩
    by_contra hba
    exact Set.disjoint_left.1
      (side_disjoint_of_same_comp hgen hb_br ha_br (hbK.trans haK.symm) hba) hLb hLa

/-- The unique branch point in component `K` pointing toward `L` (when `K ≠ L`). -/
def dir (hgen : Γ.arithmeticGenus = 0) {K L : ConnectedComponents Γ.N} (hKL : K ≠ L) : Γ.N :=
  Classical.choose (existsUnique_dir hgen K L hKL)

lemma dir_mem_branchPoints (hgen : Γ.arithmeticGenus = 0)
    {K L : ConnectedComponents Γ.N} (hKL : K ≠ L) : dir hgen hKL ∈ Γ.branchPoints :=
  (Classical.choose_spec (existsUnique_dir hgen K L hKL)).1.1

lemma dir_mk (hgen : Γ.arithmeticGenus = 0)
    {K L : ConnectedComponents Γ.N} (hKL : K ≠ L) :
    ConnectedComponents.mk (dir hgen hKL) = K :=
  (Classical.choose_spec (existsUnique_dir hgen K L hKL)).1.2.1

lemma mem_side_dir (hgen : Γ.arithmeticGenus = 0)
    {K L : ConnectedComponents Γ.N} (hKL : K ≠ L) :
    L ∈ side hgen (dir_mem_branchPoints hgen hKL) :=
  (Classical.choose_spec (existsUnique_dir hgen K L hKL)).1.2.2

lemma dir_unique (hgen : Γ.arithmeticGenus = 0)
    {K L : ConnectedComponents Γ.N} (hKL : K ≠ L)
    {a : Γ.N} (ha : a ∈ Γ.branchPoints) (haK : ConnectedComponents.mk a = K)
    (hLa : L ∈ side hgen ha) : a = dir hgen hKL :=
  (Classical.choose_spec (existsUnique_dir hgen K L hKL)).2 a ⟨ha, haK, hLa⟩

/-- If `a` points from `K` toward `L` and `b` points from `L` toward `K` (`K ≠ L`), then
`side ha ∪ side hb = univ` (equivalently `(side ha)ᶜ ⊆ side hb`). -/
lemma compl_side_dir_subset (hgen : Γ.arithmeticGenus = 0)
    {K L : ConnectedComponents Γ.N} (hKL : K ≠ L) :
    (side hgen (dir_mem_branchPoints hgen hKL))ᶜ ⊆
      side hgen (dir_mem_branchPoints hgen hKL.symm) := by
  let a := dir hgen hKL
  let b := dir hgen hKL.symm
  have ha := dir_mem_branchPoints hgen hKL
  have hb := dir_mem_branchPoints hgen hKL.symm
  have hK_in_b : ConnectedComponents.mk a ∈ side hgen hb := by
    rw [dir_mk hgen hKL]; exact mem_side_dir hgen hKL.symm
  have hL_in_a : ConnectedComponents.mk b ∈ side hgen ha := by
    rw [dir_mk hgen hKL.symm]; exact mem_side_dir hgen hKL
  have hpa_out_b : ConnectedComponents.mk (Γ.partner a) ∉ (side hgen ha)ᶜ := by
    simp only [Set.mem_compl_iff, not_not]; exact (side_spec hgen ha).2.1
  -- Apply `side_ssubset_of_mem_of_not_mem` to `partner a` and `b`? Wait: check if `a = partner b`!
  by_cases hab : b = Γ.partner a
  · have hpb : Γ.partner b = a := by rw [hab, Γ.partner_partner]
    have hside_eq : side hgen hb = (side hgen ha)ᶜ := by
      have := side_partner hgen ha
      convert this using 2
    rw [hside_eq]
  · -- `mk b ∈ side ha` and `mk (partner a) ∉ side (partner b)`? No, we want `(side ha)ᶜ ⊆ side hb`,
    -- i.e. `side (partner a) ⊆ side hb`!
    rw [← side_partner hgen ha]
    have hpa_br := partner_mem_branchPoints ha
    -- Check `mk (partner a) ∈ side hb` and `mk b ∉ side (partner a)`:
    have h_not : ConnectedComponents.mk b ∉ side hgen hpa_br := by
      rw [side_partner hgen ha]; simp only [Set.mem_compl_iff, not_not]; exact hL_in_a
    -- Check if `mk (partner a) ∈ side hb`:
    by_cases hpa_in_b : ConnectedComponents.mk (Γ.partner a) ∈ side hgen hb
    · exact (side_ssubset_of_mem_of_not_mem hgen hb hpa_br hpa_in_b h_not).1
    · -- Then `mk a ∈ side hb` and `mk (partner a) ∉ side hb`, so `a = partner b`, so `b = partner a`, contradiction!
      have ha_eq : a = Γ.partner b := (side_spec hgen hb).2.2 a ha hK_in_b hpa_in_b
      have hb_eq : b = Γ.partner a := by rw [ha_eq, Γ.partner_partner]
      exact absurd hb_eq hab

/-- Any two components `M, N ≠ K` joined by a node share the same direction from `K`. -/
lemma dir_eq_of_paired (hgen : Γ.arithmeticGenus = 0)
    {K : ConnectedComponents Γ.N} {x : Γ.N} (hx : x ∈ Γ.branchPoints)
    (hxK : ConnectedComponents.mk x ≠ K) (hpxK : ConnectedComponents.mk (Γ.partner x) ≠ K) :
    dir hgen hxK.symm = dir hgen hpxK.symm := by
  let a := dir hgen hxK.symm
  have ha := dir_mem_branchPoints hgen hxK.symm
  have hx_in : ConnectedComponents.mk x ∈ side hgen ha := mem_side_dir hgen hxK.symm
  have hpx_in : ConnectedComponents.mk (Γ.partner x) ∈ side hgen ha := by
    by_contra hnot
    have hx_eq : x = Γ.partner a := (side_spec hgen ha).2.2 x hx hx_in hnot
    have hpx_eq : Γ.partner x = a := by rw [hx_eq, Γ.partner_partner]
    exact hpxK (hpx_eq ▸ dir_mk hgen hxK.symm)
  exact dir_unique hgen hpxK.symm ha (dir_mk hgen hxK.symm) hpx_in

/-! ### Section 4: Unique median of three vertices in the dual tree -/

/-- Predicate saying a set `S` contains at least two of the three vertices `K₁, K₂, K₃`. -/
def AtLeastTwo {α : Type*} (S : Set α) (x y z : α) : Prop :=
  (x ∈ S ∧ y ∈ S) ∨ (y ∈ S ∧ z ∈ S) ∨ (x ∈ S ∧ z ∈ S)

lemma atLeastTwo_or_compl {α : Type*} (S : Set α) (x y z : α) :
    AtLeastTwo S x y z ∨ AtLeastTwo Sᶜ x y z := by
  by_cases hx : x ∈ S <;> by_cases hy : y ∈ S <;> by_cases hz : z ∈ S
  · exact Or.inl (Or.inl ⟨hx, hy⟩)
  · exact Or.inl (Or.inl ⟨hx, hy⟩)
  · exact Or.inl (Or.inr (Or.inr ⟨hx, hz⟩))
  · exact Or.inr (Or.inr (Or.inl ⟨hy, hz⟩))
  · exact Or.inl (Or.inr (Or.inl ⟨hy, hz⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨hx, hz⟩))
  · exact Or.inr (Or.inl ⟨hx, hy⟩)
  · exact Or.inr (Or.inl ⟨hx, hy⟩)

lemma not_atLeastTwo_both {α : Type*} {S : Set α} {x y z : α}
    (h1 : AtLeastTwo S x y z) (h2 : AtLeastTwo Sᶜ x y z) : False := by
  rcases h1 with ⟨hx, hy⟩ | ⟨hy, hz⟩ | ⟨hx, hz⟩ <;>
    rcases h2 with ⟨hx', hy'⟩ | ⟨hy', hz'⟩ | ⟨hx', hz'⟩ <;>
    first | exact hx' hx | exact hy' hy | exact hz' hz

lemma atLeastTwo_mono {α : Type*} {S T : Set α} (hST : S ⊆ T) {x y z : α}
    (h : AtLeastTwo S x y z) : AtLeastTwo T x y z := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨hST h1, hST h2⟩
  · exact Or.inr (Or.inl ⟨hST h1, hST h2⟩)
  · exact Or.inr (Or.inr ⟨hST h1, hST h2⟩)

/-- Every three components `K₁, K₂, K₃` of a genus-0 nodal curve have a unique median component `K₀`
such that no branch point `a ∈ K₀` has at least two of `K₁, K₂, K₃` in `side hgen ha`. -/
lemma existsUnique_median (hgen : Γ.arithmeticGenus = 0)
    (K₁ K₂ K₃ : ConnectedComponents Γ.N) :
    ∃! K₀ : ConnectedComponents Γ.N,
      ∀ (a : Γ.N) (ha : a ∈ Γ.branchPoints),
        ConnectedComponents.mk a = K₀ → ¬ AtLeastTwo (side hgen ha) K₁ K₂ K₃ := by
  classical
  haveI : Finite (ConnectedComponents Γ.N) := finite_connectedComponents_N Γ
  let A : Set Γ.N := {a | ∃ ha : a ∈ Γ.branchPoints, AtLeastTwo (side hgen ha) K₁ K₂ K₃}
  have hex : ∃ K₀ : ConnectedComponents Γ.N,
      ∀ (a : Γ.N) (ha : a ∈ Γ.branchPoints),
        ConnectedComponents.mk a = K₀ → ¬ AtLeastTwo (side hgen ha) K₁ K₂ K₃ := by
    by_cases hA : A.Nonempty
    · have hAfin : A.Finite := Γ.branchPoints_finite.subset (fun a ha => ha.1)
      let f : Γ.N → ℕ := fun a => if ha : a ∈ Γ.branchPoints then (side hgen ha).ncard else 0
      obtain ⟨a, haA_fin, hmin⟩ := hAfin.toFinset.exists_min_image f (hAfin.toFinset_nonempty.2 hA)
      have haA : a ∈ A := hAfin.mem_toFinset.1 haA_fin
      obtain ⟨ha_br, ha2⟩ := haA
      refine ⟨ConnectedComponents.mk (Γ.partner a), fun b hb_br hbK hb2 => ?_⟩
      by_cases hba : b = Γ.partner a
      · have hside : side hgen hb_br = (side hgen ha_br)ᶜ := by
          have := side_partner hgen ha_br
          convert this using 2
        rw [hside] at hb2
        exact not_atLeastTwo_both ha2 hb2
      · have hss := side_ssubset_of_adjacent hgen ha_br hb_br hbK hba
        have hlt : (side hgen hb_br).ncard < (side hgen ha_br).ncard :=
          Set.ncard_lt_ncard hss (Set.toFinite _)
        have hle := hmin b (hAfin.mem_toFinset.2 ⟨hb_br, hb2⟩)
        simp only [f, dif_pos hb_br, dif_pos ha_br] at hle
        omega
    · refine ⟨K₁, fun a ha _ h2 => hA ⟨a, ha, h2⟩⟩
  obtain ⟨K₀, hK₀⟩ := hex
  refine ⟨K₀, hK₀, fun K₀' hK₀' => ?_⟩
  by_contra hne
  have hsub := compl_side_dir_subset hgen (Ne.symm hne)
  have hnot1 := hK₀ (dir hgen (Ne.symm hne)) (dir_mem_branchPoints hgen (Ne.symm hne))
    (dir_mk hgen (Ne.symm hne))
  have hcompl : AtLeastTwo (side hgen (dir_mem_branchPoints hgen (Ne.symm hne)))ᶜ K₁ K₂ K₃ :=
    (atLeastTwo_or_compl _ K₁ K₂ K₃).resolve_left hnot1
  exact hK₀' (dir hgen hne) (dir_mem_branchPoints hgen hne) (dir_mk hgen hne)
    (atLeastTwo_mono hsub hcompl)

/-- The unique median component of three components `K₁, K₂, K₃`. -/
def medianComp (hgen : Γ.arithmeticGenus = 0)
    (K₁ K₂ K₃ : ConnectedComponents Γ.N) : ConnectedComponents Γ.N :=
  Classical.choose (existsUnique_median hgen K₁ K₂ K₃)

lemma medianComp_spec (hgen : Γ.arithmeticGenus = 0)
    (K₁ K₂ K₃ : ConnectedComponents Γ.N) :
    ∀ (a : Γ.N) (ha : a ∈ Γ.branchPoints),
      ConnectedComponents.mk a = medianComp hgen K₁ K₂ K₃ →
      ¬ AtLeastTwo (side hgen ha) K₁ K₂ K₃ :=
  (Classical.choose_spec (existsUnique_median hgen K₁ K₂ K₃)).1

lemma medianComp_unique (hgen : Γ.arithmeticGenus = 0)
    (K₁ K₂ K₃ K₀ : ConnectedComponents Γ.N)
    (h : ∀ (a : Γ.N) (ha : a ∈ Γ.branchPoints),
      ConnectedComponents.mk a = K₀ → ¬ AtLeastTwo (side hgen ha) K₁ K₂ K₃) :
    K₀ = medianComp hgen K₁ K₂ K₃ :=
  (Classical.choose_spec (existsUnique_median hgen K₁ K₂ K₃)).2 K₀ h

/-! ### Section 5: Clopen separation of `Γ.C \ {c}` at any node `c` -/

/-- The closed half-curve of `Γ.C` on the `side hgen ha` side of node `Γ.ν a`. -/
def curveSideClosed (hgen : Γ.arithmeticGenus = 0) {a : Γ.N} (ha : a ∈ Γ.branchPoints) : Set Γ.C :=
  Γ.ν '' (⋃ K ∈ side hgen ha, compSet Γ K)

/-- The open half-curve of `Γ.C` strictly on the `side hgen ha` side of node `Γ.ν a`. -/
def curveSideOpen (hgen : Γ.arithmeticGenus = 0) {a : Γ.N} (ha : a ∈ Γ.branchPoints) : Set Γ.C :=
  curveSideClosed hgen ha \ {Γ.ν a}

lemma isClosed_curveSideClosed (hgen : Γ.arithmeticGenus = 0)
    {a : Γ.N} (ha : a ∈ Γ.branchPoints) : IsClosed (curveSideClosed hgen ha) := by
  haveI : Finite (ConnectedComponents Γ.N) := finite_connectedComponents_N Γ
  exact Γ.isClosedMap_ν _ ((side hgen ha).toFinite.isClosed_biUnion fun K _ => (isClopen_compSet Γ K).1)

lemma curveSideClosed_inter_partner (hgen : Γ.arithmeticGenus = 0)
    {a : Γ.N} (ha : a ∈ Γ.branchPoints) :
    curveSideClosed hgen ha ∩ curveSideClosed hgen (partner_mem_branchPoints ha) = {Γ.ν a} := by
  have hpa := partner_mem_branchPoints ha
  ext c
  constructor
  · rintro ⟨⟨x, hx, rfl⟩, ⟨y, hy, hyx⟩⟩
    obtain ⟨Kx, hKx, hxK⟩ := Set.mem_iUnion₂.1 hx
    obtain ⟨Ky, hKy, hyK⟩ := Set.mem_iUnion₂.1 hy
    rw [side_partner hgen ha] at hKy
    have hx_in : ConnectedComponents.mk x ∈ side hgen ha := by
      change ConnectedComponents.mk x = Kx at hxK; rwa [hxK]
    have hy_out : ConnectedComponents.mk y ∉ side hgen ha := by
      change ConnectedComponents.mk y = Ky at hyK; rwa [hyK]
    have hxy : x ≠ y := fun h => hy_out (h ▸ hx_in)
    have hpair : Γ.Paired x y := ⟨hxy, hyx.symm⟩
    have hx_br : x ∈ Γ.branchPoints := ⟨y, hpair⟩
    have hx_eq : x = Γ.partner a :=
      (side_spec hgen ha).2.2 x hx_br hx_in (by rwa [Γ.partner_eq hpair])
    rw [Set.mem_singleton_iff, hx_eq, Γ.ν_partner]
  · rintro rfl
    refine ⟨⟨Γ.partner a, Set.mem_iUnion₂.2 ⟨ConnectedComponents.mk (Γ.partner a),
        (side_spec hgen ha).2.1, rfl⟩, Γ.ν_partner a⟩,
      ⟨a, Set.mem_iUnion₂.2 ⟨ConnectedComponents.mk a, ?_, rfl⟩, rfl⟩⟩
    rw [side_partner hgen ha]
    exact (side_spec hgen ha).1

lemma curveSideClosed_union_partner (hgen : Γ.arithmeticGenus = 0)
    {a : Γ.N} (ha : a ∈ Γ.branchPoints) :
    curveSideClosed hgen ha ∪ curveSideClosed hgen (partner_mem_branchPoints ha) = Set.univ := by
  have hpa := partner_mem_branchPoints ha
  ext c
  simp only [Set.mem_union, Set.mem_univ, iff_true]
  obtain ⟨x, rfl⟩ := Γ.ν_surjective c
  by_cases hx : ConnectedComponents.mk x ∈ side hgen ha
  · exact Or.inl ⟨x, Set.mem_iUnion₂.2 ⟨ConnectedComponents.mk x, hx, rfl⟩, rfl⟩
  · refine Or.inr ⟨x, Set.mem_iUnion₂.2 ⟨ConnectedComponents.mk x, ?_, rfl⟩, rfl⟩
    rw [side_partner hgen ha]; exact hx

lemma curveSideOpen_eq_compl_partner (hgen : Γ.arithmeticGenus = 0)
    {a : Γ.N} (ha : a ∈ Γ.branchPoints) :
    curveSideOpen hgen ha = (curveSideClosed hgen (partner_mem_branchPoints ha))ᶜ := by
  have hunion := curveSideClosed_union_partner hgen ha
  have hinter := curveSideClosed_inter_partner hgen ha
  ext c
  constructor
  · rintro ⟨hc1, hc2⟩ hc3
    have hmem : c ∈ ({Γ.ν a} : Set Γ.C) := hinter ▸ ⟨hc1, hc3⟩
    exact hc2 hmem
  · intro hc
    have hc1 : c ∈ curveSideClosed hgen ha := by
      have : c ∈ curveSideClosed hgen ha ∪ curveSideClosed hgen (partner_mem_branchPoints ha) := by
        rw [hunion]; trivial
      exact this.resolve_right hc
    refine ⟨hc1, fun hca => hc ?_⟩
    have hmem : c ∈ curveSideClosed hgen ha ∩ curveSideClosed hgen (partner_mem_branchPoints ha) := by
      rw [hinter]; exact hca
    exact hmem.2

lemma isOpen_curveSideOpen (hgen : Γ.arithmeticGenus = 0)
    {a : Γ.N} (ha : a ∈ Γ.branchPoints) : IsOpen (curveSideOpen hgen ha) := by
  rw [curveSideOpen_eq_compl_partner hgen ha]
  exact (isClosed_curveSideClosed hgen (partner_mem_branchPoints ha)).isOpen_compl

lemma curveSideOpen_disjoint_partner (hgen : Γ.arithmeticGenus = 0)
    {a : Γ.N} (ha : a ∈ Γ.branchPoints) :
    Disjoint (curveSideOpen hgen ha) (curveSideOpen hgen (partner_mem_branchPoints ha)) := by
  rw [Set.disjoint_left]
  intro c h1 h2
  have hmem : c ∈ ({Γ.ν a} : Set Γ.C) :=
    (curveSideClosed_inter_partner hgen ha) ▸ ⟨h1.1, h2.1⟩
  exact h1.2 hmem

lemma curveSideOpen_union_partner (hgen : Γ.arithmeticGenus = 0)
    {a : Γ.N} (ha : a ∈ Γ.branchPoints) :
    curveSideOpen hgen ha ∪ curveSideOpen hgen (partner_mem_branchPoints ha) = {Γ.ν a}ᶜ := by
  ext c
  simp only [curveSideOpen, Set.mem_union, Set.mem_diff, Set.mem_singleton_iff, Set.mem_compl_iff,
    Γ.ν_partner]
  constructor
  · rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact h
  · intro h
    have : c ∈ curveSideClosed hgen ha ∪ curveSideClosed hgen (partner_mem_branchPoints ha) := by
      rw [curveSideClosed_union_partner hgen ha]; trivial
    rcases this with h1 | h2
    · exact Or.inl ⟨h1, h⟩
    · exact Or.inr ⟨h2, h⟩

/-- Every closed half-curve `curveSideClosed hgen ha` is connected. -/
lemma isConnected_curveSideClosed (hgen : Γ.arithmeticGenus = 0)
    {a : Γ.N} (ha : a ∈ Γ.branchPoints) : IsConnected (curveSideClosed hgen ha) := by
  have hne : (curveSideClosed hgen ha).Nonempty :=
    ⟨Γ.ν (Γ.partner a), Γ.partner a,
      Set.mem_iUnion₂.2 ⟨ConnectedComponents.mk (Γ.partner a), (side_spec hgen ha).2.1, rfl⟩, rfl⟩
  refine ⟨hne, ?_⟩
  intro U V hUo hVo hsub hU hV
  -- Suppose `curveSideClosed hgen ha` is covered by disjoint open sets `U, V`.
  by_contra hdisj
  rw [Set.not_nonempty_iff_eq_empty] at hdisj
  have hUV : ∀ c ∈ curveSideClosed hgen ha, ¬ (c ∈ U ∧ c ∈ V) := fun c hc h => by
    have : c ∈ (∅ : Set Γ.C) := hdisj ▸ ⟨hc, h⟩
    exact this
  -- Each component `K ∈ side hgen ha` maps connectedly into `curveSideClosed`, so it lies in `U` or `V`.
  let SU : Set (ConnectedComponents Γ.N) :=
    {K ∈ side hgen ha | Γ.ν '' compSet Γ K ⊆ U}
  let SV : Set (ConnectedComponents Γ.N) :=
    {K ∈ side hgen ha | Γ.ν '' compSet Γ K ⊆ V}
  have hsplit : ∀ K ∈ side hgen ha, K ∈ SU ∨ K ∈ SV := by
    intro K hK
    have hconn : IsPreconnected (Γ.ν '' compSet Γ K) :=
      (isConnected_compSet Γ K).isPreconnected.image Γ.ν Γ.isQuotientMap.continuous.continuousOn
    have hKsub : Γ.ν '' compSet Γ K ⊆ curveSideClosed hgen ha := by
      rintro _ ⟨x, hx, rfl⟩
      exact ⟨x, Set.mem_iUnion₂.2 ⟨K, hK, hx⟩, rfl⟩
    have hKUV : Γ.ν '' compSet Γ K ⊆ U ∪ V := hKsub.trans hsub
    by_cases h1 : (Γ.ν '' compSet Γ K ∩ U).Nonempty
    · by_cases h2 : (Γ.ν '' compSet Γ K ∩ V).Nonempty
      · obtain ⟨c, hcK, hcU, hcV⟩ := hconn U V hUo hVo hKUV h1 h2
        exact False.elim (hUV c (hKsub hcK) ⟨hcU, hcV⟩)
      · left
        refine ⟨hK, fun c hc => (hKUV hc).resolve_right fun hcV => h2 ⟨c, hc, hcV⟩⟩
    · right
      refine ⟨hK, fun c hc => (hKUV hc).resolve_left fun hcU => h1 ⟨c, hc, hcU⟩⟩
  have hSU_ne : SU.Nonempty := by
    obtain ⟨c, hcS, hcU⟩ := hU
    obtain ⟨x, hx, rfl⟩ := hcS
    obtain ⟨K, hK, hxK⟩ := Set.mem_iUnion₂.1 hx
    rcases hsplit K hK with h1 | h2
    · exact ⟨K, h1⟩
    · exact False.elim (hUV (Γ.ν x) ⟨x, hx, rfl⟩ ⟨hcU, h2.2 ⟨x, hxK, rfl⟩⟩)
  have hSV_ne : SV.Nonempty := by
    obtain ⟨c, hcS, hcV⟩ := hV
    obtain ⟨x, hx, rfl⟩ := hcS
    obtain ⟨K, hK, hxK⟩ := Set.mem_iUnion₂.1 hx
    rcases hsplit K hK with h1 | h2
    · exact False.elim (hUV (Γ.ν x) ⟨x, hx, rfl⟩ ⟨h1.2 ⟨x, hxK, rfl⟩, hcV⟩)
    · exact ⟨K, h2⟩
  -- Pick whichever of `SU, SV` does NOT contain `mk (partner a)`; that cut is nonempty, proper,
  -- contained in `side hgen ha`, and avoids `mk (partner a)` — contradicting `side_spec`!
  have hcut_bad : ∀ T : Set (ConnectedComponents Γ.N), T ⊆ side hgen ha → T.Nonempty →
      ConnectedComponents.mk (Γ.partner a) ∉ T →
      (∀ x ∈ Γ.branchPoints, ConnectedComponents.mk x ∈ T →
        ConnectedComponents.mk (Γ.partner x) ∈ side hgen ha →
        ConnectedComponents.mk (Γ.partner x) ∈ T) → False := by
    intro T hTsub hTne hTpa hTclosed
    have hTcne : Tᶜ.Nonempty := ⟨ConnectedComponents.mk (Γ.partner a), hTpa⟩
    obtain ⟨x, hx_br, hxT, hpxT⟩ := exists_node_crossing_cut Γ T hTne hTcne
    have hpx_out : ConnectedComponents.mk (Γ.partner x) ∉ side hgen ha := fun h =>
      hpxT (hTclosed x hx_br hxT h)
    have hx_eq : x = Γ.partner a := (side_spec hgen ha).2.2 x hx_br (hTsub hxT) hpx_out
    exact hTpa (hx_eq ▸ hxT)
  have hSU_closed : ∀ x ∈ Γ.branchPoints, ConnectedComponents.mk x ∈ SU →
      ConnectedComponents.mk (Γ.partner x) ∈ side hgen ha →
      ConnectedComponents.mk (Γ.partner x) ∈ SU := by
    intro x _ hxSU hpx_in
    rcases hsplit _ hpx_in with h1 | h2
    · exact h1
    · have hcU : Γ.ν x ∈ U := hxSU.2 ⟨x, rfl, rfl⟩
      have hcV : Γ.ν x ∈ V := by
        rw [← Γ.ν_partner x]; exact h2.2 ⟨Γ.partner x, rfl, rfl⟩
      exact False.elim (hUV (Γ.ν x) ⟨x, Set.mem_iUnion₂.2 ⟨_, hxSU.1, rfl⟩, rfl⟩ ⟨hcU, hcV⟩)
  have hSV_closed : ∀ x ∈ Γ.branchPoints, ConnectedComponents.mk x ∈ SV →
      ConnectedComponents.mk (Γ.partner x) ∈ side hgen ha →
      ConnectedComponents.mk (Γ.partner x) ∈ SV := by
    intro x _ hxSV hpx_in
    rcases hsplit _ hpx_in with h1 | h2
    · have hcV : Γ.ν x ∈ V := hxSV.2 ⟨x, rfl, rfl⟩
      have hcU : Γ.ν x ∈ U := by
        rw [← Γ.ν_partner x]; exact h1.2 ⟨Γ.partner x, rfl, rfl⟩
      exact False.elim (hUV (Γ.ν x) ⟨x, Set.mem_iUnion₂.2 ⟨_, hxSV.1, rfl⟩, rfl⟩ ⟨hcU, hcV⟩)
    · exact h2
  by_cases hpaU : ConnectedComponents.mk (Γ.partner a) ∈ SU
  · have hpaV : ConnectedComponents.mk (Γ.partner a) ∉ SV := fun h =>
      hUV (Γ.ν (Γ.partner a))
        ⟨Γ.partner a, Set.mem_iUnion₂.2 ⟨_, (side_spec hgen ha).2.1, rfl⟩, rfl⟩
        ⟨hpaU.2 ⟨Γ.partner a, rfl, rfl⟩, h.2 ⟨Γ.partner a, rfl, rfl⟩⟩
    exact hcut_bad SV (fun _ h => h.1) hSV_ne hpaV hSV_closed
  · exact hcut_bad SU (fun _ h => h.1) hSU_ne hpaU hSU_closed

/-! ### Section 6: The canonical 3-mark map `threeMarkMap` -/

/-- The unique lift in `Γ.N` of a non-node point `c ∈ Γ.C`. -/
def smoothLift {c : Γ.C} (_hc : c ∉ Γ.nodes) : Γ.N :=
  Classical.choose (Γ.ν_surjective c)

lemma smoothLift_ν {c : Γ.C} (hc : c ∉ Γ.nodes) : Γ.ν (smoothLift hc) = c :=
  Classical.choose_spec (Γ.ν_surjective c)

lemma smoothLift_unique {c : Γ.C} (hc : c ∉ Γ.nodes) {x : Γ.N} (hx : Γ.ν x = c) :
    x = smoothLift hc := by
  by_contra hne
  exact hc ⟨x, smoothLift hc, hne, hx, smoothLift_ν hc⟩

/-- The unique special point on component `K₀` in the direction of a smooth point `p ∈ Γ.N`. -/
def specialPointOn (hgen : Γ.arithmeticGenus = 0)
    (K₀ : ConnectedComponents Γ.N) (p : Γ.N) : Γ.N := by
  classical
  exact if h : ConnectedComponents.mk p = K₀ then p else dir hgen (Ne.symm h)

lemma specialPointOn_of_eq (hgen : Γ.arithmeticGenus = 0)
    {K₀ : ConnectedComponents Γ.N} {p : Γ.N} (h : ConnectedComponents.mk p = K₀) :
    specialPointOn hgen K₀ p = p := by
  classical
  unfold specialPointOn
  exact dif_pos h

lemma specialPointOn_of_ne (hgen : Γ.arithmeticGenus = 0)
    {K₀ : ConnectedComponents Γ.N} {p : Γ.N} (h : ConnectedComponents.mk p ≠ K₀) :
    specialPointOn hgen K₀ p = dir hgen (Ne.symm h) := by
  classical
  unfold specialPointOn
  exact dif_neg h

lemma specialPointOn_mk (hgen : Γ.arithmeticGenus = 0)
    (K₀ : ConnectedComponents Γ.N) (p : Γ.N) :
    ConnectedComponents.mk (specialPointOn hgen K₀ p) = K₀ := by
  by_cases h : ConnectedComponents.mk p = K₀
  · rw [specialPointOn_of_eq hgen h]; exact h
  · rw [specialPointOn_of_ne hgen h]; exact dir_mk hgen (Ne.symm h)

/-- Given a genus-0 `n`-marked curve `M : MarkedCurve 0 n` and three pairwise distinct marks
`i, j, k : Fin n`, the three special points on the median component `K₀` are pairwise distinct. -/
lemma median_specialPoints_distinct {n : ℕ} (M : MarkedCurve 0 n)
    {i j k : Fin n} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    let hgen : M.curve.arithmeticGenus = 0 := by simpa using M.genus_eq
    let pi := smoothLift (M.mark_not_mem_nodes i)
    let pj := smoothLift (M.mark_not_mem_nodes j)
    let pk := smoothLift (M.mark_not_mem_nodes k)
    let K₀ := medianComp hgen (ConnectedComponents.mk pi)
      (ConnectedComponents.mk pj) (ConnectedComponents.mk pk)
    let qi := specialPointOn hgen K₀ pi
    let qj := specialPointOn hgen K₀ pj
    let qk := specialPointOn hgen K₀ pk
    qi ≠ qj ∧ qj ≠ qk ∧ qi ≠ qk := by
  intro hgen pi pj pk K₀ qi qj qk
  have hnot_br : ∀ m : Fin n, smoothLift (M.mark_not_mem_nodes m) ∉ M.curve.branchPoints := by
    intro m ⟨b, hne, hab⟩
    exact M.mark_not_mem_nodes m
      ⟨smoothLift (M.mark_not_mem_nodes m), b, hne, smoothLift_ν _, hab.symm.trans (smoothLift_ν _)⟩
  have hpair : ∀ (a b : Fin n), a ≠ b →
      (∀ d (hd : d ∈ M.curve.branchPoints), ConnectedComponents.mk d = K₀ →
        ¬ (ConnectedComponents.mk (smoothLift (M.mark_not_mem_nodes a)) ∈ side hgen hd ∧
           ConnectedComponents.mk (smoothLift (M.mark_not_mem_nodes b)) ∈ side hgen hd)) →
      specialPointOn hgen K₀ (smoothLift (M.mark_not_mem_nodes a)) ≠
        specialPointOn hgen K₀ (smoothLift (M.mark_not_mem_nodes b)) := by
    intro a b hab hno heq
    by_cases haK : ConnectedComponents.mk (smoothLift (M.mark_not_mem_nodes a)) = K₀
    · rw [specialPointOn_of_eq hgen haK] at heq
      by_cases hbK : ConnectedComponents.mk (smoothLift (M.mark_not_mem_nodes b)) = K₀
      · rw [specialPointOn_of_eq hgen hbK] at heq
        exact hab (M.legal.1 ((smoothLift_ν _).symm.trans
          ((congrArg M.curve.ν heq).trans (smoothLift_ν _))))
      · rw [specialPointOn_of_ne hgen hbK] at heq
        exact hnot_br a (heq ▸ dir_mem_branchPoints hgen (Ne.symm hbK))
    · rw [specialPointOn_of_ne hgen haK] at heq
      by_cases hbK : ConnectedComponents.mk (smoothLift (M.mark_not_mem_nodes b)) = K₀
      · rw [specialPointOn_of_eq hgen hbK] at heq
        exact hnot_br b (heq.symm ▸ dir_mem_branchPoints hgen (Ne.symm haK))
      · rw [specialPointOn_of_ne hgen hbK] at heq
        have h1 : ConnectedComponents.mk (smoothLift (M.mark_not_mem_nodes a)) ∈
            side hgen (dir_mem_branchPoints hgen (Ne.symm haK)) :=
          mem_side_dir hgen (Ne.symm haK)
        have h2 : ConnectedComponents.mk (smoothLift (M.mark_not_mem_nodes b)) ∈
            side hgen (dir_mem_branchPoints hgen (Ne.symm haK)) := by
          have := mem_side_dir hgen (Ne.symm hbK)
          convert this using 2
        exact hno _ (dir_mem_branchPoints hgen (Ne.symm haK)) (dir_mk hgen (Ne.symm haK)) ⟨h1, h2⟩
  refine ⟨hpair i j hij fun d hd hmk h => medianComp_spec hgen _ _ _ d hd hmk (Or.inl h),
    hpair j k hjk fun d hd hmk h => medianComp_spec hgen _ _ _ d hd hmk (Or.inr (Or.inl h)),
    hpair i k hik fun d hd hmk h => medianComp_spec hgen _ _ _ d hd hmk (Or.inr (Or.inr h))⟩

/-- The median component of marks `i, j, k` in a genus-0 marked curve `M`. -/
def markMedian {n : ℕ} (M : MarkedCurve 0 n) (i j k : Fin n) :
    ConnectedComponents M.curve.N :=
  let hgen : M.curve.arithmeticGenus = 0 := by simpa using M.genus_eq
  medianComp hgen
    (ConnectedComponents.mk (smoothLift (M.mark_not_mem_nodes i)))
    (ConnectedComponents.mk (smoothLift (M.mark_not_mem_nodes j)))
    (ConnectedComponents.mk (smoothLift (M.mark_not_mem_nodes k)))

/-- Existence and specification of the normalized biholomorphism on the median component. -/
lemma exists_medianChart {n : ℕ} (M : MarkedCurve 0 n) {i j k : Fin n}
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    let hgen : M.curve.arithmeticGenus = 0 := by simpa using M.genus_eq
    ∃ e : (⟨compSet M.curve (markMedian M i j k), (isClopen_compSet M.curve _).2⟩ :
        TopologicalSpace.Opens M.curve.N) ≃ₘ^ω⟮𝓘(ℂ, ℂ), 𝓘(ℂ, ℂ)⟯ AN.RiemannSphere,
      e ⟨specialPointOn hgen (markMedian M i j k) (smoothLift (M.mark_not_mem_nodes i)),
          specialPointOn_mk hgen _ _⟩ = OnePoint.some 0 ∧
      e ⟨specialPointOn hgen (markMedian M i j k) (smoothLift (M.mark_not_mem_nodes j)),
          specialPointOn_mk hgen _ _⟩ = OnePoint.some 1 ∧
      e ⟨specialPointOn hgen (markMedian M i j k) (smoothLift (M.mark_not_mem_nodes k)),
          specialPointOn_mk hgen _ _⟩ = OnePoint.infty := by
  intro hgen
  let K₀ := markMedian M i j k
  let U : TopologicalSpace.Opens M.curve.N := ⟨compSet M.curve K₀, (isClopen_compSet M.curve K₀).2⟩
  let φ : U ≃ₘ^ω⟮𝓘(ℂ, ℂ), 𝓘(ℂ, ℂ)⟯ AN.RiemannSphere :=
    Classical.choice (genus0_component_uniformization hgen K₀)
  let qi : U := ⟨specialPointOn hgen K₀ (smoothLift (M.mark_not_mem_nodes i)),
    specialPointOn_mk hgen K₀ _⟩
  let qj : U := ⟨specialPointOn hgen K₀ (smoothLift (M.mark_not_mem_nodes j)),
    specialPointOn_mk hgen K₀ _⟩
  let qk : U := ⟨specialPointOn hgen K₀ (smoothLift (M.mark_not_mem_nodes k)),
    specialPointOn_mk hgen K₀ _⟩
  have hdist := median_specialPoints_distinct M hij hjk hik
  have hpq : φ qi ≠ φ qj := fun h => hdist.1 (congrArg Subtype.val (φ.toEquiv.injective h))
  have hqr : φ qj ≠ φ qk := fun h => hdist.2.1 (congrArg Subtype.val (φ.toEquiv.injective h))
  have hpr : φ qi ≠ φ qk := fun h => hdist.2.2 (congrArg Subtype.val (φ.toEquiv.injective h))
  obtain ⟨ψ, ⟨h0, h1, hinf⟩, _⟩ := existsUnique_sphere_normalize_three (φ qi) (φ qj) (φ qk) hpq hqr hpr
  exact ⟨φ.trans ψ, h0, h1, hinf⟩

/-- The unique biholomorphism from the median component `markMedian M i j k` to `RiemannSphere`
sending the three special points for `i, j, k` to `(0, 1, ∞)`. -/
def medianChart {n : ℕ} (M : MarkedCurve 0 n) {i j k : Fin n}
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    (⟨compSet M.curve (markMedian M i j k), (isClopen_compSet M.curve _).2⟩ :
      TopologicalSpace.Opens M.curve.N) ≃ₘ^ω⟮𝓘(ℂ, ℂ), 𝓘(ℂ, ℂ)⟯ AN.RiemannSphere :=
  Classical.choose (exists_medianChart M hij hjk hik)

lemma medianChart_spec {n : ℕ} (M : MarkedCurve 0 n) {i j k : Fin n}
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    let hgen : M.curve.arithmeticGenus = 0 := by simpa using M.genus_eq
    medianChart M hij hjk hik
      ⟨specialPointOn hgen (markMedian M i j k) (smoothLift (M.mark_not_mem_nodes i)),
        specialPointOn_mk hgen _ _⟩ = OnePoint.some 0 ∧
    medianChart M hij hjk hik
      ⟨specialPointOn hgen (markMedian M i j k) (smoothLift (M.mark_not_mem_nodes j)),
        specialPointOn_mk hgen _ _⟩ = OnePoint.some 1 ∧
    medianChart M hij hjk hik
      ⟨specialPointOn hgen (markMedian M i j k) (smoothLift (M.mark_not_mem_nodes k)),
        specialPointOn_mk hgen _ _⟩ = OnePoint.infty :=
  Classical.choose_spec (exists_medianChart M hij hjk hik)

lemma medianChart_qi {n : ℕ} (M : MarkedCurve 0 n) {i j k : Fin n}
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    let hgen : M.curve.arithmeticGenus = 0 := by simpa using M.genus_eq
    medianChart M hij hjk hik
      ⟨specialPointOn hgen (markMedian M i j k) (smoothLift (M.mark_not_mem_nodes i)),
        specialPointOn_mk hgen _ _⟩ = OnePoint.some 0 :=
  (medianChart_spec M hij hjk hik).1

lemma medianChart_qj {n : ℕ} (M : MarkedCurve 0 n) {i j k : Fin n}
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    let hgen : M.curve.arithmeticGenus = 0 := by simpa using M.genus_eq
    medianChart M hij hjk hik
      ⟨specialPointOn hgen (markMedian M i j k) (smoothLift (M.mark_not_mem_nodes j)),
        specialPointOn_mk hgen _ _⟩ = OnePoint.some 1 :=
  (medianChart_spec M hij hjk hik).2.1

lemma medianChart_qk {n : ℕ} (M : MarkedCurve 0 n) {i j k : Fin n}
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    let hgen : M.curve.arithmeticGenus = 0 := by simpa using M.genus_eq
    medianChart M hij hjk hik
      ⟨specialPointOn hgen (markMedian M i j k) (smoothLift (M.mark_not_mem_nodes k)),
        specialPointOn_mk hgen _ _⟩ = OnePoint.infty :=
  (medianChart_spec M hij hjk hik).2.2

/-- The lifted 3-mark map `threeMarkLift : M.curve.N → AN.RiemannSphere`: equals `medianChart` on
the median component `K₀`, and is constant on every other component `K ≠ K₀` with value at the
branch point `dir(K₀, K)`. -/
def threeMarkLift {n : ℕ} (M : MarkedCurve 0 n) {i j k : Fin n}
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (z : M.curve.N) : AN.RiemannSphere :=
  medianChart M hij hjk hik
    ⟨specialPointOn (by simpa using M.genus_eq) (markMedian M i j k) z,
      specialPointOn_mk (by simpa using M.genus_eq) _ _⟩

lemma threeMarkLift_of_mem {n : ℕ} (M : MarkedCurve 0 n) {i j k : Fin n}
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    {z : M.curve.N} (hz : ConnectedComponents.mk z = markMedian M i j k) :
    threeMarkLift M hij hjk hik z = medianChart M hij hjk hik ⟨z, hz⟩ := by
  unfold threeMarkLift
  congr 1
  exact Subtype.ext (specialPointOn_of_eq (by simpa using M.genus_eq) hz)

lemma threeMarkLift_of_ne {n : ℕ} (M : MarkedCurve 0 n) {i j k : Fin n}
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    {z : M.curve.N} (hz : ConnectedComponents.mk z ≠ markMedian M i j k) :
    threeMarkLift M hij hjk hik z =
      medianChart M hij hjk hik
        ⟨dir (by simpa using M.genus_eq) (Ne.symm hz),
          dir_mk (by simpa using M.genus_eq) (Ne.symm hz)⟩ := by
  unfold threeMarkLift
  congr 1
  exact Subtype.ext (specialPointOn_of_ne (by simpa using M.genus_eq) hz)

lemma threeMarkLift_eq_of_ν_eq {n : ℕ} (M : MarkedCurve 0 n) {i j k : Fin n}
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    {a b : M.curve.N} (hab : M.curve.ν a = M.curve.ν b) :
    threeMarkLift M hij hjk hik a = threeMarkLift M hij hjk hik b := by
  by_cases h : a = b
  · rw [h]
  have hgen : M.curve.arithmeticGenus = 0 := by simpa using M.genus_eq
  have hpair : M.curve.Paired a b := ⟨h, hab⟩
  have ha_br : a ∈ M.curve.branchPoints := ⟨b, hpair⟩
  have hb_br : b ∈ M.curve.branchPoints := ⟨a, hpair.symm⟩
  have hpa : M.curve.partner a = b := M.curve.partner_eq hpair
  have hpb : M.curve.partner b = a := M.curve.partner_eq hpair.symm
  have hcomp_ne : ConnectedComponents.mk a ≠ ConnectedComponents.mk b := by
    rw [← hpa]; exact genus0_no_self_loop hgen ha_br
  set K₀ := markMedian M i j k
  by_cases haK : ConnectedComponents.mk a = K₀
  · have hbK : ConnectedComponents.mk b ≠ K₀ := fun hb => hcomp_ne (haK.trans hb.symm)
    rw [threeMarkLift_of_mem M hij hjk hik haK, threeMarkLift_of_ne M hij hjk hik hbK]
    congr 1
    exact Subtype.ext (dir_unique hgen (Ne.symm hbK) ha_br haK (hpa ▸ (side_spec hgen ha_br).2.1))
  · by_cases hbK : ConnectedComponents.mk b = K₀
    · rw [threeMarkLift_of_ne M hij hjk hik haK, threeMarkLift_of_mem M hij hjk hik hbK]
      congr 1
      exact Subtype.ext (dir_unique hgen (Ne.symm haK) hb_br hbK (hpb ▸ (side_spec hgen hb_br).2.1)).symm
    · rw [threeMarkLift_of_ne M hij hjk hik haK, threeMarkLift_of_ne M hij hjk hik hbK]
      congr 1
      apply Subtype.ext
      have hpa_ne : ConnectedComponents.mk (M.curve.partner a) ≠ K₀ := by rw [hpa]; exact hbK
      have h1 := dir_eq_of_paired hgen ha_br haK hpa_ne
      have h2 : dir hgen (Ne.symm hpa_ne) = dir hgen (Ne.symm hbK) := by
        refine dir_unique hgen (Ne.symm hbK) (dir_mem_branchPoints hgen (Ne.symm hpa_ne))
          (dir_mk hgen (Ne.symm hpa_ne)) ?_
        have hmem := mem_side_dir hgen (Ne.symm hpa_ne)
        have hmk : ConnectedComponents.mk (M.curve.partner a) = ConnectedComponents.mk b :=
          congrArg ConnectedComponents.mk hpa
        exact hmk ▸ hmem
      exact h1.trans h2

/-- The canonical 3-mark stabilization map `threeMarkMap : M.curve.C → AN.RiemannSphere` for any
genus-0 `n`-marked curve `M` and pairwise distinct marks `i, j, k : Fin n`. -/
def threeMarkMap {n : ℕ} (M : MarkedCurve 0 n) {i j k : Fin n}
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (c : M.curve.C) : AN.RiemannSphere :=
  threeMarkLift M hij hjk hik (Classical.choose (M.curve.ν_surjective c))

lemma threeMarkMap_comp_ν {n : ℕ} (M : MarkedCurve 0 n) {i j k : Fin n}
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (z : M.curve.N) :
    threeMarkMap M hij hjk hik (M.curve.ν z) = threeMarkLift M hij hjk hik z :=
  threeMarkLift_eq_of_ν_eq M hij hjk hik (Classical.choose_spec (M.curve.ν_surjective (M.curve.ν z)))

lemma threeMarkMap_mark_i {n : ℕ} (M : MarkedCurve 0 n) {i j k : Fin n}
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    threeMarkMap M hij hjk hik (M.mark i) = OnePoint.some 0 := by
  rw [← smoothLift_ν (M.mark_not_mem_nodes i), threeMarkMap_comp_ν]
  exact medianChart_qi M hij hjk hik

lemma threeMarkMap_mark_j {n : ℕ} (M : MarkedCurve 0 n) {i j k : Fin n}
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    threeMarkMap M hij hjk hik (M.mark j) = OnePoint.some 1 := by
  rw [← smoothLift_ν (M.mark_not_mem_nodes j), threeMarkMap_comp_ν]
  exact medianChart_qj M hij hjk hik

lemma threeMarkMap_mark_k {n : ℕ} (M : MarkedCurve 0 n) {i j k : Fin n}
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    threeMarkMap M hij hjk hik (M.mark k) = OnePoint.infty := by
  rw [← smoothLift_ν (M.mark_not_mem_nodes k), threeMarkMap_comp_ν]
  exact medianChart_qk M hij hjk hik

/-- `threeMarkLift` is holomorphic (`ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω`) on `M.curve.N`. -/
lemma threeMarkLift_holomorphic {n : ℕ} (M : MarkedCurve 0 n) {i j k : Fin n}
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (threeMarkLift M hij hjk hik) := by
  have hgen : M.curve.arithmeticGenus = 0 := by simpa using M.genus_eq
  set K₀ := markMedian M i j k
  intro x
  by_cases hx : ConnectedComponents.mk x = K₀
  · have hopen : IsOpen (compSet M.curve K₀) := (isClopen_compSet M.curve K₀).2
    have hU : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω
        (fun y : (⟨compSet M.curve K₀, hopen⟩ : TopologicalSpace.Opens M.curve.N) =>
          medianChart M hij hjk hik y) ⟨x, hx⟩ :=
      (medianChart M hij hjk hik).contMDiff ⟨x, hx⟩
    have hval : (fun y : (⟨compSet M.curve K₀, hopen⟩ : TopologicalSpace.Opens M.curve.N) =>
        threeMarkLift M hij hjk hik y.1) =
        fun y => medianChart M hij hjk hik y := by
      funext y
      exact threeMarkLift_of_mem M hij hjk hik y.2
    rw [← hval] at hU
    exact contMDiffAt_subtype_iff.1 hU
  · have hopen : IsOpen (compSet M.curve (ConnectedComponents.mk x)) :=
      (isClopen_compSet M.curve _).2
    have hev : threeMarkLift M hij hjk hik =ᶠ[𝓝 x]
        fun _ => threeMarkLift M hij hjk hik x := by
      filter_upwards [hopen.mem_nhds rfl] with y hy
      change ConnectedComponents.mk y = ConnectedComponents.mk x at hy
      have hy' : ConnectedComponents.mk y ≠ K₀ := hy ▸ hx
      rw [threeMarkLift_of_ne M hij hjk hik hy', threeMarkLift_of_ne M hij hjk hik hx]
      congr 1
      apply Subtype.ext
      exact dir_unique hgen (Ne.symm hx) (dir_mem_branchPoints hgen (Ne.symm hy'))
        (dir_mk hgen (Ne.symm hy')) (hy ▸ mem_side_dir hgen (Ne.symm hy'))
    exact contMDiffAt_const.congr_of_eventuallyEq hev

/-- `threeMarkMap` is continuous on `M.curve.C`. -/
lemma threeMarkMap_continuous {n : ℕ} (M : MarkedCurve 0 n) {i j k : Fin n}
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    Continuous (threeMarkMap M hij hjk hik) := by
  rw [M.curve.isQuotientMap.continuous_iff]
  have heq : threeMarkMap M hij hjk hik ∘ M.curve.ν = threeMarkLift M hij hjk hik :=
    funext (threeMarkMap_comp_ν M hij hjk hik)
  rw [heq]
  exact (threeMarkLift_holomorphic M hij hjk hik).continuous

/-- `threeMarkMap` is constant on every closed half-curve `curveSideClosed hgen ha` when
`mk a = K₀` (or more generally whenever `K₀ ∉ side hgen ha`). -/
lemma threeMarkMap_const_on_curveSideClosed {n : ℕ} (M : MarkedCurve 0 n) {i j k : Fin n}
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    {a : M.curve.N} (ha : a ∈ M.curve.branchPoints)
    (hK0 : markMedian M i j k ∉ side (by simpa using M.genus_eq) ha) :
    ∀ c ∈ curveSideClosed (by simpa using M.genus_eq) ha,
      threeMarkMap M hij hjk hik c = threeMarkMap M hij hjk hik (M.curve.ν a) := by
  have hgen : M.curve.arithmeticGenus = 0 := by simpa using M.genus_eq
  set K₀ := markMedian M i j k
  rintro c ⟨x, hx, rfl⟩
  obtain ⟨K, hK, hxK⟩ := Set.mem_iUnion₂.1 hx
  have hx_in : ConnectedComponents.mk x ∈ side hgen ha := by
    change ConnectedComponents.mk x = K at hxK; rwa [hxK]
  have hx_ne : ConnectedComponents.mk x ≠ K₀ := fun h => hK0 (h ▸ hx_in)
  rw [threeMarkMap_comp_ν, threeMarkMap_comp_ν]
  by_cases haK : ConnectedComponents.mk a = K₀
  · rw [threeMarkLift_of_ne M hij hjk hik hx_ne, threeMarkLift_of_mem M hij hjk hik haK]
    congr 1
    exact Subtype.ext (dir_unique hgen (Ne.symm hx_ne) ha haK hx_in).symm
  · rw [threeMarkLift_of_ne M hij hjk hik hx_ne, threeMarkLift_of_ne M hij hjk hik haK]
    congr 1
    apply Subtype.ext
    set d := dir hgen (Ne.symm haK)
    have hd_br := dir_mem_branchPoints hgen (Ne.symm haK)
    have hd_mk : ConnectedComponents.mk d = K₀ := dir_mk hgen (Ne.symm haK)
    have ha_in_d : ConnectedComponents.mk a ∈ side hgen hd_br := mem_side_dir hgen (Ne.symm haK)
    have hd_out_a : ConnectedComponents.mk d ∉ side hgen ha := by rw [hd_mk]; exact hK0
    have hsub := (side_ssubset_of_mem_of_not_mem hgen hd_br ha ha_in_d hd_out_a).1
    exact (dir_unique hgen (Ne.symm hx_ne) hd_br hd_mk (hsub hx_in)).symm

/-- A map into an open subset of a complex 1-manifold is holomorphic iff its coercion to the
ambient manifold is holomorphic. -/
lemma contMDiff_to_opens {M N : Type} [TopologicalSpace M] [ChartedSpace ℂ M]
    [TopologicalSpace N] [ChartedSpace ℂ N]
    {U : TopologicalSpace.Opens N} {f : M → U}
    (hf : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (fun x => (f x : N))) :
    ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω f := by
  intro x
  have h := contMDiffAt_iff.1 (hf x)
  rw [contMDiffAt_iff]
  refine ⟨Topology.IsInducing.subtypeVal.continuousAt_iff.2 h.1, ?_⟩
  exact h.2

/-- **Isomorphism invariance** of `threeMarkMap`: any `e : MarkedCurve.Iso M₁ M₂` intertwines
`threeMarkMap M₁` and `threeMarkMap M₂`. -/
lemma threeMarkMap_iso_invariant {n : ℕ} {M₁ M₂ : MarkedCurve 0 n} (e : MarkedCurve.Iso M₁ M₂)
    {i j k : Fin n} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (c : M₁.curve.C) :
    threeMarkMap M₂ hij hjk hik (e.hom c) = threeMarkMap M₁ hij hjk hik c := by
  have hgen₁ : M₁.curve.arithmeticGenus = 0 := by simpa using M₁.genus_eq
  have hgen₂ : M₂.curve.arithmeticGenus = 0 := by simpa using M₂.genus_eq
  -- Transport `ConnectedComponents` along `e.lift : M₁.curve.N ≃ₘ^ω M₂.curve.N`.
  let eComp : ConnectedComponents M₁.curve.N ≃ ConnectedComponents M₂.curve.N :=
    { toFun := Quotient.lift (fun z : M₁.curve.N => ConnectedComponents.mk (e.lift z))
        (fun x y (h : connectedComponent x = connectedComponent y) => by
          have hmem : y ∈ connectedComponent x := h ▸ mem_connectedComponent
          have hmap := e.lift.continuous.mapsTo_connectedComponent x hmem
          exact ConnectedComponents.coe_eq_coe.2 (connectedComponent_eq hmap))
      invFun := Quotient.lift (fun z : M₂.curve.N => ConnectedComponents.mk (e.lift.symm z))
        (fun x y (h : connectedComponent x = connectedComponent y) => by
          have hmem : y ∈ connectedComponent x := h ▸ mem_connectedComponent
          have hmap := e.lift.symm.continuous.mapsTo_connectedComponent x hmem
          exact ConnectedComponents.coe_eq_coe.2 (connectedComponent_eq hmap))
      left_inv := fun K => by
        obtain ⟨z, rfl⟩ := ConnectedComponents.surjective_coe K
        change ConnectedComponents.mk (e.lift.symm (e.lift z)) = ConnectedComponents.mk z
        rw [e.lift.symm_apply_apply]
      right_inv := fun K => by
        obtain ⟨z, rfl⟩ := ConnectedComponents.surjective_coe K
        change ConnectedComponents.mk (e.lift (e.lift.symm z)) = ConnectedComponents.mk z
        rw [e.lift.apply_symm_apply] }
  have heComp_mk : ∀ z : M₁.curve.N,
      eComp (ConnectedComponents.mk z) = ConnectedComponents.mk (e.lift z) :=
    fun _ => rfl
  have he_br : ∀ a : M₁.curve.N, a ∈ M₁.curve.branchPoints ↔ e.lift a ∈ M₂.curve.branchPoints := by
    intro a
    constructor
    · rintro ⟨b, hne, hab⟩
      refine ⟨e.lift b, fun h => hne (e.lift.toEquiv.injective h), ?_⟩
      rw [← e.hom_ν, ← e.hom_ν, hab]
    · rintro ⟨b', hne, hab⟩
      refine ⟨e.lift.symm b', fun h => hne (by rw [h, e.lift.apply_symm_apply]), ?_⟩
      apply e.hom.injective
      rw [e.hom_ν, e.hom_ν, e.lift.apply_symm_apply, hab]
  have he_partner : ∀ a : M₁.curve.N, a ∈ M₁.curve.branchPoints →
      e.lift (M₁.curve.partner a) = M₂.curve.partner (e.lift a) := by
    intro a ha
    have hpair := M₁.curve.paired_partner ha
    have hpair' : M₂.curve.Paired (e.lift a) (e.lift (M₁.curve.partner a)) :=
      ⟨fun h => hpair.1 (e.lift.toEquiv.injective h), by rw [← e.hom_ν, ← e.hom_ν, hpair.2]⟩
    exact (M₂.curve.partner_eq hpair').symm
  have he_side : ∀ (a : M₁.curve.N) (ha : a ∈ M₁.curve.branchPoints) (K : ConnectedComponents M₁.curve.N),
      K ∈ side hgen₁ ha ↔ eComp K ∈ side hgen₂ ((he_br a).1 ha) := by
    intro a ha
    have ha' := (he_br a).1 ha
    have hEq : eComp '' side hgen₁ ha = side hgen₂ ha' := by
      have hs₁ := side_spec hgen₁ ha
      have hs₂ := side_spec hgen₂ ha'
      refine genus0_cut_unique hgen₂ ha' ?_ ?_ ?_ hs₂.1 hs₂.2.1 hs₂.2.2
      · rintro ⟨K, hK, hKe⟩
        have : K = ConnectedComponents.mk a := eComp.injective (hKe.trans (heComp_mk a).symm)
        exact hs₁.1 (this ▸ hK)
      · exact ⟨ConnectedComponents.mk (M₁.curve.partner a), hs₁.2.1,
          (heComp_mk _).trans (congrArg ConnectedComponents.mk (he_partner a ha))⟩
      · intro x' hx' ⟨K, hK, hKe⟩ hpx'
        set x := e.lift.symm x'
        have hx_br : x ∈ M₁.curve.branchPoints := (he_br x).2 (by rwa [e.lift.apply_symm_apply])
        have hx_mk : ConnectedComponents.mk x = K :=
          eComp.injective ((heComp_mk x).trans (by rw [e.lift.apply_symm_apply]; exact hKe.symm))
        have hpx_not : ConnectedComponents.mk (M₁.curve.partner x) ∉ side hgen₁ ha := by
          intro hmem
          apply hpx'
          refine ⟨ConnectedComponents.mk (M₁.curve.partner x), hmem, ?_⟩
          rw [heComp_mk, he_partner x hx_br, e.lift.apply_symm_apply]
        have hx_eq : x = M₁.curve.partner a := hs₁.2.2 x hx_br (hx_mk ▸ hK) hpx_not
        have : x' = e.lift (M₁.curve.partner a) := by
          rw [← hx_eq, e.lift.apply_symm_apply]
        exact this.trans (he_partner a ha)
    intro K
    rw [← hEq]
    exact ⟨fun h => ⟨K, h, rfl⟩, fun ⟨K', hK', hEq'⟩ => eComp.injective hEq' ▸ hK'⟩
  have he_markLift : ∀ m : Fin n,
      e.lift (smoothLift (M₁.mark_not_mem_nodes m)) = smoothLift (M₂.mark_not_mem_nodes m) := by
    intro m
    exact smoothLift_unique (M₂.mark_not_mem_nodes m)
      (by rw [← e.hom_ν, smoothLift_ν, e.hom_mark])
  have he_median : eComp (markMedian M₁ i j k) = markMedian M₂ i j k := by
    refine medianComp_unique hgen₂ _ _ _ (eComp (markMedian M₁ i j k)) fun a' ha' hmk h2 => ?_
    set a := e.lift.symm a'
    have ha_br : a ∈ M₁.curve.branchPoints := (he_br a).2 (by rwa [e.lift.apply_symm_apply])
    have ha_mk : ConnectedComponents.mk a = markMedian M₁ i j k :=
      eComp.injective ((heComp_mk a).trans (by rw [e.lift.apply_symm_apply]; exact hmk))
    have h2' : AtLeastTwo (side hgen₁ ha_br)
        (ConnectedComponents.mk (smoothLift (M₁.mark_not_mem_nodes i)))
        (ConnectedComponents.mk (smoothLift (M₁.mark_not_mem_nodes j)))
        (ConnectedComponents.mk (smoothLift (M₁.mark_not_mem_nodes k))) := by
      have hconv : ∀ m : Fin n,
          ConnectedComponents.mk (smoothLift (M₂.mark_not_mem_nodes m)) ∈ side hgen₂ ha' →
          ConnectedComponents.mk (smoothLift (M₁.mark_not_mem_nodes m)) ∈ side hgen₁ ha_br := by
        intro m hm
        rw [he_side a ha_br, heComp_mk, he_markLift m]
        convert hm using 2
        exact e.lift.apply_symm_apply a'
      rcases h2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨hconv i h1, hconv j h2⟩
      · exact Or.inr (Or.inl ⟨hconv j h1, hconv k h2⟩)
      · exact Or.inr (Or.inr ⟨hconv i h1, hconv k h2⟩)
    exact medianComp_spec hgen₁ _ _ _ a ha_br ha_mk h2'
  have he_dir : ∀ {K L : ConnectedComponents M₁.curve.N} (hKL : K ≠ L),
      e.lift (dir hgen₁ hKL) = dir hgen₂ (fun h => hKL (eComp.injective h)) := by
    intro K L hKL
    refine dir_unique hgen₂ _ ((he_br _).1 (dir_mem_branchPoints hgen₁ hKL))
      ((heComp_mk _).symm.trans (congrArg eComp (dir_mk hgen₁ hKL)))
      ((he_side _ (dir_mem_branchPoints hgen₁ hKL) L).1 (mem_side_dir hgen₁ hKL))
  have he_spec : ∀ z : M₁.curve.N,
      e.lift (specialPointOn hgen₁ (markMedian M₁ i j k) z) =
        specialPointOn hgen₂ (markMedian M₂ i j k) (e.lift z) := by
    intro z
    unfold specialPointOn
    by_cases hz : ConnectedComponents.mk z = markMedian M₁ i j k
    · have hz2 : ConnectedComponents.mk (e.lift z) = markMedian M₂ i j k := by
        rw [← heComp_mk, hz, he_median]
      rw [dif_pos hz, dif_pos hz2]
    · have hz2 : ConnectedComponents.mk (e.lift z) ≠ markMedian M₂ i j k := fun h =>
        hz (eComp.injective ((heComp_mk z).trans (h.trans he_median.symm)))
      rw [dif_neg hz, dif_neg hz2]
      have := he_dir (Ne.symm hz)
      convert this using 2
      exact he_median.symm
  -- Now compare the two biholomorphisms `medianChart M₁` and `medianChart M₂ ∘ e.lift` on `K₀`!
  let U₁ : TopologicalSpace.Opens M₁.curve.N :=
    ⟨compSet M₁.curve (markMedian M₁ i j k), (isClopen_compSet M₁.curve _).2⟩
  let U₂ : TopologicalSpace.Opens M₂.curve.N :=
    ⟨compSet M₂.curve (markMedian M₂ i j k), (isClopen_compSet M₂.curve _).2⟩
  have hmap₁₂ : ∀ x : U₁, e.lift x.1 ∈ U₂ := fun x => by
    change ConnectedComponents.mk (e.lift x.1) = markMedian M₂ i j k
    rw [← heComp_mk, x.2, he_median]
  have hmap₂₁ : ∀ y : U₂, e.lift.symm y.1 ∈ U₁ := fun y => by
    change ConnectedComponents.mk (e.lift.symm y.1) = markMedian M₁ i j k
    apply eComp.injective
    rw [heComp_mk, e.lift.apply_symm_apply, he_median]
    exact y.2
  let eU : U₁ ≃ₘ^ω⟮𝓘(ℂ, ℂ), 𝓘(ℂ, ℂ)⟯ U₂ :=
    { toFun := fun x => ⟨e.lift x.1, hmap₁₂ x⟩
      invFun := fun y => ⟨e.lift.symm y.1, hmap₂₁ y⟩
      left_inv := fun x => Subtype.ext (e.lift.symm_apply_apply x.1)
      right_inv := fun y => Subtype.ext (e.lift.apply_symm_apply y.1)
      contMDiff_toFun := contMDiff_to_opens (e.lift.contMDiff.comp contMDiff_subtype_val)
      contMDiff_invFun := contMDiff_to_opens (e.lift.symm.contMDiff.comp contMDiff_subtype_val) }
  let aut : RiemannSphere ≃ₘ^ω⟮𝓘(ℂ, ℂ), 𝓘(ℂ, ℂ)⟯ RiemannSphere :=
    (medianChart M₁ hij hjk hik).symm.trans (eU.trans (medianChart M₂ hij hjk hik))
  have haut_eq : ∀ u : U₁, aut (medianChart M₁ hij hjk hik u) = medianChart M₂ hij hjk hik (eU u) :=
    fun u => by
      show medianChart M₂ hij hjk hik (eU ((medianChart M₁ hij hjk hik).symm
        (medianChart M₁ hij hjk hik u))) = _
      rw [(medianChart M₁ hij hjk hik).symm_apply_apply]
  have hfix : ∀ s : RiemannSphere, aut s = s := riemannSphere_aut_fix_three aut
    (OnePoint.some 0) (OnePoint.some 1) OnePoint.infty
    (fun h => zero_ne_one (OnePoint.coe_injective h))
    (OnePoint.coe_ne_infty 1) (OnePoint.coe_ne_infty 0)
    (by
      have hsub : eU ⟨specialPointOn hgen₁ (markMedian M₁ i j k)
          (smoothLift (M₁.mark_not_mem_nodes i)), specialPointOn_mk hgen₁ _ _⟩ =
          ⟨specialPointOn hgen₂ (markMedian M₂ i j k)
            (smoothLift (M₂.mark_not_mem_nodes i)), specialPointOn_mk hgen₂ _ _⟩ :=
        Subtype.ext ((he_spec _).trans (by rw [he_markLift i]))
      calc aut (OnePoint.some 0)
          = aut (medianChart M₁ hij hjk hik ⟨specialPointOn hgen₁ (markMedian M₁ i j k)
              (smoothLift (M₁.mark_not_mem_nodes i)), specialPointOn_mk hgen₁ _ _⟩) := by
                rw [medianChart_qi M₁ hij hjk hik]
        _ = medianChart M₂ hij hjk hik (eU _) := haut_eq _
        _ = medianChart M₂ hij hjk hik ⟨specialPointOn hgen₂ (markMedian M₂ i j k)
              (smoothLift (M₂.mark_not_mem_nodes i)), specialPointOn_mk hgen₂ _ _⟩ := by rw [hsub]
        _ = OnePoint.some 0 := medianChart_qi M₂ hij hjk hik)
    (by
      have hsub : eU ⟨specialPointOn hgen₁ (markMedian M₁ i j k)
          (smoothLift (M₁.mark_not_mem_nodes j)), specialPointOn_mk hgen₁ _ _⟩ =
          ⟨specialPointOn hgen₂ (markMedian M₂ i j k)
            (smoothLift (M₂.mark_not_mem_nodes j)), specialPointOn_mk hgen₂ _ _⟩ :=
        Subtype.ext ((he_spec _).trans (by rw [he_markLift j]))
      calc aut (OnePoint.some 1)
          = aut (medianChart M₁ hij hjk hik ⟨specialPointOn hgen₁ (markMedian M₁ i j k)
              (smoothLift (M₁.mark_not_mem_nodes j)), specialPointOn_mk hgen₁ _ _⟩) := by
                rw [medianChart_qj M₁ hij hjk hik]
        _ = medianChart M₂ hij hjk hik (eU _) := haut_eq _
        _ = medianChart M₂ hij hjk hik ⟨specialPointOn hgen₂ (markMedian M₂ i j k)
              (smoothLift (M₂.mark_not_mem_nodes j)), specialPointOn_mk hgen₂ _ _⟩ := by rw [hsub]
        _ = OnePoint.some 1 := medianChart_qj M₂ hij hjk hik)
    (by
      have hsub : eU ⟨specialPointOn hgen₁ (markMedian M₁ i j k)
          (smoothLift (M₁.mark_not_mem_nodes k)), specialPointOn_mk hgen₁ _ _⟩ =
          ⟨specialPointOn hgen₂ (markMedian M₂ i j k)
            (smoothLift (M₂.mark_not_mem_nodes k)), specialPointOn_mk hgen₂ _ _⟩ :=
        Subtype.ext ((he_spec _).trans (by rw [he_markLift k]))
      calc aut OnePoint.infty
          = aut (medianChart M₁ hij hjk hik ⟨specialPointOn hgen₁ (markMedian M₁ i j k)
              (smoothLift (M₁.mark_not_mem_nodes k)), specialPointOn_mk hgen₁ _ _⟩) := by
                rw [medianChart_qk M₁ hij hjk hik]
        _ = medianChart M₂ hij hjk hik (eU _) := haut_eq _
        _ = medianChart M₂ hij hjk hik ⟨specialPointOn hgen₂ (markMedian M₂ i j k)
              (smoothLift (M₂.mark_not_mem_nodes k)), specialPointOn_mk hgen₂ _ _⟩ := by rw [hsub]
        _ = OnePoint.infty := medianChart_qk M₂ hij hjk hik)
  obtain ⟨z, rfl⟩ := M₁.curve.ν_surjective c
  rw [e.hom_ν, threeMarkMap_comp_ν, threeMarkMap_comp_ν]
  unfold threeMarkLift
  have hsub : eU ⟨specialPointOn hgen₁ (markMedian M₁ i j k) z, specialPointOn_mk hgen₁ _ _⟩ =
      ⟨specialPointOn hgen₂ (markMedian M₂ i j k) (e.lift z), specialPointOn_mk hgen₂ _ _⟩ :=
    Subtype.ext (he_spec z)
  rw [← hsub, ← haut_eq, hfix]

/-- **Monotonicity** of `threeMarkMap`: the preimage of every connected subset `D ⊆ RiemannSphere`
is connected in `M.curve.C`. -/
lemma threeMarkMap_monotone {n : ℕ} (M : MarkedCurve 0 n) {i j k : Fin n}
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    {D : Set AN.RiemannSphere} (hD : IsConnected D) :
    IsConnected (threeMarkMap M hij hjk hik ⁻¹' D) := by
  have hgen : M.curve.arithmeticGenus = 0 := by simpa using M.genus_eq
  set K₀ := markMedian M i j k
  set f := threeMarkMap M hij hjk hik
  let U₀ : TopologicalSpace.Opens M.curve.N := ⟨compSet M.curve K₀, (isClopen_compSet M.curve K₀).2⟩
  -- Define `Base := M.curve.ν '' (Subtype.val '' ((medianChart M ...) ⁻¹' D)) ⊆ f ⁻¹' D`.
  let baseN : Set U₀ := medianChart M hij hjk hik ⁻¹' D
  let baseC : Set M.curve.C := (fun u : U₀ => M.curve.ν u.1) '' baseN
  have hbase_conn : IsConnected baseC := by
    have h1 : IsConnected baseN := by
      have heq : baseN = (medianChart M hij hjk hik).symm '' D := by
        ext u
        simp only [baseN, Set.mem_preimage, Set.mem_image]
        exact ⟨fun hu => ⟨_, hu, (medianChart M hij hjk hik).symm_apply_apply u⟩,
          fun ⟨y, hy, hye⟩ => by rw [← hye, (medianChart M hij hjk hik).apply_symm_apply]; exact hy⟩
      rw [heq]
      exact hD.image _ (medianChart M hij hjk hik).symm.continuous.continuousOn
    exact h1.image _ (M.curve.isQuotientMap.continuous.comp continuous_subtype_val).continuousOn
  have hbase_sub : baseC ⊆ f ⁻¹' D := by
    rintro _ ⟨u, hu, rfl⟩
    change threeMarkMap M hij hjk hik (M.curve.ν u.1) ∈ D
    rw [threeMarkMap_comp_ν, threeMarkLift_of_mem M hij hjk hik u.2]
    exact hu
  have hcover : ∀ c ∈ f ⁻¹' D, ∃ S : Set M.curve.C, IsConnected S ∧ c ∈ S ∧ S ⊆ f ⁻¹' D ∧
      (S ∩ baseC).Nonempty := by
    intro c hc
    obtain ⟨z, rfl⟩ := M.curve.ν_surjective c
    by_cases hz : ConnectedComponents.mk z = K₀
    · have hz_in : M.curve.ν z ∈ baseC := by
        refine ⟨⟨z, hz⟩, ?_, rfl⟩
        change medianChart M hij hjk hik ⟨z, hz⟩ ∈ D
        rw [← threeMarkLift_of_mem M hij hjk hik hz, ← threeMarkMap_comp_ν]
        exact hc
      exact ⟨baseC, hbase_conn, hz_in, hbase_sub, ⟨M.curve.ν z, hz_in, hz_in⟩⟩
    · set a := dir hgen (Ne.symm hz)
      have ha := dir_mem_branchPoints hgen (Ne.symm hz)
      have haK : ConnectedComponents.mk a = K₀ := dir_mk hgen (Ne.symm hz)
      have hK0_not : K₀ ∉ side hgen ha := fun h =>
        (side_spec hgen ha).1 (haK.symm ▸ h)
      have hfa : threeMarkMap M hij hjk hik (M.curve.ν a) =
          threeMarkMap M hij hjk hik (M.curve.ν z) := by
        rw [threeMarkMap_comp_ν, threeMarkMap_comp_ν,
          threeMarkLift_of_mem M hij hjk hik haK, threeMarkLift_of_ne M hij hjk hik hz]
      have ha_base : M.curve.ν a ∈ baseC := by
        refine ⟨⟨a, haK⟩, ?_, rfl⟩
        change medianChart M hij hjk hik ⟨a, haK⟩ ∈ D
        rw [← threeMarkLift_of_mem M hij hjk hik haK, ← threeMarkMap_comp_ν, hfa]
        exact hc
      refine ⟨curveSideClosed hgen ha, isConnected_curveSideClosed hgen ha,
        ⟨z, Set.mem_iUnion₂.2 ⟨_, mem_side_dir hgen (Ne.symm hz), rfl⟩, rfl⟩, ?_, ?_⟩
      · intro c' hc'
        change threeMarkMap M hij hjk hik c' ∈ D
        rw [threeMarkMap_const_on_curveSideClosed M hij hjk hik ha hK0_not c' hc', hfa]
        exact hc
      · exact ⟨M.curve.ν a, ⟨M.curve.partner a, Set.mem_iUnion₂.2 ⟨_, (side_spec hgen ha).2.1, rfl⟩,
          M.curve.ν_partner a⟩, ha_base⟩
  have hne : (f ⁻¹' D).Nonempty := hbase_conn.nonempty.mono hbase_sub
  refine ⟨hne, ?_⟩
  -- Use `isPreconnected_iff_subset_of_fully_disjoint_closed` or direct open-cover argument!
  intro U V hUo hVo hsub hU hV
  -- Since `baseC` is connected and covered by `U, V`, if `f ⁻¹' D ∩ (U ∩ V) = ∅`,
  -- `baseC` lies entirely in `U` or entirely in `V`, and every `S` intersects `baseC`,
  -- so every `S` lies in the same open set — contradiction!
  by_contra hdisj
  rw [Set.not_nonempty_iff_eq_empty] at hdisj
  have hUV : ∀ c ∈ f ⁻¹' D, ¬ (c ∈ U ∧ c ∈ V) := fun c hc h => by
    have : c ∈ (∅ : Set M.curve.C) := hdisj ▸ ⟨hc, h⟩; exact this
  have hbase_in : baseC ⊆ U ∨ baseC ⊆ V := by
    by_cases h1 : (baseC ∩ U).Nonempty
    · by_cases h2 : (baseC ∩ V).Nonempty
      · obtain ⟨c, hcB, hcU, hcV⟩ := hbase_conn.isPreconnected U V hUo hVo (hbase_sub.trans hsub) h1 h2
        exact False.elim (hUV c (hbase_sub hcB) ⟨hcU, hcV⟩)
      · left; exact fun c hc => (hsub (hbase_sub hc)).resolve_right fun hcV => h2 ⟨c, hc, hcV⟩
    · right; exact fun c hc => (hsub (hbase_sub hc)).resolve_left fun hcU => h1 ⟨c, hc, hcU⟩
  rcases hbase_in with hbU | hbV
  · obtain ⟨c, hcD, hcV⟩ := hV
    obtain ⟨S, hSconn, hcS, hSD, ⟨b, hbS, hbB⟩⟩ := hcover c hcD
    obtain ⟨x, hxS, hxU, hxV⟩ := hSconn.isPreconnected U V hUo hVo (hSD.trans hsub)
      ⟨b, hbS, hbU hbB⟩ ⟨c, hcS, hcV⟩
    exact hUV x (hSD hxS) ⟨hxU, hxV⟩
  · obtain ⟨c, hcD, hcU⟩ := hU
    obtain ⟨S, hSconn, hcS, hSD, ⟨b, hbS, hbB⟩⟩ := hcover c hcD
    obtain ⟨x, hxS, hxU, hxV⟩ := hSconn.isPreconnected U V hUo hVo (hSD.trans hsub)
      ⟨c, hcS, hcU⟩ ⟨b, hbS, hbV hbB⟩
    exact hUV x (hSD hxS) ⟨hxU, hxV⟩

/-- Outside the finite set `threeMarkMap '' M.curve.nodes`, `threeMarkMap` is injective! -/
lemma threeMarkMap_inj_outside_nodes {n : ℕ} (M : MarkedCurve 0 n) {i j k : Fin n}
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    {c₁ c₂ : M.curve.C}
    (hnot : threeMarkMap M hij hjk hik c₁ ∉ threeMarkMap M hij hjk hik '' M.curve.nodes)
    (heq : threeMarkMap M hij hjk hik c₁ = threeMarkMap M hij hjk hik c₂) :
    c₁ = c₂ := by
  have hgen : M.curve.arithmeticGenus = 0 := by simpa using M.genus_eq
  set K₀ := markMedian M i j k
  obtain ⟨z₁, rfl⟩ := M.curve.ν_surjective c₁
  obtain ⟨z₂, rfl⟩ := M.curve.ν_surjective c₂
  have hz1 : ConnectedComponents.mk z₁ = K₀ := by
    by_contra hne
    set a := dir hgen (Ne.symm hne)
    have ha := dir_mem_branchPoints hgen (Ne.symm hne)
    have ha_node : M.curve.ν a ∈ M.curve.nodes :=
      ⟨a, M.curve.partner a, (M.curve.paired_partner ha).1, rfl, (M.curve.paired_partner ha).2.symm⟩
    apply hnot
    refine ⟨M.curve.ν a, ha_node, ?_⟩
    rw [threeMarkMap_comp_ν, threeMarkMap_comp_ν,
      threeMarkLift_of_mem M hij hjk hik (dir_mk hgen (Ne.symm hne)),
      threeMarkLift_of_ne M hij hjk hik hne]
  have hz2 : ConnectedComponents.mk z₂ = K₀ := by
    by_contra hne
    set a := dir hgen (Ne.symm hne)
    have ha := dir_mem_branchPoints hgen (Ne.symm hne)
    have ha_node : M.curve.ν a ∈ M.curve.nodes :=
      ⟨a, M.curve.partner a, (M.curve.paired_partner ha).1, rfl, (M.curve.paired_partner ha).2.symm⟩
    apply hnot
    refine ⟨M.curve.ν a, ha_node, ?_⟩
    rw [heq, threeMarkMap_comp_ν, threeMarkMap_comp_ν,
      threeMarkLift_of_mem M hij hjk hik (dir_mk hgen (Ne.symm hne)),
      threeMarkLift_of_ne M hij hjk hik hne]
  rw [threeMarkMap_comp_ν, threeMarkMap_comp_ν,
    threeMarkLift_of_mem M hij hjk hik hz1, threeMarkLift_of_mem M hij hjk hik hz2] at heq
  have hinj := (medianChart M hij hjk hik).toEquiv.injective heq
  exact congrArg M.curve.ν (congrArg Subtype.val hinj)

end DualTree

end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajDMUnique
end

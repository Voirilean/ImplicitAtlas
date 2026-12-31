import ImplicitAtlas.Impl.Full.DM.Uniformization.Basic
import ImplicitAtlas.Impl.Full.DM.StableComponents.Basic
import ImplicitAtlas.Impl.Full.DM.UniversalProjection.Surjectivity.SphereRigidity.Basic
import ImplicitAtlas.Impl.Full.GW.MarkedNodes.Topology

/-!
# Genus-0 Nodal Curve Dual Tree Basics

Three-point normalization on `AN.RiemannSphere`, component clopenness/finiteness on `Γ.N`,
the Prim cut-crossing bound `Γ.numComponents ≤ Γ.numNodes + 1`, and genus-0 consequences
(every component has genus 0 and is biholomorphic to `AN.RiemannSphere`, and
`Γ.numComponents = Γ.numNodes + 1`).
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Filter
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.DM ImplicitAtlas.Full.AN
open ImplicitAtlas.Full.DM.Impl.Uniformization
open ImplicitAtlas.Full.DM.Impl.StableComponents
open ImplicitAtlas.Full.DM.Impl.ElementaryContraction
open ImplicitAtlas.Full.DM.Impl.UniversalProjection.SphereRigidity

namespace ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajDMUnique.Inj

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
    change ConnectedComponents.mk a = Ka at haKa; rwa [haKa]
  have hbSc : ConnectedComponents.mk b ∉ S := by
    change ConnectedComponents.mk b = Kb at hbKb; rwa [hbKb]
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
        have hScne : Sᶜ.Nonempty := by rw [← Finset.card_pos, Finset.card_compl]; omega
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
    obtain ⟨c⟩ := ‹Nonempty Γ.C›; exact ⟨(Γ.ν_surjective c).choose⟩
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
      obtain ⟨K, hK⟩ := hScne; exact ⟨K, Finset.mem_compl.1 hK⟩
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
      rw [h3, ← hpa']; exact Or.inr ⟨haS, hpaS⟩
  have hbound := card_le_edges_add_one edges u v hcut
  have hcomp : Γ.numComponents = Fintype.card (ConnectedComponents Γ.N) := Nat.card_eq_fintype_card
  have hnodes : Γ.numNodes = edges.card := Set.ncard_eq_toFinset_card Γ.nodes Γ.nodes_finite
  rw [hcomp, hnodes]
  exact hbound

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

end DualTree

end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajDMUnique.Inj

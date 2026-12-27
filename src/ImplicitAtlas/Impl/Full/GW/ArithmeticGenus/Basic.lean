import ImplicitAtlas.Specs.Full.GW.MarkedNodes
import ImplicitAtlas.Impl.Full.GW.MarkedNodes.Topology

/-!
# Nonnegativity of arithmetic genus for connected nodal curves (GW_ARITH_GENUS)

Proves `ImplicitAtlas.Full.GW.ArithmeticGenusNonnegStatement` (Pardon Def. 9.1.1):
for every connected compact nodal Riemann surface `Γ`,
`Γ.arithmeticGenus = ∑_K g_K + #nodes - #components + 1 ≥ 0`.
-/

open scoped Manifold ContDiff Topology
open ImplicitAtlas.Full.GW

noncomputable section

namespace ImplicitAtlas.Impl.Full.GW.ArithmeticGenus.Basic

/-- Every connected component of the normalization `Γ.N` (a complex 1-manifold) is open. -/
private lemma isOpen_connectedComponent_N (Γ : NodalCurve) (x : Γ.N) :
    IsOpen (connectedComponent x) := by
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

/-- The normalization `Γ.N` has finitely many connected components. -/
private lemma finite_connectedComponents (Γ : NodalCurve) :
    Finite (ConnectedComponents Γ.N) := by
  have hopen : ∀ K : ConnectedComponents Γ.N, IsOpen (ConnectedComponents.mk ⁻¹' {K} : Set Γ.N) := by
    intro K
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe K
    have hpre : (ConnectedComponents.mk ⁻¹' {ConnectedComponents.mk x} : Set Γ.N) =
        connectedComponent x := by
      ext y
      simp [ConnectedComponents.coe_eq_coe, connectedComponent_eq_iff_mem]
    rw [hpre]
    exact isOpen_connectedComponent_N Γ x
  have hcov : (Set.univ : Set Γ.N) ⊆ ⋃ K : ConnectedComponents Γ.N,
      (ConnectedComponents.mk ⁻¹' {K} : Set Γ.N) := by
    intro x _
    exact Set.mem_iUnion.2 ⟨ConnectedComponents.mk x, rfl⟩
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover _ hopen hcov
  have hall : ∀ K : ConnectedComponents Γ.N, K ∈ t := by
    intro K
    obtain ⟨x, hx⟩ := ConnectedComponents.surjective_coe K
    have hx' : x ∈ ⋃ K' ∈ t, (ConnectedComponents.mk ⁻¹' {K'} : Set Γ.N) := ht (Set.mem_univ x)
    obtain ⟨K', hK't, hK'x⟩ := Set.mem_iUnion₂.1 hx'
    have hEq : K = K' := hx.symm.trans hK'x
    rwa [hEq]
  letI : Fintype (ConnectedComponents Γ.N) := ⟨t, hall⟩
  infer_instance

/-- Each connected component fibre `ConnectedComponents.mk ⁻¹' {K}` is closed in `Γ.N`. -/
private lemma isClosed_componentFibre (Γ : NodalCurve) (K : ConnectedComponents Γ.N) :
    IsClosed (ConnectedComponents.mk ⁻¹' {K} : Set Γ.N) := by
  obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe K
  have hpre : (ConnectedComponents.mk ⁻¹' {ConnectedComponents.mk x} : Set Γ.N) =
      connectedComponent x := by
    ext y
    simp [ConnectedComponents.coe_eq_coe, connectedComponent_eq_iff_mem]
  rw [hpre]
  exact isClosed_connectedComponent

/-- Prim-style bound: if every nonempty proper cut of a nonempty finite vertex set `V`
is crossed by some edge in `E`, then `|V| ≤ |E| + 1`. -/
private lemma card_le_edges_add_one {V E : Type} [Fintype V] [DecidableEq V] [DecidableEq E]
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
      · have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.2 hm
        obtain ⟨S, F, hScard, hFsub, hFcard, hFinv⟩ := ih hm1 (Nat.le_of_succ_le hkle)
        have hSne : S.Nonempty := Finset.card_pos.1 (by omega)
        have hScne : Sᶜ.Nonempty := by
          rw [← Finset.card_pos, Finset.card_compl]
          omega
        obtain ⟨e, he_edges, he_cut⟩ := hcut S hSne hScne
        have he_notF : e ∉ F := by
          intro heF
          have ⟨huS, hvS⟩ := hFinv e heF
          rcases he_cut with ⟨_, hv⟩ | ⟨_, hu⟩
          · exact hv hvS
          · exact hu huS
        rcases he_cut with ⟨huS, hvS⟩ | ⟨hvS, huS⟩
        · refine ⟨insert (v e) S, insert e F, ?_, ?_, ?_, ?_⟩
          · rw [Finset.card_insert_of_not_mem hvS, hScard]
          · exact Finset.insert_subset he_edges hFsub
          · rw [Finset.card_insert_of_not_mem he_notF]; omega
          · intro e' he'
            rcases Finset.mem_insert.1 he' with rfl | he'F
            · exact ⟨Finset.mem_insert_of_mem huS, Finset.mem_insert_self _ _⟩
            · exact ⟨Finset.mem_insert_of_mem (hFinv e' he'F).1,
                Finset.mem_insert_of_mem (hFinv e' he'F).2⟩
        · refine ⟨insert (u e) S, insert e F, ?_, ?_, ?_, ?_⟩
          · rw [Finset.card_insert_of_not_mem huS, hScard]
          · exact Finset.insert_subset he_edges hFsub
          · rw [Finset.card_insert_of_not_mem he_notF]; omega
          · intro e' he'
            rcases Finset.mem_insert.1 he' with rfl | he'F
            · exact ⟨Finset.mem_insert_self _ _, Finset.mem_insert_of_mem hvS⟩
            · exact ⟨Finset.mem_insert_of_mem (hFinv e' he'F).1,
                Finset.mem_insert_of_mem (hFinv e' he'F).2⟩
  have hpos : 1 ≤ Fintype.card V := Fintype.card_pos
  obtain ⟨_, F, _, hFsub, hFcard, _⟩ := hstep (Fintype.card V) hpos le_rfl
  have hFle : F.card ≤ edges.card := Finset.card_le_card hFsub
  omega

/-- The number of connected components of the normalization is at most `#nodes + 1`. -/
private lemma numComponents_le_numNodes_add_one (Γ : NodalCurve) :
    Γ.numComponents ≤ Γ.numNodes + 1 := by
  classical
  haveI : Finite (ConnectedComponents Γ.N) := finite_connectedComponents Γ
  letI : Fintype (ConnectedComponents Γ.N) := Fintype.ofFinite _
  haveI : Nonempty Γ.C := Γ.connected.toNonempty
  haveI : Nonempty Γ.N := by
    obtain ⟨c⟩ := ‹Nonempty Γ.C›
    obtain ⟨a, _⟩ := Γ.ν_surjective c
    exact ⟨a⟩
  haveI : Nonempty (ConnectedComponents Γ.N) :=
    ⟨ConnectedComponents.mk (Classical.arbitrary Γ.N)⟩
  let edges : Finset Γ.C := Γ.nodes_finite.toFinset
  let u : Γ.C → ConnectedComponents Γ.N := fun c =>
    if h : c ∈ Γ.nodes then ConnectedComponents.mk (Classical.choose h)
    else Classical.arbitrary _
  let v : Γ.C → ConnectedComponents Γ.N := fun c =>
    if h : c ∈ Γ.nodes then ConnectedComponents.mk (Classical.choose (Classical.choose_spec h))
    else Classical.arbitrary _
  have hcut : ∀ S : Finset (ConnectedComponents Γ.N), S.Nonempty → Sᶜ.Nonempty →
      ∃ c ∈ edges, (u c ∈ S ∧ v c ∉ S) ∨ (v c ∈ S ∧ u c ∉ S) := by
    intro S hSne hScne
    let A0 : Set Γ.N := ⋃ K ∈ S, (ConnectedComponents.mk ⁻¹' {K} : Set Γ.N)
    let B0 : Set Γ.N := ⋃ K ∈ Sᶜ, (ConnectedComponents.mk ⁻¹' {K} : Set Γ.N)
    have hbiUnion_closed : ∀ T : Finset (ConnectedComponents Γ.N),
        IsClosed (⋃ K ∈ T, (ConnectedComponents.mk ⁻¹' {K} : Set Γ.N)) := by
      intro T
      induction T using Finset.induction_on with
      | empty => simp
      | @insert K T _ ih =>
        have heq : (⋃ K' ∈ insert K T, (ConnectedComponents.mk ⁻¹' {K'} : Set Γ.N)) =
            (ConnectedComponents.mk ⁻¹' {K} : Set Γ.N) ∪
            (⋃ K' ∈ T, (ConnectedComponents.mk ⁻¹' {K'} : Set Γ.N)) := by
          ext z
          simp
        rw [heq]
        exact (isClosed_componentFibre Γ K).union ih
    have hA0_closed : IsClosed A0 := hbiUnion_closed S
    have hB0_closed : IsClosed B0 := hbiUnion_closed Sᶜ
    let A : Set Γ.C := Γ.ν '' A0
    let B : Set Γ.C := Γ.ν '' B0
    have hA_closed : IsClosed A := Γ.isClosedMap_ν A0 hA0_closed
    have hB_closed : IsClosed B := Γ.isClosedMap_ν B0 hB0_closed
    have hA_ne : A.Nonempty := by
      obtain ⟨K, hKS⟩ := hSne
      obtain ⟨a, ha⟩ := ConnectedComponents.surjective_coe K
      exact ⟨Γ.ν a, a, Set.mem_iUnion₂.2 ⟨K, hKS, ha⟩, rfl⟩
    have hB_ne : B.Nonempty := by
      obtain ⟨K, hKSc⟩ := hScne
      obtain ⟨b, hb⟩ := ConnectedComponents.surjective_coe K
      exact ⟨Γ.ν b, b, Set.mem_iUnion₂.2 ⟨K, hKSc, hb⟩, rfl⟩
    have hAB_univ : (Set.univ : Set Γ.C) ⊆ A ∪ B := by
      intro c _
      obtain ⟨x, rfl⟩ := Γ.ν_surjective c
      by_cases hx : ConnectedComponents.mk x ∈ S
      · exact Or.inl ⟨x, Set.mem_iUnion₂.2 ⟨ConnectedComponents.mk x, hx, rfl⟩, rfl⟩
      · exact Or.inr ⟨x, Set.mem_iUnion₂.2
          ⟨ConnectedComponents.mk x, Finset.mem_compl.2 hx, rfl⟩, rfl⟩
    have hAB_inter : (A ∩ B).Nonempty := by
      by_contra h_empty
      rw [Set.not_nonempty_iff_eq_empty] at h_empty
      have hcov_compl : (Set.univ : Set Γ.C) ⊆ Aᶜ ∪ Bᶜ := by
        intro c _
        by_contra hc
        rw [Set.mem_union, not_or, Set.mem_compl_iff, Set.mem_compl_iff, not_not, not_not] at hc
        have : c ∈ (∅ : Set Γ.C) := h_empty ▸ hc
        exact this
      have hAc_ne : (Set.univ ∩ Aᶜ).Nonempty := by
        obtain ⟨b, hb⟩ := hB_ne
        refine ⟨b, trivial, fun hbA => ?_⟩
        have : b ∈ (∅ : Set Γ.C) := h_empty ▸ ⟨hbA, hb⟩
        exact this
      have hBc_ne : (Set.univ ∩ Bᶜ).Nonempty := by
        obtain ⟨a, ha⟩ := hA_ne
        refine ⟨a, trivial, fun haB => ?_⟩
        have : a ∈ (∅ : Set Γ.C) := h_empty ▸ ⟨ha, haB⟩
        exact this
      obtain ⟨c, _, hcA, hcB⟩ := Γ.connected.isPreconnected_univ Aᶜ Bᶜ
        hA_closed.isOpen_compl hB_closed.isOpen_compl hcov_compl hAc_ne hBc_ne
      rcases hAB_univ (Set.mem_univ c) with hA | hB
      · exact hcA hA
      · exact hcB hB
    obtain ⟨c, ⟨a, haA0, rfl⟩, ⟨b, hbB0, hba⟩⟩ := hAB_inter
    obtain ⟨Ka, hKaS, haKa⟩ := Set.mem_iUnion₂.1 haA0
    obtain ⟨Kb, hKbSc, hbKb⟩ := Set.mem_iUnion₂.1 hbB0
    have ha_mem : ConnectedComponents.mk a ∈ S := by
      have : ConnectedComponents.mk a = Ka := haKa
      rwa [this]
    have hb_not_mem : ConnectedComponents.mk b ∉ S := by
      have : ConnectedComponents.mk b = Kb := hbKb
      rw [this]
      exact Finset.mem_compl.1 hKbSc
    have hab_ne : a ≠ b := by
      intro heq
      subst heq
      exact hb_not_mem ha_mem
    have hc_node : Γ.ν a ∈ Γ.nodes := ⟨a, b, hab_ne, rfl, hba⟩
    have hc_edges : Γ.ν a ∈ edges := (Set.Finite.mem_toFinset Γ.nodes_finite).2 hc_node
    let a0 : Γ.N := Classical.choose hc_node
    let b0 : Γ.N := Classical.choose (Classical.choose_spec hc_node)
    have hspec : a0 ≠ b0 ∧ Γ.ν a0 = Γ.ν a ∧ Γ.ν b0 = Γ.ν a :=
      Classical.choose_spec (Classical.choose_spec hc_node)
    have hu_eq : u (Γ.ν a) = ConnectedComponents.mk a0 := dif_pos hc_node
    have hv_eq : v (Γ.ν a) = ConnectedComponents.mk b0 := dif_pos hc_node
    refine ⟨Γ.ν a, hc_edges, ?_⟩
    rw [hu_eq, hv_eq]
    rcases Γ.fibre_le_two a0 b0 a (hspec.2.1.trans hspec.2.2.symm) hspec.2.1 with h1 | h2 | h3
    · exact absurd h1 hspec.1
    · rcases Γ.fibre_le_two a0 b0 b (hspec.2.1.trans hspec.2.2.symm)
          (hspec.2.1.trans hba.symm) with h4 | h5 | h6
      · exact absurd h4 hspec.1
      · exact absurd (h2.symm.trans h5) hab_ne
      · rw [h2, h6]; exact Or.inl ⟨ha_mem, hb_not_mem⟩
    · rcases Γ.fibre_le_two a0 b0 b (hspec.2.1.trans hspec.2.2.symm)
          (hspec.2.1.trans hba.symm) with h4 | h5 | h6
      · exact absurd h4 hspec.1
      · rw [h3, h5]; exact Or.inr ⟨ha_mem, hb_not_mem⟩
      · exact absurd (h3.symm.trans h6) hab_ne
  have hbound : Fintype.card (ConnectedComponents Γ.N) ≤ edges.card + 1 :=
    card_le_edges_add_one edges u v hcut
  have hcomp : Γ.numComponents = Fintype.card (ConnectedComponents Γ.N) := by
    unfold NodalCurve.numComponents
    exact Nat.card_eq_fintype_card
  have hnodes : Γ.numNodes = edges.card := by
    unfold NodalCurve.numNodes
    exact Set.ncard_eq_toFinset_card Γ.nodes Γ.nodes_finite
  rw [hcomp, hnodes]
  exact hbound

/-- Pardon Def. 9.1.1 · 连通结点曲线的算术亏格非负 -/
theorem proved : ArithmeticGenusNonnegStatement := by
  intro Γ
  unfold NodalCurve.arithmeticGenus
  have hsum : (0 : ℤ) ≤ ∑ᶠ K : ConnectedComponents Γ.N, (Γ.componentGenus K : ℤ) :=
    finsum_nonneg fun K => Int.natCast_nonneg _
  have hgraph : (Γ.numComponents : ℤ) ≤ (Γ.numNodes : ℤ) + 1 := by
    exact_mod_cast numComponents_le_numNodes_add_one Γ
  linarith

end ImplicitAtlas.Impl.Full.GW.ArithmeticGenus.Basic

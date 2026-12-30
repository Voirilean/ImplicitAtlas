import ImplicitAtlas.Specs.Full.HF.TrajCompactSplit
import ImplicitAtlas.Impl.Full.GW.ArithmeticGenus.Basic
import ImplicitAtlas.Impl.Full.DM.Uniformization.Basic
import ImplicitAtlas.Impl.Full.DM.UniversalProjection.Surjectivity.SphereRigidity.Basic
import ImplicitAtlas.Impl.Full.DM.StableComponents.Basic
import ImplicitAtlas.Impl.Full.DM.ForgetStabilize.Basic
import ImplicitAtlas.Impl.Full.DM.UniversalProjection.Reduction
import ImplicitAtlas.Impl.Full.GW.GromovBubbling.Marks.Marking
import ImplicitAtlas.Impl.Full.GW.GromovBasisLaws.ChoiceForget.Dense
import ImplicitAtlas.Impl.Full.GW.GromovBasisLaws.ChoiceForget.Remark
import ImplicitAtlas.Impl.Full.GW.GromovBasisLaws.ChoiceForget.Mobius
import ImplicitAtlas.Impl.Full.GW.GromovBasisLaws.ChoiceForget.Collapse
import Batteries.Tactic.OpenPrivate

/-!
# Genus-0 Deligne–Mumford Rigidity, Forgetful Maps, and Initial Marked Sequences

Establishes the pure genus-0 Deligne–Mumford foundations for `XT3_HF_TRAJ_COMPACT_MARKS_NOLOSS`:
1. `genus0_stable_rigid`: every stable genus-0 marked curve `M : DM.StableMarked 0 m` has trivial
   automorphism group (`Subsingleton (DM.automorphismGroup (DM.markedRelation 0 m) M.val)`), via
   the dual-tree leaf-pruning argument (`GW.ArithmeticGenus.Basic` + `genusZeroUniformization` +
   `riemannSphere_aut_fix_three`).
2. `forget_universal_genus0` and `exists_forget_last_s_genus0`: continuous forgetful maps
   `DM.PointedClasses 0 (2 + (r + s)) → DM.PointedClasses 0 (2 + r)` constructed strictly from
   `Genus0DMData C A`.
3. `exists_initial_floerMarkedSeq`: extracts an initial `FloerMarkedSeq D x` for any sequence
   `x : ℕ → FloerModuli σ γm γp` using `FloerEnergyFacts.combinatorialBound`,
   `TreePresentationAll`, `Marks.exists_stable_marks_of_card_le`, and compactness of
   `C.curves 0 (2 + r)`.
-/

noncomputable section

open scoped Classical Manifold Topology ContDiff ENNReal NNReal
open Set Filter TopologicalSpace

namespace ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactMarksNoLoss.Genus0DM

open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.DM
open ImplicitAtlas.Full.HF ImplicitAtlas.Full.HF.TrajectoriesSplit
open ImplicitAtlas.Full.HF.TrajCompactSplit
open ImplicitAtlas.Full.DM.Impl.Uniformization
open ImplicitAtlas.Full.DM.Impl.UniversalProjection
open ImplicitAtlas.Full.DM.Impl.UniversalProjection.SmoothPoint
open ImplicitAtlas.Full.DM.Impl.UniversalProjection.SphereRigidity
open ImplicitAtlas.Full.DM.Impl.StableComponents
open ImplicitAtlas.Full.DM.Impl.ElementaryContraction
open ImplicitAtlas.Impl.Full.GW.GromovBubbling.Marks
open ImplicitAtlas.Impl.Full.GW.GromovBasisLaws.ChoiceForget

open private isOpen_connectedComponent_N finite_connectedComponents isClosed_componentFibre
  card_le_edges_add_one numComponents_le_numNodes_add_one from
  ImplicitAtlas.Impl.Full.GW.ArithmeticGenus.Basic

/-! ### Section 1: Every stable genus-0 marked curve is automatically rigid -/

private lemma connectedComponent_eq_preimage (Γ : NodalCurve) (K : ConnectedComponents Γ.N)
    {x : Γ.N} (hx : ConnectedComponents.mk x = K) :
    (ConnectedComponents.mk ⁻¹' {K} : Set Γ.N) = connectedComponent x := by
  ext y
  simp [← hx, ConnectedComponents.coe_eq_coe, connectedComponent_eq_iff_mem]

private lemma isOpen_componentFibre (Γ : NodalCurve) (K : ConnectedComponents Γ.N) :
    IsOpen (ConnectedComponents.mk ⁻¹' {K} : Set Γ.N) := by
  obtain ⟨x, hx⟩ := ConnectedComponents.surjective_coe K
  rw [connectedComponent_eq_preimage Γ K hx]
  exact isOpen_connectedComponent_N Γ x

private lemma graph_cut_of_nodalCurve (Γ : NodalCurve)
    [Fintype (ConnectedComponents Γ.N)]
    (u v : Γ.C → ConnectedComponents Γ.N)
    (huv : ∀ c ∈ Γ.nodes, ∃ a b : Γ.N, a ≠ b ∧ Γ.ν a = c ∧ Γ.ν b = c ∧
      u c = ConnectedComponents.mk a ∧ v c = ConnectedComponents.mk b)
    (S : Finset (ConnectedComponents Γ.N)) (hSne : S.Nonempty) (hScne : Sᶜ.Nonempty) :
    ∃ c ∈ Γ.nodes_finite.toFinset, (u c ∈ S ∧ v c ∉ S) ∨ (v c ∈ S ∧ u c ∉ S) := by
  classical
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
        ext z; simp
      rw [heq]
      exact (isClosed_componentFibre Γ K).union ih
  let A : Set Γ.C := Γ.ν '' A0
  let B : Set Γ.C := Γ.ν '' B0
  have hA_closed : IsClosed A := Γ.isClosedMap_ν A0 (hbiUnion_closed S)
  have hB_closed : IsClosed B := Γ.isClosedMap_ν B0 (hbiUnion_closed Sᶜ)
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
    · exact Or.inr ⟨x, Set.mem_iUnion₂.2 ⟨ConnectedComponents.mk x, Finset.mem_compl.2 hx, rfl⟩, rfl⟩
  have hAB_inter : (A ∩ B).Nonempty := by
    by_contra h_empty
    rw [Set.not_nonempty_iff_eq_empty] at h_empty
    have hcov_compl : (Set.univ : Set Γ.C) ⊆ Aᶜ ∪ Bᶜ := by
      intro c _
      by_contra hc
      rw [Set.mem_union, not_or, Set.mem_compl_iff, Set.mem_compl_iff, not_not, not_not] at hc
      exact Set.not_mem_empty c (h_empty ▸ hc)
    have hAc_ne : (Set.univ ∩ Aᶜ).Nonempty := by
      obtain ⟨b, hb⟩ := hB_ne
      exact ⟨b, trivial, fun hbA => Set.not_mem_empty b (h_empty ▸ ⟨hbA, hb⟩)⟩
    have hBc_ne : (Set.univ ∩ Bᶜ).Nonempty := by
      obtain ⟨a, ha⟩ := hA_ne
      exact ⟨a, trivial, fun haB => Set.not_mem_empty a (h_empty ▸ ⟨ha, haB⟩)⟩
    obtain ⟨c, _, hcA, hcB⟩ := Γ.connected.isPreconnected_univ Aᶜ Bᶜ
      hA_closed.isOpen_compl hB_closed.isOpen_compl hcov_compl hAc_ne hBc_ne
    rcases hAB_univ (Set.mem_univ c) with hcA' | hcB'
    · exact hcA hcA'
    · exact hcB hcB'
  obtain ⟨c, ⟨x, hxA0, hxν⟩, ⟨y, hyB0, hyν⟩⟩ := hAB_inter
  obtain ⟨Kx, hKxS, hKx⟩ := Set.mem_iUnion₂.1 hxA0
  obtain ⟨Ky, hKySc, hKy⟩ := Set.mem_iUnion₂.1 hyB0
  have hKx_eq : ConnectedComponents.mk x = Kx := hKx
  have hKy_eq : ConnectedComponents.mk y = Ky := hKy
  have hxy : x ≠ y := by
    intro heq; subst heq
    exact (Finset.mem_compl.1 hKySc) (by rw [← hKy_eq, hKx_eq]; exact hKxS)
  have hc_node : c ∈ Γ.nodes := ⟨x, y, hxy, hxν, hyν⟩
  obtain ⟨a, b, hab, haν, hbν, hua, hvb⟩ := huv c hc_node
  refine ⟨c, Γ.nodes_finite.mem_toFinset.2 hc_node, ?_⟩
  have hxa : x = a ∨ x = b := by
    rcases Γ.fibre_le_two x a b (hxν.trans haν.symm) (hxν.trans hbν.symm) with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exact absurd h hab
  have hya : y = a ∨ y = b := by
    rcases Γ.fibre_le_two y a b (hyν.trans haν.symm) (hyν.trans hbν.symm) with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exact absurd h hab
  rcases hxa with rfl | rfl <;> rcases hya with rfl | rfl
  · exact absurd rfl hxy
  · exact Or.inl ⟨hua ▸ hKx_eq ▸ hKxS, by rw [hvb, hKy_eq]; exact Finset.mem_compl.1 hKySc⟩
  · exact Or.inr ⟨hvb ▸ hKx_eq ▸ hKxS, by rw [hua, hKy_eq]; exact Finset.mem_compl.1 hKySc⟩
  · exact absurd rfl hxy

private lemma induced_edges_lt_card {V E : Type} [Fintype V] [DecidableEq V] [DecidableEq E]
    (edges : Finset E) (u v : E → V)
    (hcut : ∀ S : Finset V, S.Nonempty → Sᶜ.Nonempty →
      ∃ e ∈ edges, (u e ∈ S ∧ v e ∉ S) ∨ (v e ∈ S ∧ u e ∉ S))
    (htree : edges.card + 1 = Fintype.card V)
    (U : Finset V) (hUne : U.Nonempty) :
    (edges.filter fun e => u e ∈ U ∧ v e ∈ U).card < U.card := by
  classical
  let E_U : Finset E := edges.filter fun e => u e ∈ U ∧ v e ∈ U
  let E_out : Finset E := edges \ E_U
  let V' := Option {x : V // x ∉ U}
  let proj : V → V' := fun x => if hx : x ∈ U then none else some ⟨x, hx⟩
  have hcut' : ∀ S' : Finset V', S'.Nonempty → S'ᶜ.Nonempty →
      ∃ e ∈ E_out, (proj (u e) ∈ S' ∧ proj (v e) ∉ S') ∨
        (proj (v e) ∈ S' ∧ proj (u e) ∉ S') := by
    intro S' hS'ne hS'cne
    let S : Finset V := Finset.univ.filter fun x => proj x ∈ S'
    have hSne : S.Nonempty := by
      obtain ⟨w, hw⟩ := hS'ne
      cases w with
      | none =>
        obtain ⟨x₀, hx₀⟩ := hUne
        exact ⟨x₀, Finset.mem_filter.2 ⟨Finset.mem_univ _, by simpa [proj, hx₀] using hw⟩⟩
      | some y =>
        exact ⟨y.1, Finset.mem_filter.2 ⟨Finset.mem_univ _, by simpa [proj, y.2] using hw⟩⟩
    have hScne : Sᶜ.Nonempty := by
      obtain ⟨w, hw⟩ := hS'cne
      rw [Finset.mem_compl] at hw
      cases w with
      | none =>
        obtain ⟨x₀, hx₀⟩ := hUne
        refine ⟨x₀, Finset.mem_compl.2 ?_⟩
        intro hmem
        exact hw (by simpa [S, proj, hx₀] using hmem)
      | some y =>
        refine ⟨y.1, Finset.mem_compl.2 ?_⟩
        intro hmem
        exact hw (by simpa [S, proj, y.2] using hmem)
    obtain ⟨e, he, hcross⟩ := hcut S hSne hScne
    have he_notU : e ∉ E_U := by
      intro hmem
      have ⟨huU, hvU⟩ := (Finset.mem_filter.1 hmem).2
      have hpu : proj (u e) = none := dif_pos huU
      have hpv : proj (v e) = none := dif_pos hvU
      rcases hcross with ⟨huS, hvS⟩ | ⟨hvS, huS⟩
      · exact hvS (Finset.mem_filter.2 ⟨Finset.mem_univ _, by
          rw [hpv, ← hpu]; exact (Finset.mem_filter.1 huS).2⟩)
      · exact huS (Finset.mem_filter.2 ⟨Finset.mem_univ _, by
          rw [hpu, ← hpv]; exact (Finset.mem_filter.1 hvS).2⟩)
    refine ⟨e, Finset.mem_sdiff.2 ⟨he, he_notU⟩, ?_⟩
    rcases hcross with ⟨huS, hvS⟩ | ⟨hvS, huS⟩
    · exact Or.inl ⟨(Finset.mem_filter.1 huS).2, fun h => hvS (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)⟩
    · exact Or.inr ⟨(Finset.mem_filter.1 hvS).2, fun h => huS (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)⟩
  have hcard' := card_le_edges_add_one E_out (fun e => proj (u e)) (fun e => proj (v e)) hcut'
  have hV'_card : Fintype.card V' = Fintype.card V - U.card + 1 := by
    rw [Fintype.card_option, Fintype.card_subtype_compl, Fintype.card_coe]
  have hE_out_card : E_out.card = edges.card - E_U.card := by
    rw [Finset.card_sdiff (Finset.filter_subset _ _)]
  have hE_U_le : E_U.card ≤ edges.card := Finset.card_le_card (Finset.filter_subset _ _)
  have hU_le : U.card ≤ Fintype.card V := Finset.card_le_univ U
  rw [hV'_card, hE_out_card] at hcard'
  change E_U.card < U.card
  omega

/-- Every stable genus-0 marked curve has trivial automorphism group (`M̄_{0, m}` is a fine moduli
space). -/
theorem genus0_stable_rigid {m : ℕ} (M : DM.StableMarked 0 m) :
    Subsingleton (DM.automorphismGroup (DM.markedRelation 0 m) M.val) := by
  classical
  let Γ : NodalCurve := M.val.curve
  haveI : Finite (ConnectedComponents Γ.N) := finite_connectedComponents Γ
  letI : Fintype (ConnectedComponents Γ.N) := Fintype.ofFinite _
  haveI : Nonempty Γ.C := Γ.connected.toNonempty
  haveI : Nonempty Γ.N := by
    obtain ⟨c⟩ := ‹Nonempty Γ.C›
    obtain ⟨a, _⟩ := Γ.ν_surjective c
    exact ⟨a⟩
  haveI : Nonempty (ConnectedComponents Γ.N) := ⟨ConnectedComponents.mk (Classical.arbitrary Γ.N)⟩
  -- Arithmetic genus 0 forces every component to have genus 0 and the dual graph to be a tree.
  have hgen0 : Γ.arithmeticGenus = 0 := M.val.genus_eq
  have hgraph_le : Γ.numComponents ≤ Γ.numNodes + 1 := numComponents_le_numNodes_add_one Γ
  have hsum_nonneg : (0 : ℤ) ≤ ∑ᶠ K : ConnectedComponents Γ.N, (Γ.componentGenus K : ℤ) :=
    finsum_nonneg fun K => Int.natCast_nonneg _
  have htree_int : (Γ.numNodes : ℤ) + 1 = (Γ.numComponents : ℤ) := by
    unfold NodalCurve.arithmeticGenus at hgen0
    linarith only [hgen0, hgraph_le, hsum_nonneg]
  have htree_nat : Γ.numNodes + 1 = Γ.numComponents := by exact_mod_cast htree_int
  have hsum_zero : ∑ᶠ K : ConnectedComponents Γ.N, (Γ.componentGenus K : ℤ) = 0 := by
    unfold NodalCurve.arithmeticGenus at hgen0
    linarith only [hgen0, htree_int]
  have hcomp_genus_zero : ∀ K : ConnectedComponents Γ.N, Γ.componentGenus K = 0 := by
    intro K
    rw [finsum_eq_sum_of_fintype] at hsum_zero
    have hK0 : (Γ.componentGenus K : ℤ) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun K' _ => Int.natCast_nonneg _)).1 hsum_zero K
        (Finset.mem_univ K)
    exact_mod_cast hK0
  -- Build edge endpoints on the dual tree.
  let edges : Finset Γ.C := Γ.nodes_finite.toFinset
  have hedges_card : edges.card = Γ.numNodes :=
    (Set.ncard_eq_toFinset_card Γ.nodes Γ.nodes_finite).symm
  have hV_card : Fintype.card (ConnectedComponents Γ.N) = Γ.numComponents := by
    rw [NodalCurve.numComponents, Nat.card_eq_fintype_card]
  have htree : edges.card + 1 = Fintype.card (ConnectedComponents Γ.N) := by
    rw [hedges_card, hV_card]; exact htree_nat
  let u : Γ.C → ConnectedComponents Γ.N := fun c =>
    if h : c ∈ Γ.nodes then ConnectedComponents.mk (Classical.choose h)
    else Classical.arbitrary _
  let v : Γ.C → ConnectedComponents Γ.N := fun c =>
    if h : c ∈ Γ.nodes then ConnectedComponents.mk (Classical.choose (Classical.choose_spec h))
    else Classical.arbitrary _
  have huv : ∀ c ∈ Γ.nodes, ∃ a b : Γ.N, a ≠ b ∧ Γ.ν a = c ∧ Γ.ν b = c ∧
      u c = ConnectedComponents.mk a ∧ v c = ConnectedComponents.mk b := by
    intro c hc
    refine ⟨Classical.choose hc, Classical.choose (Classical.choose_spec hc), ?_, ?_, ?_, ?_, ?_⟩
    · exact (Classical.choose_spec (Classical.choose_spec hc)).1
    · exact (Classical.choose_spec (Classical.choose_spec hc)).2.1
    · exact (Classical.choose_spec (Classical.choose_spec hc)).2.2
    · exact dif_pos hc
    · exact dif_pos hc
  have hcut := graph_cut_of_nodalCurve Γ u v huv
  -- No self-loops: every node connects two distinct components.
  have hno_loop : ∀ c ∈ edges, u c ≠ v c := by
    intro c hc heq
    have hlt := induced_edges_lt_card edges u v hcut htree {u c} (Finset.singleton_nonempty _)
    have hmem : c ∈ edges.filter fun e => u e ∈ ({u c} : Finset _) ∧ v e ∈ ({u c} : Finset _) :=
      Finset.mem_filter.2 ⟨hc, Finset.mem_singleton_self _, by rw [← heq]; exact Finset.mem_singleton_self _⟩
    have hpos : 1 ≤ (edges.filter fun e => u e ∈ ({u c} : Finset _) ∧ v e ∈ ({u c} : Finset _)).card :=
      Finset.card_pos.2 ⟨c, hmem⟩
    simp only [Finset.card_singleton] at hlt
    omega
  -- Prove any automorphism is the identity.
  refine ⟨fun σ τ => ?_⟩
  have hkey : ∀ α : DM.automorphismGroup (DM.markedRelation 0 m) M.val, ∀ c : Γ.C, α.1 c = c := by
    intro α
    obtain ⟨e, he⟩ := iso_mem_iff.1 α.2.1
    have hmark_e : ∀ i : Fin m, e.hom (M.val.mark i) = M.val.mark i := by
      intro i
      have hm := α.2.2 i
      change α.1 (M.val.mark i) = M.val.mark i at hm
      rw [← he] at hm
      exact hm
    let U : Finset (ConnectedComponents Γ.N) :=
      Finset.univ.filter fun K => ∃ x : Γ.N, ConnectedComponents.mk x = K ∧ e.lift x ≠ x
    have hU_empty : U = ∅ := by
      by_contra hUne_eq
      have hUne : U.Nonempty := Finset.nonempty_iff_ne_empty.2 hUne_eq
      let E_U : Finset Γ.C := edges.filter fun c => u c ∈ U ∧ v c ∈ U
      have hEU_lt : E_U.card < U.card := induced_edges_lt_card edges u v hcut htree U hUne
      -- Handshaking lemma on (U, E_U): find K ∈ U with at most 1 incident edge in E_U.
      have hhandshake : ∑ K ∈ U, (E_U.filter fun c => u c = K ∨ v c = K).card = 2 * E_U.card := by
        calc ∑ K ∈ U, (E_U.filter fun c => u c = K ∨ v c = K).card
            = ∑ K ∈ U, ∑ c ∈ E_U, (if u c = K ∨ v c = K then 1 else 0) := by
                refine Finset.sum_congr rfl fun K _ => ?_
                rw [Finset.card_filter]
          _ = ∑ c ∈ E_U, ∑ K ∈ U, (if u c = K ∨ v c = K then 1 else 0) := Finset.sum_comm
          _ = ∑ c ∈ E_U, 2 := by
                refine Finset.sum_congr rfl fun c hc => ?_
                have hcE : c ∈ edges := (Finset.mem_filter.1 hc).1
                have ⟨huU, hvU⟩ := (Finset.mem_filter.1 hc).2
                have hne : u c ≠ v c := hno_loop c hcE
                rw [← Finset.card_filter]
                have hfilt : (U.filter fun K => u c = K ∨ v c = K) = {u c, v c} := by
                  ext K
                  simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
                  constructor
                  · rintro ⟨_, rfl | rfl⟩
                    · exact Or.inl rfl
                    · exact Or.inr rfl
                  · rintro (rfl | rfl)
                    · exact ⟨huU, Or.inl rfl⟩
                    · exact ⟨hvU, Or.inr rfl⟩
                rw [hfilt, Finset.card_pair hne]
          _ = 2 * E_U.card := by simp [mul_comm]
      have hex_leaf : ∃ K ∈ U, (E_U.filter fun c => u c = K ∨ v c = K).card ≤ 1 := by
        by_contra hall
        push_neg at hall
        have hge : 2 * U.card ≤ ∑ K ∈ U, (E_U.filter fun c => u c = K ∨ v c = K).card := by
          calc 2 * U.card = ∑ _K ∈ U, 2 := by simp [mul_comm]
            _ ≤ ∑ K ∈ U, (E_U.filter fun c => u c = K ∨ v c = K).card :=
                Finset.sum_le_sum fun K hK => hall K hK
        rw [hhandshake] at hge
        exact Nat.not_le.2 (Nat.mul_lt_mul_of_pos_left hEU_lt (by decide : 0 < 2)) hge
      obtain ⟨K, hKU, hdeg⟩ := hex_leaf
      -- `K` has ≥ 3 special points by stability and genus 0.
      have hnot_unst : ¬ unstableRational M.val K :=
        noUnstableRational_of_isStable 0 m M.val M.property K
      have hfinS : (specialOn M.val K).Finite := specialOn_finite M.val K
      have hcardS : 3 ≤ (specialOn M.val K).ncard := by
        by_contra hlt
        push_neg at hlt
        exact hnot_unst ⟨hcomp_genus_zero K, hfinS, Nat.lt_succ_iff.1 (by omega)⟩
      -- Every special point of K outside the ≤ 1 incident E_U edge is fixed by `e.lift`.
      let incEU : Finset Γ.C := E_U.filter fun c => u c = K ∨ v c = K
      have hfix_not_inc : ∀ x ∈ specialOn M.val K, Γ.ν x ∉ incEU → e.lift x = x := by
        intro x hx hnot
        rcases hx.2 with hbr | ⟨i, hi⟩
        · -- `x` is a node preimage; let `y` with `x ≠ y` be the other preimage.
          obtain ⟨y, hxy, hyν⟩ := hbr
          have hc_node : Γ.ν x ∈ Γ.nodes := ⟨x, y, hxy, rfl, hyν.symm⟩
          have hc_edges : Γ.ν x ∈ edges := Γ.nodes_finite.mem_toFinset.2 hc_node
          obtain ⟨a, b, hab, haν, hbν, hua, hvb⟩ := huv (Γ.ν x) hc_node
          have hxy_ab : (x = a ∧ y = b) ∨ (x = b ∧ y = a) := by
            rcases Γ.fibre_le_two x a b haν.symm hbν.symm with rfl | rfl | h
            · rcases Γ.fibre_le_two y x b hyν.symm (hyν.symm.trans hbν.symm) with h1 | h1 | h1
              · exact absurd h1.symm hxy
              · exact Or.inl ⟨rfl, h1⟩
              · exact absurd h1 hab
            · rcases Γ.fibre_le_two y a x (hyν.symm.trans haν.symm) hyν.symm with h1 | h1 | h1
              · exact Or.inr ⟨rfl, h1⟩
              · exact absurd h1.symm hxy
              · exact absurd h1 hab
            · exact absurd h hab
          have hy_notU : ConnectedComponents.mk y ∉ U := by
            intro hyU
            apply hnot
            refine Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨hc_edges, ?_, ?_⟩, ?_⟩
            · rcases hxy_ab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · rw [hua, hx.1]; exact hKU
              · rw [hua]; exact hyU
            · rcases hxy_ab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · rw [hvb]; exact hyU
              · rw [hvb, hx.1]; exact hKU
            · rcases hxy_ab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact Or.inl (hua.trans hx.1)
              · exact Or.inr (hvb.trans hx.1)
          have hey : e.lift y = y := by
            by_contra hne
            exact hy_notU (Finset.mem_filter.2 ⟨Finset.mem_univ _, ⟨y, rfl, hne⟩⟩)
          have hν_eq : Γ.ν (e.lift x) = Γ.ν x := by
            calc Γ.ν (e.lift x) = e.hom (Γ.ν x) := (e.hom_ν x).symm
              _ = e.hom (Γ.ν y) := by rw [hyν]
              _ = Γ.ν (e.lift y) := e.hom_ν y
              _ = Γ.ν y := by rw [hey]
              _ = Γ.ν x := hyν.symm
          have hex_ne_y : e.lift x ≠ y := by
            intro h; exact hxy (e.lift.injective (h.trans hey.symm))
          rcases Γ.fibre_le_two (e.lift x) x y hν_eq (hν_eq.trans hyν) with h | h | h
          · exact h
          · exact absurd h hex_ne_y
          · exact absurd h hxy
        · -- `x` is a mark preimage; marks are not nodes so `e.lift x = x`.
          have hν_eq : Γ.ν (e.lift x) = Γ.ν x := by
            calc Γ.ν (e.lift x) = e.hom (Γ.ν x) := (e.hom_ν x).symm
              _ = e.hom (M.val.mark i) := by rw [← hi]
              _ = M.val.mark i := hmark_e i
              _ = Γ.ν x := hi
          by_contra hne
          exact M.val.mark_not_mem_nodes i ⟨e.lift x, x, hne, hν_eq.trans hi.symm, hi.symm⟩
      -- Show at most one point of `specialOn M.val K` maps into `incEU`.
      have hbad_card : (hfinS.toFinset.filter fun x => Γ.ν x ∈ incEU).card ≤ 1 := by
        have hinj : Set.InjOn Γ.ν (hfinS.toFinset.filter fun x => Γ.ν x ∈ incEU) := by
          intro x₁ hx₁ x₂ hx₂ hν
          by_contra hne
          have hx₁S : x₁ ∈ specialOn M.val K := hfinS.mem_toFinset.1 (Finset.mem_filter.1 hx₁).1
          have hx₂S : x₂ ∈ specialOn M.val K := hfinS.mem_toFinset.1 (Finset.mem_filter.1 hx₂).1
          have hc_node : Γ.ν x₁ ∈ Γ.nodes := ⟨x₁, x₂, hne, rfl, hν.symm⟩
          have hc_edges : Γ.ν x₁ ∈ edges := Γ.nodes_finite.mem_toFinset.2 hc_node
          obtain ⟨a, b, hab, haν, hbν, hua, hvb⟩ := huv (Γ.ν x₁) hc_node
          have hx₁₂ : (x₁ = a ∧ x₂ = b) ∨ (x₁ = b ∧ x₂ = a) := by
            rcases Γ.fibre_le_two x₁ a b haν.symm hbν.symm with rfl | rfl | h
            · rcases Γ.fibre_le_two x₂ x₁ b hν.symm (hν.symm.trans hbν.symm) with h1 | h1 | h1
              · exact absurd h1.symm hne
              · exact Or.inl ⟨rfl, h1⟩
              · exact absurd h1 hab
            · rcases Γ.fibre_le_two x₂ a x₁ (hν.symm.trans haν.symm) hν.symm with h1 | h1 | h1
              · exact Or.inr ⟨rfl, h1⟩
              · exact absurd h1.symm hne
              · exact absurd h1 hab
            · exact absurd h hab
          apply hno_loop (Γ.ν x₁) hc_edges
          rcases hx₁₂ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rw [hua, hvb, hx₁S.1, hx₂S.1]
          · rw [hua, hvb, hx₁S.1, hx₂S.1]
        have hle := Finset.card_le_card_of_injOn Γ.ν
          (fun x hx => (Finset.mem_filter.1 hx).2) hinj
        exact hle.trans hdeg
      -- Hence at least 2 points of `specialOn M.val K` are fixed by `e.lift`.
      let Sfin : Finset Γ.N := hfinS.toFinset
      let Sgood : Finset Γ.N := Sfin.filter fun x => Γ.ν x ∉ incEU
      let Sbad : Finset Γ.N := Sfin.filter fun x => Γ.ν x ∈ incEU
      have hSfin_card : 3 ≤ Sfin.card := by
        rwa [Set.ncard_eq_toFinset_card _ hfinS] at hcardS
      have hSbad_le : Sbad.card ≤ 1 := hbad_card
      have hpart : Sgood.card + Sbad.card = Sfin.card := by
        have h := Finset.filter_card_add_filter_neg_card_eq_card (s := Sfin) (p := fun x => Γ.ν x ∈ incEU)
        rw [add_comm] at h
        exact h
      have hSgood_ge : 2 ≤ Sgood.card := by omega
      -- Since `Sgood` is nonempty, `e.lift` preserves the component `K`.
      obtain ⟨x₀, hx₀⟩ := Finset.card_pos.1 (by omega : 0 < Sgood.card)
      have hx₀S : x₀ ∈ specialOn M.val K := hfinS.mem_toFinset.1 (Finset.mem_filter.1 hx₀).1
      have hx₀_fix : e.lift x₀ = x₀ := hfix_not_inc x₀ hx₀S (Finset.mem_filter.1 hx₀).2
      have hK_eq : (ConnectedComponents.mk ⁻¹' {K} : Set Γ.N) = connectedComponent x₀ :=
        connectedComponent_eq_preimage Γ K hx₀S.1
      have he_pres : ∀ x : Γ.N, ConnectedComponents.mk x = K →
          ConnectedComponents.mk (e.lift x) = K := by
        intro x hx
        have hx' : x ∈ connectedComponent x₀ := by
          rw [← hK_eq]; exact hx
        have himg : e.lift x ∈ connectedComponent (e.lift x₀) :=
          e.lift.continuous.image_connectedComponent_subset x₀ (Set.mem_image_of_mem e.lift hx')
        rw [hx₀_fix, ← hK_eq] at himg
        exact himg
      have he_symm_pres : ∀ x : Γ.N, ConnectedComponents.mk x = K →
          ConnectedComponents.mk (e.lift.symm x) = K := by
        intro x hx
        have hx₀_symm : e.lift.symm x₀ = x₀ := by
          calc e.lift.symm x₀ = e.lift.symm (e.lift x₀) := by rw [hx₀_fix]
            _ = x₀ := e.lift.symm_apply_apply x₀
        have hx' : x ∈ connectedComponent x₀ := by
          rw [← hK_eq]; exact hx
        have himg : e.lift.symm x ∈ connectedComponent (e.lift.symm x₀) :=
          e.lift.symm.continuous.image_connectedComponent_subset x₀ (Set.mem_image_of_mem e.lift.symm hx')
        rw [hx₀_symm, ← hK_eq] at himg
        exact himg
      -- `e.lift` permutes `Sfin`, hence fixes EVERY point of `Sfin` (since `|Sbad| ≤ 1`).
      have he_mem_Sfin : ∀ x ∈ Sfin, e.lift x ∈ Sfin := by
        intro x hx
        have hxS : x ∈ specialOn M.val K := hfinS.mem_toFinset.1 hx
        refine hfinS.mem_toFinset.2 ⟨he_pres x hxS.1, ?_⟩
        rcases hxS.2 with ⟨y, hxy, hyν⟩ | ⟨i, hi⟩
        · refine Or.inl ⟨e.lift y, fun h => hxy (e.lift.injective h), ?_⟩
          rw [← e.hom_ν, ← e.hom_ν, hyν]
        · refine Or.inr ⟨i, ?_⟩
          rw [← e.hom_ν, ← hi, hmark_e i]
      have hfix_all_Sfin : ∀ x ∈ Sfin, e.lift x = x := by
        intro x hx
        by_cases hnot : Γ.ν x ∉ incEU
        · exact hfix_not_inc x (hfinS.mem_toFinset.1 hx) hnot
        · push_neg at hnot
          have hx_bad : x ∈ Sbad := Finset.mem_filter.2 ⟨hx, hnot⟩
          have hex_in : e.lift x ∈ Sfin := he_mem_Sfin x hx
          by_cases hbad' : Γ.ν (e.lift x) ∈ incEU
          · have hex_bad : e.lift x ∈ Sbad := Finset.mem_filter.2 ⟨hex_in, hbad'⟩
            exact Finset.card_le_one.1 hSbad_le (e.lift x) hex_bad x hx_bad
          · exfalso
            have hfix_ex : e.lift (e.lift x) = e.lift x :=
              hfix_not_inc (e.lift x) (hfinS.mem_toFinset.1 hex_in) hbad'
            have heq : e.lift x = x := e.lift.injective hfix_ex
            rw [heq] at hbad'
            exact hbad' hnot
      -- Extract 3 distinct fixed points in `K`.
      obtain ⟨a₁, ha₁, a₂, ha₂, a₃, ha₃, h12, h13, h23⟩ :
          ∃ a₁ ∈ Sfin, ∃ a₂ ∈ Sfin, ∃ a₃ ∈ Sfin, a₁ ≠ a₂ ∧ a₁ ≠ a₃ ∧ a₂ ≠ a₃ := by
        obtain ⟨a₁, ha₁⟩ := Finset.card_pos.1 (by omega : 0 < Sfin.card)
        have hc2 : 2 ≤ (Sfin.erase a₁).card := by
          rw [Finset.card_erase_of_mem ha₁]; omega
        obtain ⟨a₂, ha₂'⟩ := Finset.card_pos.1 (by omega : 0 < (Sfin.erase a₁).card)
        have ha₂ : a₂ ∈ Sfin := Finset.mem_of_mem_erase ha₂'
        have h12 : a₁ ≠ a₂ := (Finset.ne_of_mem_erase ha₂').symm
        have hc3 : 1 ≤ ((Sfin.erase a₁).erase a₂).card := by
          rw [Finset.card_erase_of_mem ha₂']; omega
        obtain ⟨a₃, ha₃''⟩ := Finset.card_pos.1 hc3
        have ha₃' : a₃ ∈ Sfin.erase a₁ := Finset.mem_of_mem_erase ha₃''
        have ha₃ : a₃ ∈ Sfin := Finset.mem_of_mem_erase ha₃'
        have h23 : a₂ ≠ a₃ := (Finset.ne_of_mem_erase ha₃'').symm
        have h13 : a₁ ≠ a₃ := (Finset.ne_of_mem_erase ha₃').symm
        exact ⟨a₁, ha₁, a₂, ha₂, a₃, ha₃, h12, h13, h23⟩
      -- Restrict `e.lift` to the open-closed genus-0 component `K` and apply `riemannSphere_aut_fix_three`.
      let Uopen : TopologicalSpace.Opens Γ.N :=
        ⟨(ConnectedComponents.mk ⁻¹' {K} : Set Γ.N), isOpen_componentFibre Γ K⟩
      haveI : CompactSpace Uopen :=
        isCompact_iff_compactSpace.1 (isClosed_componentFibre Γ K).isCompact
      haveI : ConnectedSpace Uopen := Subtype.connectedSpace (by
        change IsConnected (ConnectedComponents.mk ⁻¹' {K} : Set Γ.N)
        rw [hK_eq]
        exact isConnected_connectedComponent)
      have hgen_U : Module.finrank ℚ (VFC.HQ 1 Uopen) / 2 = 0 := hcomp_genus_zero K
      obtain ⟨uK⟩ := genusZeroUniformization Uopen hgen_U
      let φK : Uopen ≃ₘ^ω⟮𝓘(ℂ, ℂ), 𝓘(ℂ, ℂ)⟯ Uopen :=
        diffeoRestrict e.lift Uopen (fun x hx => he_pres x hx) (fun x hx => he_symm_pres x hx)
      let ψ : AN.RiemannSphere ≃ₘ^ω⟮𝓘(ℂ, ℂ), 𝓘(ℂ, ℂ)⟯ AN.RiemannSphere :=
        (uK.symm.trans φK).trans uK
      let p₁ : Uopen := ⟨a₁, (hfinS.mem_toFinset.1 ha₁).1⟩
      let p₂ : Uopen := ⟨a₂, (hfinS.mem_toFinset.1 ha₂).1⟩
      let p₃ : Uopen := ⟨a₃, (hfinS.mem_toFinset.1 ha₃).1⟩
      have hψ_fix : ∀ p : Uopen, e.lift p.1 = p.1 → ψ (uK p) = uK p := by
        intro p hp
        change uK (φK (uK.symm (uK p))) = uK p
        rw [uK.symm_apply_apply]
        exact congrArg uK (Subtype.ext hp)
      have hψ_id : ∀ z : AN.RiemannSphere, ψ z = z :=
        riemannSphere_aut_fix_three ψ (uK p₁) (uK p₂) (uK p₃)
          (fun h => h12 (congrArg Subtype.val (uK.injective h)))
          (fun h => h23 (congrArg Subtype.val (uK.injective h)))
          (fun h => h13 (congrArg Subtype.val (uK.injective h)))
          (hψ_fix p₁ (hfix_all_Sfin a₁ ha₁))
          (hψ_fix p₂ (hfix_all_Sfin a₂ ha₂))
          (hψ_fix p₃ (hfix_all_Sfin a₃ ha₃))
      obtain ⟨x_bad, hx_bad_K, hx_bad_ne⟩ := (Finset.mem_filter.1 hKU).2
      let p_bad : Uopen := ⟨x_bad, hx_bad_K⟩
      have hp_eq : φK p_bad = p_bad := by
        apply uK.injective
        have h := hψ_id (uK p_bad)
        change uK (φK (uK.symm (uK p_bad))) = uK p_bad at h
        rwa [uK.symm_apply_apply] at h
      exact hx_bad_ne (congrArg Subtype.val hp_eq)
    intro c
    obtain ⟨x, rfl⟩ := Γ.ν_surjective c
    have hx_fix : e.lift x = x := by
      by_contra hne
      have hmem : ConnectedComponents.mk x ∈ U :=
        Finset.mem_filter.2 ⟨Finset.mem_univ _, ⟨x, rfl, hne⟩⟩
      rw [hU_empty] at hmem
      exact Finset.not_mem_empty _ hmem
    change α.1 (M.val.curve.ν x) = M.val.curve.ν x
    rw [← he]
    exact (e.hom_ν x).trans (congrArg M.val.curve.ν hx_fix)
  exact Subtype.ext (Equiv.ext fun c => (hkey σ c).trans (hkey τ c).symm)

/-! ### Section 2: Genus-0 continuous forgetful maps from `Genus0DMData` -/

private def isoOfEq {g n : ℕ} {A B : MarkedCurve g n} (h : A = B) :
    MarkedCurve.Iso A B :=
  h ▸ MarkedCurve.Iso.refl A

private theorem isoOfEq_hom {g n : ℕ} {A B : MarkedCurve g n} (h : A = B) (x : A.curve.C) :
    (isoOfEq h).hom x = cast (congrArg (fun M : MarkedCurve g n => M.curve.C) h) x := by
  cases h; rfl

private theorem contractionOfEq {g n : ℕ} {A A' B : MarkedCurve g n}
    (h : A = A') {c : A'.curve.C → B.curve.C} (hc : Contraction A' B c) :
    Contraction A B (fun x => c (cast (congrArg (fun M : MarkedCurve g n => M.curve.C) h) x)) := by
  cases h; exact hc

private theorem lastSection_addMark_genus0 {C : DM.CurveMetrics} {k : ℕ} (hk : DM.stableRange 0 k)
    (e : letI := C.curves 0 (k + 1); letI := C.points 0 k;
      DM.StableClasses 0 (k + 1) ≃ₜ DM.PointedClasses 0 k)
    (he : ∀ (A : DM.StableMarked 0 (k + 1)) (s : DM.Stabilization (n := k) (r := 1) A.val),
      e (DM.DMcoarsePoint _ A) = Quotient.mk _ (DM.lastImage A s) ∧
      DM.UniversalCurve.coarseProjQuot _ (e (DM.DMcoarsePoint _ A)) = DM.DMcoarsePoint _ s.target)
    (Γ : DM.StableMarked 0 k) (w : Γ.val.curve.C)
    (hw : w ∉ Γ.val.curve.nodes) (hwm : w ∉ Set.range Γ.val.mark) :
    e (DM.DMcoarsePoint _ ⟨addMark Γ w hw hwm, stable_addMark Γ w hw hwm⟩) = GW.intoUniversal Γ w := by
  let Γ' : DM.StableMarked 0 (k + 1) := ⟨addMark Γ w hw hwm, stable_addMark Γ w hw hwm⟩
  have hdrop : DM.dropAux (n := k) (r := 1) Γ'.val = Γ.val :=
    Remark.dropAux_addMark Γ w hw hwm
  let s : DM.Stabilization (n := k) (r := 1) Γ'.val :=
    { range_ok := hk
      target := Γ
      contract := (isoOfEq hdrop).hom
      contracts := Contraction.iso (isoOfEq hdrop) }
  have h1 := (he Γ' s).1
  rw [h1]
  show GW.intoUniversal Γ ((isoOfEq hdrop).hom (Γ'.val.mark (Fin.last k))) = GW.intoUniversal Γ w
  rw [isoOfEq_hom hdrop, Remark.addMark_mark_last Γ w hw hwm]
  rfl

/-- Continuous one-step forgetful map on genus-0 pointed universal curves
`PointedClasses 0 (2 + r + 1) → PointedClasses 0 (2 + r)` constructed strictly from
`Genus0DMData C A`. -/
theorem forget_universal_genus0 {C : DM.CurveMetrics} {A : DM.CurveCharts}
    (hData : Genus0DMData C A) (r : ℕ) (hr : 0 < r) :
    ∃ G : DM.PointedClasses 0 (2 + r + 1) → DM.PointedClasses 0 (2 + r),
      (letI := C.points 0 (2 + r + 1); letI := C.points 0 (2 + r); Continuous G) ∧
      ∀ (B : DM.StableMarked 0 (2 + r + 1))
        (s : DM.Stabilization (n := 2 + r) (r := 1) B.val) (w : B.val.curve.C),
        G (GW.intoUniversal B w) = GW.intoUniversal s.target (s.contract w) := by
  have hk : DM.stableRange 0 (2 + r) := by unfold DM.stableRange; omega
  have hk1 : DM.stableRange 0 (2 + (r + 1)) := by unfold DM.stableRange; omega
  have hk2 : DM.stableRange 0 (2 + r + 2) := by unfold DM.stableRange; omega
  have hlsc_k : DM.lastSectionComparison C 0 (2 + r) := hData.lastSection r hk
  have hlsc_k1 : DM.lastSectionComparison C 0 (2 + r + 1) := by
    simpa only [Nat.add_assoc] using hData.lastSection (r + 1) hk1
  have hatlas_k1 : DM.atlasComparison C (A 0 (2 + (r + 1)) hk1) := hData.atlas (r + 1) hk1
  letI : MetricSpace (DM.StableClasses 0 (2 + r + 1)) := C.curves 0 (2 + r + 1)
  letI : MetricSpace (DM.StableClasses 0 (2 + r + 2)) := C.curves 0 (2 + r + 2)
  letI : MetricSpace (DM.PointedClasses 0 (2 + r)) := C.points 0 (2 + r)
  letI : MetricSpace (DM.PointedClasses 0 (2 + r + 1)) := C.points 0 (2 + r + 1)
  obtain ⟨ek, hek⟩ := hlsc_k
  obtain ⟨ek1, hek1⟩ := hlsc_k1
  have hproj_cont : Continuous (DM.UniversalCurve.coarseProjQuot (DM.markedRelation 0 (2 + r + 1))) := by
    simpa only [Nat.add_assoc] using hatlas_k1.2.2.2.2.1
  have hswap_cont : Continuous (DM.reorderClass (g := 0) (n := 2 + r) (r := 2) (Equiv.swap (0 : Fin 2) 1)) :=
    hData.reorder r 2 (Equiv.swap (0 : Fin 2) 1) hk2
  let G : DM.PointedClasses 0 (2 + r + 1) → DM.PointedClasses 0 (2 + r) := fun x =>
    ek (DM.UniversalCurve.coarseProjQuot (DM.markedRelation 0 (2 + r + 1))
      (ek1 (DM.reorderClass (g := 0) (n := 2 + r) (r := 2) (Equiv.swap (0 : Fin 2) 1) (ek1.symm x))))
  have hG_cont : Continuous G :=
    ek.continuous.comp (hproj_cont.comp (ek1.continuous.comp (hswap_cont.comp ek1.symm.continuous)))
  refine ⟨G, hG_cont, fun B s => ?_⟩
  have hFib_k : ∀ M : DM.StableMarked 0 (2 + r), Continuous (GW.intoUniversal M) :=
    hData.continuousFibres0 r hk
  have hFib_k1 : ∀ M : DM.StableMarked 0 (2 + r + 1), Continuous (GW.intoUniversal M) := by
    simpa only [Nat.add_assoc] using hData.continuousFibres0 (r + 1) hk1
  have hu_cont : Continuous (fun w : B.val.curve.C => G (GW.intoUniversal B w)) :=
    hG_cont.comp (hFib_k1 B)
  have hv_cont : Continuous (fun w : B.val.curve.C => GW.intoUniversal s.target (s.contract w)) :=
    (hFib_k s.target).comp (Collapse.contraction_isQuotientMap s.contracts).continuous
  have heq : (fun w : B.val.curve.C => G (GW.intoUniversal B w)) =
      (fun w : B.val.curve.C => GW.intoUniversal s.target (s.contract w)) := by
    apply Continuous.ext_on (Dense.proved 0 (2 + r + 1) B.val).1 hu_cont hv_cont
    intro w ⟨hw, hwm⟩
    let B' : DM.StableMarked 0 (2 + r + 2) := ⟨addMark B w hw hwm, stable_addMark B w hw hwm⟩
    have hek1_B' : ek1 (DM.DMcoarsePoint _ B') = GW.intoUniversal B w :=
      lastSection_addMark_genus0 (by unfold DM.stableRange; omega) ek1 hek1 B w hw hwm
    have hsymm : ek1.symm (GW.intoUniversal B w) = DM.DMcoarsePoint _ B' := by
      rw [← hek1_B', ek1.symm_apply_apply]
    let Bsw : DM.StableMarked 0 (2 + r + 2) :=
      DM.reindexStable (n := 2 + r) (r := 2) B' (Equiv.swap (0 : Fin 2) 1)
    have hG_eval : G (GW.intoUniversal B w) =
        ek (DM.UniversalCurve.coarseProjQuot (DM.markedRelation 0 (2 + r + 1)) (ek1 (DM.DMcoarsePoint _ Bsw))) := by
      show ek (DM.UniversalCurve.coarseProjQuot (DM.markedRelation 0 (2 + r + 1))
        (ek1 (DM.reorderClass (g := 0) (n := 2 + r) (r := 2) (Equiv.swap (0 : Fin 2) 1)
          (ek1.symm (GW.intoUniversal B w))))) = _
      rw [hsymm]
      rfl
    dsimp only
    rw [hG_eval]
    let hy : GW.legalMarks B.val.curve.ν (DM.newLabels (n := 2 + r) (ℓ := 1) (r := 1) B.val ![w]) :=
      Remark.remarkLegal B.val w hw hwm
    let R : GW.MarkedCurve 0 (2 + r + 1) := DM.remarkCurve (n := 2 + r) (ℓ := 1) (r := 1) B.val ![w] hy
    have hdrop_sw : DM.dropAux (n := 2 + r + 1) (r := 1) Bsw.val = R :=
      Remark.dropAux_reindex_swap_addMark B w hw hwm
    by_cases hst : DM.IsStable (DM.markedRelation 0 (2 + r)) (DM.dropAux (n := 2 + r) (r := 1) B.val)
    · have hwm_drop : w ∉ Set.range (DM.dropAux (n := 2 + r) (r := 1) B.val).mark :=
        fun ⟨a, ha⟩ => hwm ⟨Fin.castAdd 1 a, ha⟩
      have hR_eq : R = addMark ⟨DM.dropAux (n := 2 + r) (r := 1) B.val, hst⟩ w hw hwm_drop :=
        Remark.remarkCurve_eq_addMark B.val hst w hw hwm_drop hy
      have hR_st : DM.IsStable (DM.markedRelation 0 (2 + r + 1)) R := by
        rw [hR_eq]
        exact stable_addMark ⟨DM.dropAux (n := 2 + r) (r := 1) B.val, hst⟩ w hw hwm_drop
      let Rst : DM.StableMarked 0 (2 + r + 1) := ⟨R, hR_st⟩
      let t : DM.Stabilization (n := 2 + r + 1) (r := 1) Bsw.val :=
        { range_ok := by unfold DM.stableRange; omega
          target := Rst
          contract := (isoOfEq hdrop_sw).hom
          contracts := Contraction.iso (isoOfEq hdrop_sw) }
      rw [(hek1 Bsw t).2]
      have hdrop_R : DM.dropAux (n := 2 + r) (r := 1) Rst.val = DM.dropAux (n := 2 + r) (r := 1) B.val :=
        Remark.dropAux_remarkCurve B.val w hy
      let u : DM.Stabilization (n := 2 + r) (r := 1) Rst.val :=
        { range_ok := hk
          target := s.target
          contract := fun x => s.contract
            (cast (congrArg (fun M : GW.MarkedCurve 0 (2 + r) => M.curve.C) hdrop_R) x)
          contracts := contractionOfEq hdrop_R s.contracts }
      rw [(hek Rst u).1]
      show GW.intoUniversal s.target
        (s.contract (cast (congrArg (fun M : GW.MarkedCurve 0 (2 + r) => M.curve.C) hdrop_R)
          (Rst.val.mark (Fin.last (2 + r))))) = GW.intoUniversal s.target (s.contract w)
      have hlast : Rst.val.mark (Fin.last (2 + r)) = w := Remark.remarkCurve_mark_last B.val w hy
      rw [hlast]
      rfl
    · have hE : ElementaryCollapse (DM.dropAux (n := 2 + r) (r := 1) B.val)
          s.target.val s.contract (lastBranch B) :=
        (singleForgetReduction 0 (2 + r) hk B s).2 hst
      by_cases hbranch : ∃ x : B.val.curve.N, B.val.curve.ν x = w ∧ x ∈ lastBranch B
      · have hK : unstableRational (DM.dropAux (n := 2 + r) (r := 1) B.val)
            (ConnectedComponents.mk (lastLift B)) :=
          unstable_last B (noUnstableRational_of_isStable 0 (2 + r + 1) B.val B.property)
            s.target.property s.contracts hst
        obtain ⟨e_mob⟩ := Mobius.proved 0 (2 + r) B hK w hy hbranch
        have hR_st : DM.IsStable (DM.markedRelation 0 (2 + r + 1)) R :=
          DM.IsStable.congr (DM.markedRelation 0 (2 + r + 1))
            (DM.markedIso_symm (DM.markedIso_iff_nonemptyIso.mpr ⟨e_mob⟩)) B.property
        let Rst : DM.StableMarked 0 (2 + r + 1) := ⟨R, hR_st⟩
        let t : DM.Stabilization (n := 2 + r + 1) (r := 1) Bsw.val :=
          { range_ok := by unfold DM.stableRange; omega
            target := Rst
            contract := (isoOfEq hdrop_sw).hom
            contracts := Contraction.iso (isoOfEq hdrop_sw) }
        rw [(hek1 Bsw t).2]
        have hRB : DM.DMcoarsePoint (DM.markedRelation 0 (2 + r + 1)) Rst =
            DM.DMcoarsePoint (DM.markedRelation 0 (2 + r + 1)) B :=
          (DM.DMcoarsePoint_eq (DM.markedRelation 0 (2 + r + 1)) Rst B).2
            (DM.markedIso_iff_nonemptyIso.mpr ⟨e_mob⟩)
        rw [hRB, (hek B s).1]
        obtain ⟨xw, hνw, hxw_br⟩ := hbranch
        have hsame : s.contract (B.val.mark (Fin.last (2 + r))) = s.contract w :=
          (hE.1 (B.val.mark (Fin.last (2 + r))) w).2
            (Or.inr ⟨⟨lastLift B, mem_connectedComponent, lastLift_ν B⟩,
              ⟨xw, hxw_br, hνw⟩⟩)
        show GW.intoUniversal s.target (s.contract (B.val.mark (Fin.last (2 + r)))) =
          GW.intoUniversal s.target (s.contract w)
        rw [hsame]
      · have hw_out : ∀ x : B.val.curve.N, B.val.curve.ν x = w → x ∉ lastBranch B :=
          fun x hx hmem => hbranch ⟨x, hx, hmem⟩
        obtain ⟨hn, hm, _, hcontr⟩ := Collapse.proved.2 0 (2 + r) B s w hE hw_out hy
        let T : DM.StableMarked 0 (2 + r + 1) :=
          ⟨addMark s.target (s.contract w) hn hm, stable_addMark s.target (s.contract w) hn hm⟩
        have hC_sw : (DM.dropAux (n := 2 + r + 1) (r := 1) Bsw.val).curve.C = R.curve.C :=
          congrArg (fun M : GW.MarkedCurve 0 (2 + r + 1) => M.curve.C) hdrop_sw
        let t : DM.Stabilization (n := 2 + r + 1) (r := 1) Bsw.val :=
          { range_ok := by unfold DM.stableRange; omega
            target := T
            contract := fun x => s.contract (cast hC_sw x)
            contracts := contractionOfEq hdrop_sw hcontr }
        rw [(hek1 Bsw t).2]
        exact lastSection_addMark_genus0 hk ek hek s.target (s.contract w) hn hm
  exact fun w => congrFun heq w

/-- Dropping marks down to a still-stable marked curve on the same underlying nodal curve preserves
stability, since every automorphism of the larger marking restricts injectively to the smaller one. -/
theorem isStable_of_same_curve_extends_marks {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂)
    (A₀ : DM.StableMarked 0 m₁) (B : GW.MarkedCurve 0 m₂) (hC : B.curve = A₀.val.curve)
    (hmark : ∀ i : Fin m₁, B.mark ⟨i.val, lt_of_lt_of_le i.isLt hm⟩ =
      cast (congrArg (fun Γ => Γ.C) hC.symm) (A₀.val.mark i)) :
    DM.IsStable (DM.markedRelation 0 m₂) B := by
  classical
  cases A₀ with | mk Av hAs =>
  dsimp only at hC hmark
  cases B with | mk Bc Bm Bl Bg =>
  cases Av with | mk Ac Am Al Ag =>
  dsimp only at hC hmark
  subst hC
  have hmark' : ∀ i : Fin m₁, Bm ⟨i.val, lt_of_lt_of_le i.isLt hm⟩ = Am i := fun i => by
    simpa using hmark i
  let f : DM.automorphismGroup (DM.markedRelation 0 m₂) ⟨Bc, Bm, Bl, Bg⟩ →
      DM.automorphismGroup (DM.markedRelation 0 m₁) ⟨Bc, Am, Al, Ag⟩ := fun σ =>
    ⟨σ.1,
     by
       obtain ⟨e, he⟩ := DM.iso_mem_iff.1 σ.2.1
       refine DM.iso_mem_iff.2 ⟨⟨e.lift, e.hom, e.hom_ν, fun i => ?_⟩, he⟩
       dsimp only
       rw [← hmark' i]
       have h1 := σ.2.2 ⟨i.val, lt_of_lt_of_le i.isLt hm⟩
       change σ.1 (Bm ⟨i.val, lt_of_lt_of_le i.isLt hm⟩) = Bm ⟨i.val, lt_of_lt_of_le i.isLt hm⟩ at h1
       rwa [← he] at h1,
     fun i => by
       change σ.1 (Am i) = Am i
       rw [← hmark' i]
       exact σ.2.2 ⟨i.val, lt_of_lt_of_le i.isLt hm⟩⟩
  have hf_inj : Function.Injective f := fun σ τ h => Subtype.ext (congrArg (fun x => x.1) h)
  haveI : Finite (DM.automorphismGroup (DM.markedRelation 0 m₁) ⟨Bc, Am, Al, Ag⟩) := hAs
  exact Finite.of_injective f hf_inj

/-- Continuous one-step forgetful map on genus-0 pointed universal curves for any `k ≥ 3`. -/
theorem forget_universal_genus0_ge3 {C : DM.CurveMetrics} {A : DM.CurveCharts}
    (hData : Genus0DMData C A) (k : ℕ) (hk : 3 ≤ k) :
    ∃ G : DM.PointedClasses 0 (k + 1) → DM.PointedClasses 0 k,
      (letI := C.points 0 (k + 1); letI := C.points 0 k; Continuous G) ∧
      ∀ (B : DM.StableMarked 0 (k + 1))
        (s : DM.Stabilization (n := k) (r := 1) B.val) (w : B.val.curve.C),
        G (GW.intoUniversal B w) = GW.intoUniversal s.target (s.contract w) := by
  obtain ⟨r, rfl⟩ : ∃ r, 2 + r = k := ⟨k - 2, by omega⟩
  exact forget_universal_genus0 hData r (by omega)

/-- Iterated continuous forgetful map forgetting the last `s` marks (`k + s → k` for `k ≥ 3`). -/
theorem exists_forget_last_s_ge3_genus0 {C : DM.CurveMetrics} {A : DM.CurveCharts}
    (hData : Genus0DMData C A) (k s : ℕ) (hk : 3 ≤ k) :
    ∃ π : DM.PointedClasses 0 (k + s) → DM.PointedClasses 0 k,
      (letI := C.points 0 (k + s); letI := C.points 0 k; Continuous π) ∧
      ∀ (B : DM.StableMarked 0 (k + s)) (A₀ : DM.StableMarked 0 k)
        (hC : B.val.curve = A₀.val.curve),
        (∀ i : Fin k,
          B.val.mark ⟨i.val, by omega⟩ = cast (congrArg (fun Γ => Γ.C) hC.symm) (A₀.val.mark i)) →
        ∀ w : B.val.curve.C,
          π (GW.intoUniversal B w) =
            GW.intoUniversal A₀ (cast (congrArg (fun Γ => Γ.C) hC) w) := by
  induction s with
  | zero =>
    refine ⟨id, ?_, fun B A₀ hC hmark w => ?_⟩
    · letI := C.points 0 (k + 0)
      exact continuous_id
    · have hEq : B.val = A₀.val := by
        cases B with | mk Bv hBs =>
        cases A₀ with | mk Av hAs =>
        dsimp only at hC hmark ⊢
        cases Bv with | mk Bc Bm Bl Bg =>
        cases Av with | mk Ac Am Al Ag =>
        dsimp only at hC hmark ⊢
        subst hC
        have hm : Bm = Am := by
          funext i
          simpa using hmark i
        subst hm
        rfl
      let he : MarkedCurve.Iso B.val A₀.val := isoOfEq hEq
      refine Quotient.sound ⟨he.hom, DM.iso_mem_iff.2 ⟨he, rfl⟩, he.hom_mark, ?_⟩
      exact isoOfEq_hom hEq w
  | succ s ih =>
    obtain ⟨πs, hπs_cont, hπs_eq⟩ := ih
    obtain ⟨G, hG_cont, hG_eq⟩ := forget_universal_genus0_ge3 hData (k + s) (by omega)
    refine ⟨fun x => πs (G x), ?_, fun B A₀ hC hmark w => ?_⟩
    · letI := C.points 0 (k + (s + 1))
      letI := C.points 0 (k + s)
      letI := C.points 0 k
      exact hπs_cont.comp hG_cont
    · let Bdrop_val : GW.MarkedCurve 0 (k + s) := DM.dropAux (n := k + s) (r := 1) B.val
      have hdrop_mark : ∀ i : Fin k,
          Bdrop_val.mark ⟨i.val, by omega⟩ =
            cast (congrArg (fun Γ => Γ.C) hC.symm) (A₀.val.mark i) := fun i => hmark i
      have hdrop_st : DM.IsStable (DM.markedRelation 0 (k + s)) Bdrop_val :=
        isStable_of_same_curve_extends_marks (by omega) A₀ Bdrop_val hC hdrop_mark
      let Bdrop : DM.StableMarked 0 (k + s) := ⟨Bdrop_val, hdrop_st⟩
      let st : DM.Stabilization (n := k + s) (r := 1) B.val :=
        { range_ok := by unfold DM.stableRange; omega
          target := Bdrop
          contract := id
          contracts := Contraction.iso (MarkedCurve.Iso.refl Bdrop_val) }
      dsimp only
      rw [hG_eq B st w]
      exact hπs_eq Bdrop A₀ hC hdrop_mark w

/-- Iterated continuous forgetful map forgetting the last `s` marks (`2 + (r + s) → 2 + r`). -/
theorem exists_forget_last_s_genus0 {C : DM.CurveMetrics} {A : DM.CurveCharts}
    (hData : Genus0DMData C A) (r s : ℕ) (hr : 0 < r) :
    ∃ π : DM.PointedClasses 0 (2 + (r + s)) → DM.PointedClasses 0 (2 + r),
      (letI := C.points 0 (2 + (r + s)); letI := C.points 0 (2 + r); Continuous π) ∧
      ∀ (B : DM.StableMarked 0 (2 + (r + s))) (A₀ : DM.StableMarked 0 (2 + r))
        (hC : B.val.curve = A₀.val.curve),
        (∀ i : Fin (2 + r),
          B.val.mark ⟨i.val, by omega⟩ = cast (congrArg (fun Γ => Γ.C) hC.symm) (A₀.val.mark i)) →
        ∀ w : B.val.curve.C,
          π (GW.intoUniversal B w) =
            GW.intoUniversal A₀ (cast (congrArg (fun Γ => Γ.C) hC) w) := by
  have h_assoc : 2 + r + s = 2 + (r + s) := Nat.add_assoc 2 r s
  have hgen : ∀ (m : ℕ) (hm : 2 + r ≤ m), 2 + r + s = m →
      ∃ π : DM.PointedClasses 0 m → DM.PointedClasses 0 (2 + r),
        (letI := C.points 0 m; letI := C.points 0 (2 + r); Continuous π) ∧
        ∀ (B : DM.StableMarked 0 m) (A₀ : DM.StableMarked 0 (2 + r))
          (hC : B.val.curve = A₀.val.curve),
          (∀ i : Fin (2 + r),
            B.val.mark ⟨i.val, lt_of_lt_of_le i.isLt hm⟩ =
              cast (congrArg (fun Γ => Γ.C) hC.symm) (A₀.val.mark i)) →
          ∀ w : B.val.curve.C,
            π (GW.intoUniversal B w) =
              GW.intoUniversal A₀ (cast (congrArg (fun Γ => Γ.C) hC) w) := by
    rintro m hm rfl
    exact exists_forget_last_s_ge3_genus0 hData (2 + r) s (by omega)
  exact hgen (2 + (r + s)) (by omega) h_assoc

/-! ### Section 3: Initial `FloerMarkedSeq` via uniform branch bound -/

/-- The number of unstable rational components of a presented Floer cylinder tree is at most
`T.nBranch`. -/
theorem card_unstableFinset_le_nBranch {k : ℕ} (T : AN.FloerCylinderTree k)
    (P : FloerCurvePresentation T) :
    (unstableFinset P.marked).card ≤ T.nBranch := by
  classical
  haveI : Finite (ConnectedComponents P.marked.curve.N) := finite_connectedComponents P.marked.curve
  letI : Fintype (ConnectedComponents P.marked.curve.N) := Fintype.ofFinite _
  let toBranch : ConnectedComponents P.marked.curve.N → Fin T.nBranch := fun K =>
    (P.normal (Classical.choose (ConnectedComponents.surjective_coe K))).1
  have hinj : Function.Injective toBranch := by
    intro K₁ K₂ heq
    set x₁ := Classical.choose (ConnectedComponents.surjective_coe K₁)
    set x₂ := Classical.choose (ConnectedComponents.surjective_coe K₂)
    have hx₁ : ConnectedComponents.mk x₁ = K₁ := Classical.choose_spec (ConnectedComponents.surjective_coe K₁)
    have hx₂ : ConnectedComponents.mk x₂ = K₂ := Classical.choose_spec (ConnectedComponents.surjective_coe K₂)
    have hbr : (P.normal x₁).1 = (P.normal x₂).1 := heq
    let c : T.Branch := (P.normal x₁).1
    have hconn : IsConnected ((fun z : AN.RiemannSphere => P.normal.symm (c, z)) '' Set.univ) :=
      isConnected_univ.image _ (P.normal.symm.continuous.comp (continuous_const.prod_mk continuous_id)).continuousOn
    have h1 : x₁ ∈ (fun z : AN.RiemannSphere => P.normal.symm (c, z)) '' Set.univ :=
      ⟨(P.normal x₁).2, trivial, by simp [c]⟩
    have h2 : x₂ ∈ (fun z : AN.RiemannSphere => P.normal.symm (c, z)) '' Set.univ :=
      ⟨(P.normal x₂).2, trivial, by simp [c, hbr]⟩
    have hsub : (fun z : AN.RiemannSphere => P.normal.symm (c, z)) '' Set.univ ⊆ connectedComponent x₁ :=
      hconn.isPreconnected.subset_connectedComponent h1
    have hx₂_mem : x₂ ∈ connectedComponent x₁ := hsub h2
    rw [← hx₁, ← hx₂, ConnectedComponents.coe_eq_coe]
    exact connectedComponent_eq hx₂_mem
  calc (unstableFinset P.marked).card
      ≤ Fintype.card (ConnectedComponents P.marked.curve.N) := Finset.card_le_univ _
    _ ≤ Fintype.card (Fin T.nBranch) := Fintype.card_le_of_injective toBranch hinj
    _ = T.nBranch := Fintype.card_fin T.nBranch

/-- Initial marked subsequence `FloerMarkedSeq D x` extracted from `TreePresentationAll`,
`Genus0DMData`, and `FloerEnergyFacts.combinatorialBound`. -/
theorem exists_initial_floerMarkedSeq
    (hTree : TreePresentationAll)
    {C : DM.CurveMetrics} {A : DM.CurveCharts} (hData : Genus0DMData C A)
    {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace X] [ChartedSpace E X] {M : GW.ClosedSymplectic E X}
    {n : ℕ} {σ : AN.FloerHamiltonianSimplex M.symp n}
    {γm : σ.Orbit 0} {γp : σ.Orbit (Fin.last n)}
    {D : GraphMetric (GraphSpace X n)} (hD : D.curves = C)
    (hEF : FloerEnergyFacts σ γm γp)
    (x : ℕ → FloerModuli σ γm γp) :
    Nonempty (FloerMarkedSeq D x) := by
  classical
  -- Step 1: pick a representative `rep₀ m : StableTrajectory σ γm γp` for each `x m`.
  have hrep : ∀ m : ℕ, ∃ a : StableTrajectory σ γm γp, Quot.mk _ a = x m :=
    fun m => Quot.exists_rep (x m)
  choose rep₀ hrep₀ using hrep
  -- Step 2: uniform bound `Bmax` on `nBranch` and stabilization with `r₀ = max (3 * Bmax) 1`.
  obtain ⟨_Kmax, Bmax, hcomb⟩ := hEF.combinatorialBound
  let r₀ : ℕ := max (3 * Bmax) 1
  have hr₀_pos : 0 < r₀ := lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _)
  have hr₀_ge : 3 * Bmax ≤ r₀ := le_max_left _ _
  have haux : ∀ m : ℕ, Nonempty (FloerAuxMarks (rep₀ m).1.2.tree r₀) := by
    intro m
    obtain ⟨⟨P⟩, _⟩ := hTree (rep₀ m).1.1 (rep₀ m).1.2.tree
    have hcard : (unstableFinset P.marked).card ≤ Bmax :=
      (card_unstableFinset_le_nBranch (rep₀ m).1.2.tree P).trans (hcomb (rep₀ m)).2
    obtain ⟨y, hy, hst⟩ := exists_stable_marks_of_card_le P.marked Bmax r₀ hcard hr₀_ge hr₀_pos
    exact ⟨⟨hr₀_pos, P, y, hy, hst⟩⟩
  let L₀ : ∀ m, FloerAuxMarks (rep₀ m).1.2.tree r₀ := fun m => Classical.choice (haux m)
  -- Step 3: compactness of `DM.StableClasses 0 (2 + r₀)` gives a convergent subsequence.
  have hsr : DM.stableRange 0 (2 + r₀) := by unfold DM.stableRange; omega
  have hcomp : @CompactSpace (DM.StableClasses 0 (2 + r₀))
      (D.curves.curves 0 (2 + r₀)).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace := by
    rw [hD]
    exact (hData.atlas r₀ hsr).1
  letI : MetricSpace (DM.StableClasses 0 (2 + r₀)) := D.curves.curves 0 (2 + r₀)
  haveI : CompactSpace (DM.StableClasses 0 (2 + r₀)) := hcomp
  let seq : ℕ → DM.StableClasses 0 (2 + r₀) := fun m =>
    DM.DMcoarsePoint (DM.markedRelation 0 (2 + r₀)) (L₀ m).markedCurve
  obtain ⟨pt, φ, hφ, hlim⟩ := CompactSpace.tendsto_subseq seq
  obtain ⟨C_lim, hC_lim⟩ := DM.DMcoarsePoint_surjective (DM.markedRelation 0 (2 + r₀)) pt
  refine ⟨{
    idx := φ
    mono := hφ
    rep := fun m => rep₀ (φ m)
    rep_eq := fun m => hrep₀ (φ m)
    r := r₀
    r_pos := hr₀_pos
    L := fun m => L₀ (φ m)
    C_lim := C_lim
    rigid := genus0_stable_rigid C_lim
    conv := ?_ }⟩
  rw [hC_lim]
  simpa [seq, Function.comp_def] using hlim

end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactMarksNoLoss.Genus0DM
end

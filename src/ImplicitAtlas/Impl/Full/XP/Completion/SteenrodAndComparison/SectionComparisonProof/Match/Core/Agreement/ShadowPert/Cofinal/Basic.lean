import ImplicitAtlas.Specs.Full.XP.Completion.SectionMatchShadowPertParts
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.NeighborhoodShadow.Cofinal.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Match.Core.Agreement.ShadowPert.Cofinal.DoubleManifold

/-!
# Polyhedral neighborhood cofinality on metrizable smooth manifolds

We prove `PolyhedraCofinalMetrizable`: every metrizable Hausdorff smooth `n`-manifold `B`
satisfies `PolyhedraCofinal B`.

Given a compact subset `S ⊆ B` and an open window `W ∈ VFC.Windows S`:
1. If `S = ∅`, take `K = ∅`.
2. Otherwise, `exists_cutoffData` yields a smooth cutoff `f : B → ℝ` with `0 ≤ f`, `1 ≤ f` on `S`,
   and `f = 0` outside a compact subset `C ⊆ W` covered by finitely many coordinate charts.
3. `exists_regular_value` (via `VFC.volume_critical_values_eq_zero`) yields a regular value
   `c ∈ (0, 1)` of `f`.
4. `DoubleManifold` equips `M = {(x, t) ∈ B × ℝ | f x - c = t ^ 2}` with a compact, Hausdorff,
   second-countable smooth `n`-manifold structure.
5. Applying `NeighborhoodShadow.Cofinal.proved M n` to the positive sheet `M₊ = {p ∈ M | 0 < p.2}`
   and compact subset `S' = {(x, √(f x - c)) | x ∈ S} ⊆ M₊` yields a compact finite polyhedron
   `K' ⊆ M₊` with `S' ⊆ interior K'`. Projecting `K = Prod.fst '' K'` back to `B` gives the
   desired compact finite polyhedron neighborhood of `S` inside `W`.
-/

open scoped Classical Manifold ContDiff Topology BigOperators
open Set ImplicitAtlas.Full.SA

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Match.Core.Agreement.ShadowPert.Cofinal

open ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Match.Core.Agreement.ShadowPertParts

private lemma finitePolyhedron_of_isEmpty {X : Type} [TopologicalSpace X] [IsEmpty X] :
    FinitePolyhedron X := by
  refine ⟨0, ∅, fun _ h => False.elim h, ⟨?_⟩⟩
  haveI : IsEmpty {w : Fin 0 → ℝ //
      (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧ {i | w i ≠ 0} ∈ (∅ : Set (Set (Fin 0)))} :=
    ⟨fun w => w.2.2.2⟩
  exact
    { toFun := isEmptyElim
      invFun := isEmptyElim
      left_inv := fun x => isEmptyElim x
      right_inv := fun y => isEmptyElim y
      continuous_toFun := continuous_of_discreteTopology
      continuous_invFun := continuous_of_discreteTopology }

private lemma finitePolyhedron_of_homeomorph {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) (hX : FinitePolyhedron X) : FinitePolyhedron Y := by
  obtain ⟨m, F, hdown, ⟨h⟩⟩ := hX
  exact ⟨m, F, hdown, ⟨e.symm.trans h⟩⟩

/-- Every metrizable Hausdorff smooth manifold admits cofinal compact finite polyhedron
neighborhoods for compact subsets. -/
theorem proved : PolyhedraCofinalMetrizable := by
  intro B _ _ _ n _ _ S hS W
  by_cases hSempty : S = ∅
  · subst hSempty
    haveI : IsEmpty ↥(∅ : Set B) := by simp
    exact ⟨∅, finitePolyhedron_of_isEmpty, isCompact_empty, by simp, Set.empty_subset _⟩
  obtain ⟨D⟩ := exists_cutoffData (n := n) hS W.property.1 W.property.2
  obtain ⟨c, hc, hreg⟩ := exists_regular_value D
  let M := ↥(DoubleSet D.f c)
  haveI : CompactSpace M := isCompact_iff_compactSpace.1 (isCompact_doubleSet D hc.1)
  haveI : SecondCountableTopology M := secondCountable_doubleSet D hc.1
  letI : ChartedSpace (VFC.Rn n) M := doubleChartedSpace (n := n) D.f_smooth hreg
  haveI : IsManifold 𝓘(ℝ, VFC.Rn n) ∞ M := doubleIsManifold (n := n) D.f_smooth hreg
  let liftVal : B → B × ℝ := fun x => (x, Real.sqrt (D.f x - c))
  have hlift_cont : Continuous liftVal :=
    continuous_id.prod_mk (Real.continuous_sqrt.comp (D.f_smooth.continuous.sub continuous_const))
  let Mpos : Set M := { p | 0 < p.1.2 }
  have hMpos_open : IsOpen Mpos :=
    isOpen_lt continuous_const (continuous_snd.comp continuous_subtype_val)
  let S' : Set M := Subtype.val ⁻¹' (liftVal '' S)
  have hS'_sub : S' ⊆ Mpos := by
    rintro ⟨⟨x, t⟩, hxt⟩ ⟨y, hyS, hy_eq⟩
    have hxy : y = x := congrArg Prod.fst hy_eq
    have ht : Real.sqrt (D.f y - c) = t := congrArg Prod.snd hy_eq
    have hpos : 0 < D.f y - c := by linarith [D.f_ge_one y hyS, hc.2]
    change 0 < t
    rw [← ht]
    exact Real.sqrt_pos.2 hpos
  have hS'_comp : IsCompact S' := by
    have himg : IsCompact (liftVal '' S) := hS.image hlift_cont
    have hsub : liftVal '' S ⊆ DoubleSet D.f c := by
      rintro _ ⟨x, hxS, rfl⟩
      change D.f x - c = Real.sqrt (D.f x - c) ^ 2
      exact (Real.sq_sqrt (by linarith [D.f_ge_one x hxS, hc.2])).symm
    have hval : (Subtype.val : M → B × ℝ) '' S' = liftVal '' S := by
      ext q
      constructor
      · rintro ⟨p, hp, rfl⟩; exact hp
      · intro hq; exact ⟨⟨q, hsub hq⟩, hq, rfl⟩
    exact Topology.IsInducing.subtypeVal.isCompact_iff.2 (hval ▸ himg)
  have hcof :=
    ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.NeighborhoodShadow.Cofinal.proved
      M n S' hS'_comp ⟨Mpos, hMpos_open, hS'_sub⟩
  obtain ⟨K', hK'fp, hK'comp, hS'int, hK'sub⟩ := hcof
  let K : Set B := (fun p : M => p.1.1) '' K'
  have hK_comp : IsCompact K :=
    hK'comp.image (continuous_fst.comp continuous_subtype_val)
  have hK_W : K ⊆ W.val := by
    rintro _ ⟨p, hpK', rfl⟩
    have hp_pos : 0 < p.1.2 := hK'sub hpK'
    have hxC : p.1.1 ∈ D.C := by
      by_contra hnot
      have h0 : D.f p.1.1 = 0 := D.f_zero_outside p.1.1 hnot
      have hp_eq : D.f p.1.1 - c = p.1.2 ^ 2 := p.2
      have hsq : 0 ≤ p.1.2 ^ 2 := sq_nonneg p.1.2
      linarith [hc.1]
    exact D.C_subset_W hxC
  have hK_lift : ∀ p ∈ K', p.1 = liftVal p.1.1 := by
    intro p hpK'
    have hp_pos : 0 < p.1.2 := hK'sub hpK'
    have hp_eq : D.f p.1.1 - c = p.1.2 ^ 2 := p.2
    exact Prod.ext rfl (by
      change p.1.2 = Real.sqrt (D.f p.1.1 - c)
      rw [hp_eq, Real.sqrt_sq hp_pos.le])
  have hK_fp : FinitePolyhedron ↥K := by
    have hmem_lift : ∀ x : ↥K, ∃ p : ↥K', p.1.1.1 = x.1 := by
      rintro ⟨x, p, hpK', rfl⟩
      exact ⟨⟨p, hpK'⟩, rfl⟩
    let invM : ↥K → ↥K' := fun x => (hmem_lift x).choose
    have hinv_fst : ∀ x : ↥K, (invM x).1.1.1 = x.1 := fun x => (hmem_lift x).choose_spec
    have hinv_eq : ∀ x : ↥K, (invM x).1.1 = liftVal x.1 := by
      intro x
      rw [hK_lift (invM x).1 (invM x).2, hinv_fst x]
    let e : ↥K' ≃ₜ ↥K :=
      { toFun := fun p => ⟨p.1.1.1, p.1, p.2, rfl⟩
        invFun := invM
        left_inv := fun p => by
          apply Subtype.ext
          apply Subtype.ext
          rw [hinv_eq, ← hK_lift p.1 p.2]
        right_inv := fun x => Subtype.ext (hinv_fst x)
        continuous_toFun :=
          Continuous.subtype_mk
            ((continuous_fst.comp continuous_subtype_val).comp continuous_subtype_val) _
        continuous_invFun := by
          have h1 : Continuous (fun x : ↥K => (invM x).1.1) := by
            have heq : (fun x : ↥K => (invM x).1.1) = liftVal ∘ Subtype.val := by
              funext x; exact hinv_eq x
            rw [heq]
            exact hlift_cont.comp continuous_subtype_val
          exact Continuous.subtype_mk (Continuous.subtype_mk h1 _) _ }
    exact finitePolyhedron_of_homeomorph e hK'fp
  have hS_int : S ⊆ interior K := by
    let Uopen : Set B := { x : B | c < D.f x }
    have hUopen : IsOpen Uopen := isOpen_lt continuous_const D.f_smooth.continuous
    have hlift_mem : ∀ x ∈ Uopen, liftVal x ∈ DoubleSet D.f c := by
      intro x hx
      have hxc : c < D.f x := hx
      change D.f x - c = Real.sqrt (D.f x - c) ^ 2
      exact (Real.sq_sqrt (by linarith)).symm
    let liftM : ↥Uopen → M := fun x => ⟨liftVal x.1, hlift_mem x.1 x.2⟩
    have hliftM_cont : Continuous liftM :=
      Continuous.subtype_mk (hlift_cont.comp continuous_subtype_val) _
    let V : Set B := Subtype.val '' (liftM ⁻¹' interior K')
    have hV_open : IsOpen V :=
      hUopen.isOpenMap_subtype_val _ (isOpen_interior.preimage hliftM_cont)
    have hSV : S ⊆ V := by
      intro x hxS
      have hxU : x ∈ Uopen := by
        change c < D.f x
        linarith [D.f_ge_one x hxS, hc.2]
      refine ⟨⟨x, hxU⟩, ?_, rfl⟩
      exact hS'int ⟨x, hxS, rfl⟩
    have hVK : V ⊆ K := by
      rintro _ ⟨⟨x, hxU⟩, hx_int, rfl⟩
      exact ⟨liftM ⟨x, hxU⟩, interior_subset hx_int, rfl⟩
    exact hSV.trans (interior_maximal hVK hV_open)
  exact ⟨K, hK_fp, hK_comp, hS_int, hK_W⟩

end ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Match.Core.Agreement.ShadowPert.Cofinal

import ImplicitAtlas.Specs.Full.HF.TrajCompactSplit
import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactEnergyBubbleGap.Torus

/-!
# Smooth surjection `Torus n → Δⁿ` and product manifold helpers

Constructs the smooth surjection `simplexFromTorus : Torus n → AN.FloerSimplex n` via tail
products of `θ ↦ sin²(π θ)`, together with product `ModelWithCorners` / `HasMFDerivAt` helpers.
-/

noncomputable section

open scoped Classical Manifold ContDiff Topology
open Set Filter
open ImplicitAtlas.Full ImplicitAtlas.Full.HF
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.CappedGeometry.Flow

namespace ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactEnergyBubbleGap

/-! ### Smooth surjection `Torus n → AN.FloerSimplex n` -/

/-- Smooth `1`-periodic function `θ ↦ sin²(π θ)` mapping `TimeCircle` onto `[0, 1]`. -/
def sinSq (θ : TimeCircle) : ℝ :=
  (Real.sin (Real.pi * (AddCircle.equivIco (1 : ℝ) 0 θ.val).val)) ^ 2

theorem sinSq_proj (t : ℝ) : sinSq (TimeCircle.proj t) = (Real.sin (Real.pi * t)) ^ 2 := by
  unfold sinSq
  have hsym := (AddCircle.equivIco (1 : ℝ) 0).symm_apply_apply (t : AN.FloerTime)
  set s := (AddCircle.equivIco (1 : ℝ) 0 (t : AN.FloerTime)).val with hs_def
  have heq : (s : AN.FloerTime) = (t : AN.FloerTime) := hsym
  rw [QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff] at heq
  obtain ⟨k, hk⟩ := heq
  have hts : t = s + (k : ℝ) := by
    have hk' : (k : ℝ) = -s + t := by simpa [zsmul_eq_mul] using hk
    linarith only [hk']
  have hsin : Real.sin (Real.pi * t) = (-1 : ℝ) ^ k * Real.sin (Real.pi * s) := by
    rw [hts, mul_add, mul_comm Real.pi (k : ℝ), Real.sin_add_int_mul_pi]
  rw [hsin, mul_pow]
  have hsq : ((-1 : ℝ) ^ k) ^ 2 = 1 := by
    rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul]
    norm_num
  rw [hsq, one_mul]
  rfl

theorem sinSq_bounds (θ : TimeCircle) : 0 ≤ sinSq θ ∧ sinSq θ ≤ 1 :=
  ⟨sq_nonneg _, Real.sin_sq_le_one _⟩

theorem sinSq_surjective {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    ∃ θ : TimeCircle, sinSq θ = y := by
  refine ⟨TimeCircle.proj (Real.arcsin (Real.sqrt y) / Real.pi), ?_⟩
  rw [sinSq_proj, mul_div_cancel₀ _ Real.pi_ne_zero, Real.sin_arcsin]
  · exact Real.sq_sqrt hy0
  · linarith only [Real.sqrt_nonneg y]
  · exact Real.sqrt_le_one.mpr hy1

theorem contMDiff_sinSq : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ sinSq := by
  intro θ
  rw [contMDiffAt_iff]
  have hcont : ContinuousAt sinSq θ := by
    have hcomp : Continuous (sinSq ∘ TimeCircle.proj) := by
      have : sinSq ∘ TimeCircle.proj = fun s => (Real.sin (Real.pi * s)) ^ 2 :=
        funext sinSq_proj
      rw [this]
      exact (Real.continuous_sin.comp (continuous_const.mul continuous_id)).pow 2
    have hq : Topology.IsQuotientMap TimeCircle.proj :=
      TimeCircle.isOpenMap_proj.isQuotientMap TimeCircle.continuous_proj fun y => by
        obtain ⟨s, hs⟩ := QuotientAddGroup.mk_surjective y.val
        exact ⟨s, by ext; exact hs⟩
    exact (hq.continuous_iff.mpr hcomp).continuousAt
  refine ⟨hcont, ?_⟩
  have hfun : (extChartAt 𝓘(ℝ, ℝ) (sinSq θ) ∘ sinSq ∘ (extChartAt 𝓘(ℝ, ℝ) θ).symm) =
      fun t => (Real.sin (Real.pi * t)) ^ 2 := by
    funext t
    simp only [Function.comp_def, extChartAt_self_apply, modelWithCornersSelf_coe, id_eq,
      TimeCircle.extChartAt_symm_eq_proj, sinSq_proj]
  rw [hfun, ModelWithCorners.range_eq_univ, contDiffWithinAt_univ]
  exact ((Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)).pow 2).contDiffAt

/-- Smooth surjection `Torus n → AN.FloerSimplex n` given by tail products of `sinSq`. -/
def simplexFromTorus {n : ℕ} (θ : Torus n) : AN.FloerSimplex n :=
  ⟨fun j => ∏ k ∈ Finset.univ.filter (fun k : Fin n => j ≤ k), sinSq (θ.coord k), by
    constructor
    · intro i j hij
      dsimp only
      have hsub : Finset.univ.filter (fun k : Fin n => j ≤ k) ⊆
          Finset.univ.filter (fun k : Fin n => i ≤ k) := by
        intro k hk
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
        exact hij.trans hk
      rw [← Finset.prod_sdiff hsub]
      have h1 : 0 ≤ ∏ k ∈ Finset.univ.filter (fun k : Fin n => j ≤ k), sinSq (θ.coord k) :=
        Finset.prod_nonneg fun k _ => (sinSq_bounds _).1
      have h2 : ∏ k ∈ Finset.univ.filter (fun k : Fin n => i ≤ k) \
          Finset.univ.filter (fun k : Fin n => j ≤ k), sinSq (θ.coord k) ≤ 1 :=
        Finset.prod_le_one (fun k _ => (sinSq_bounds _).1) (fun k _ => (sinSq_bounds _).2)
      nlinarith only [h1, h2]
    · intro j
      exact ⟨Finset.prod_nonneg fun k _ => (sinSq_bounds _).1,
        Finset.prod_le_one (fun k _ => (sinSq_bounds _).1) (fun k _ => (sinSq_bounds _).2)⟩⟩

private theorem contMDiff_finset_prod {n : ℕ} {ι : Type*} (s : Finset ι)
    (g : ι → Torus n → ℝ) (hg : ∀ k ∈ s, ContMDiff 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, ℝ) ∞ (g k)) :
    ContMDiff 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, ℝ) ∞ (fun θ : Torus n => ∏ k ∈ s, g k θ) := by
  revert hg
  refine Finset.induction_on s ?_ (fun a s ha ih => ?_)
  · intro _
    simpa using (contMDiff_const : ContMDiff 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, ℝ) ∞ (fun _ : Torus n => (1 : ℝ)))
  · intro hg
    have h1 : ContMDiff 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, ℝ) ∞ (g a) := hg a (Finset.mem_insert_self a s)
    have h2 := ih (fun k hk => hg k (Finset.mem_insert_of_mem hk))
    have heq : (fun θ : Torus n => ∏ k ∈ insert a s, g k θ) =
        fun θ => g a θ * ∏ k ∈ s, g k θ := by
      funext θ; exact Finset.prod_insert ha
    rw [heq]
    exact h1.mul h2

theorem contMDiff_simplexFromTorus (n : ℕ) :
    ContMDiff 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, Fin n → ℝ) ∞
      (fun θ : Torus n => (simplexFromTorus θ).val) := by
  rw [contMDiff_pi_space]
  intro j
  exact contMDiff_finset_prod (Finset.univ.filter (fun k : Fin n => j ≤ k))
    (fun k θ => sinSq (θ.coord k))
    (fun k _ => contMDiff_sinSq.comp (Torus.contMDiff_coord k))

theorem surjective_simplexFromTorus (n : ℕ) :
    Function.Surjective (simplexFromTorus (n := n)) := by
  intro p
  have hex : ∀ k : Fin n, ∃ θk : TimeCircle,
      sinSq θk =
        if h : k.val + 1 < n then
          if p.val ⟨k.val + 1, h⟩ = 0 then 0 else p.val k / p.val ⟨k.val + 1, h⟩
        else p.val k := by
    intro k
    by_cases h : k.val + 1 < n
    · simp only [dif_pos h]
      by_cases hz : p.val ⟨k.val + 1, h⟩ = 0
      · simp only [if_pos hz]
        exact sinSq_surjective le_rfl zero_le_one
      · simp only [if_neg hz]
        have hpos : 0 < p.val ⟨k.val + 1, h⟩ := lt_of_le_of_ne (p.property.2 _).1 (Ne.symm hz)
        have hle : p.val k ≤ p.val ⟨k.val + 1, h⟩ :=
          p.property.1 (show k ≤ ⟨k.val + 1, h⟩ from Nat.le_succ k.val)
        exact sinSq_surjective (div_nonneg (p.property.2 k).1 hpos.le)
          ((div_le_one hpos).mpr hle)
    · simp only [dif_neg h]
      exact sinSq_surjective (p.property.2 k).1 (p.property.2 k).2
  choose f hf using hex
  refine ⟨⟨f⟩, Subtype.ext (funext fun j => ?_)⟩
  change ∏ k ∈ Finset.univ.filter (fun k : Fin n => j ≤ k), sinSq (f k) = p.val j
  have hprod : ∀ m : ℕ, ∀ (j : Fin n), n - j.val = m →
      ∏ k ∈ Finset.univ.filter (fun k : Fin n => j ≤ k), sinSq (f k) = p.val j := by
    intro m
    induction m with
    | zero => intro j hj; omega
    | succ m ih =>
      intro j hj
      by_cases hlast : j.val + 1 < n
      · let j1 : Fin n := ⟨j.val + 1, hlast⟩
        have hset : Finset.univ.filter (fun k : Fin n => j ≤ k) =
            insert j (Finset.univ.filter (fun k : Fin n => j1 ≤ k)) := by
          ext k
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.le_def, Fin.ext_iff, j1]
          omega
        have hnotmem : j ∉ Finset.univ.filter (fun k : Fin n => j1 ≤ k) := by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def, j1]
          omega
        rw [hset, Finset.prod_insert hnotmem, ih j1 (by dsimp [j1]; omega), hf j, dif_pos hlast]
        by_cases hz : p.val j1 = 0
        · simp only [j1] at hz
          rw [if_pos hz, zero_mul]
          have h0 : 0 ≤ p.val j := (p.property.2 j).1
          have hle : p.val j ≤ p.val j1 := p.property.1 (Nat.le_succ j.val)
          linarith only [h0, hle, hz]
        · simp only [j1] at hz
          rw [if_neg hz]
          exact div_mul_cancel₀ _ hz
      · have hset : Finset.univ.filter (fun k : Fin n => j ≤ k) = {j} := by
          ext k
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
            Fin.le_def, Fin.ext_iff]
          omega
        rw [hset, Finset.prod_singleton, hf j, dif_neg hlast]
  exact hprod (n - j.val) j rfl

/-! ### Helper for product manifolds and `tangentCoordChange` -/

theorem modelWithCornersSelf_prod_eq
    (E₁ E₂ : Type*) [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] :
    𝓘(ℝ, E₁).prod 𝓘(ℝ, E₂) = 𝓘(ℝ, E₁ × E₂) := by
  have h : ∀ I J : ModelWithCorners ℝ (E₁ × E₂) (E₁ × E₂),
      I.toPartialEquiv = J.toPartialEquiv → I = J := by
    intro I J hpe
    cases I; cases J; cases hpe; rfl
  refine h _ _ ?_
  refine PartialEquiv.ext (fun _ => rfl) (fun _ => rfl) ?_
  simp [ModelWithCorners.prod]

namespace ProdManifold

scoped instance instChartedSpaceTorusProd (n : ℕ) :
    ChartedSpace ((Fin n → ℝ) × (Fin n → ℝ)) (Torus n × Torus n) :=
  prodChartedSpace (Fin n → ℝ) (Torus n) (Fin n → ℝ) (Torus n)

scoped instance instIsManifoldTorusProd (n : ℕ) :
    IsManifold 𝓘(ℝ, (Fin n → ℝ) × (Fin n → ℝ)) ∞ (Torus n × Torus n) := by
  have h : IsManifold (𝓘(ℝ, Fin n → ℝ).prod 𝓘(ℝ, Fin n → ℝ)) ∞ (Torus n × Torus n) := inferInstance
  rwa [modelWithCornersSelf_prod_eq] at h

scoped instance instChartedSpaceXTorusProd {E X : Type} [TopologicalSpace E] [TopologicalSpace X]
    [ChartedSpace E X] (n : ℕ) :
    ChartedSpace (E × ((Fin n → ℝ) × (Fin n → ℝ))) (X × (Torus n × Torus n)) :=
  prodChartedSpace E X ((Fin n → ℝ) × (Fin n → ℝ)) (Torus n × Torus n)

scoped instance instIsManifoldXTorusProd {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] (n : ℕ) :
    IsManifold 𝓘(ℝ, E × ((Fin n → ℝ) × (Fin n → ℝ))) ∞ (X × (Torus n × Torus n)) := by
  have h : IsManifold (𝓘(ℝ, E).prod 𝓘(ℝ, (Fin n → ℝ) × (Fin n → ℝ))) ∞
      (X × (Torus n × Torus n)) := inferInstance
  rwa [modelWithCornersSelf_prod_eq] at h

end ProdManifold

theorem hasMFDerivAt_prod_self
    {E₀ E₁ E₂ X₀ X₁ X₂ : Type*}
    [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [TopologicalSpace X₀] [ChartedSpace E₀ X₀]
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [TopologicalSpace X₁] [ChartedSpace E₁ X₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [TopologicalSpace X₂] [ChartedSpace E₂ X₂]
    {f₁ : X₀ → X₁} {f₂ : X₀ → X₂} {x : X₀}
    {L₁ : TangentSpace 𝓘(ℝ, E₀) x →L[ℝ] TangentSpace 𝓘(ℝ, E₁) (f₁ x)}
    {L₂ : TangentSpace 𝓘(ℝ, E₀) x →L[ℝ] TangentSpace 𝓘(ℝ, E₂) (f₂ x)}
    (h₁ : HasMFDerivAt 𝓘(ℝ, E₀) 𝓘(ℝ, E₁) f₁ x L₁)
    (h₂ : HasMFDerivAt 𝓘(ℝ, E₀) 𝓘(ℝ, E₂) f₂ x L₂) :
    @HasMFDerivAt ℝ _ E₀ _ _ E₀ _ 𝓘(ℝ, E₀) X₀ _ _
      (E₁ × E₂) _ _ (E₁ × E₂) _ 𝓘(ℝ, E₁ × E₂) (X₁ × X₂) _
      (prodChartedSpace E₁ X₁ E₂ X₂) (fun z => (f₁ z, f₂ z)) x (L₁.prod L₂) :=
  ⟨h₁.1.prod h₂.1, h₁.2.prod h₂.2⟩

theorem contMDiff_prod_self
    {E₀ E₁ E₂ X₀ X₁ X₂ : Type*}
    [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [TopologicalSpace X₀] [ChartedSpace E₀ X₀]
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [TopologicalSpace X₁] [ChartedSpace E₁ X₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [TopologicalSpace X₂] [ChartedSpace E₂ X₂]
    {f₁ : X₀ → X₁} {f₂ : X₀ → X₂}
    (h₁ : ContMDiff 𝓘(ℝ, E₀) 𝓘(ℝ, E₁) ∞ f₁)
    (h₂ : ContMDiff 𝓘(ℝ, E₀) 𝓘(ℝ, E₂) ∞ f₂) :
    @ContMDiff ℝ _ E₀ _ _ E₀ _ 𝓘(ℝ, E₀) X₀ _ _
      (E₁ × E₂) _ _ (E₁ × E₂) _ 𝓘(ℝ, E₁ × E₂) (X₁ × X₂) _
      (prodChartedSpace E₁ X₁ E₂ X₂) ∞ (fun z => (f₁ z, f₂ z)) := by
  letI : ChartedSpace (E₁ × E₂) (X₁ × X₂) := prodChartedSpace E₁ X₁ E₂ X₂
  have h := h₁.prod_mk h₂
  rwa [modelWithCornersSelf_prod_eq E₁ E₂] at h

end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactEnergyBubbleGap
end

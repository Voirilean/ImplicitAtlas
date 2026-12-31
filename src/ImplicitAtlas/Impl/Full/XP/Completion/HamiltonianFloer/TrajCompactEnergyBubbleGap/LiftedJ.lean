import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactEnergyBubbleGap.ProductTarget

/-!
# Lifted tame almost complex structure on `X × (Torus n × Torus n)`

Defines `liftedTameJ` lifting the smooth simplex family `p ↦ J^σ(p)` along
`simplexFromTorus : Torus n → Δⁿ` onto the closed symplectic product `ProdSpace X n`.
-/

set_option maxSynthPendingDepth 3

noncomputable section

open scoped Classical Manifold ContDiff Topology
open Set Filter
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.HF
open scoped ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactEnergyBubbleGap.ProdManifold

namespace ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactEnergyBubbleGap

private theorem contMDiffAt_prod_mk_self
    {E₀ H₀ M₀ E₁ E₂ : Type*}
    [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [TopologicalSpace H₀]
    {I : ModelWithCorners ℝ E₀ H₀}
    [TopologicalSpace M₀] [ChartedSpace H₀ M₀]
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    {f₁ : M₀ → E₁} {f₂ : M₀ → E₂} {x : M₀}
    (h₁ : ContMDiffAt I 𝓘(ℝ, E₁) ∞ f₁ x)
    (h₂ : ContMDiffAt I 𝓘(ℝ, E₂) ∞ f₂ x) :
    ContMDiffAt I 𝓘(ℝ, E₁ × E₂) ∞ (fun z => (f₁ z, f₂ z)) x := by
  rw [contMDiffAt_iff] at h₁ h₂ ⊢
  exact ⟨h₁.1.prod h₂.1, h₁.2.prod h₂.2⟩

section LiftedJ

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace X] [ChartedSpace E X] (M : GW.ClosedSymplectic E X) (n : ℕ)

/-- Fiberwise endomorphism of the lifted almost complex structure `J̃`. -/
def liftedEndo (σ : AN.FloerHamiltonianSimplex M.symp n) (p : ProdSpace X n) :
    TangentSpace 𝓘(ℝ, ProdModel E n) p →L[ℝ] TangentSpace 𝓘(ℝ, ProdModel E n) p :=
  ((σ.almostComplex (simplexFromTorus p.2.1)).endo p.1).prodMap (torusJ n)

private theorem liftedEndo_proj1_contMDiffAt [IsManifold 𝓘(ℝ, E) ∞ X]
    (v₀ : TangentBundle 𝓘(ℝ, ProdModel E n) (ProdSpace X n)) :
    ContMDiffAt 𝓘(ℝ, ProdModel E n).tangent 𝓘(ℝ, E).tangent ∞
      (fun w : TangentBundle 𝓘(ℝ, ProdModel E n) (ProdSpace X n) =>
        (⟨w.1.1, w.2.1⟩ : TangentBundle 𝓘(ℝ, E) X)) v₀ := by
  have hfstP : ContMDiff 𝓘(ℝ, ProdModel E n) 𝓘(ℝ, E) ∞ (fun p : ProdSpace X n => p.1) := by
    have h : ContMDiff (𝓘(ℝ, E).prod 𝓘(ℝ, (Fin n → ℝ) × (Fin n → ℝ))) 𝓘(ℝ, E) ∞
        (Prod.fst : ProdSpace X n → X) := contMDiff_fst
    rwa [modelWithCornersSelf_prod_eq] at h
  have hfstE : ContMDiff 𝓘(ℝ, ProdModel E n) 𝓘(ℝ, E) ∞ (fun q : ProdModel E n => q.1) :=
    contDiff_fst.contMDiff
  have hprojP : ContMDiffAt 𝓘(ℝ, ProdModel E n).tangent 𝓘(ℝ, ProdModel E n) ∞
      (fun w : TangentBundle 𝓘(ℝ, ProdModel E n) (ProdSpace X n) => w.1) v₀ :=
    Bundle.contMDiffAt_proj (TangentSpace 𝓘(ℝ, ProdModel E n))
  have htriv_id : ContMDiffAt 𝓘(ℝ, ProdModel E n).tangent 𝓘(ℝ, ProdModel E n) ∞
      (fun w : TangentBundle 𝓘(ℝ, ProdModel E n) (ProdSpace X n) =>
        (trivializationAt (ProdModel E n) (TangentSpace 𝓘(ℝ, ProdModel E n)) v₀.1 w).2) v₀ := by
    have hid : ContMDiffAt 𝓘(ℝ, ProdModel E n).tangent 𝓘(ℝ, ProdModel E n).tangent ∞
        (id : TangentBundle 𝓘(ℝ, ProdModel E n) (ProdSpace X n) → _) v₀ := contMDiffAt_id
    rw [Bundle.contMDiffAt_totalSpace] at hid
    exact hid.2
  have hopen : IsOpen ((chartAt (ProdModel E n) v₀.1).source) :=
    (chartAt (ProdModel E n) v₀.1).open_source
  rw [Bundle.contMDiffAt_totalSpace]
  refine ⟨hfstP.contMDiffAt.comp v₀ hprojP, ?_⟩
  refine (hfstE.contMDiffAt.comp v₀ htriv_id).congr_of_eventuallyEq ?_
  filter_upwards [hprojP.continuousAt.preimage_mem_nhds
    (hopen.mem_nhds (mem_chart_source _ v₀.1))] with w hw
  change tangentCoordChange 𝓘(ℝ, E) w.1.1 v₀.1.1 w.1.1 w.2.1 =
    (tangentCoordChange 𝓘(ℝ, ProdModel E n) w.1 v₀.1 w.1 w.2).1
  rw [tangentCoordChange_prodSpace_apply n w.1 v₀.1 w.1 (mem_chart_source _ w.1) hw w.2]

private theorem liftedEndo_coord1_contMDiffAt (σ : AN.FloerHamiltonianSimplex M.symp n)
    (v₀ : TangentBundle 𝓘(ℝ, ProdModel E n) (ProdSpace X n)) :
    letI := M.symp.manifold
    ContMDiffAt 𝓘(ℝ, ProdModel E n).tangent 𝓘(ℝ, E) ∞
      (fun w : TangentBundle 𝓘(ℝ, ProdModel E n) (ProdSpace X n) =>
        (trivializationAt E (TangentSpace 𝓘(ℝ, E)) v₀.1.1
          (⟨w.1.1, (σ.almostComplex (simplexFromTorus w.1.2.1)).endo w.1.1 w.2.1⟩ :
            TangentBundle 𝓘(ℝ, E) X)).2) v₀ := by
  letI := M.symp.manifold
  obtain ⟨F, hF, hFeq⟩ := σ.complex_smooth
  have hsndP : ContMDiff 𝓘(ℝ, ProdModel E n) 𝓘(ℝ, (Fin n → ℝ) × (Fin n → ℝ)) ∞
      (fun p : ProdSpace X n => p.2) := by
    have h : ContMDiff (𝓘(ℝ, E).prod 𝓘(ℝ, (Fin n → ℝ) × (Fin n → ℝ)))
        𝓘(ℝ, (Fin n → ℝ) × (Fin n → ℝ)) ∞ (Prod.snd : ProdSpace X n → Torus n × Torus n) :=
      contMDiff_snd
    rwa [modelWithCornersSelf_prod_eq] at h
  have hfstT : ContMDiff 𝓘(ℝ, (Fin n → ℝ) × (Fin n → ℝ)) 𝓘(ℝ, Fin n → ℝ) ∞
      (fun p : Torus n × Torus n => p.1) := by
    have h : ContMDiff (𝓘(ℝ, Fin n → ℝ).prod 𝓘(ℝ, Fin n → ℝ)) 𝓘(ℝ, Fin n → ℝ) ∞
        (Prod.fst : Torus n × Torus n → Torus n) := contMDiff_fst
    rwa [modelWithCornersSelf_prod_eq] at h
  have hprojP : ContMDiffAt 𝓘(ℝ, ProdModel E n).tangent 𝓘(ℝ, ProdModel E n) ∞
      (fun w : TangentBundle 𝓘(ℝ, ProdModel E n) (ProdSpace X n) => w.1) v₀ :=
    Bundle.contMDiffAt_proj (TangentSpace 𝓘(ℝ, ProdModel E n))
  have hsimp : ContMDiffAt 𝓘(ℝ, ProdModel E n).tangent 𝓘(ℝ, Fin n → ℝ) ∞
      (fun w : TangentBundle 𝓘(ℝ, ProdModel E n) (ProdSpace X n) =>
        (simplexFromTorus w.1.2.1).val) v₀ :=
    ((contMDiff_simplexFromTorus n).comp (hfstT.comp hsndP)).contMDiffAt.comp v₀ hprojP
  have hpair := (hsimp.prod_mk (liftedEndo_proj1_contMDiffAt n v₀)).contMDiffWithinAt (s := Set.univ)
  have hF_at := hF ((simplexFromTorus v₀.1.2.1).val, ⟨v₀.1.1, v₀.2.1⟩)
    ⟨(simplexFromTorus v₀.1.2.1).property, Set.mem_univ _⟩
  have hmaps : Set.MapsTo
      (fun w : TangentBundle 𝓘(ℝ, ProdModel E n) (ProdSpace X n) =>
        ((simplexFromTorus w.1.2.1).val, (⟨w.1.1, w.2.1⟩ : TangentBundle 𝓘(ℝ, E) X)))
      Set.univ (AN.floerSimplex n ×ˢ Set.univ) :=
    fun w _ => ⟨(simplexFromTorus w.1.2.1).property, Set.mem_univ _⟩
  have hcompF : ContMDiffAt 𝓘(ℝ, ProdModel E n).tangent 𝓘(ℝ, E).tangent ∞
      (fun w : TangentBundle 𝓘(ℝ, ProdModel E n) (ProdSpace X n) =>
        F ((simplexFromTorus w.1.2.1).val, ⟨w.1.1, w.2.1⟩)) v₀ :=
    contMDiffWithinAt_univ.mp (hF_at.comp v₀ hpair hmaps)
  have hF_base : (F ((simplexFromTorus v₀.1.2.1).val, ⟨v₀.1.1, v₀.2.1⟩)).1 = v₀.1.1 := by
    rw [hFeq]
  rw [Bundle.contMDiffAt_totalSpace] at hcompF
  have hcoord1 := hcompF.2
  rw [hF_base] at hcoord1
  refine hcoord1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w => ?_)
  dsimp only
  rw [hFeq (simplexFromTorus w.1.2.1) w.1.1 w.2.1]

private theorem liftedEndo_coord2_contMDiffAt [IsManifold 𝓘(ℝ, E) ∞ X]
    (v₀ : TangentBundle 𝓘(ℝ, ProdModel E n) (ProdSpace X n)) :
    ContMDiffAt 𝓘(ℝ, ProdModel E n).tangent
      𝓘(ℝ, (Fin n → ℝ) × (Fin n → ℝ)) ∞
      (fun w : TangentBundle 𝓘(ℝ, ProdModel E n) (ProdSpace X n) => torusJ n w.2.2) v₀ := by
  have hsndE : ContMDiff 𝓘(ℝ, ProdModel E n) 𝓘(ℝ, (Fin n → ℝ) × (Fin n → ℝ)) ∞
      (fun q : ProdModel E n => q.2) :=
    contDiff_snd.contMDiff
  have hprojP : ContMDiffAt 𝓘(ℝ, ProdModel E n).tangent 𝓘(ℝ, ProdModel E n) ∞
      (fun w : TangentBundle 𝓘(ℝ, ProdModel E n) (ProdSpace X n) => w.1) v₀ :=
    Bundle.contMDiffAt_proj (TangentSpace 𝓘(ℝ, ProdModel E n))
  have htriv_id : ContMDiffAt 𝓘(ℝ, ProdModel E n).tangent 𝓘(ℝ, ProdModel E n) ∞
      (fun w : TangentBundle 𝓘(ℝ, ProdModel E n) (ProdSpace X n) =>
        (trivializationAt (ProdModel E n) (TangentSpace 𝓘(ℝ, ProdModel E n)) v₀.1 w).2) v₀ := by
    have hid : ContMDiffAt 𝓘(ℝ, ProdModel E n).tangent 𝓘(ℝ, ProdModel E n).tangent ∞
        (id : TangentBundle 𝓘(ℝ, ProdModel E n) (ProdSpace X n) → _) v₀ := contMDiffAt_id
    rw [Bundle.contMDiffAt_totalSpace] at hid
    exact hid.2
  have hopen : IsOpen ((chartAt (ProdModel E n) v₀.1).source) :=
    (chartAt (ProdModel E n) v₀.1).open_source
  have hsnd : ContMDiffAt 𝓘(ℝ, ProdModel E n).tangent
      𝓘(ℝ, (Fin n → ℝ) × (Fin n → ℝ)) ∞
      (fun w : TangentBundle 𝓘(ℝ, ProdModel E n) (ProdSpace X n) => w.2.2) v₀ := by
    refine (hsndE.contMDiffAt.comp v₀ htriv_id).congr_of_eventuallyEq ?_
    filter_upwards [hprojP.continuousAt.preimage_mem_nhds
      (hopen.mem_nhds (mem_chart_source _ v₀.1))] with w hw
    change w.2.2 = (tangentCoordChange 𝓘(ℝ, ProdModel E n) w.1 v₀.1 w.1 w.2).2
    rw [tangentCoordChange_prodSpace_apply n w.1 v₀.1 w.1 (mem_chart_source _ w.1) hw w.2]
  exact (torusJ n).contDiff.contMDiff.contMDiffAt.comp v₀ hsnd

theorem liftedEndo_contMDiff (σ : AN.FloerHamiltonianSimplex M.symp n) :
    letI := M.symp.manifold
    ContMDiff 𝓘(ℝ, ProdModel E n).tangent 𝓘(ℝ, ProdModel E n).tangent ∞
      (fun v : TangentBundle 𝓘(ℝ, ProdModel E n) (ProdSpace X n) =>
        (⟨v.1, liftedEndo M n σ v.1 v.2⟩ :
          TangentBundle 𝓘(ℝ, ProdModel E n) (ProdSpace X n))) := by
  letI := M.symp.manifold
  intro v₀
  rw [Bundle.contMDiffAt_totalSpace]
  have hprojP : ContMDiffAt 𝓘(ℝ, ProdModel E n).tangent 𝓘(ℝ, ProdModel E n) ∞
      (fun w : TangentBundle 𝓘(ℝ, ProdModel E n) (ProdSpace X n) => w.1) v₀ :=
    Bundle.contMDiffAt_proj (TangentSpace 𝓘(ℝ, ProdModel E n))
  refine ⟨hprojP, ?_⟩
  have hopen : IsOpen ((chartAt (ProdModel E n) v₀.1).source) :=
    (chartAt (ProdModel E n) v₀.1).open_source
  have hpair := contMDiffAt_prod_mk_self
    (liftedEndo_coord1_contMDiffAt M n σ v₀)
    (liftedEndo_coord2_contMDiffAt n v₀)
  refine hpair.congr_of_eventuallyEq ?_
  filter_upwards [hprojP.continuousAt.preimage_mem_nhds
    (hopen.mem_nhds (mem_chart_source _ v₀.1))] with w hw
  change tangentCoordChange 𝓘(ℝ, ProdModel E n) w.1 v₀.1 w.1 (liftedEndo M n σ w.1 w.2) =
    (tangentCoordChange 𝓘(ℝ, E) w.1.1 v₀.1.1 w.1.1
      ((σ.almostComplex (simplexFromTorus w.1.2.1)).endo w.1.1 w.2.1),
     torusJ n w.2.2)
  rw [tangentCoordChange_prodSpace_apply n w.1 v₀.1 w.1 (mem_chart_source _ w.1) hw
    (liftedEndo M n σ w.1 w.2)]
  rfl

/-- Lifted tame almost complex structure `J̃_{(x, θ, φ)}(v, a, b) = (J^σ(ψ(θ))_x v, -b, a)`. -/
def liftedTameJ [FiniteDimensional ℝ E] (σ : AN.FloerHamiltonianSimplex M.symp n) :
    GW.TameJ (prodClosedSymplectic M n) :=
  letI := M.symp.manifold
  have hsmoothT := liftedEndo_contMDiff M n σ
  { ac :=
      { manifold := inferInstance
        finite := inferInstance
        endo := liftedEndo M n σ
        sq := fun p v => by
          refine Prod.ext ((σ.almostComplex (simplexFromTorus p.2.1)).sq p.1 v.1) ?_
          change torusJ n (torusJ n v.2) = -v.2
          exact Prod.ext rfl rfl
        smooth := fun Y hY => hsmoothT.comp hY }
    smooth := hsmoothT
    tame := fun p v hv => by
      change 0 < M.symp.omega p.1 v.1
          ((σ.almostComplex (simplexFromTorus p.2.1)).endo p.1 v.1) +
        torusOmega n v.2 (torusJ n v.2)
      by_cases hv1 : v.1 = 0
      · have hv2 : v.2 ≠ 0 := fun h2 => hv (Prod.ext hv1 h2)
        rw [hv1, map_zero, LinearMap.zero_apply, zero_add]
        exact torusOmega_tame n v.2 hv2
      · have h1 : 0 < M.symp.omega p.1 v.1
            ((σ.almostComplex (simplexFromTorus p.2.1)).endo p.1 v.1) :=
          σ.tame (simplexFromTorus p.2.1) p.1 v.1 hv1
        have h2 : 0 ≤ torusOmega n v.2 (torusJ n v.2) := by
          by_cases hv2 : v.2 = 0
          · rw [hv2, map_zero, LinearMap.zero_apply]
          · exact (torusOmega_tame n v.2 hv2).le
        linarith only [h1, h2] }

end LiftedJ

end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactEnergyBubbleGap
end

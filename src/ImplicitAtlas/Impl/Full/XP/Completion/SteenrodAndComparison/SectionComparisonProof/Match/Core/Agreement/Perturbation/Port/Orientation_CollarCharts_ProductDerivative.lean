import VirtualFundamentalClass.Specs.VirtualFundamentalClass

open VFC
open CategoryTheory TopCat Bundle AlgebraicTopology
open scoped Manifold ContDiff Topology
noncomputable section
namespace XT3PertGen

namespace CollarProd

/-- Drop the first coordinate of `ℝ^{d+1}`. -/
def tailCLM (d : ℕ) : Rn (d+1) →L[ℝ] Rn d :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u => (fun i : Fin d => u i.succ)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

/-- The first coordinate of `ℝ^{d+1}`. -/
def headCLM (d : ℕ) : Rn (d+1) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin (d+1))

theorem tailCLM_apply (d : ℕ) (u : Rn (d+1)) : tailCLM d u = (fun i : Fin d => u i.succ) := rfl

theorem headCLM_apply (d : ℕ) (u : Rn (d+1)) : headCLM d u = u 0 := rfl

theorem one_le_inf : (1 : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top

end CollarProd

theorem collar_product_derivative :
    ∀ {B : Type} [TopologicalSpace B] [T2Space B] 
    {n r : ℕ} [ChartedSpace (Rn n) B] [IsManifold 𝓘(ℝ, Rn n) ∞ B]
    {E : B → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [TopologicalSpace (TotalSpace (Rn r) E)] [∀ x, TopologicalSpace (E x)]
    [FiberBundle (Rn r) E] [VectorBundle ℝ (Rn r) E]
    [ContMDiffVectorBundle ∞ (Rn r) E 𝓘(ℝ, Rn n)]
    (oB : ∀ x : B, Orientation ℝ (TangentSpace 𝓘(ℝ, Rn n) x) (Fin n))
    (oE : ∀ x : B, Orientation ℝ (E x) (Fin r)), orientedPair oB oE →
    ∀ s : Sec n r E, ∀ d : ℕ, d + r = n →
    ∀ (p q : Sec n r E) (P : ℝ → Sec n r E) (ε : ℝ), 0 < ε → ε < 1 / 2 →
      (∀ t ≤ ε, P t = p) → (∀ t ≥ 1 - ε, P t = q) →
    ∀ (σ : Sec n r E) (e : ℝ), ((e = 0 ∧ σ = p) ∨ (e = 1 ∧ σ = q)) →
    ∀ (x : ↥(zeros (s + σ))) (φ : PartialHomeomorph (Rn d) ↥(zeros (s + σ))) (a : ℚ),
      zeroChart oB oE (s + σ) x φ a →
    ∀ t : ℝ, t ∈ Set.Ioo (0 : ℝ) 1 → |t - e| < ε →
    ∀ (φ' : PartialHomeomorph (Rn (d+1)) ↥(track s P)), 0 ∈ φ'.source →
      (∀ u ∈ φ'.source, (fun i : Fin d => u i.succ) ∈ φ.source ∧
          (φ' u).val = (t + u 0, (φ (fun i : Fin d => u i.succ)).val)) →
      ContMDiffOn 𝓘(ℝ, Rn (d+1)) ((𝓘(ℝ, ℝ)).prod 𝓘(ℝ, Rn n)) ∞
        (fun y => (φ' y).val) φ'.source ∧
      ∀ u : Rn (d+1),
        (fderiv ℝ (fun y => ((φ' y).val.1, chartAt (Rn n) x.val (φ' y).val.2)) 0) u =
          (u 0, (fderiv ℝ (fun z => chartAt (Rn n) x.val (φ z).val) 0)
            (fun i : Fin d => u i.succ)) := by
  intro B _ _ n r _ _ E _ _ _ _ _ _ _ oB oE _ s d _ p q P ε _ _ _ _ σ e _ x φ a hφ t _ _
    φ' h0 hrel
  have hF : ContMDiffOn 𝓘(ℝ, Rn d) 𝓘(ℝ, Rn n) ∞ (fun y => (φ y).val) φ.source := hφ.2.2.1
  have htail : ContMDiff 𝓘(ℝ, Rn (d+1)) 𝓘(ℝ, Rn d) ∞ (CollarProd.tailCLM d) :=
    (CollarProd.tailCLM d).contDiff.contMDiff
  have hhead : ContMDiff 𝓘(ℝ, Rn (d+1)) 𝓘(ℝ, ℝ) ∞ (fun u : Rn (d+1) => t + u 0) :=
    (contDiff_const.add (CollarProd.headCLM d).contDiff).contMDiff
  have hmaps : Set.MapsTo (CollarProd.tailCLM d) φ'.source φ.source :=
    fun u hu => (hrel u hu).1
  constructor
  · have h2 : ContMDiffOn 𝓘(ℝ, Rn (d+1)) 𝓘(ℝ, Rn n) ∞
        (fun u => (φ (CollarProd.tailCLM d u)).val) φ'.source :=
      hF.comp htail.contMDiffOn hmaps
    refine (hhead.contMDiffOn.prod_mk h2).congr ?_
    intro y hy
    exact (hrel y hy).2
  · intro u
    have hφ0 : (0 : Rn d) ∈ φ.source := hφ.1
    have hx : φ 0 = x := hφ.2.1
    have hφs : ContMDiffAt 𝓘(ℝ, Rn d) 𝓘(ℝ, Rn n) ∞ (fun y => (φ y).val) 0 :=
      hF.contMDiffAt (φ.open_source.mem_nhds hφ0)
    have hchart : ContMDiffAt 𝓘(ℝ, Rn n) 𝓘(ℝ, Rn n) ∞ (chartAt (Rn n) x.val)
        ((fun y => (φ y).val) 0) := by
      show ContMDiffAt 𝓘(ℝ, Rn n) 𝓘(ℝ, Rn n) ∞ (chartAt (Rn n) x.val) (φ 0).val
      rw [hx]
      exact (contMDiffOn_chart (I := 𝓘(ℝ, Rn n))).contMDiffAt
        ((chartAt (Rn n) x.val).open_source.mem_nhds (mem_chart_source (Rn n) x.val))
    have hFa : ContMDiffAt 𝓘(ℝ, Rn d) 𝓘(ℝ, Rn n) ∞
        (fun z => chartAt (Rn n) x.val (φ z).val) 0 := hchart.comp 0 hφs
    have hFd : DifferentiableAt ℝ (fun z => chartAt (Rn n) x.val (φ z).val) 0 :=
      (contMDiffAt_iff_contDiffAt.1 hFa).differentiableAt CollarProd.one_le_inf
    have hF' : HasFDerivAt (fun z => chartAt (Rn n) x.val (φ z).val)
        (fderiv ℝ (fun z => chartAt (Rn n) x.val (φ z).val) 0) (CollarProd.tailCLM d 0) := by
      rw [map_zero]
      exact hFd.hasFDerivAt
    have hG : HasFDerivAt (fun y : Rn (d+1) =>
        (t + y 0, chartAt (Rn n) x.val (φ (CollarProd.tailCLM d y)).val))
        ((CollarProd.headCLM d).prod
          ((fderiv ℝ (fun z => chartAt (Rn n) x.val (φ z).val) 0).comp (CollarProd.tailCLM d)))
        0 :=
      ((CollarProd.headCLM d).hasFDerivAt.const_add t).prod
        (HasFDerivAt.comp (0 : Rn (d+1)) hF' (CollarProd.tailCLM d).hasFDerivAt)
    have heq : (fun y => ((φ' y).val.1, chartAt (Rn n) x.val (φ' y).val.2)) =ᶠ[𝓝 0]
        (fun y : Rn (d+1) =>
          (t + y 0, chartAt (Rn n) x.val (φ (CollarProd.tailCLM d y)).val)) := by
      filter_upwards [φ'.open_source.mem_nhds h0] with y hy
      rw [(hrel y hy).2]
      rfl
    rw [heq.fderiv_eq, hG.fderiv]
    rfl

end XT3PertGen
end

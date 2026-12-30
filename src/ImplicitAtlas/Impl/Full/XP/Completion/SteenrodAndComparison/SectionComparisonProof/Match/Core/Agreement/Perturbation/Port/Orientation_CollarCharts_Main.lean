import VirtualFundamentalClass.Specs.VirtualFundamentalClass
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Match.Core.Agreement.Perturbation.Port.Orientation_CollarCharts_ProductChart
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Match.Core.Agreement.Perturbation.Port.Orientation_CollarCharts_ProductDerivative
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Match.Core.Agreement.Perturbation.Port.Orientation_CollarCharts_ProductKernel

open VFC
/-!
# Interior product charts of the collar of a collared cylinder

McDuff–Wehrheim, *Smooth Kuranishi atlases with isotropy*, arXiv:1508.01560, pp. 136–138:
(8.1.12), Prop. 8.1.13 (ii) and footnote 43 (the time direction comes first, as the outward-normal-first
convention at the two ends requires).

Let `P` be a collared family from `p` to `q` (`P t = p` for `t ≤ ε`, `P t = q` for `t ≥ 1 - ε`) and
let `σ ∈ {p, q}` be the end section selected by `e ∈ {0, 1}`.  For a `zeroChart` `φ` of
`zeros (s + σ)` at `x` with sign `a` and a time `t ∈ (0,1)` with `|t - e| < ε` we build the product
chart `φ'(u) = (t + u₀, φ(u₁,…,u_d))` of `track s P` at `(t, x)` and prove all components of
`trackChart oB oE s P ⟨(t,x),_⟩ φ' a`:

* `φ' 0 = (t,x)`, `0 ∈ source` (P07DBA, `collar_product_chart`);
* smoothness of `φ'` and the formula for its coordinate derivative (P07DBB, `collar_product_derivative`);
* an orientation `o` of `ℝ × ℝⁿ` with `timeFirst` and the same `kernelSign` sign `a`
  (P07DBC, `collar_product_kernel_sign`), once the family derivative is identified with
  `vertical (s + σ) x ∘ snd` (`familyD_collar`, below): for `u₁` in a neighbourhood of `t` the
  perturbation `P u₁` equals `σ`, so the time derivative of the fibre component vanishes.

The product formula `(φ' u).val = (t + u 0, (φ (tail u)).val)` is part of the conclusion.
-/

open CategoryTheory TopCat Bundle AlgebraicTopology
open scoped Manifold ContDiff Topology
noncomputable section
namespace XT3PertGen

namespace CollarEnd

/-- The derivative of a function that ignores the parameter. -/
theorem fderiv_comp_snd {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] (g : F → G) (t : ℝ) (c : F) :
    fderiv ℝ (fun u : ℝ × F => g u.2) (t, c) =
      (fderiv ℝ g c).comp (ContinuousLinearMap.snd ℝ ℝ F) := by
  by_cases h : DifferentiableAt ℝ g c
  · exact (HasFDerivAt.comp (x := (t, c)) (f := Prod.snd) h.hasFDerivAt
      (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := F) (p := (t, c)))).fderiv
  · have h' : ¬ DifferentiableAt ℝ (fun u : ℝ × F => g u.2) (t, c) := by
      intro hd
      apply h
      have hι : DifferentiableAt ℝ (fun v : F => ((t, v) : ℝ × F)) c :=
        (differentiableAt_const t).prod differentiableAt_id
      exact hd.comp c hι
    rw [fderiv_zero_of_not_differentiableAt h', fderiv_zero_of_not_differentiableAt h]
    rfl

end CollarEnd

theorem collar_end_charts :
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
      ∃ (hy : (t, x.val) ∈ track s P) (φ' : PartialHomeomorph (Rn (d+1)) ↥(track s P)),
        trackChart oB oE s P ⟨(t, x.val), hy⟩ φ' a ∧
        ∀ u ∈ φ'.source, (fun i : Fin d => u i.succ) ∈ φ.source ∧
          (φ' u).val = (t + u 0, (φ (fun i : Fin d => u i.succ)).val) := by
  intro B _ _ n r _ _ E _ _ _ _ _ _ _ oB oE hop s d hdr p q P ε hε0 hε1 hPp hPq σ e he x φ a
    hφ t ht hte
  obtain ⟨hy, φ', h0, hφ'0, hprod⟩ :=
    collar_product_chart oB oE hop s d hdr p q P ε hε0 hε1 hPp hPq σ e he x φ a hφ t ht hte
  obtain ⟨hsm, hder⟩ :=
    collar_product_derivative oB oE hop s d hdr p q P ε hε0 hε1 hPp hPq σ e he x φ a hφ t ht hte
      φ' h0 hprod
  -- the time derivative vanishes: `P u₁ = σ` for `u₁` near `t`
  have hD : familyD s P t x.val =
      (vertical (s + σ) x.val).comp (ContinuousLinearMap.snd ℝ ℝ (Rn n)) := by
    have hev : ∀ᶠ u : ℝ × Rn n in 𝓝 (t, chartAt (Rn n) x.val x.val), P u.1 = σ := by
      rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · have ht' : t < ε := by
          have := (abs_lt.mp hte).2
          linarith
        exact ((continuousAt_fst (p := (t, chartAt (Rn n) x.val x.val))).eventually
          (gt_mem_nhds ht')).mono fun u hu => hPp u.1 hu.le
      · have ht' : 1 - ε < t := by
          have := (abs_lt.mp hte).1
          linarith
        exact ((continuousAt_fst (p := (t, chartAt (Rn n) x.val x.val))).eventually
          (lt_mem_nhds ht')).mono fun u hu => hPq u.1 hu.le
    let g : Rn n → Rn r := fun v =>
      let y := (chartAt (Rn n) x.val).symm v
      (trivializationAt (Rn r) E x.val (TotalSpace.mk' (Rn r) y ((s + σ) y))).2
    have hfg : (fun u : ℝ × Rn n =>
        let y := (chartAt (Rn n) x.val).symm u.2
        (trivializationAt (Rn r) E x.val (TotalSpace.mk' (Rn r) y ((s + P u.1) y))).2)
        =ᶠ[𝓝 (t, chartAt (Rn n) x.val x.val)] fun u : ℝ × Rn n => g u.2 :=
      hev.mono fun u hu => by simp only [g, hu]
    have hvert : vertical (s + σ) x.val = fderiv ℝ g (chartAt (Rn n) x.val x.val) := rfl
    unfold familyD
    rw [hfg.fderiv_eq, CollarEnd.fderiv_comp_snd, hvert]
  obtain ⟨o, ho, hk⟩ :=
    collar_product_kernel_sign oB oE hop s d hdr σ x φ a hφ
      ((vertical (s + σ) x.val).comp (ContinuousLinearMap.snd ℝ ℝ (Rn n)))
      (fderiv ℝ (fun y => ((φ' y).val.1, chartAt (Rn n) x.val (φ' y).val.2)) 0)
      (fun v => rfl) hder
  refine ⟨hy, φ', ⟨h0, hφ'0, hsm, o, ho, ?_⟩, hprod⟩
  show kernelSign (m := n+1) (familyD s P t x.val) _ o (fibreOrientation oE x.val) a
  rw [hD]
  exact hk

end XT3PertGen
end

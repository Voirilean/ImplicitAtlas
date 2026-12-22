import ImplicitAtlas.Specs.Full.AN.GluingGerm
import ImplicitAtlas.Impl.Full.AN.GluingChart.Ball

/-! Projection and local injectivity for B.10 / C.10, and the
topological step of B.12 / C.12. -/
noncomputable section
namespace ImplicitAtlas.Full.AN
open Filter Topology
variable {P W Y U E M : Type}
  [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  (f : P → GluingFiber) (F₀ : W → Y)
  (pre : ∀ p, BasedDirections F₀ → (f p).X)
  (T : ∀ p, (f p).H →L[ℝ] (f p).X) (r : GluingReadout f U E)
  (E' : Submodule ℝ E) (coef : W →L[ℝ] E)

/-- (B.10.5)/(C.10.5) and im Q ⊆ ker L recover the based evaluation
from the Newton limit. In particular the preglued vector need not
belong to the deformed kernel. -/
theorem corrected_evaluation {Z : Type} [AddCommGroup Z] [Module ℝ Z]
    (p : P) (κ : BasedDirections F₀) (L : (f p).X →ₗ[ℝ] Z)
    (hL : ∀ y, L (iterationInverse f T p y) = 0)
    {ρ : ℝ} (h : NewtonConclusion (f p).F (iterationInverse f T p) (pre p κ) ρ) :
    L (correctedKernelVector f F₀ pre T p κ) = L (pre p κ) := by
  obtain ⟨y, hy⟩ := h.2.2.2.1.1
  apply sub_eq_zero.mp
  rw [← map_sub]
  exact (congrArg L hy).symm.trans (hL y)

/-- B.10.3 and C.10.3 after local recovery of the exponential
coordinate: the evaluation at the based kernel separates parameters. -/
theorem corrected_injective {Z : Type} [AddCommGroup Z] [Module ℝ Z]
    (p : P) (L : (f p).X →ₗ[ℝ] Z) (L₀ : BasedDirections F₀ → Z)
    (hinj : Function.Injective L₀) (hpre : ∀ κ, L (pre p κ) = L₀ κ)
    (hL : ∀ y, L (iterationInverse f T p y) = 0)
    {ρ : ℝ} {κ κ' : BasedDirections F₀}
    (h : NewtonConclusion (f p).F (iterationInverse f T p) (pre p κ) ρ)
    (h' : NewtonConclusion (f p).F (iterationInverse f T p) (pre p κ') ρ)
    (heq : correctedKernelVector f F₀ pre T p κ = correctedKernelVector f F₀ pre T p κ') :
    κ = κ' := by
  apply hinj
  rw [← hpre κ, ← hpre κ', ← corrected_evaluation f F₀ pre T p κ L hL h,
    ← corrected_evaluation f F₀ pre T p κ' L hL h', heq]

/-- Projection to E/E'. The required inclusion for the right inverse
follows from site normalization by AN05 coefficient_mem_of_site_zero. -/
theorem corrected_coefficient_class (p : P) (κ : BasedDirections F₀)
    (hpre : r.proj p (pre p κ) = coef κ.val)
    (hQ : ∀ y, r.proj p (iterationInverse f T p y) ∈ E')
    {ρ : ℝ} (h : NewtonConclusion (f p).F (iterationInverse f T p) (pre p κ) ρ) :
    E'.mkQ (gluingCoefficient f F₀ pre T r p κ) = E'.mkQ (r.e₀ + coef κ.val) := by
  let L := E'.mkQ.comp (r.proj p).toLinearMap
  have hL : ∀ y, L (iterationInverse f T p y) = 0 := fun y =>
    (Submodule.Quotient.mk_eq_zero E').mpr (hQ y)
  rw [gluingCoefficient, map_add, map_add, ← hpre]
  exact congrArg (E'.mkQ r.e₀ + ·) (corrected_evaluation f F₀ pre T p κ L hL h)

/-- B.12 / C.12 for the actual germ. All analytic requirements are
local. No global inverse to the coordinate readout is required. -/
theorem gluingGerm_of_local_estimates
    [TopologicalSpace P] [T2Space P] [TopologicalSpace M] [T2Space M]
    [LocallyCompactSpace (P × BasedDirections F₀)] [FiniteDimensional ℝ E]
    (realize : P × U × E → M) (view : M → P × U × E) (p₀ : P) (x₀ : M)
    (atPoint : M → GluingFiber) (component : ∀ x, (atPoint x).X →L[ℝ] E)
    (hg : GluingMapAssertions F₀ (gluingGerm f F₀ pre T r realize) p₀ x₀
      (gluingRegularSet E' atPoint component))
    (hsmall : ∀ᶠ q in 𝓝 (p₀, (0 : BasedDirections F₀)),
      view (gluingGerm f F₀ pre T r realize q) = gluingMap f F₀ pre T r q ∧
      r.proj q.1 (pre q.1 q.2) = coef q.2.val ∧
      (∀ y, r.proj q.1 (iterationInverse f T q.1 y) ∈ E') ∧
      ∃ ρ, NewtonConclusion (f q.1).F (iterationInverse f T q.1) (pre q.1 q.2) ρ) :
    GluingGermStatement f F₀ pre T r E' coef realize view p₀ x₀ atPoint component := by
  obtain ⟨hbase, hreg, hinj, hcont, hcov⟩ := hg
  unfold GluingGermStatement
  rw [← hbase]
  apply gluingChart_of_hypotheses'
  refine ⟨hcont, hinj, hcov, hreg, ?_⟩
  obtain ⟨O, hO, hopen, hp⟩ := mem_nhds_iff.mp hsmall
  refine ⟨O, hopen, hp, ?_⟩
  intro q hq
  obtain ⟨hv, hpre, hQ, ρ, hN⟩ := hO hq
  unfold moduliGluingProjection
  rw [hv]
  exact Prod.ext rfl (corrected_coefficient_class f F₀ pre T r E' coef q.1 q.2 hpre hQ hN)

end ImplicitAtlas.Full.AN
end

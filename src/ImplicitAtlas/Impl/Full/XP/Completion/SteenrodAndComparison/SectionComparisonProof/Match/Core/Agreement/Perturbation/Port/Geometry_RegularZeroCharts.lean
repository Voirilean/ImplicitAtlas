import VirtualFundamentalClass.Specs.VirtualFundamentalClass
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Match.Core.Agreement.Perturbation.Port.Geometry_ZeroChartTransport
import VirtualFundamentalClass.Impl.Geometry.SurjectiveKernelSign

open VFC
/-!
# Regular zero sets carry signed charts (card `P05`)

Okonek–Teleman, math/0102119, §3.1, Remark 3.1 and footnote 2: at a zero `x` of a regular section
the zero set is locally a `d`-dimensional submanifold, `d = n - r`, whose tangent space at `x` is
the kernel of the vertical derivative.  McDuff–Wehrheim, arXiv:1508.01560, Proposition 8.1.13 (i):
the orientation of a regular zero set is induced from orientations of the base and the fibre by
the convention "kernel first, then lifts of the ordered fibre basis".

Assembly of `regularGeometry oB oE d s` for a compact regular zero set, `d + r = n`:

* compactness of `zeros s` is a hypothesis;
* for every zero `x`, `zero_chart_transport` (P05C) provides a partial homeomorphism `φ` of
  `ℝ^d` onto an open piece of the zero set with `φ 0 = x`, smooth into `B`, whose chart
  derivative `A` at `0` is injective with range `ker (vertical s x)`;
* `surjective_kernel_sign` (P05D), applied to the surjective vertical derivative, `A`, the
  orientation of the base at `x` and the transported fibre orientation, produces the rational
  sign `a` with `kernelSign (vertical s x) A (oB x) (fibreOrientation oE x) a`.
-/

open CategoryTheory TopCat Bundle AlgebraicTopology
open scoped Manifold ContDiff
noncomputable section
namespace XT3PertGen

theorem regular_zero_charts :
    ∀ {B : Type} [TopologicalSpace B] [T2Space B] 
    {n r : ℕ} [ChartedSpace (Rn n) B] [IsManifold 𝓘(ℝ, Rn n) ∞ B]
    {E : B → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [TopologicalSpace (TotalSpace (Rn r) E)] [∀ x, TopologicalSpace (E x)]
    [FiberBundle (Rn r) E] [VectorBundle ℝ (Rn r) E]
    [ContMDiffVectorBundle ∞ (Rn r) E 𝓘(ℝ, Rn n)]
    (oB : ∀ x : B, Orientation ℝ (TangentSpace 𝓘(ℝ, Rn n) x) (Fin n))
    (oE : ∀ x : B, Orientation ℝ (E x) (Fin r)), orientedPair oB oE →
    ∀ s : Sec n r E, ∀ d : ℕ, d + r = n →
  IsCompact (zeros s) → regular s → regularGeometry oB oE d s := by
  intro B _ _ n r _ _ E _ _ _ _ _ _ _ oB oE _ s d hd hc hreg
  refine ⟨hc, fun x => ?_⟩
  obtain ⟨φ, h0, hφx, hsm, hA⟩ := zero_chart_transport s d hd hc hreg x
  obtain ⟨hinj, hrange⟩ := hA
  obtain ⟨a, ha⟩ := surjective_kernel_sign hd (vertical s x.val)
    (fderiv ℝ (fun y => chartAt (Rn n) x.val (φ y).val) 0)
    (oB x.val) (fibreOrientation oE x.val) (hreg x.val x.property) hinj hrange
  exact ⟨φ, a, h0, hφx, hsm, ha⟩

end XT3PertGen
end

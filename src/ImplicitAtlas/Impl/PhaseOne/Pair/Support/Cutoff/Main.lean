import ImplicitAtlas.Impl.PhaseOne.Pair.Support.Model.Result

/-!
# The supported cone of the two-chart arrow

Pardon, arXiv:1309.2370, §2.3.4–5 (pp. 22–24), (2.3.12)–(2.3.16).  This module uses

* `pairModel`, `pairModelIso`, `pairModelRestriction_surjective`, `pairModel_kernel` (P10): the
  compact-support K-presheaf model `F•(K)` of the cone, its identification with the global cone, the
  surjectivity of all restrictions from the global cone, and the kernel characterization;

into `pairModel_supportedCone : SupportedCone A (pairModel A h) (pairModelIso A h)`
(the conjunction with `PairPushFormula` is formed in `Support.Result`).
The restriction `(pairModelIso).hom ≫ res X K` is surjective as the composite of an isomorphism
(a bijection in every degree) and the surjection `pairModelRestriction_surjective`; its kernel in
degree `q` consists exactly of the elements with vanishing `cutSource` component in degree `q + 1`
and `cutTarget` component in degree `q`, which is `pairModel_kernel` — in the paper (§2.3.5), `F•(K)`
is obtained by replacing `U_α, U_β, U_{αβ}` by their intersections with `K`, so the restriction is
the cut and its kernel is the part with no support over `K`.
-/

open CategoryTheory CategoryTheory.Limits
noncomputable section
namespace ImplicitAtlas.PhaseOne

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] {d : ℤ} (A : Atlas X Bool d)

/-- The restriction from the global cone to `F•(K)` is surjective in every degree. -/
theorem pairModel_comp_surjective (h : Proto A) (K : KSet X) (q : ℤ) :
    Function.Surjective
      (((pairModelIso A h).hom ≫
        (pairModel A h).res ⟨Set.univ, isCompact_univ⟩ K (Set.subset_univ _)).f q) := by
  have hres := pairModelRestriction_surjective A h K q
  have hiso : Function.Surjective ((pairModelIso A h).hom.f q) :=
    (Iso.toLinearEquiv ((HomologicalComplex.eval _ _ q).mapIso (pairModelIso A h))).surjective
  intro y
  obtain ⟨u, hu⟩ := hres y
  obtain ⟨v, hv⟩ := hiso u
  refine ⟨v, ?_⟩
  rw [HomologicalComplex.comp_f, ModuleCat.comp_apply, hv, hu]

/-- The supported cone: `F•(K)` with its global identification satisfies (2.3.12) restricted to
the support over `K`. -/
theorem pairModel_supportedCone (h : Proto A) :
    SupportedCone A (pairModel A h) (pairModelIso A h) := by
  intro K q
  dsimp only
  exact ⟨pairModel_comp_surjective A h K q, fun z => pairModel_kernel A h K q z⟩

end ImplicitAtlas.PhaseOne
end

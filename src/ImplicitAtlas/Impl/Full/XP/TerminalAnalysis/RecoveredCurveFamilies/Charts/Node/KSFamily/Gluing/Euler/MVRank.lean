import Mathlib
import ImplicitAtlas.Impl.Homology.MayerVietoris.Basic

/-!
# Rank identity and finiteness from the Mayer–Vietoris sequence

The long exact sequence of an open cover `X = U ∪ V` (Hatcher §2.2) gives propagation of finite
dimensionality from `U ∩ V`, `X` to `U`, and, when `H₂(V) = 0`, an alternating sum identity
for the ranks in degrees `≤ 2`.
-/

open scoped Manifold ContDiff Topology

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily.Gluing.Euler.MVRank

open VFC

/-- Pushforward in homology as a linear map. -/
def pushL (n : ℕ) {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)) :
    HQ n X →ₗ[ℚ] HQ n Y :=
  ((rationalH n).map (X := TopCat.of X) (Y := TopCat.of Y) f).hom

theorem pushL_apply (n : ℕ) {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y))
    (a : HQ n X) : pushL n f a = push n f a := rfl

section Cover

variable {X : Type} [TopologicalSpace X] (U V : Set X)

/-- The inclusion of `U` in `X`. -/
def incl (W : Set X) : C(W, X) := ⟨Subtype.val, continuous_subtype_val⟩

/-- The first Mayer–Vietoris map `H(U ∩ V) → H(U) × H(V)`. -/
def α (n : ℕ) : HQ n ↥(U ∩ V) →ₗ[ℚ] HQ n U × HQ n V :=
  (pushL n ⟨Set.inclusion Set.inter_subset_left,
      continuous_inclusion Set.inter_subset_left⟩).prod
    (pushL n ⟨Set.inclusion Set.inter_subset_right,
      continuous_inclusion Set.inter_subset_right⟩)

/-- The second Mayer–Vietoris map `H(U) × H(V) → H(X)`. -/
def β (n : ℕ) : HQ n U × HQ n V →ₗ[ℚ] HQ n X :=
  (pushL n (incl U)).comp (LinearMap.fst ℚ _ _) -
    (pushL n (incl V)).comp (LinearMap.snd ℚ _ _)

/-- The long exact sequence, packaged with linear maps. -/
theorem mv (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ) :
    ∃ δ : ∀ n : ℕ, HQ (n+1) X →ₗ[ℚ] HQ n ↥(U ∩ V),
      (∀ n, LinearMap.range (α U V n) = LinearMap.ker (β U V n)) ∧
      (∀ n, LinearMap.range (β U V (n+1)) = LinearMap.ker (δ n)) ∧
      (∀ n, LinearMap.range (δ n) = LinearMap.ker (α U V n)) ∧
      Function.Surjective (β U V 0) := by
  obtain ⟨δ, h1, h2, h3, h4⟩ :=
    ImplicitAtlas.Impl.Homology.MayerVietoris.mayerVietoris.1 X U V hU hV hUV
  refine ⟨δ, fun n => ?_, fun n => ?_, fun n => ?_, h4⟩
  · ext y
    exact ((h1 n) y).symm
  · ext y
    exact ((h2 n) y).symm
  · ext y
    exact ((h3 n) y).symm

end Cover

theorem finiteDimensional_of_cover :
    ∀ (X : Type) [TopologicalSpace X] (U V : Set X), IsOpen U → IsOpen V → U ∪ V = Set.univ →
    ∀ (n : ℕ), FiniteDimensional ℚ (VFC.HQ n ↥(U ∩ V)) → FiniteDimensional ℚ (VFC.HQ n X) →
      FiniteDimensional ℚ (VFC.HQ n V) → FiniteDimensional ℚ (VFC.HQ n U) := by
  intro X _ U V hU hV hUV n hI hX _
  obtain ⟨δ, h1, -, -, -⟩ := mv U V hU hV hUV
  have hker : Module.Finite ℚ (LinearMap.ker (β U V n)) := by
    rw [← h1 n]
    exact Module.Finite.range (α U V n)
  have hfg : (⊤ : Submodule ℚ (HQ n U × HQ n V)).FG := by
    apply Submodule.fg_of_fg_map_of_fg_inf_ker (β U V n)
    · exact IsNoetherian.noetherian _
    · rw [top_inf_eq]
      exact Module.Finite.iff_fg.1 hker
  have hprod : Module.Finite ℚ (HQ n U × HQ n V) := ⟨hfg⟩
  exact Module.Finite.of_surjective (LinearMap.fst ℚ (HQ n U) (HQ n V)) Prod.fst_surjective

theorem mv_finrank :
    ∀ (X : Type) [TopologicalSpace X] (U V : Set X), IsOpen U → IsOpen V → U ∪ V = Set.univ →
    Subsingleton (VFC.HQ 2 V) →
    (∀ n : ℕ, n ≤ 2 → FiniteDimensional ℚ (VFC.HQ n ↥(U ∩ V)) ∧
      FiniteDimensional ℚ (VFC.HQ n U) ∧ FiniteDimensional ℚ (VFC.HQ n V)) →
    (∀ n : ℕ, n ≤ 2 → FiniteDimensional ℚ (VFC.HQ n X)) →
    Module.finrank ℚ (VFC.HQ 1 X) + Module.finrank ℚ (VFC.HQ 1 ↥(U ∩ V)) +
      (Module.finrank ℚ (VFC.HQ 0 U) + Module.finrank ℚ (VFC.HQ 0 V)) +
      Module.finrank ℚ (Submodule.span ℚ (Set.range (VFC.push 2
        (⟨Subtype.val, continuous_subtype_val⟩ : ContinuousMap ↥U X)))) =
    Module.finrank ℚ (VFC.HQ 1 U) + Module.finrank ℚ (VFC.HQ 1 V) +
      Module.finrank ℚ (VFC.HQ 0 ↥(U ∩ V)) + Module.finrank ℚ (VFC.HQ 0 X) +
      Module.finrank ℚ (VFC.HQ 2 X) := by
  intro X _ U V hU hV hUV hV2 hsmall hX
  obtain ⟨δ, h1, h2, h3, h4⟩ := mv U V hU hV hUV
  have hI0 := (hsmall 0 (by norm_num)).1
  have hU0 := (hsmall 0 (by norm_num)).2.1
  have hV0 := (hsmall 0 (by norm_num)).2.2
  have hI1 := (hsmall 1 (by norm_num)).1
  have hU1 := (hsmall 1 (by norm_num)).2.1
  have hV1 := (hsmall 1 (by norm_num)).2.2
  have hU2 := (hsmall 2 le_rfl).2.1
  have hV2' := (hsmall 2 le_rfl).2.2
  have hX0 := hX 0 (by norm_num)
  have hX1 := hX 1 (by norm_num)
  have hX2 := hX 2 le_rfl
  have hspan : Submodule.span ℚ (Set.range (VFC.push 2
      (⟨Subtype.val, continuous_subtype_val⟩ : ContinuousMap ↥U X))) =
      LinearMap.range (β U V 2) := by
    have hr : LinearMap.range (β U V 2) = LinearMap.range (pushL 2 (incl U)) := by
      ext y
      constructor
      · rintro ⟨⟨a, c⟩, rfl⟩
        refine ⟨a, ?_⟩
        have hc : c = 0 := Subsingleton.elim _ _
        show pushL 2 (incl U) a = pushL 2 (incl U) a - pushL 2 (incl V) c
        rw [hc, map_zero, sub_zero]
      · rintro ⟨a, rfl⟩
        refine ⟨(a, 0), ?_⟩
        show pushL 2 (incl U) a - pushL 2 (incl V) 0 = pushL 2 (incl U) a
        rw [map_zero, sub_zero]
    rw [hr]
    exact Submodule.span_eq (LinearMap.range (pushL 2 (incl U)))
  rw [hspan]
  have r1 : Module.finrank ℚ (LinearMap.range (δ 1)) + Module.finrank ℚ (LinearMap.ker (δ 1)) =
      Module.finrank ℚ (HQ 2 X) := LinearMap.finrank_range_add_finrank_ker (δ 1)
  have r2 := LinearMap.finrank_range_add_finrank_ker (α U V 1)
  have r3 := LinearMap.finrank_range_add_finrank_ker (β U V 1)
  have r4 : Module.finrank ℚ (LinearMap.range (δ 0)) + Module.finrank ℚ (LinearMap.ker (δ 0)) =
      Module.finrank ℚ (HQ 1 X) := LinearMap.finrank_range_add_finrank_ker (δ 0)
  have r5 := LinearMap.finrank_range_add_finrank_ker (α U V 0)
  have r6 := LinearMap.finrank_range_add_finrank_ker (β U V 0)
  have e0 : Module.finrank ℚ (LinearMap.range (β U V 2)) =
      Module.finrank ℚ (LinearMap.ker (δ 1)) := by rw [h2 1]
  have e1 : Module.finrank ℚ (LinearMap.range (δ 1)) =
      Module.finrank ℚ (LinearMap.ker (α U V 1)) := by rw [h3 1]
  have e2 : Module.finrank ℚ (LinearMap.range (α U V 1)) =
      Module.finrank ℚ (LinearMap.ker (β U V 1)) := by rw [h1 1]
  have e3 : Module.finrank ℚ (LinearMap.range (β U V 1)) =
      Module.finrank ℚ (LinearMap.ker (δ 0)) := by rw [h2 0]
  have e4 : Module.finrank ℚ (LinearMap.range (δ 0)) =
      Module.finrank ℚ (LinearMap.ker (α U V 0)) := by rw [h3 0]
  have e5 : Module.finrank ℚ (LinearMap.range (α U V 0)) =
      Module.finrank ℚ (LinearMap.ker (β U V 0)) := by rw [h1 0]
  have e6 : Module.finrank ℚ (LinearMap.range (β U V 0)) = Module.finrank ℚ (HQ 0 X) := by
    rw [LinearMap.range_eq_top.2 h4, finrank_top]
  rw [Module.finrank_prod] at r3 r6
  omega

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily.Gluing.Euler.MVRank

end

import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Reg.Restrict
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Reg.Moving
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Reg.AutKernel

/-!
# Slice Regularity (`XT3_GW_REG_SLICE_REG`)

Proves `ImplicitAtlas.Full.GW.SliceComparisonStages.SliceRegular`: on any assembled B.1 slice
`S : Slice a.val` at a point `a.classOf ∈ zeroLocus data β A B` whose image under `forget` lies in
`locus J β (FinFam data A)`, `S.RegularWith (supported data A B)` holds.
-/

noncomputable section

open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.GW.AtlasRegularityStages ImplicitAtlas.Full.GW.SliceComparisonStages

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Reg.Basic

theorem proved : SliceRegular := by
  classical
  intro E X _ _ _ _ M atlas J β D g n _ _ Idx _ data hChart A B h hs a hx hregA S _
  obtain ⟨k₀, hk₀⟩ := (hChart B).1 a 2 (by norm_num) 1
  obtain ⟨Mo, b, _, _, _⟩ := hk₀ k₀ le_rfl
  refine ⟨k₀, 2, Mo, b, slice_moving S b, ?_⟩
  rintro ⟨y, q⟩
  obtain ⟨eCoeff, heCoeff⟩ := (supported data A B).mkQ_surjective q
  let e₀ : Mo.E := Mo.coeff.symm eCoeff
  have he₀ : (supported data A B).mkQ (Mo.coeff e₀) = q := by
    simp [e₀, heCoeff]
  obtain ⟨w₁, hw₁_fderiv, hw₁_supp⟩ :=
    restrict_surjective hChart h hs a hx hregA b (y - fderiv ℝ b.F b.center (0, e₀))
  let w₂ : Mo.U × Mo.E := (w₁.1, w₁.2 + e₀)
  have hw₂_fderiv : fderiv ℝ b.F b.center w₂ = y := by
    have hsplit : w₂ = w₁ + (0, e₀) := Prod.ext (by simp [w₂]) rfl
    rw [hsplit, map_add, hw₁_fderiv, sub_add_cancel]
  have hw₂_q : (supported data A B).mkQ (Mo.coeff w₂.2) = q := by
    have h0 : (supported data A B).mkQ (Mo.coeff w₁.2) = 0 :=
      (Submodule.Quotient.mk_eq_zero _).mpr hw₁_supp
    rw [show w₂.2 = w₁.2 + e₀ from rfl, map_add, map_add, h0, zero_add, he₀]
  choose u hu_ker hu_zero hu_tan using fun j : Fin S.stab.ℓ =>
    aut_kernel_surjective S.stab b j (Mo.ξ w₂.1 (S.stab.y j))
  let u_sum : Mo.U := ∑ j : Fin S.stab.ℓ, u j
  have hker_sum : fderiv ℝ b.F b.center (u_sum, 0) = 0 := by
    have hprod : (u_sum, (0 : Mo.E)) = ∑ j : Fin S.stab.ℓ, (u j, (0 : Mo.E)) :=
      Prod.ext (by rw [Prod.fst_sum]) (by rw [Prod.snd_sum]; simp)
    rw [hprod, map_sum]
    exact Finset.sum_eq_zero fun j _ => hu_ker j
  have htan : ∀ i : Fin S.stab.ℓ,
      Mo.ξ (w₂.1 - u_sum) (S.stab.y i) ∈ S.stab.D.tangent (a.val.u (S.stab.y i)) := by
    intro i
    have hξ_sum : Mo.ξ u_sum (S.stab.y i) = Mo.ξ (u i) (S.stab.y i) := by
      simp only [u_sum, map_sum, Finset.sum_apply]
      rw [Finset.sum_eq_single i]
      · intro j _ hji; exact hu_zero j i hji.symm
      · intro hi; exact absurd (Finset.mem_univ i) hi
    rw [map_sub, Pi.sub_apply, hξ_sum]
    exact hu_tan i
  refine ⟨⟨(w₂.1 - u_sum, w₂.2), htan⟩, Prod.ext ?_ hw₂_q⟩
  dsimp only
  have hsub : (w₂.1 - u_sum, w₂.2) = w₂ - (u_sum, (0 : Mo.E)) := Prod.ext rfl (by simp)
  rw [hsub, map_sub, hw₂_fderiv, hker_sum, sub_zero]

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Reg.Basic

import ImplicitAtlas.Specs.Full.GW.SmoothOrientBanachCoreStages
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.Inclusion.Basic
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.DerivCompat.Basic
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Stab.StableRange
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientChart.Banach.Sol.Core.Nhds.KerBound

/-!
# Exact-Sequence Dimension Bound and Sobolev Order Transfer
-/

noncomputable section

open scoped ContDiff Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW.SmoothOrient
open ImplicitAtlas.Full.GW.SmoothOrient.BanachCoreStages
open ImplicitAtlas.Full.GW.AtlasRegularityStages
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientChart.Banach.Sol.Core.Nhds.KerBound

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientChart.Banach.Sol.Core.Nhds.LinearDim

section ExactSeq

private theorem finrank_ker_prod_le
    {B U E Y Z : Type*}
    [AddCommGroup B] [Module ℝ B] [FiniteDimensional ℝ B]
    [AddCommGroup U] [Module ℝ U]
    [AddCommGroup E] [Module ℝ E]
    [AddCommGroup Y] [Module ℝ Y]
    [AddCommGroup Z] [Module ℝ Z] [FiniteDimensional ℝ Z]
    (L : B × U × E →ₗ[ℝ] Y × Z)
    (D_ch : U × E →ₗ[ℝ] Y)
    (hvert_surj : Function.Surjective (fun v : U × E => L (0, v)))
    (hpde : ∀ u e, (L (0, u, e)).1 = D_ch (u, e))
    (hfin : FiniteDimensional ℝ (LinearMap.ker L)) :
    FiniteDimensional ℝ (LinearMap.ker D_ch) ∧
      Module.finrank ℝ B + Module.finrank ℝ (LinearMap.ker D_ch) ≤
        Module.finrank ℝ (LinearMap.ker L) + Module.finrank ℝ Z := by
  classical
  haveI : FiniteDimensional ℝ (LinearMap.ker L) := hfin
  let L_v : U × E →ₗ[ℝ] Y × Z :=
    { toFun := fun v => L (0, v)
      map_add' := fun v₁ v₂ => by
        dsimp only
        have h : ((0 : B), v₁ + v₂) = ((0 : B), v₁) + (0, v₂) := by ext <;> simp
        rw [h, map_add]
      map_smul' := fun r v => by
        dsimp only
        have h : ((0 : B), r • v) = r • ((0 : B), v) := by ext <;> simp
        rw [h, map_smul]; rfl }
  let π : LinearMap.ker L →ₗ[ℝ] B :=
    { toFun := fun w => w.1.1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hπ_surj : Function.Surjective π := by
    intro b
    obtain ⟨v, hv⟩ := hvert_surj (-L (b, 0, 0))
    have hker : L (b, v) = 0 := by
      have hsplit : (b, v) = (b, (0 : U), (0 : E)) + (0, v) := by ext <;> simp
      rw [hsplit, map_add]
      dsimp only at hv
      rw [hv, add_neg_cancel]
    exact ⟨⟨(b, v), hker⟩, rfl⟩
  let e_kerπ : LinearMap.ker π ≃ₗ[ℝ] LinearMap.ker L_v :=
    { toFun := fun w => ⟨w.1.1.2, by
        change L (0, w.1.1.2) = 0
        have hb : w.1.1.1 = 0 := w.2
        have hmem : L w.1.1 = 0 := w.1.2
        have heq : ((0 : B), w.1.1.2) = w.1.1 := Prod.ext hb.symm rfl
        rw [heq]; exact hmem⟩
      invFun := fun v => ⟨⟨(0, v.1), v.2⟩, rfl⟩
      left_inv := fun w => by
        apply Subtype.ext
        apply Subtype.ext
        apply Prod.ext
        · exact w.2.symm
        · rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  haveI : FiniteDimensional ℝ (LinearMap.ker π) :=
    Module.Finite.of_injective (LinearMap.ker π).subtype Subtype.val_injective
  haveI : FiniteDimensional ℝ (LinearMap.ker L_v) := Module.Finite.equiv e_kerπ
  have hdim_L : Module.finrank ℝ B + Module.finrank ℝ (LinearMap.ker L_v) =
      Module.finrank ℝ (LinearMap.ker L) := by
    have h1 := LinearMap.finrank_range_add_finrank_ker π
    rw [LinearMap.range_eq_top.mpr hπ_surj, finrank_top, e_kerπ.finrank_eq] at h1
    exact h1
  let φ : LinearMap.ker D_ch →ₗ[ℝ] Z :=
    { toFun := fun v => (L_v v.1).2
      map_add' := fun v₁ v₂ => by
        change (L_v (v₁.1 + v₂.1)).2 = (L_v v₁.1).2 + (L_v v₂.1).2
        rw [map_add]; rfl
      map_smul' := fun r v => by
        change (L_v (r • v.1)).2 = r • (L_v v.1).2
        rw [map_smul]; rfl }
  let e_kerφ : LinearMap.ker φ ≃ₗ[ℝ] LinearMap.ker L_v :=
    { toFun := fun v => ⟨v.1.1, by
        apply Prod.ext
        · change (L (0, v.1.1.1, v.1.1.2)).1 = 0
          rw [hpde v.1.1.1 v.1.1.2]
          exact v.1.2
        · exact v.2⟩
      invFun := fun v => ⟨⟨v.1, by
        change D_ch (v.1.1, v.1.2) = 0
        rw [← hpde v.1.1 v.1.2]
        exact congrArg Prod.fst v.2⟩, congrArg Prod.snd v.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  haveI : FiniteDimensional ℝ (LinearMap.ker φ) := Module.Finite.equiv e_kerφ.symm
  obtain ⟨K, hK⟩ := Submodule.exists_isCompl (LinearMap.ker φ)
  have hK_inj : Function.Injective (φ.comp K.subtype) := by
    intro v₁ v₂ hEq
    have hv1 : ((v₁ : LinearMap.ker D_ch) - v₂) ∈ LinearMap.ker φ := by
      change φ ((v₁ : LinearMap.ker D_ch) - v₂) = 0
      rw [map_sub, sub_eq_zero]
      exact hEq
    have hv2 : ((v₁ : LinearMap.ker D_ch) - v₂) ∈ K := K.sub_mem v₁.2 v₂.2
    have hmem : ((v₁ : LinearMap.ker D_ch) - v₂) ∈ LinearMap.ker φ ⊓ K := ⟨hv1, hv2⟩
    rw [hK.inf_eq_bot] at hmem
    exact Subtype.ext (sub_eq_zero.mp hmem)
  haveI : FiniteDimensional ℝ K := Module.Finite.of_injective (φ.comp K.subtype) hK_inj
  haveI hfin_Dch : FiniteDimensional ℝ (LinearMap.ker D_ch) :=
    Module.Finite.equiv (Submodule.prodEquivOfIsCompl (LinearMap.ker φ) K hK)
  have hdim_Dch : Module.finrank ℝ (LinearMap.range φ) + Module.finrank ℝ (LinearMap.ker φ) =
      Module.finrank ℝ (LinearMap.ker D_ch) :=
    LinearMap.finrank_range_add_finrank_ker φ
  have hrange_le : Module.finrank ℝ (LinearMap.range φ) ≤ Module.finrank ℝ Z :=
    Submodule.finrank_le (LinearMap.range φ)
  refine ⟨hfin_Dch, ?_⟩
  rw [e_kerφ.finrank_eq] at hdim_Dch
  omega

variable {g n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace V X] {W : ClosedSymplectic V X}
  {atlas : ThickeningAtlas} {J : TameJ W} {β : H₂ X}
  {ι : Type} [Fintype ι] {α : ι → ThickeningDatum g n atlas J}

/-- Exact-sequence dimension inequality between `ker (fderiv ℝ op.F 0)` and
`ker (fderiv ℝ setup.ch.F setup.ch.center)`. -/
theorem finrank_ker_vert_le [τR : TopologicalSpace ↥(locus J β α)]
    {x : ↥(locus J β α)} {setup : SmoothSliceSetup x} {triv : SmoothFibreTriv setup}
    (op : SmoothBanachOperator setup triv)
    (hfin : FiniteDimensional ℝ (LinearMap.ker (fderiv ℝ op.F 0))) :
    FiniteDimensional ℝ (LinearMap.ker (fderiv ℝ setup.ch.F setup.ch.center)) ∧
      Module.finrank ℝ (BaseModel g (n + setup.S.stab.ℓ)) +
        Module.finrank ℝ (LinearMap.ker (fderiv ℝ setup.ch.F setup.ch.center)) ≤
        Module.finrank ℝ (LinearMap.ker (fderiv ℝ op.F 0)) + 2 * setup.S.stab.ℓ := by
  have h := finrank_ker_prod_le
    (fderiv ℝ op.F 0).toLinearMap
    (fderiv ℝ setup.ch.F setup.ch.center).toLinearMap
    (surj_fderiv_vert op)
    (fun u e => op.F_vert_pde u e)
    hfin
  have hZ : Module.finrank ℝ (Fin setup.S.stab.ℓ → Fin 2 → ℝ) = 2 * setup.S.stab.ℓ := by
    rw [Module.finrank_pi_fintype]
    simp [Module.finrank_fin_fun, mul_comm]
  rw [hZ] at h
  exact h

/-- Real dimension of `BaseModel g m` as an integer when `stableRange g m` holds. -/
theorem finrank_baseModel_int {g m : ℕ} (h : stableRange g m) :
    (Module.finrank ℝ (BaseModel g m) : ℤ) = 6 * (g : ℤ) - 6 + 2 * (m : ℤ) := by
  have h3 : 3 ≤ 3 * g + m := by
    unfold stableRange at h
    omega
  have hbm : Module.finrank ℝ (BaseModel g m) = 2 * (3 * g + m - 3) := by
    change Module.finrank ℝ (Fin (3 * g + m - 3) → ℂ) = 2 * (3 * g + m - 3)
    rw [Module.finrank_pi_fintype]
    simp [Complex.finrank_real_complex, mul_comm]
  rw [hbm]
  omega

end ExactSeq

section DownTransfer

private theorem finrank_ker_le_of_linear_inj
    {U₀ E₀ Y₀ U E Y : Type*}
    [AddCommGroup U₀] [Module ℝ U₀] [AddCommGroup E₀] [Module ℝ E₀]
    [AddCommGroup Y₀] [Module ℝ Y₀] [AddCommGroup U] [Module ℝ U]
    [AddCommGroup E] [Module ℝ E] [AddCommGroup Y] [Module ℝ Y]
    (Df₀ : U₀ × E₀ →ₗ[ℝ] Y₀) (Df : U × E →ₗ[ℝ] Y)
    (uOf : U₀ →ₗ[ℝ] U) (hu_inj : Function.Injective uOf)
    (eOf : E₀ →ₗ[ℝ] E) (he_inj : Function.Injective eOf)
    (hker : ∀ u e, Df₀ (u, e) = 0 → Df (uOf u, eOf e) = 0)
    (hfin : FiniteDimensional ℝ (LinearMap.ker Df)) :
    Module.finrank ℝ (LinearMap.ker Df₀) ≤ Module.finrank ℝ (LinearMap.ker Df) := by
  haveI : FiniteDimensional ℝ (LinearMap.ker Df) := hfin
  let ι : LinearMap.ker Df₀ →ₗ[ℝ] LinearMap.ker Df :=
    { toFun := fun w => ⟨(uOf w.1.1, eOf w.1.2), hker w.1.1 w.1.2 w.2⟩
      map_add' := fun w₁ w₂ => by
        apply Subtype.ext; apply Prod.ext
        · exact map_add uOf w₁.1.1 w₂.1.1
        · exact map_add eOf w₁.1.2 w₂.1.2
      map_smul' := fun r w => by
        apply Subtype.ext; apply Prod.ext
        · exact map_smul uOf r w.1.1
        · exact map_smul eOf r w.1.2 }
  have hι_inj : Function.Injective ι := by
    intro w₁ w₂ hEq
    apply Subtype.ext; apply Prod.ext
    · exact hu_inj (congrArg (fun z => z.1.1) hEq)
    · exact he_inj (congrArg (fun z => z.1.2) hEq)
  exact LinearMap.finrank_le_finrank_of_injective hι_inj

private theorem xi_injective {g n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {X : Type} [TopologicalSpace X] [ChartedSpace V X] {W : ClosedSymplectic V X}
    {atlas : ThickeningAtlas} {J : TameJ W} {β : H₂ X}
    {ι : Type} [Fintype ι] {α : ι → ThickeningDatum g n atlas J}
    {a : ThickenedMap J β α} {k : ℕ} {p : ℝ} (M : Model a k p) :
    Function.Injective M.ξ := by
  intro u u' he
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  rw [M.snorm, map_sub, he, sub_self]
  simpa only [map_zero, norm_zero] using (M.snorm 0).symm

private theorem eta_injective {g n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {X : Type} [TopologicalSpace X] [ChartedSpace V X] {W : ClosedSymplectic V X}
    {atlas : ThickeningAtlas} {J : TameJ W} {β : H₂ X}
    {ι : Type} [Fintype ι] {α : ι → ThickeningDatum g n atlas J}
    {a : ThickenedMap J β α} {k : ℕ} {p : ℝ} (M : Model a k p) :
    Function.Injective M.η := by
  intro y y' he
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  rw [M.tnorm, map_sub, he, sub_self]
  simpa only [map_zero, norm_zero] using (M.tnorm 0).symm

/-- Injectivity of kernel transfer from `(k₀, 2)` down to `(k, p)` under `max (k + 2) 6 ≤ k₀`. -/
theorem ker_down_finrank_le
    {V X : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [TopologicalSpace X] [ChartedSpace V X]
    {W : ClosedSymplectic V X} {atlas : ThickeningAtlas} {J : TameJ W}
    {β : H₂ X} {D : GraphMetrics X} {g n : ℕ}
    (hD : D.DMCompatible) (hhol : atlas.Holomorphic)
    {Idx : Type} [DecidableEq Idx] (data : Idx → ThickeningDatum g n atlas J)
    (hCons : Construction data β)
    (A : Finset Idx) (a : StableThickened J β (FinFam data A))
    {k : ℕ} {p : ℝ} {k₀ : ℕ} (hk : max (k + 2) 6 ≤ k₀)
    (M : Model a.val k p) (M₀ : Model a.val k₀ 2)
    (f : Chart M) (f₀ : Chart M₀)
    (hfin : FiniteDimensional ℝ (LinearMap.ker (fderiv ℝ f.F f.center))) :
    Module.finrank ℝ (LinearMap.ker (fderiv ℝ f₀.F f₀.center)) ≤
      Module.finrank ℝ (LinearMap.ker (fderiv ℝ f.F f.center)) := by
  classical
  have hIncl := ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.Inclusion.Basic.proved
    W atlas J β D g n hD hhol Idx data A a k p k₀ hk M M₀
  have hDeriv := ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.DerivCompat.Basic.proved
    W atlas J β D g n hD hhol Idx data hCons A a k p k₀ hk M M₀ f f₀
  let uOfFun : M₀.U → M.U := fun v => (hIncl.1 v).choose
  have huOf : ∀ v, M.ξ (uOfFun v) = M₀.ξ v := fun v => (hIncl.1 v).choose_spec
  let uOf : M₀.U →ₗ[ℝ] M.U :=
    { toFun := uOfFun
      map_add' := fun v₁ v₂ => by
        apply xi_injective M
        rw [map_add, huOf, huOf, huOf, map_add]
      map_smul' := fun r v => by
        dsimp only
        apply xi_injective M
        rw [map_smul, huOf, huOf, map_smul]; rfl }
  have hu_inj : Function.Injective uOf := by
    intro v₁ v₂ hEq
    apply xi_injective M₀
    rw [← huOf, ← huOf]
    exact congrArg M.ξ hEq
  let eOf : M₀.E →ₗ[ℝ] M.E := M.coeff.symm.toLinearMap.comp M₀.coeff.toLinearMap
  have he_inj : Function.Injective eOf :=
    M.coeff.symm.injective.comp M₀.coeff.injective
  exact finrank_ker_le_of_linear_inj
    (fderiv ℝ f₀.F f₀.center).toLinearMap
    (fderiv ℝ f.F f.center).toLinearMap
    uOf hu_inj eOf he_inj
    (fun u e hw => by
      apply eta_injective M
      change M.η (fderiv ℝ f.F f.center (uOf u, eOf e)) = M.η 0
      rw [hDeriv (uOf u) (eOf e) u e (huOf u) (M.coeff.apply_symm_apply _)]
      have hw' : fderiv ℝ f₀.F f₀.center (u, e) = 0 := hw
      rw [hw', map_zero, map_zero])
    hfin

end DownTransfer

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientChart.Banach.Sol.Core.Nhds.LinearDim
end

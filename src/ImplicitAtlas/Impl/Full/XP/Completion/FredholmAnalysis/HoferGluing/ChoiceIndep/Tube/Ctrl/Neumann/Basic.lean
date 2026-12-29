import ImplicitAtlas.Specs.Full.EL.FloerGluingTubeIndepCtrlSplit
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferAlgebra.Basic

/-!
# Neumann-series right inverse and positive-determinant kernel transition assembly
(`XT3_FA2_HOFER_GLUE_INDEP_TUBE_CTRL_NEUMANN`)

Proves `ImplicitAtlas.Full.EL.FloerTubeContractiveAssembly` (Pardon arXiv:1309.2370v6 §C.13.5;
Floer–Hofer [FH93, Prop. 9 & Thm. 10]):

Given a tube deformation family `F : FloerTubeDeformFamily m₁ m₂ A₁ A₂ L`, matching endpoint
stabilizations `(S₁, κ₁)` and `(S₂, κ₂)`, the exterior stabilization match `L3_match`, and the
analytic control data `B : FloerTubeAnalyticBound F S₁ S₂ κ₁ κ₂`:

1. **Neumann series (`R₁`)**: Set `E₁ = (P₁ - P₀) ∘ snd ∘ R₀ : Y →L[ℝ] Y`. Since `‖E₁‖ ≤ 1/4 < 1`
   and `Y` is complete, `u = Units.oneSub (-E₁)` inverts `1 + E₁`, and `R₁ = R₀ ∘ u⁻¹`
   is a continuous right inverse of `stabilizedValue P₁ L₃₀` satisfying
   `R₁ (stabilizedValue P₁ L₃₀ (R₀ y)) = R₀ y`.
2. **Endpoint kernel transition (`transition`)**: The projection `v₁ ↦ v₁ - R₁ (stabilizedValue P₁ L₃₀ v₁)`
   maps into `stabilizedKernel P₁ L₃₀`, which identifies with `stabilizedKernel d₂.glued.op S₂.L₃`
   via `L3_match` and `entry'.symm`, yielding a linear endomorphism `T` of
   `K₁ := stabilizedKernel m₁.op S₁.L₁ × stabilizedKernel m₂.op S₁.L₂`.
3. **Bijectivity and positive determinant**: Pulling back the positive-definite quadratic form
   `Q(a, w) = S₂.innerF a a + d₂.inner w w` via `κ₂ ∘ castK`, `B.endpoint_l2_close` gives
   `Q(T x - x) < Q(x)` for every `x ≠ 0`. Hence the affine path `γ(s) = (1 - s) • id + s • T`
   is injective (hence bijective on finite-dimensional `K₁`) for all `s ∈ [0, 1]`, giving
   `transition` as a linear equivalence and `0 < LinearMap.det transition.toLinearMap` by
   `HoferAlgebra.det_pos_of_path`.
-/

noncomputable section

set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 80000

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.Tube.Ctrl.Neumann

open ImplicitAtlas.Full.EL
open ImplicitAtlas.Full.EL.FamilyDet
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferAlgebra

/-! ### 1. Index-cast and finite-dimensional helpers -/

section Helpers

private def castAux {n n' : ℕ} (hn : n = n') : Aux n ≃ₗ[ℝ] Aux n' := by
  subst hn
  exact LinearEquiv.refl ℝ (Aux n)

private theorem heq_castAux {n n' : ℕ} (hn : n = n') (a : Aux n) :
    HEq a (castAux hn a) := by
  subst hn
  rfl

private theorem heq_prod_castAux {n n' : ℕ} {W : Type} (hn : n = n') (a : Aux n) (w : W) :
    HEq (a, w) (castAux hn a, w) := by
  subst hn
  rfl

private theorem castAux_apply_eq {Y : Type} [AddCommGroup Y] [Module ℝ Y]
    {n n' : ℕ} (hn : n = n') {L : Aux n →ₗ[ℝ] Y} {L' : Aux n' →ₗ[ℝ] Y}
    (hL : HEq L L') (a : Aux n) : L' (castAux hn a) = L a := by
  subst hn
  cases hL
  rfl

private def castStabKernel {W Y : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (D : W →L[ℝ] Y) {n n' : ℕ} (hn : n = n')
    {L : Aux n →ₗ[ℝ] Y} {L' : Aux n' →ₗ[ℝ] Y} (hL : HEq L L') :
    stabilizedKernel D L ≃ₗ[ℝ] stabilizedKernel D L' := by
  subst hn
  cases hL
  exact LinearEquiv.refl ℝ (stabilizedKernel D L)

private def prodLinearEquiv {A₁ A₂ B₁ B₂ : Type}
    [AddCommGroup A₁] [Module ℝ A₁] [AddCommGroup A₂] [Module ℝ A₂]
    [AddCommGroup B₁] [Module ℝ B₁] [AddCommGroup B₂] [Module ℝ B₂]
    (e₁ : A₁ ≃ₗ[ℝ] B₁) (e₂ : A₂ ≃ₗ[ℝ] B₂) : (A₁ × A₂) ≃ₗ[ℝ] (B₁ × B₂) where
  toFun p := (e₁ p.1, e₂ p.2)
  invFun q := (e₁.symm q.1, e₂.symm q.2)
  left_inv p := Prod.ext (e₁.symm_apply_apply p.1) (e₂.symm_apply_apply p.2)
  right_inv q := Prod.ext (e₁.apply_symm_apply q.1) (e₂.apply_symm_apply q.2)
  map_add' p₁ p₂ := Prod.ext (map_add e₁ p₁.1 p₂.1) (map_add e₂ p₁.2 p₂.2)
  map_smul' c p := Prod.ext (map_smul e₁ c p.1) (map_smul e₂ c p.2)

private theorem heq_castK {W₁ Y₁ W₂ Y₂ : Type}
    [NormedAddCommGroup W₁] [NormedSpace ℝ W₁] [NormedAddCommGroup Y₁] [NormedSpace ℝ Y₁]
    [NormedAddCommGroup W₂] [NormedSpace ℝ W₂] [NormedAddCommGroup Y₂] [NormedSpace ℝ Y₂]
    (D₁ : W₁ →L[ℝ] Y₁) (D₂ : W₂ →L[ℝ] Y₂)
    {n₁ n₁' n₂ n₂' : ℕ} (hn₁ : n₁ = n₁') (hn₂ : n₂ = n₂')
    {L₁ : Aux n₁ →ₗ[ℝ] Y₁} {L₁' : Aux n₁' →ₗ[ℝ] Y₁} (hL₁ : HEq L₁ L₁')
    {L₂ : Aux n₂ →ₗ[ℝ] Y₂} {L₂' : Aux n₂' →ₗ[ℝ] Y₂} (hL₂ : HEq L₂ L₂')
    (x : stabilizedKernel D₁ L₁ × stabilizedKernel D₂ L₂) :
    HEq x (prodLinearEquiv (castStabKernel D₁ hn₁ hL₁) (castStabKernel D₂ hn₂ hL₂) x) := by
  subst hn₁
  subst hn₂
  cases hL₁
  cases hL₂
  rfl

private theorem det_pos_of_quad_contraction
    {K : Type} [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K]
    (T : K →ₗ[ℝ] K) (Q : K → ℝ)
    (hQ_nonneg : ∀ x, 0 ≤ Q x)
    (hQ_smul : ∀ (c : ℝ) (x : K), Q (c • x) = c * c * Q x)
    (hT_lt : ∀ x, x ≠ 0 → Q (T x - x) < Q x) :
    ∃ e : K ≃ₗ[ℝ] K, (∀ x, e x = T x) ∧ 0 < LinearMap.det e.toLinearMap := by
  have hγ_inj : ∀ (s : ℝ), 0 ≤ s → s ≤ 1 →
      Function.Injective (((1 - s) • (LinearMap.id : K →ₗ[ℝ] K) + s • T) : K →ₗ[ℝ] K) := by
    intro s hs0 hs1
    rw [injective_iff_map_eq_zero]
    intro x hx
    by_contra hne
    have h0 : (1 - s) • x + s • T x = 0 := hx
    have h1 : x - s • x + s • T x = 0 := by
      simpa [sub_smul, one_smul] using h0
    have hlin : x = (-s) • (T x - x) := by
      calc x = (x - s • x + s • T x) + (s • x - s • T x) := by abel
        _ = 0 + (s • x - s • T x) := by rw [h1]
        _ = (-s) • (T x - x) := by
          rw [zero_add, smul_sub, neg_smul, neg_smul, sub_neg_eq_add, neg_add_eq_sub]
    have hQeq : Q x = s * s * Q (T x - x) := by
      conv_lhs => rw [hlin]
      rw [hQ_smul]
      ring
    have hss : s * s ≤ 1 := by nlinarith
    have hle : s * s * Q (T x - x) ≤ Q (T x - x) := by
      nlinarith [hQ_nonneg (T x - x)]
    have hlt := hT_lt x hne
    linarith
  have hγ_bij : ∀ (s : ℝ), 0 ≤ s → s ≤ 1 →
      Function.Bijective (((1 - s) • (LinearMap.id : K →ₗ[ℝ] K) + s • T) : K →ₗ[ℝ] K) := by
    intro s hs0 hs1
    have hinj := hγ_inj s hs0 hs1
    exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  have hT_bij : Function.Bijective T := by
    have h1 := hγ_bij 1 (by norm_num) (le_refl 1)
    have heq : ((1 - (1 : ℝ)) • (LinearMap.id : K →ₗ[ℝ] K) + (1 : ℝ) • T) = T := by
      simp
    rwa [heq] at h1
  let e : K ≃ₗ[ℝ] K := LinearEquiv.ofBijective T hT_bij
  let T_clm : K →L[ℝ] K := ⟨T, T.continuous_of_finiteDimensional⟩
  let e_cle : K ≃L[ℝ] K :=
    { toLinearEquiv := e
      continuous_toFun := e.toLinearMap.continuous_of_finiteDimensional
      continuous_invFun := e.symm.toLinearMap.continuous_of_finiteDimensional }
  let γ : Interval → (K →L[ℝ] K) := fun t =>
    (1 - (t : ℝ)) • ContinuousLinearMap.id ℝ K + (t : ℝ) • T_clm
  have hγ_cont : Continuous γ := by
    refine Continuous.add ?_ ?_
    · exact (continuous_const.sub continuous_subtype_val).smul continuous_const
    · exact continuous_subtype_val.smul continuous_const
  have hdet_pos : 0 < LinearMap.det e.toLinearMap := by
    have h := det_pos_of_path (ContinuousLinearEquiv.refl ℝ K) e_cle γ hγ_cont
      (fun t => hγ_bij t.1 t.2.1 t.2.2)
      (by ext x; simp [γ])
      (by ext x; simp [γ, e_cle, e, T_clm]; rfl)
    simpa [e_cle] using h
  exact ⟨e, fun x => rfl, hdet_pos⟩

end Helpers

/-! ### 2. Main assembly theorem -/

theorem proved : FloerTubeContractiveAssembly := by
  intro T p q r k δ m₁ m₂ A₁ A₂ L F C₁ C₂ I S₁ S₂ κ₁ κ₂ hM₁ hM₂ hL3 B
  let P₀ : F.transport.W →L[ℝ] F.transport.Y := (F.transport.path 0).1
  let P₁ : F.transport.W →L[ℝ] F.transport.Y := (F.transport.path 1).1
  let L₃₀ : Aux (S₁.n₁ + S₁.n₂) →ₗ[ℝ] F.transport.Y := F.transport.exit.toLinearMap.comp S₁.L₃
  let E₁ : F.transport.Y →L[ℝ] F.transport.Y :=
    (P₁ - P₀).comp ((ContinuousLinearMap.snd ℝ (Aux (S₁.n₁ + S₁.n₂)) F.transport.W).comp B.R₀)
  have hE₁_lt : ‖-E₁‖ < 1 := by
    rw [norm_neg]
    exact lt_of_le_of_lt (B.pert_small 1) (by norm_num)
  let u : (F.transport.Y →L[ℝ] F.transport.Y)ˣ := Units.oneSub (-E₁) hE₁_lt
  have hu_val : (u : F.transport.Y →L[ℝ] F.transport.Y) = 1 + E₁ := by
    change (Units.oneSub (-E₁) hE₁_lt : F.transport.Y →L[ℝ] F.transport.Y) = 1 + E₁
    rw [Units.val_oneSub, sub_neg_eq_add]
  have hstab_R₀ : ∀ y : F.transport.Y,
      stabilizedValue P₁ L₃₀ (B.R₀ y) = (u : F.transport.Y →L[ℝ] F.transport.Y) y := by
    intro y
    rw [hu_val]
    have h0 := B.R₀_right_inv y
    change L₃₀ (B.R₀ y).1 + P₁ (B.R₀ y).2 = y + (P₁ - P₀) (B.R₀ y).2
    change L₃₀ (B.R₀ y).1 + P₀ (B.R₀ y).2 = y at h0
    calc L₃₀ (B.R₀ y).1 + P₁ (B.R₀ y).2
        = (L₃₀ (B.R₀ y).1 + P₀ (B.R₀ y).2) + (P₁ (B.R₀ y).2 - P₀ (B.R₀ y).2) := by abel
      _ = y + (P₁ - P₀) (B.R₀ y).2 := by rw [h0, ContinuousLinearMap.sub_apply]
  let uInv : F.transport.Y →L[ℝ] F.transport.Y := (u⁻¹ : (F.transport.Y →L[ℝ] F.transport.Y)ˣ)
  let R₁ : F.transport.Y →L[ℝ] Aux (S₁.n₁ + S₁.n₂) × F.transport.W := B.R₀.comp uInv
  have hu_inv_mul : ∀ y : F.transport.Y, uInv ((u : F.transport.Y →L[ℝ] F.transport.Y) y) = y := by
    intro y
    exact congrArg (fun f : F.transport.Y →L[ℝ] F.transport.Y => f y) u.inv_mul
  have hu_mul_inv : ∀ y : F.transport.Y, (u : F.transport.Y →L[ℝ] F.transport.Y) (uInv y) = y := by
    intro y
    exact congrArg (fun f : F.transport.Y →L[ℝ] F.transport.Y => f y) u.mul_inv
  have hR₁_compat : ∀ y : F.transport.Y,
      R₁ (stabilizedValue P₁ L₃₀ (B.R₀ y)) = B.R₀ y := by
    intro y
    change B.R₀ (uInv (stabilizedValue P₁ L₃₀ (B.R₀ y))) = B.R₀ y
    rw [hstab_R₀ y, hu_inv_mul y]
  have hR₁_right_inv : ∀ y : F.transport.Y,
      stabilizedValue P₁ L₃₀ (R₁ y) = y := by
    intro y
    change stabilizedValue P₁ L₃₀ (B.R₀ (uInv y)) = y
    rw [hstab_R₀ (uInv y), hu_mul_inv y]
  -- Index casts between S₁ and S₂
  have hn₁ : S₁.n₁ = S₂.n₁ := hM₁.1.trans hM₂.1.symm
  have hn₂ : S₁.n₂ = S₂.n₂ := hM₁.2.1.trans hM₂.2.1.symm
  have hn₁₂ : S₁.n₁ + S₁.n₂ = S₂.n₁ + S₂.n₂ := congrArg₂ (· + ·) hn₁ hn₂
  have hL₁ : HEq S₁.L₁ S₂.L₁ := hM₁.2.2.1.trans hM₂.2.2.1.symm
  have hL₂ : HEq S₁.L₂ S₂.L₂ := hM₁.2.2.2.1.trans hM₂.2.2.2.1.symm
  let castK : (stabilizedKernel m₁.op S₁.L₁ × stabilizedKernel m₂.op S₁.L₂) ≃ₗ[ℝ]
      (stabilizedKernel m₁.op S₂.L₁ × stabilizedKernel m₂.op S₂.L₂) :=
    prodLinearEquiv (castStabKernel m₁.op hn₁ hL₁) (castStabKernel m₂.op hn₂ hL₂)
  -- Identification of P₁ with conjugated d₂.glued.op
  have hP₁_eq : P₁ = conjugated F.d₂.glued.op F.transport.entry' F.transport.exit' :=
    congrArg Subtype.val F.transport.path.target
  -- Embedding v₁ and projected map proj₁
  let embed₁ : (stabilizedKernel m₁.op S₁.L₁ × stabilizedKernel m₂.op S₁.L₂) →ₗ[ℝ]
      Aux (S₁.n₁ + S₁.n₂) × F.transport.W :=
    { toFun := fun x₁ =>
        ((κ₁ x₁ : Aux (S₁.n₁ + S₁.n₂) × F.d₁.glued.W).1,
          F.transport.entry (κ₁ x₁ : Aux (S₁.n₁ + S₁.n₂) × F.d₁.glued.W).2)
      map_add' := fun x y => by
        ext <;> simp [map_add]
      map_smul' := fun c x => by
        ext <;> simp [map_smul] }
  let proj₁ : (stabilizedKernel m₁.op S₁.L₁ × stabilizedKernel m₂.op S₁.L₂) →ₗ[ℝ]
      Aux (S₁.n₁ + S₁.n₂) × F.transport.W :=
    embed₁ - (R₁.toLinearMap.comp (stabilizedValue P₁ L₃₀)).comp embed₁
  have hproj₁_ker : ∀ x₁, stabilizedValue P₁ L₃₀ (proj₁ x₁) = 0 := by
    intro x₁
    change stabilizedValue P₁ L₃₀ (embed₁ x₁ - R₁ (stabilizedValue P₁ L₃₀ (embed₁ x₁))) = 0
    rw [map_sub, hR₁_right_inv, sub_self]
  let toKer₂ : (stabilizedKernel m₁.op S₁.L₁ × stabilizedKernel m₂.op S₁.L₂) →ₗ[ℝ]
      stabilizedKernel F.d₂.glued.op S₂.L₃ :=
    { toFun := fun x₁ =>
        ⟨(castAux hn₁₂ (proj₁ x₁).1, F.transport.entry'.symm (proj₁ x₁).2), by
          have hk := hproj₁_ker x₁
          change L₃₀ (proj₁ x₁).1 + P₁ (proj₁ x₁).2 = 0 at hk
          rw [hP₁_eq] at hk
          have hL3_app :
              F.transport.exit' (S₂.L₃ (castAux hn₁₂ (proj₁ x₁).1)) = L₃₀ (proj₁ x₁).1 :=
            castAux_apply_eq hn₁₂ hL3 (proj₁ x₁).1
          change S₂.L₃ (castAux hn₁₂ (proj₁ x₁).1) +
            F.d₂.glued.op (F.transport.entry'.symm (proj₁ x₁).2) = 0
          apply F.transport.exit'.injective
          rw [map_add, map_zero, hL3_app]
          exact hk⟩
      map_add' := fun x y => by
        apply Subtype.ext
        ext <;> simp [map_add]
      map_smul' := fun c x => by
        apply Subtype.ext
        ext <;> simp [map_smul] }
  let Tmap : (stabilizedKernel m₁.op S₁.L₁ × stabilizedKernel m₂.op S₁.L₂) →ₗ[ℝ]
      (stabilizedKernel m₁.op S₁.L₁ × stabilizedKernel m₂.op S₁.L₂) :=
    castK.symm.toLinearMap.comp (κ₂.symm.toLinearMap.comp toKer₂)
  -- Positive-definite quadratic form on K₁ pulled back from S₂.innerF + F.d₂.inner
  let φ : (stabilizedKernel m₁.op S₁.L₁ × stabilizedKernel m₂.op S₁.L₂) →ₗ[ℝ]
      Aux (S₂.n₁ + S₂.n₂) × F.d₂.glued.W :=
    { toFun := fun x₁ => (κ₂ (castK x₁) : Aux (S₂.n₁ + S₂.n₂) × F.d₂.glued.W)
      map_add' := fun x y => by simp [map_add]
      map_smul' := fun c x => by simp [map_smul] }
  let Q : (stabilizedKernel m₁.op S₁.L₁ × stabilizedKernel m₂.op S₁.L₂) → ℝ := fun x₁ =>
    S₂.innerF (φ x₁).1 (φ x₁).1 +
      F.d₂.inner ⟨(φ x₁).2, F.l2Full₂.symm ▸ Submodule.mem_top⟩
        ⟨(φ x₁).2, F.l2Full₂.symm ▸ Submodule.mem_top⟩
  have hQ_nonneg : ∀ x₁, 0 ≤ Q x₁ := fun x₁ =>
    add_nonneg (S₂.innerF_nonneg _) (F.d₂.inner_nonneg _)
  have hQ_smul : ∀ (c : ℝ) (x₁), Q (c • x₁) = c * c * Q x₁ := by
    intro c x₁
    have h1 : (φ (c • x₁)).1 = c • (φ x₁).1 := by rw [map_smul]; rfl
    have h2 : (⟨(φ (c • x₁)).2, F.l2Full₂.symm ▸ Submodule.mem_top⟩ : F.d₂.L2Sub) =
        c • ⟨(φ x₁).2, F.l2Full₂.symm ▸ Submodule.mem_top⟩ := by
      apply Subtype.ext
      rw [map_smul]
      rfl
    dsimp only [Q]
    rw [h1, h2]
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
    ring
  have hφ_T : ∀ x₁, φ (Tmap x₁) =
      (castAux hn₁₂ (proj₁ x₁).1, F.transport.entry'.symm (proj₁ x₁).2) := by
    intro x₁
    change (κ₂ (castK (castK.symm (κ₂.symm (toKer₂ x₁)))) : Aux (S₂.n₁ + S₂.n₂) × F.d₂.glued.W) = _
    rw [castK.apply_symm_apply, κ₂.apply_symm_apply]
    rfl
  have hT_lt : ∀ x₁, x₁ ≠ 0 → Q (Tmap x₁ - x₁) < Q x₁ := by
    intro x₁ hx₁
    let y : F.transport.Y := uInv (stabilizedValue P₁ L₃₀ (embed₁ x₁))
    have hclose := B.endpoint_l2_close x₁ (castK x₁) (heq_castK m₁.op m₂.op hn₁ hn₂ hL₁ hL₂ x₁)
      hx₁ y (castAux hn₁₂ (proj₁ x₁).1)
      (hproj₁_ker x₁)
      (heq_castAux hn₁₂ (proj₁ x₁).1)
    have hdiff1 : (φ (Tmap x₁ - x₁)).1 = castAux hn₁₂ (proj₁ x₁).1 - (φ x₁).1 := by
      rw [map_sub, Prod.fst_sub, hφ_T x₁]
    have hdiff2 : (φ (Tmap x₁ - x₁)).2 = F.transport.entry'.symm (proj₁ x₁).2 - (φ x₁).2 := by
      rw [map_sub, Prod.snd_sub, hφ_T x₁]
    dsimp only [Q]
    simp only [hdiff1, hdiff2]
    exact hclose
  -- Finite-dimensionality of K₁ and positive-determinant equivalence
  letI : FiniteDimensional ℝ (stabilizedKernel m₁.op S₁.L₁) :=
    stabilized_finite m₁.op S₁.L₁ m₁.fredholm
  letI : FiniteDimensional ℝ (stabilizedKernel m₂.op S₁.L₂) :=
    stabilized_finite m₂.op S₁.L₂ m₂.fredholm
  obtain ⟨transition, htrans_eq, hdet_pos⟩ :=
    det_pos_of_quad_contraction Tmap Q hQ_nonneg hQ_smul hT_lt
  refine ⟨⟨hL3, B.R₀, B.R₀_right_inv, B.pert_small, R₁, hR₁_compat, transition, ?_, hdet_pos⟩⟩
  intro x₁ x₂ hx
  have hcast_eq : castK (transition x₁) = x₂ :=
    heq_iff_eq.mp ((heq_castK m₁.op m₂.op hn₁ hn₂ hL₁ hL₂ (transition x₁)).symm.trans hx)
  have hκ₂ : (κ₂ x₂ : Aux (S₂.n₁ + S₂.n₂) × F.d₂.glued.W) =
      (castAux hn₁₂ (proj₁ x₁).1, F.transport.entry'.symm (proj₁ x₁).2) := by
    rw [← hcast_eq, htrans_eq x₁]
    exact hφ_T x₁
  have hv₂ : ((κ₂ x₂ : Aux (S₂.n₁ + S₂.n₂) × F.d₂.glued.W).1,
      F.transport.entry' (κ₂ x₂ : Aux (S₂.n₁ + S₂.n₂) × F.d₂.glued.W).2) =
      (castAux hn₁₂ (proj₁ x₁).1, (proj₁ x₁).2) := by
    rw [hκ₂]
    exact Prod.ext rfl (F.transport.entry'.apply_symm_apply _)
  dsimp only
  rw [hv₂]
  exact heq_prod_castAux hn₁₂ (proj₁ x₁).1 (proj₁ x₁).2

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.Tube.Ctrl.Neumann

end

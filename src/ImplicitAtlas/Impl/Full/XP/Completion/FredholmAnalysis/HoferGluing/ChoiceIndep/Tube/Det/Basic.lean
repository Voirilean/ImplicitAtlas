import ImplicitAtlas.Specs.Full.EL.FloerGluingTubeIndepSplit
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Associativity.FamilyTransport.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Formula.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.PathIndependence.Basic

/-!
# Determinant-line compatibility along tube deformation (`XT3_FA2_HOFER_GLUE_INDEP_TUBE_DET`)

Proves `ImplicitAtlas.Full.EL.FloerTubeDetCompat` (Pardon arXiv:1309.2370v6 §C.13.5, pp. 197–199;
Floer–Hofer [FH93, Theorem 10]):

Given a geometric tube deformation `F : FloerTubeDeformFamily m₁ m₂ A₁ A₂ L`, endpoint
stabilizations `S₁`, `S₂` matching `(C₁, C₂, I)`, orientation isomorphisms `Φ₁`, `Φ₂` satisfying
`FloerGluingFormula`, and a continuous surjective stabilization and kernel-isomorphism family
`K : FloerTubeKernelFamily F S₁ S₂ κ₁ κ₂` along `F.transport.path`:

1. Finite-dimensional pointwise continuity upgrades `K.L3Fam` and `K.κFam` to continuous families
   of bounded linear maps.
2. Combining `stabilizationScalar_conj` at both endpoints (`t = 0` and `t = 1`) with
   `transport_along_stabilization` along `F.transport.path` shows that `Φ₁.trans (F.transport.orientation h)`
   satisfies `FloerGluingFormula F.d₂ S₂ κ₂`.
3. Uniqueness of the gluing formula (`HoferGluing.Formula.proved`) yields
   `Φ₁.trans (F.transport.orientation h) = Φ₂`.
4. Path independence of Floer orientation transport (`HoferLocal.PathIndependence.proved`,
   [FH93, Theorem 2]) upgrades this to every `t : FloerTransport F.d₁.glued F.d₂.glued`, giving
   `FloerGluingCompat h F.d₁ F.d₂ Φ₁ Φ₂`.
-/

noncomputable section

open scoped TensorProduct

set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 80000

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.Tube.Det

open ImplicitAtlas.Full.EL
open ImplicitAtlas.Full.EL.FamilyDet
open ImplicitAtlas.Full.EL.FloerGluingAssoc
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Associativity.FamilyTransport
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Formula
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Stabilization.Chart
  (push_refl_frame)

/-! ### 1. Continuity of linear map families on finite-dimensional domains -/

section ContinuityHelpers

private theorem t2Space_of_normed {V : Type} [NormedAddCommGroup V] : T2Space V := by
  refine ⟨fun x y hxy => ?_⟩
  have hpos : 0 < dist x y := dist_pos.mpr hxy
  refine ⟨Metric.ball x (dist x y / 2), Metric.ball y (dist x y / 2),
    Metric.isOpen_ball, Metric.isOpen_ball,
    Metric.mem_ball_self (half_pos hpos), Metric.mem_ball_self (half_pos hpos),
    Metric.ball_disjoint_ball (by linarith)⟩

private def toCLM {V E : Type}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : V →ₗ[ℝ] E) : V →L[ℝ] E :=
  letI : T2Space V := t2Space_of_normed
  ⟨L, L.continuous_of_finiteDimensional⟩

private theorem continuous_clm_of_pointwise
    {X V E : Type} [TopologicalSpace X]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : X → (V →ₗ[ℝ] E)) (hL : ∀ v : V, Continuous (fun x => L x v)) :
    Continuous (fun x => toCLM (L x)) := by
  let b : Basis (Fin (Module.finrank ℝ V)) ℝ V := Module.finBasis ℝ V
  have hsum :
      (fun x => toCLM (L x)) =
        fun x => ∑ i : Fin (Module.finrank ℝ V),
          (toCLM (b.coord i)).smulRight (L x (b i)) := by
    funext x
    ext v
    change L x v = (∑ i : Fin (Module.finrank ℝ V),
      (toCLM (b.coord i)).smulRight (L x (b i))) v
    simp only [ContinuousLinearMap.coe_sum', Finset.sum_apply,
      ContinuousLinearMap.smulRight_apply]
    have hv : ∑ i : Fin (Module.finrank ℝ V), b.coord i v • b i = v := b.sum_repr v
    conv_lhs => rw [← hv]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul]
    rfl
  rw [hsum]
  refine continuous_finset_sum Finset.univ fun i _ => ?_
  exact (ContinuousLinearMap.smulRightL ℝ V E (toCLM (b.coord i))).continuous.comp (hL (b i))

end ContinuityHelpers

/-! ### 2. Index-cast and frame-push helpers -/

section CastHelpers

private def castAux {n n' : ℕ} (hn : n = n') : Aux n ≃ₗ[ℝ] Aux n' := by
  subst hn
  exact LinearEquiv.refl ℝ (Aux n)

private theorem castAux_apply_eq {Y : Type} [AddCommGroup Y] [Module ℝ Y]
    {n n' : ℕ} (hn : n = n') {L : Aux n →ₗ[ℝ] Y} {L' : Aux n' →ₗ[ℝ] Y}
    (hL : HEq L L') (a : Aux n) : L' (castAux hn a) = L a := by
  subst hn
  cases hL
  rfl

private theorem castAux_symm_apply_eq {Y : Type} [AddCommGroup Y] [Module ℝ Y]
    {n n' : ℕ} (hn : n = n') {L : Aux n →ₗ[ℝ] Y} {L' : Aux n' →ₗ[ℝ] Y}
    (hL : HEq L L') (a' : Aux n') : L ((castAux hn).symm a') = L' a' := by
  subst hn
  cases hL
  rfl

private theorem castAux_addCases
    {n₁ n₁' n₂ n₂' : ℕ} (hn₁ : n₁ = n₁') (hn₂ : n₂ = n₂')
    (e₁ : (Aux n₁ × Aux n₂) ≃ₗ[ℝ] Aux (n₁ + n₂))
    (he₁ : ∀ a₁ a₂ i, e₁.toLinearMap (a₁, a₂) i = Fin.addCases a₁ a₂ i)
    (e₂ : (Aux n₁' × Aux n₂') ≃ₗ[ℝ] Aux (n₁' + n₂'))
    (he₂ : ∀ a₁ a₂ i, e₂.toLinearMap (a₁, a₂) i = Fin.addCases a₁ a₂ i)
    (a₁ : Aux n₁) (a₂ : Aux n₂) :
    castAux (congrArg₂ (· + ·) hn₁ hn₂) (e₁ (a₁, a₂)) =
      e₂ (castAux hn₁ a₁, castAux hn₂ a₂) := by
  subst hn₁
  subst hn₂
  funext i
  exact (he₁ a₁ a₂ i).trans (he₂ a₁ a₂ i).symm

private def castStabKernel {W Y : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (D : W →L[ℝ] Y) {n n' : ℕ} (hn : n = n')
    {L : Aux n →ₗ[ℝ] Y} {L' : Aux n' →ₗ[ℝ] Y} (hL : HEq L L') :
    stabilizedKernel D L ≃ₗ[ℝ] stabilizedKernel D L' where
  toFun x := ⟨(castAux hn x.1.1, x.1.2), by
    change L' (castAux hn x.1.1) + D x.1.2 = 0
    rw [castAux_apply_eq hn hL]
    exact x.2⟩
  invFun y := ⟨((castAux hn).symm y.1.1, y.1.2), by
    change L ((castAux hn).symm y.1.1) + D y.1.2 = 0
    rw [← castAux_apply_eq hn hL, (castAux hn).apply_symm_apply]
    exact y.2⟩
  left_inv x := Subtype.ext (Prod.ext ((castAux hn).symm_apply_apply x.1.1) rfl)
  right_inv y := Subtype.ext (Prod.ext ((castAux hn).apply_symm_apply y.1.1) rfl)
  map_add' x y := Subtype.ext (Prod.ext (map_add (castAux hn) x.1.1 y.1.1) rfl)
  map_smul' c x := Subtype.ext (Prod.ext (map_smul (castAux hn) c x.1.1) rfl)

private theorem heq_castStabKernel_prod
    {W₁ Y₁ W₂ Y₂ : Type} [NormedAddCommGroup W₁] [NormedSpace ℝ W₁]
    [NormedAddCommGroup Y₁] [NormedSpace ℝ Y₁]
    [NormedAddCommGroup W₂] [NormedSpace ℝ W₂]
    [NormedAddCommGroup Y₂] [NormedSpace ℝ Y₂]
    (D₁ : W₁ →L[ℝ] Y₁) (D₂ : W₂ →L[ℝ] Y₂)
    {n₁ n₁' n₂ n₂' : ℕ} (hn₁ : n₁ = n₁') (hn₂ : n₂ = n₂')
    {L₁ : Aux n₁ →ₗ[ℝ] Y₁} {L₁' : Aux n₁' →ₗ[ℝ] Y₁} (hL₁ : HEq L₁ L₁')
    {L₂ : Aux n₂ →ₗ[ℝ] Y₂} {L₂' : Aux n₂' →ₗ[ℝ] Y₂} (hL₂ : HEq L₂ L₂')
    (x₁ : stabilizedKernel D₁ L₁) (x₂ : stabilizedKernel D₂ L₂) :
    HEq (x₁, x₂) (castStabKernel D₁ hn₁ hL₁ x₁, castStabKernel D₂ hn₂ hL₂ x₂) := by
  subst hn₁
  subst hn₂
  cases hL₁
  cases hL₂
  exact heq_of_eq (Prod.ext (Subtype.ext rfl) (Subtype.ext rfl))

private theorem eq_of_heq_aux_prod {W : Type} {n n' : ℕ} (hn : n = n')
    {p : Aux n × W} {q : Aux n' × W} (h : HEq p q) :
    p = ((castAux hn).symm q.1, q.2) := by
  subst hn
  cases eq_of_heq h
  rfl

private theorem push_push {A B C : Type} [AddCommGroup A] [Module ℝ A]
    [AddCommGroup B] [Module ℝ B] [AddCommGroup C] [Module ℝ C]
    (a : DetFrame.Frame A) (u : A ≃ₗ[ℝ] B) (v : B ≃ₗ[ℝ] C) :
    DetFrame.push (DetFrame.push a u) v = DetFrame.push a (u.trans v) := by
  refine Basis.eq_of_apply_eq fun i => ?_
  simp only [DetFrame.push, Basis.reindex_apply, Basis.map_apply, LinearEquiv.trans_apply]
  congr 1

private theorem push_joinedFrame_eq {A B C D : Type}
    [AddCommGroup A] [Module ℝ A] [AddCommGroup B] [Module ℝ B]
    [AddCommGroup C] [Module ℝ C] [AddCommGroup D] [Module ℝ D]
    (κ : (A × B) ≃ₗ[ℝ] C) (e : C ≃ₗ[ℝ] D)
    (a : DetFrame.Frame A) (b : DetFrame.Frame B) :
    DetFrame.push (joinedFrame κ a b) e = joinedFrame (κ.trans e) a b := by
  refine Basis.eq_of_apply_eq fun i => ?_
  simp only [DetFrame.push, joinedFrame, Basis.reindex_apply, Basis.map_apply,
    Equiv.symm_trans_apply, finCongr_symm, finCongr_apply, LinearEquiv.trans_apply]
  congr 2

private theorem push_joinedFrame
    {A₁ A₂ A₃ B₁ B₂ B₃ : Type}
    [AddCommGroup A₁] [Module ℝ A₁] [AddCommGroup A₂] [Module ℝ A₂]
    [AddCommGroup A₃] [Module ℝ A₃]
    [AddCommGroup B₁] [Module ℝ B₁] [AddCommGroup B₂] [Module ℝ B₂]
    [AddCommGroup B₃] [Module ℝ B₃]
    (e₁ : A₁ ≃ₗ[ℝ] B₁) (e₂ : A₂ ≃ₗ[ℝ] B₂) (e₃ : A₃ ≃ₗ[ℝ] B₃)
    (κ₁ : (A₁ × A₂) ≃ₗ[ℝ] A₃) (κ₂ : (B₁ × B₂) ≃ₗ[ℝ] B₃)
    (hκ : ∀ x₁ x₂, e₃ (κ₁ (x₁, x₂)) = κ₂ (e₁ x₁, e₂ x₂))
    (b₁ : DetFrame.Frame B₁) (b₂ : DetFrame.Frame B₂) :
    DetFrame.push
        (joinedFrame κ₁ (DetFrame.push b₁ e₁.symm) (DetFrame.push b₂ e₂.symm)) e₃ =
      joinedFrame κ₂ b₁ b₂ := by
  have h1 : Module.finrank ℝ A₁ = Module.finrank ℝ B₁ := e₁.finrank_eq
  have h2 : Module.finrank ℝ A₂ = Module.finrank ℝ B₂ := e₂.finrank_eq
  refine Basis.eq_of_apply_eq fun i => ?_
  simp only [DetFrame.push, joinedFrame, Basis.reindex_apply, Basis.map_apply,
    Equiv.symm_trans_apply, finCongr_symm, finCongr_apply]
  set kL : Fin (Module.finrank ℝ A₁ + Module.finrank ℝ A₂) :=
    Fin.cast _ (Fin.cast e₃.finrank_eq.symm i)
  set kR : Fin (Module.finrank ℝ B₁ + Module.finrank ℝ B₂) := Fin.cast _ i
  have hkval : kL.1 = kR.1 := rfl
  rcases hsplit : finSumFinEquiv.symm kL with j | j
  · have hj_lt : j.1 < Module.finrank ℝ B₁ := by
      rw [← h1]
      exact j.2
    have hRHS : finSumFinEquiv.symm kR = Sum.inl ⟨j.1, hj_lt⟩ := by
      apply finSumFinEquiv.injective
      rw [Equiv.apply_symm_apply]
      have hLHS := congrArg finSumFinEquiv hsplit
      rw [Equiv.apply_symm_apply] at hLHS
      apply Fin.ext
      have hv := congrArg Fin.val hLHS
      rw [hkval] at hv
      simp only [finSumFinEquiv_apply_left, Fin.coe_castAdd] at hv ⊢
      exact hv
    rw [hRHS]
    simp only [Basis.prod_apply, Sum.elim_inl, Function.comp_apply, LinearMap.inl_apply,
      Basis.reindex_apply, Basis.map_apply, finCongr_symm, finCongr_apply]
    rw [hκ, e₁.apply_symm_apply, map_zero]
    rfl
  · have hj_lt : j.1 < Module.finrank ℝ B₂ := by
      rw [← h2]
      exact j.2
    have hRHS : finSumFinEquiv.symm kR = Sum.inr ⟨j.1, hj_lt⟩ := by
      apply finSumFinEquiv.injective
      rw [Equiv.apply_symm_apply]
      have hLHS := congrArg finSumFinEquiv hsplit
      rw [Equiv.apply_symm_apply] at hLHS
      apply Fin.ext
      have hv := congrArg Fin.val hLHS
      rw [hkval] at hv
      simp only [finSumFinEquiv_apply_right, Fin.coe_natAdd, h1] at hv ⊢
      exact hv
    rw [hRHS]
    simp only [Basis.prod_apply, Sum.elim_inr, Function.comp_apply, LinearMap.inr_apply,
      Basis.reindex_apply, Basis.map_apply, finCongr_symm, finCongr_apply]
    rw [hκ, map_zero, e₂.apply_symm_apply]
    rfl

private theorem stabilizationScalar_cast {W Y : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (D : W →L[ℝ] Y) (hD : fredholmCondition D)
    {n n' : ℕ} (hn : n = n')
    {L : Aux n →ₗ[ℝ] Y} {L' : Aux n' →ₗ[ℝ] Y} (hL : HEq L L')
    (hs : Function.Surjective (stabilizedValue D L))
    (hs' : Function.Surjective (stabilizedValue D L'))
    (k' : DetFrame.Frame (stabilizedKernel D L'))
    (f' : DetFrame.Frame (Aux n')) :
    (stabilizationScalar D hD L hs
        (DetFrame.push k' (castStabKernel D hn hL).symm)
        (DetFrame.push f' (castAux hn).symm)).symm 1 =
      (stabilizationScalar D hD L' hs' k' f').symm 1 := by
  subst hn
  cases hL
  have hK : (castStabKernel D rfl HEq.rfl).symm = LinearEquiv.refl ℝ (stabilizedKernel D L) := by
    ext x <;> rfl
  have hF : (castAux (rfl : n = n)).symm = LinearEquiv.refl ℝ (Aux n) := rfl
  rw [hK, hF, push_refl_frame, push_refl_frame]

end CastHelpers

/-! ### 3. Transport of `FloerGluingFormula` along `F.transport` -/

section TubeDetCompat

private theorem gluingFormula_along_tube
    (h : PathLifting) {T : FloerTarget} {p q r : FloerEnd T} {k : ℕ} {δ : ℝ}
    {m₁ : FloerModelledDatum T p q k δ} {m₂ : FloerModelledDatum T q r k δ}
    {A₁ A₂ : FloerTube q} {L : ℝ}
    (F : FloerTubeDeformFamily m₁ m₂ A₁ A₂ L)
    (C₁ : FloerCompactStabilization m₁) (C₂ : FloerCompactStabilization m₂)
    (I : AuxInnerProduct (C₁.n + C₂.n))
    (S₁ : FloerStabilization F.d₁) (S₂ : FloerStabilization F.d₂)
    (κ₁ : (stabilizedKernel m₁.op S₁.L₁ × stabilizedKernel m₂.op S₁.L₂) ≃ₗ[ℝ]
      stabilizedKernel F.d₁.glued.op S₁.L₃)
    (κ₂ : (stabilizedKernel m₁.op S₂.L₁ × stabilizedKernel m₂.op S₂.L₂) ≃ₗ[ℝ]
      stabilizedKernel F.d₂.glued.op S₂.L₃)
    (Φ₁ : (m₁.orientation ⊗[ℤ] m₂.orientation) ≃ₗ[ℤ] F.d₁.glued.orientation)
    (hM₁ : S₁.Matches C₁ C₂ I) (hF₁ : FloerGluingFormula F.d₁ S₁ κ₁ Φ₁)
    (hM₂ : S₂.Matches C₁ C₂ I)
    (K : FloerTubeKernelFamily F S₁ S₂ κ₁ κ₂) :
    FloerGluingFormula F.d₂ S₂ κ₂ (Φ₁.trans (F.transport.orientation h)) := by
  let t₀ := F.transport
  let N : ℕ := S₁.n₁ + S₁.n₂
  have hn₁ : S₁.n₁ = S₂.n₁ := hM₁.1.trans hM₂.1.symm
  have hn₂ : S₁.n₂ = S₂.n₂ := hM₁.2.1.trans hM₂.2.1.symm
  have hn₁₂ : N = S₂.n₁ + S₂.n₂ := congrArg₂ (· + ·) hn₁ hn₂
  have hL₁ : HEq S₁.L₁ S₂.L₁ := hM₁.2.2.1.trans hM₂.2.2.1.symm
  have hL₂ : HEq S₁.L₂ S₂.L₂ := hM₁.2.2.2.1.trans hM₂.2.2.2.1.symm
  let eK₁ : stabilizedKernel m₁.op S₁.L₁ ≃ₗ[ℝ] stabilizedKernel m₁.op S₂.L₁ :=
    castStabKernel m₁.op hn₁ hL₁
  let eK₂ : stabilizedKernel m₂.op S₁.L₂ ≃ₗ[ℝ] stabilizedKernel m₂.op S₂.L₂ :=
    castStabKernel m₂.op hn₂ hL₂
  letI : FiniteDimensional ℝ (stabilizedKernel m₁.op S₁.L₁) :=
    stabilized_finite m₁.op S₁.L₁ m₁.fredholm
  letI : FiniteDimensional ℝ (stabilizedKernel m₂.op S₁.L₂) :=
    stabilized_finite m₂.op S₁.L₂ m₂.fredholm
  let V := stabilizedKernel m₁.op S₁.L₁ × stabilizedKernel m₂.op S₁.L₂
  let M : Interval → (Aux N →L[ℝ] t₀.Y) := fun τ => toCLM (K.L3Fam τ)
  have hM : Continuous M := continuous_clm_of_pointwise K.L3Fam K.continuous_L3
  have hsurj : ∀ τ : Interval, Function.Surjective (stabilizedValue (t₀.path τ).val (M τ).toLinearMap) :=
    fun τ => K.surj τ
  let Ψlin : Interval → (V →ₗ[ℝ] Aux N × t₀.W) := fun τ =>
    (Submodule.subtype _).comp (K.κFam τ).toLinearMap
  let Ψ : Interval → (V →L[ℝ] Aux N × t₀.W) := fun τ => toCLM (Ψlin τ)
  have hΨ : Continuous Ψ := continuous_clm_of_pointwise Ψlin K.continuous_κ
  have hmem : ∀ τ v, Ψ τ v ∈ LinearMap.ker (stabilizedValue (t₀.path τ).val (M τ).toLinearMap) :=
    fun τ v => (K.κFam τ v).property
  have hbij : ∀ τ, Function.Bijective (fun v : V =>
      (⟨Ψ τ v, hmem τ v⟩ : stabilizedKernel (t₀.path τ).val (M τ).toLinearMap)) :=
    fun τ => (K.κFam τ).bijective
  have h0eq : (t₀.path 0).val = conjugated F.d₁.glued.op t₀.entry t₀.exit :=
    congrArg Subtype.val t₀.path.source
  have h1eq : (t₀.path 1).val = conjugated F.d₂.glued.op t₀.entry' t₀.exit' :=
    congrArg Subtype.val t₀.path.target
  have hs0 : Function.Surjective (stabilizedValue (conjugated F.d₁.glued.op t₀.entry t₀.exit) (M 0).toLinearMap) := by
    rw [← h0eq]
    exact hsurj 0
  have hs1 : Function.Surjective (stabilizedValue (conjugated F.d₂.glued.op t₀.entry' t₀.exit') (M 1).toLinearMap) := by
    rw [← h1eq]
    exact hsurj 1
  have hdet0 :
      0 < LinearMap.det
        ((LinearEquiv.ofBijective ((Ψ 0).toLinearMap.codRestrict _ (hmem 0)) (hbij 0)).symm.toLinearMap ∘ₗ
          (K.κFam 0).toLinearMap) := by
    have hid :
        ((LinearEquiv.ofBijective ((Ψ 0).toLinearMap.codRestrict _ (hmem 0)) (hbij 0)).symm.toLinearMap ∘ₗ
          (K.κFam 0).toLinearMap) = LinearMap.id := by
      refine LinearMap.ext fun v => ?_
      change (LinearEquiv.ofBijective ((Ψ 0).toLinearMap.codRestrict _ (hmem 0)) (hbij 0)).symm
        (K.κFam 0 v) = v
      apply (LinearEquiv.ofBijective ((Ψ 0).toLinearMap.codRestrict _ (hmem 0)) (hbij 0)).injective
      rw [LinearEquiv.apply_symm_apply]
      exact Subtype.ext rfl
    rw [hid, LinearMap.det_id]
    exact zero_lt_one
  have hdet1 :
      0 < LinearMap.det
        ((LinearEquiv.ofBijective ((Ψ 1).toLinearMap.codRestrict _ (hmem 1)) (hbij 1)).symm.toLinearMap ∘ₗ
          (K.κFam 1).toLinearMap) := by
    have hid :
        ((LinearEquiv.ofBijective ((Ψ 1).toLinearMap.codRestrict _ (hmem 1)) (hbij 1)).symm.toLinearMap ∘ₗ
          (K.κFam 1).toLinearMap) = LinearMap.id := by
      refine LinearMap.ext fun v => ?_
      change (LinearEquiv.ofBijective ((Ψ 1).toLinearMap.codRestrict _ (hmem 1)) (hbij 1)).symm
        (K.κFam 1 v) = v
      apply (LinearEquiv.ofBijective ((Ψ 1).toLinearMap.codRestrict _ (hmem 1)) (hbij 1)).injective
      rw [LinearEquiv.apply_symm_apply]
      exact Subtype.ext rfl
    rw [hid, LinearMap.det_id]
    exact zero_lt_one
  let u₀ : Aux N ≃ₗ[ℝ] Aux N := LinearEquiv.refl ℝ (Aux N)
  have hu₀ : ∀ a : Aux N, t₀.exit (S₁.L₃ a) = (M 0).toLinearMap (u₀ a) := by
    intro a
    change t₀.exit (S₁.L₃ a) = K.L3Fam 0 a
    rw [K.L3_zero]
    rfl
  let u₁ : Aux (S₂.n₁ + S₂.n₂) ≃ₗ[ℝ] Aux N := (castAux hn₁₂).symm
  have hu₁ : ∀ a : Aux (S₂.n₁ + S₂.n₂), t₀.exit' (S₂.L₃ a) = (M 1).toLinearMap (u₁ a) := by
    intro a
    change t₀.exit' (S₂.L₃ a) = K.L3Fam 1 ((castAux hn₁₂).symm a)
    exact (castAux_symm_apply_eq hn₁₂ K.L3_one a).symm
  let v₀ : stabilizedKernel F.d₁.glued.op S₁.L₃ ≃ₗ[ℝ]
      stabilizedKernel (conjugated F.d₁.glued.op t₀.entry t₀.exit) (M 0).toLinearMap :=
    stabilizedKernelConj F.d₁.glued.op t₀.entry t₀.exit S₁.L₃ (M 0).toLinearMap u₀ hu₀
  let v₁ : stabilizedKernel F.d₂.glued.op S₂.L₃ ≃ₗ[ℝ]
      stabilizedKernel (conjugated F.d₂.glued.op t₀.entry' t₀.exit') (M 1).toLinearMap :=
    stabilizedKernelConj F.d₂.glued.op t₀.entry' t₀.exit' S₂.L₃ (M 1).toLinearMap u₁ hu₁
  have hκ0_eq :
      (K.κFam 0).trans (stabilizedKernelEq h0eq) = κ₁.trans v₀ :=
    LinearEquiv.ext fun x => Subtype.ext (K.κ_zero x)
  have hκ1_intertwine : ∀ (x₁ : stabilizedKernel m₁.op S₁.L₁) (x₂ : stabilizedKernel m₂.op S₁.L₂),
      ((K.κFam 1).trans (stabilizedKernelEq h1eq)) (x₁, x₂) =
        (κ₂.trans v₁) (eK₁ x₁, eK₂ x₂) := by
    intro x₁ x₂
    have hheq := K.κ_one (x₁, x₂) (eK₁ x₁, eK₂ x₂)
      (heq_castStabKernel_prod m₁.op m₂.op hn₁ hn₂ hL₁ hL₂ x₁ x₂)
    have hp := eq_of_heq_aux_prod hn₁₂ hheq
    exact Subtype.ext hp
  intro k₁' f₁' k₂' f₂' x₁ x₂
  let k₁ : DetFrame.Frame (stabilizedKernel m₁.op S₁.L₁) := DetFrame.push k₁' eK₁.symm
  let f₁ : DetFrame.Frame (Aux S₁.n₁) := DetFrame.push f₁' (castAux hn₁).symm
  let k₂ : DetFrame.Frame (stabilizedKernel m₂.op S₁.L₂) := DetFrame.push k₂' eK₂.symm
  let f₂ : DetFrame.Frame (Aux S₁.n₂) := DetFrame.push f₂' (castAux hn₂).symm
  let kV : DetFrame.Frame V := joinedFrame (LinearEquiv.refl ℝ V) k₁ k₂
  let fAux : DetFrame.Frame (Aux N) := joinedFrame S₁.e f₁ f₂
  have hf_push0 : DetFrame.push (joinedFrame S₁.e f₁ f₂) u₀ = fAux :=
    push_refl_frame fAux
  have hf_push1 : DetFrame.push (joinedFrame S₂.e f₁' f₂') u₁ = fAux := by
    have hfwd : DetFrame.push fAux (castAux hn₁₂) = joinedFrame S₂.e f₁' f₂' :=
      push_joinedFrame (castAux hn₁) (castAux hn₂) (castAux hn₁₂) S₁.e S₂.e
        (castAux_addCases hn₁ hn₂ S₁.e S₁.e_apply S₂.e S₂.e_apply) f₁' f₂'
    rw [← hfwd, push_push]
    have hrefl : (castAux hn₁₂).trans u₁ = LinearEquiv.refl ℝ (Aux N) :=
      LinearEquiv.ext fun a => (castAux hn₁₂).symm_apply_apply a
    rw [hrefl, push_refl_frame]
  have hk_push0 :
      DetFrame.push (joinedFrame κ₁ k₁ k₂) v₀ =
        DetFrame.push kV ((K.κFam 0).trans (stabilizedKernelEq h0eq)) := by
    rw [push_joinedFrame_eq, ← hκ0_eq]
    exact (push_joinedFrame_eq (LinearEquiv.refl ℝ V)
      ((K.κFam 0).trans (stabilizedKernelEq h0eq)) k₁ k₂).symm
  have hk_push1 :
      DetFrame.push (joinedFrame κ₂ k₁' k₂') v₁ =
        DetFrame.push kV ((K.κFam 1).trans (stabilizedKernelEq h1eq)) := by
    rw [push_joinedFrame_eq,
      push_joinedFrame_eq (LinearEquiv.refl ℝ V)
        ((K.κFam 1).trans (stabilizedKernelEq h1eq)) k₁ k₂]
    have hjoin := push_joinedFrame eK₁ eK₂
      (LinearEquiv.refl ℝ (stabilizedKernel (conjugated F.d₂.glued.op t₀.entry' t₀.exit') (M 1).toLinearMap))
      ((K.κFam 1).trans (stabilizedKernelEq h1eq)) (κ₂.trans v₁)
      hκ1_intertwine k₁' k₂'
    rw [push_refl_frame] at hjoin
    exact hjoin.symm
  let φ₁ : F.d₁.glued.orientation := Φ₁ (x₁ ⊗ₜ[ℤ] x₂)
  let c₀ := t₀.conj.orientation F.d₁.glued.op t₀.entry t₀.exit F.d₁.glued.fredholm
  let c₁ := t₀.conj'.orientation F.d₂.glued.op t₀.entry' t₀.exit' F.d₂.glued.fredholm
  let φ₂ : F.d₂.glued.orientation := (Φ₁.trans (t₀.orientation h)) (x₁ ⊗ₜ[ℤ] x₂)
  have hc₁φ₂ : c₁ φ₂ = pathTransport h t₀.path (c₀ φ₁) := by
    change c₁ (c₁.symm (pathTransport h t₀.path (c₀ φ₁))) = pathTransport h t₀.path (c₀ φ₁)
    exact c₁.apply_symm_apply _
  have hstep1 :
      φ₂.val ((stabilizationScalar F.d₂.glued.op F.d₂.glued.fredholm S₂.L₃ S₂.surj₃
          (joinedFrame κ₂ k₁' k₂') (joinedFrame S₂.e f₁' f₂')).symm 1) =
        (c₁ φ₂).val ((stabilizationScalar (conjugated F.d₂.glued.op t₀.entry' t₀.exit')
          t₀.conj'.fredholm (M 1).toLinearMap hs1
          (DetFrame.push (joinedFrame κ₂ k₁' k₂') v₁)
          (DetFrame.push (joinedFrame S₂.e f₁' f₂') u₁)).symm 1) :=
    (stabilizationScalar_conj F.d₂.glued.op F.d₂.glued.fredholm t₀.entry' t₀.exit' t₀.conj'
      S₂.L₃ (M 1).toLinearMap S₂.surj₃ hs1 u₁ hu₁
      (joinedFrame κ₂ k₁' k₂') (joinedFrame S₂.e f₁' f₂') φ₂).symm
  have hstep2 :
      (pathTransport h t₀.path (c₀ φ₁)).val
        ((stabilizationScalar (conjugated F.d₂.glued.op t₀.entry' t₀.exit')
          t₀.conj'.fredholm (M 1).toLinearMap hs1
          (DetFrame.push kV ((K.κFam 1).trans (stabilizedKernelEq h1eq))) fAux).symm 1) =
        (c₀ φ₁).val
          ((stabilizationScalar (conjugated F.d₁.glued.op t₀.entry t₀.exit)
            t₀.conj.fredholm (M 0).toLinearMap hs0
            (DetFrame.push kV ((K.κFam 0).trans (stabilizedKernelEq h0eq))) fAux).symm 1) :=
    transport_along_stabilization h t₀.path M hM hsurj Ψ hΨ hmem hbij kV fAux
      (K.κFam 0) (K.κFam 1) hdet0 hdet1 hs0 hs1 (c₀ φ₁)
  have hstep3 :
      (c₀ φ₁).val ((stabilizationScalar (conjugated F.d₁.glued.op t₀.entry t₀.exit)
          t₀.conj.fredholm (M 0).toLinearMap hs0
          (DetFrame.push (joinedFrame κ₁ k₁ k₂) v₀)
          (DetFrame.push (joinedFrame S₁.e f₁ f₂) u₀)).symm 1) =
        φ₁.val ((stabilizationScalar F.d₁.glued.op F.d₁.glued.fredholm S₁.L₃ S₁.surj₃
          (joinedFrame κ₁ k₁ k₂) (joinedFrame S₁.e f₁ f₂)).symm 1) :=
    stabilizationScalar_conj F.d₁.glued.op F.d₁.glued.fredholm t₀.entry t₀.exit t₀.conj
      S₁.L₃ (M 0).toLinearMap S₁.surj₃ hs0 u₀ hu₀
      (joinedFrame κ₁ k₁ k₂) (joinedFrame S₁.e f₁ f₂) φ₁
  have hLHS :
      φ₂.val ((stabilizationScalar F.d₂.glued.op F.d₂.glued.fredholm S₂.L₃ S₂.surj₃
          (joinedFrame κ₂ k₁' k₂') (joinedFrame S₂.e f₁' f₂')).symm 1) =
        φ₁.val ((stabilizationScalar F.d₁.glued.op F.d₁.glued.fredholm S₁.L₃ S₁.surj₃
          (joinedFrame κ₁ k₁ k₂) (joinedFrame S₁.e f₁ f₂)).symm 1) := by
    rw [hstep1, hc₁φ₂, hk_push1, hf_push1, hstep2, ← hk_push0, ← hf_push0, hstep3]
  have hvec1 :
      (stabilizationScalar m₁.op m₁.fredholm S₁.L₁ S₁.surj₁ k₁ f₁).symm 1 =
        (stabilizationScalar m₁.op m₁.fredholm S₂.L₁ S₂.surj₁ k₁' f₁').symm 1 :=
    stabilizationScalar_cast m₁.op m₁.fredholm hn₁ hL₁ S₁.surj₁ S₂.surj₁ k₁' f₁'
  have hvec2 :
      (stabilizationScalar m₂.op m₂.fredholm S₁.L₂ S₁.surj₂ k₂ f₂).symm 1 =
        (stabilizationScalar m₂.op m₂.fredholm S₂.L₂ S₂.surj₂ k₂' f₂').symm 1 :=
    stabilizationScalar_cast m₂.op m₂.fredholm hn₂ hL₂ S₁.surj₂ S₂.surj₂ k₂' f₂'
  have hrank : Module.finrank ℝ (stabilizedKernel m₁.op S₁.L₁) =
      Module.finrank ℝ (stabilizedKernel m₁.op S₂.L₁) := eK₁.finrank_eq
  change (φ₂.val ((stabilizationScalar F.d₂.glued.op F.d₂.glued.fredholm S₂.L₃ S₂.surj₃
      (joinedFrame κ₂ k₁' k₂') (joinedFrame S₂.e f₁' f₂')).symm 1) : ℝ) = _
  rw [hLHS]
  rw [hF₁ k₁ f₁ k₂ f₂ x₁ x₂, hvec1, hvec2, hrank, hn₁, hn₂]

/-- Main theorem (`XT3_FA2_HOFER_GLUE_INDEP_TUBE_DET`): determinant-line compatibility
along a geometric tube deformation equipped with a continuous kernel-gluing family. -/
theorem proved : FloerTubeDetCompat := by
  intro h T p q r k δ m₁ m₂ A₁ A₂ L F C₁ C₂ I S₁ S₂ κ₁ κ₂ Φ₁ Φ₂ hM₁ hF₁ hM₂ hF₂ K t
  have hformula : FloerGluingFormula F.d₂ S₂ κ₂ (Φ₁.trans (F.transport.orientation h)) :=
    gluingFormula_along_tube h F C₁ C₂ I S₁ S₂ κ₁ κ₂ Φ₁ hM₁ hF₁ hM₂ K
  obtain ⟨Φ₀, _, hΦ₀_uniq⟩ := HoferGluing.Formula.proved F.d₂ S₂ κ₂
  have hmain : Φ₁.trans (F.transport.orientation h) = Φ₂ :=
    (hΦ₀_uniq _ hformula).trans (hΦ₀_uniq _ hF₂).symm
  have ht : t.orientation h = F.transport.orientation h :=
    HoferLocal.PathIndependence.proved h T p r k δ F.d₁.glued F.d₂.glued t F.transport
  rw [ht]
  exact hmain

end TubeDetCompat

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.Tube.Det

end

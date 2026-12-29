import ImplicitAtlas.Specs.Full.EL.FloerGluingNaturalitySplit
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Associativity.FamilyTransport.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Associativity.FamilyTransport.Conjugation
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.DeterminantFamily.Correction.Basic

/-!
# Determinant-bundle naturality along a continuous kernel-gluing family (`XT3_FA2_HOFER_GLUE_NAT_DET`)

Proves `FloerGluingDetFamilyNatural` ([FH93, Theorem 10]; Pardon (C.13.5)):
given a `FloerGluingKernelFamily` joining `(d₀, S₀, κ₀)` to `(d₁, S₁, κ₁)` along transports
`t₁, t₂, t₃`, any orientation isomorphisms `Φ₀, Φ₁` satisfying `FloerGluingFormula` at the two
endpoints commute with `FloerTransport.orientation`.

Proof structure (pure Fredholm determinant-bundle continuity, zero PDE estimates):
1. Lift `t₁.conj.orientation x₁`, `t₂.conj.orientation x₂`, and `t₃.conj.orientation (Φ₀ (x₁ ⊗ₜ x₂))`
   to continuous sections `φ₁(t), φ₂(t), φ₃(t)` over `unitInterval` via `pathTransport_spec`.
2. Show the set `S ⊆ unitInterval` of parameters where the glued `stabilizationScalar` formula
   holds for `(φ₁ t, φ₂ t, φ₃ t)` is clopen: around any `t₀`, bounded right inverses of the
   surjective augmented operators at `t₀` give local continuous kernel trivializations `Ψ₁, Ψ₂`,
   their composite with `F.G` gives a local continuous kernel trivialization `Ψ₃`, and
   `transport_along_stabilization` shows `t ∈ S ↔ t₀ ∈ S` on the resulting convex neighborhood.
3. Verify `0 ∈ S` from `hΦ₀` and `stabilizationScalar_conj`; connectedness of `unitInterval`
   yields `1 ∈ S`; `stabilizationScalar_conj` at `t = 1` and `hΦ₁` yield the desired equality
   via `orientationEvalEquiv`.
-/

noncomputable section

open scoped TensorProduct Topology

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.DetFamily

open ImplicitAtlas.Full.EL
open ImplicitAtlas.Full.EL.FamilyDet
open ImplicitAtlas.Full.EL.FloerGluingAssoc (stabilizedKernelConj stabilizedKernelEq)
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Associativity.FamilyTransport
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.DeterminantFamily

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 80000

section Helpers

private theorem det_symm_comp_self {A B : Type} [AddCommGroup A] [Module ℝ A]
    [AddCommGroup B] [Module ℝ B] (e : A ≃ₗ[ℝ] B) :
    0 < LinearMap.det (e.symm.toLinearMap ∘ₗ e.toLinearMap) := by
  have hid : e.symm.toLinearMap ∘ₗ e.toLinearMap = LinearMap.id :=
    LinearMap.ext fun v => e.symm_apply_apply v
  rw [hid, LinearMap.det_id]
  exact zero_lt_one

/-- Canonical concatenation isomorphism `(Aux n₁ × Aux n₂) ≃ₗ[ℝ] Aux (n₁ + n₂)` via `Fin.addCases`. -/
private def auxAddEquiv (n₁ n₂ : ℕ) : (Aux n₁ × Aux n₂) ≃ₗ[ℝ] Aux (n₁ + n₂) where
  toFun p i := Fin.addCases p.1 p.2 i
  invFun a := (fun i => a (Fin.castAdd n₂ i), fun j => a (Fin.natAdd n₁ j))
  left_inv p := by
    ext i
    · simp
    · simp
  right_inv a := by
    ext i
    refine Fin.addCases ?_ ?_ i <;> intro j <;> simp
  map_add' p q := by
    ext i
    refine Fin.addCases ?_ ?_ i <;> intro j <;> simp
  map_smul' c p := by
    ext i
    refine Fin.addCases ?_ ?_ i <;> intro j <;> simp

private theorem auxCast_addCases {n₁ n₂ m₁ m₂ : ℕ} (hn₁ : n₁ = m₁) (hn₂ : n₂ = m₂)
    (e : (Aux n₁ × Aux n₂) ≃ₗ[ℝ] Aux (n₁ + n₂))
    (he : ∀ (a₁ : Aux n₁) (a₂ : Aux n₂) (i : Fin (n₁ + n₂)),
      e.toLinearMap (a₁, a₂) i = Fin.addCases a₁ a₂ i)
    (a₁ : Aux n₁) (a₂ : Aux n₂) :
    auxCast (congrArg₂ (· + ·) hn₁ hn₂) (e (a₁, a₂)) =
      auxAddEquiv m₁ m₂ (auxCast hn₁ a₁, auxCast hn₂ a₂) := by
  subst hn₁
  subst hn₂
  ext i
  exact he a₁ a₂ i

/-- Pushing a `joinedFrame` through compatible linear equivalences commutes with `joinedFrame`. -/
private theorem push_joinedFrame
    {A₁ A₂ A₃ B₁ B₂ B₃ : Type}
    [AddCommGroup A₁] [Module ℝ A₁] [AddCommGroup A₂] [Module ℝ A₂]
    [AddCommGroup A₃] [Module ℝ A₃]
    [AddCommGroup B₁] [Module ℝ B₁] [AddCommGroup B₂] [Module ℝ B₂]
    [AddCommGroup B₃] [Module ℝ B₃]
    (e₁ : A₁ ≃ₗ[ℝ] B₁) (e₂ : A₂ ≃ₗ[ℝ] B₂) (e₃ : A₃ ≃ₗ[ℝ] B₃)
    (κ₁ : (A₁ × A₂) ≃ₗ[ℝ] A₃) (κ₂ : (B₁ × B₂) ≃ₗ[ℝ] B₃)
    (hκ : ∀ x₁ x₂, e₃ (κ₁ (x₁, x₂)) = κ₂ (e₁ x₁, e₂ x₂))
    (a₁ : DetFrame.Frame A₁) (a₂ : DetFrame.Frame A₂) :
    DetFrame.push (joinedFrame κ₁ a₁ a₂) e₃ =
      joinedFrame κ₂ (DetFrame.push a₁ e₁) (DetFrame.push a₂ e₂) := by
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
    rw [hκ, map_zero]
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
      simp only [finSumFinEquiv_apply_right, Fin.coe_natAdd] at hv ⊢
      omega
    rw [hRHS]
    simp only [Basis.prod_apply, Sum.elim_inr, Function.comp_apply, LinearMap.inr_apply,
      Basis.reindex_apply, Basis.map_apply, finCongr_symm, finCongr_apply]
    rw [hκ, map_zero]
    rfl

private theorem push_push_frame {A B C : Type} [AddCommGroup A] [Module ℝ A]
    [AddCommGroup B] [Module ℝ B] [AddCommGroup C] [Module ℝ C]
    (a : DetFrame.Frame A) (u : A ≃ₗ[ℝ] B) (v : B ≃ₗ[ℝ] C) :
    DetFrame.push (DetFrame.push a u) v = DetFrame.push a (u.trans v) := by
  refine Basis.eq_of_apply_eq fun i => ?_
  simp only [DetFrame.push, Basis.reindex_apply, Basis.map_apply, LinearEquiv.trans_apply]
  congr 1

private theorem push_symm_push {A B : Type} [AddCommGroup A] [Module ℝ A]
    [AddCommGroup B] [Module ℝ B] (b : DetFrame.Frame B) (u : A ≃ₗ[ℝ] B) :
    DetFrame.push (DetFrame.push b u.symm) u = b := by
  refine Basis.eq_of_apply_eq fun i => ?_
  simp only [DetFrame.push, Basis.reindex_apply, Basis.map_apply, finCongr_symm,
    finCongr_apply, u.apply_symm_apply]
  congr 1

private def orientCast {W Y : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {D₁ D₂ : W →L[ℝ] Y} (h : D₁ = D₂) :
    fredholmOrientation D₁ → fredholmOrientation D₂ :=
  fun φ => h ▸ φ

private theorem stabilizationScalar_cast_eq {W Y : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {D₁ D₂ : W →L[ℝ] Y} (hEq : D₁ = D₂)
    (hD₁ : fredholmCondition D₁) (hD₂ : fredholmCondition D₂)
    {n : ℕ} (L : Aux n →ₗ[ℝ] Y)
    (hs₁ : Function.Surjective (stabilizedValue D₁ L))
    (hs₂ : Function.Surjective (stabilizedValue D₂ L))
    (k : DetFrame.Frame (stabilizedKernel D₁ L)) (f : DetFrame.Frame (Aux n))
    (φ : fredholmOrientation D₁) :
    (orientCast hEq φ).val
        ((stabilizationScalar D₂ hD₂ L hs₂ (DetFrame.push k (stabilizedKernelEq hEq)) f).symm 1) =
      φ.val ((stabilizationScalar D₁ hD₁ L hs₁ k f).symm 1) := by
  subst hEq
  have hk : DetFrame.push k (stabilizedKernelEq (rfl : D₁ = D₁)) = k := by
    refine Basis.eq_of_apply_eq fun i => ?_
    simp [DetFrame.push, stabilizedKernelEq]
  rw [hk]
  rfl

private theorem continuous_augmented_varying {X W Y : Type} [TopologicalSpace X]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup Y] [NormedSpace ℝ Y] {N : ℕ}
    (D : X → W →L[ℝ] Y) (hD : Continuous D)
    (M : X → (Aux N →L[ℝ] Y)) (hM : Continuous M) :
    Continuous fun x : X => augmented (D x) (M x).toLinearMap := by
  have h : (fun x : X => augmented (D x) (M x).toLinearMap) =
      fun x => (M x).comp (ContinuousLinearMap.fst ℝ (Aux N) W) +
        (D x).comp (ContinuousLinearMap.snd ℝ (Aux N) W) := by
    funext x
    exact ContinuousLinearMap.ext fun _ => rfl
  rw [h]
  exact (hM.clm_comp continuous_const).add (hD.clm_comp continuous_const)

private def augKerEquiv {W Y : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {N : ℕ} (D : W →L[ℝ] Y) (L : Aux N →ₗ[ℝ] Y) :
    operatorKernel (augmented D L) ≃ₗ[ℝ] stabilizedKernel D L where
  toFun x := ⟨x.val, x.property⟩
  invFun x := ⟨x.val, x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def segMap (t₀ t : unitInterval) (s : unitInterval) : unitInterval :=
  ⟨(1 - (s : ℝ)) * (t₀ : ℝ) + (s : ℝ) * (t : ℝ), by
    have h0 : 0 ≤ (t₀ : ℝ) := t₀.2.1
    have h1 : (t₀ : ℝ) ≤ 1 := t₀.2.2
    have h2 : 0 ≤ (t : ℝ) := t.2.1
    have h3 : (t : ℝ) ≤ 1 := t.2.2
    have hs0 : 0 ≤ (s : ℝ) := s.2.1
    have hs1 : (s : ℝ) ≤ 1 := s.2.2
    constructor
    · nlinarith
    · nlinarith⟩

private theorem continuous_segMap (t₀ t : unitInterval) : Continuous (segMap t₀ t) := by
  refine Continuous.subtype_mk ?_ _
  exact ((continuous_const.sub continuous_subtype_val).mul continuous_const).add
    (continuous_subtype_val.mul continuous_const)

private theorem segMap_zero (t₀ t : unitInterval) : segMap t₀ t 0 = t₀ := by
  apply Subtype.ext
  change (1 - (0 : ℝ)) * (t₀ : ℝ) + (0 : ℝ) * (t : ℝ) = (t₀ : ℝ)
  ring

private theorem segMap_one (t₀ t : unitInterval) : segMap t₀ t 1 = t := by
  apply Subtype.ext
  change (1 - (1 : ℝ)) * (t₀ : ℝ) + (1 : ℝ) * (t : ℝ) = (t : ℝ)
  ring

private theorem segMap_dist_le (t₀ t s : unitInterval) :
    |(segMap t₀ t s : ℝ) - (t₀ : ℝ)| ≤ |(t : ℝ) - (t₀ : ℝ)| := by
  have h : (segMap t₀ t s : ℝ) - (t₀ : ℝ) = (s : ℝ) * ((t : ℝ) - (t₀ : ℝ)) := by
    change (1 - (s : ℝ)) * (t₀ : ℝ) + (s : ℝ) * (t : ℝ) - (t₀ : ℝ) =
      (s : ℝ) * ((t : ℝ) - (t₀ : ℝ))
    ring
  rw [h, abs_mul, abs_of_nonneg s.2.1]
  exact mul_le_of_le_one_left (abs_nonneg _) s.2.2

private def subPath {W Y : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {a b : Locus W Y} (p : Path a b) (t₀ t : unitInterval) : Path (p t₀) (p t) where
  toFun s := p (segMap t₀ t s)
  continuous_toFun := p.continuous.comp (continuous_segMap t₀ t)
  source' := congrArg p (segMap_zero t₀ t)
  target' := congrArg p (segMap_one t₀ t)

private theorem sigma_mk_orientCast {W Y : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {x y : Locus W Y} (h : x = y) (φ : fredholmOrientation x.1) :
    (⟨x, φ⟩ : IntegralTotal W Y) = ⟨y, orientCast (congrArg Subtype.val h) φ⟩ := by
  subst h
  rfl

private theorem pathTransport_subPath {W Y : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [CompleteSpace W] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (h : PathLifting) {a b : Locus W Y} (p : Path a b)
    (u : unitInterval → IntegralTotal W Y)
    (hu_cont : @Continuous unitInterval (IntegralTotal W Y) _ (integralTopology W Y) u)
    (hu_proj : ∀ t, (u t).1 = p t)
    (t₀ t : unitInterval) :
    pathTransport h (subPath p t₀ t) (orientCast (congrArg Subtype.val (hu_proj t₀)) (u t₀).2) =
      orientCast (congrArg Subtype.val (hu_proj t)) (u t).2 := by
  letI := integralTopology W Y
  refine (pathTransport_spec h (subPath p t₀ t) _ _).mp ?_
  refine ⟨fun s => u (segMap t₀ t s), hu_cont.comp (continuous_segMap t₀ t),
    fun s => hu_proj (segMap t₀ t s), ?_, ?_⟩
  · simp only [segMap_zero]
    exact sigma_mk_orientCast (hu_proj t₀) (u t₀).2
  · simp only [segMap_one]
    exact sigma_mk_orientCast (hu_proj t) (u t).2

private theorem lifted_section_endpoint {W Y : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {a b : Locus W Y} (p : Path a b)
    (u : unitInterval → IntegralTotal W Y)
    (hu_proj : ∀ t, (u t).1 = p t)
    {t : unitInterval} {x : Locus W Y} (ht : p t = x)
    {φ : fredholmOrientation x.val} (hu : u t = ⟨x, φ⟩) :
    orientCast (congrArg Subtype.val (hu_proj t)) (u t).2 =
      orientCast (congrArg Subtype.val ht.symm) φ := by
  subst ht
  have h1 : (⟨(u t).1, (u t).2⟩ : IntegralTotal W Y) = ⟨p t, φ⟩ := hu
  rw [sigma_mk_orientCast (hu_proj t) (u t).2] at h1
  exact eq_of_heq (Sigma.mk.inj_iff.mp h1).2

private theorem continuous_prodMap_clm {X E₁ E₂ F₁ F₂ : Type} [TopologicalSpace X]
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
    [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
    (A : X → (E₁ →L[ℝ] F₁)) (hA : Continuous A)
    (B : X → (E₂ →L[ℝ] F₂)) (hB : Continuous B) :
    Continuous fun x => (A x).prodMap (B x) := by
  have heq : (fun x => (A x).prodMap (B x)) = fun x =>
      (ContinuousLinearMap.inl ℝ F₁ F₂).comp
        ((A x).comp (ContinuousLinearMap.fst ℝ E₁ E₂)) +
      (ContinuousLinearMap.inr ℝ F₁ F₂).comp
        ((B x).comp (ContinuousLinearMap.snd ℝ E₁ E₂)) := by
    funext x; ext v <;> simp
  rw [heq]
  exact (continuous_const.clm_comp (hA.clm_comp continuous_const)).add
    (continuous_const.clm_comp (hB.clm_comp continuous_const))

private def kernelEqOfParam {W Y : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {n : ℕ}
    (D : unitInterval → W →L[ℝ] Y) (L : unitInterval → (Aux n →L[ℝ] Y))
    {a b : unitInterval} (h : a = b) :
    stabilizedKernel (D a) (L a).toLinearMap ≃ₗ[ℝ]
      stabilizedKernel (D b) (L b).toLinearMap :=
  LinearEquiv.ofEq _ _ (by subst h; rfl)

private theorem kernelEqOfParam_val {W Y : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {n : ℕ}
    (D : unitInterval → W →L[ℝ] Y) (L : unitInterval → (Aux n →L[ℝ] Y))
    {a b : unitInterval} (h : a = b)
    (z : stabilizedKernel (D a) (L a).toLinearMap) :
    (kernelEqOfParam D L h z).1 = z.1 := by
  subst h
  rfl

private theorem stabilizationScalar_param_eq {W Y : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {n : ℕ}
    (D : unitInterval → Locus W Y) (L : unitInterval → (Aux n →L[ℝ] Y))
    {a b : unitInterval} (hab : a = b)
    (hD : (D a).1 = (D b).1)
    (hs_ab : Function.Surjective (stabilizedValue (D b).1 (L a).toLinearMap))
    (hs_b : Function.Surjective (stabilizedValue (D b).1 (L b).toLinearMap))
    (k : DetFrame.Frame (stabilizedKernel (D a).1 (L a).toLinearMap))
    (f : DetFrame.Frame (Aux n))
    (φ : fredholmOrientation (D b).1) :
    φ.val ((stabilizationScalar (D b).1 (D b).2 (L a).toLinearMap hs_ab
        (DetFrame.push k (stabilizedKernelEq hD)) f).symm 1) =
      φ.val ((stabilizationScalar (D b).1 (D b).2 (L b).toLinearMap hs_b
        (DetFrame.push k (kernelEqOfParam (fun x => (D x).1) L hab)) f).symm 1) := by
  subst hab
  have hk : DetFrame.push k (stabilizedKernelEq hD) =
      DetFrame.push k (kernelEqOfParam (fun x => (D x).1) L rfl) := by
    refine Basis.eq_of_apply_eq fun i => ?_
    simp [DetFrame.push, stabilizedKernelEq, kernelEqOfParam]
  rw [hk]

private theorem gluePred_iff_of_isos
    {W₁ Y₁ W₂ Y₂ W₃ Y₃ : Type}
    [NormedAddCommGroup W₁] [NormedSpace ℝ W₁] [NormedAddCommGroup Y₁] [NormedSpace ℝ Y₁]
    [NormedAddCommGroup W₂] [NormedSpace ℝ W₂] [NormedAddCommGroup Y₂] [NormedSpace ℝ Y₂]
    [NormedAddCommGroup W₃] [NormedSpace ℝ W₃] [NormedAddCommGroup Y₃] [NormedSpace ℝ Y₃]
    {n₁ n₂ : ℕ}
    {D₁ D₁₀ : W₁ →L[ℝ] Y₁} {hD₁ : fredholmCondition D₁} {hD₁₀ : fredholmCondition D₁₀}
    {L₁ L₁₀ : Aux n₁ →ₗ[ℝ] Y₁}
    {hs₁ : Function.Surjective (stabilizedValue D₁ L₁)}
    {hs₁₀ : Function.Surjective (stabilizedValue D₁₀ L₁₀)}
    {D₂ D₂₀ : W₂ →L[ℝ] Y₂} {hD₂ : fredholmCondition D₂} {hD₂₀ : fredholmCondition D₂₀}
    {L₂ L₂₀ : Aux n₂ →ₗ[ℝ] Y₂}
    {hs₂ : Function.Surjective (stabilizedValue D₂ L₂)}
    {hs₂₀ : Function.Surjective (stabilizedValue D₂₀ L₂₀)}
    {D₃ D₃₀ : W₃ →L[ℝ] Y₃} {hD₃ : fredholmCondition D₃} {hD₃₀ : fredholmCondition D₃₀}
    {L₃ L₃₀ : Aux (n₁ + n₂) →ₗ[ℝ] Y₃}
    {hs₃ : Function.Surjective (stabilizedValue D₃ L₃)}
    {hs₃₀ : Function.Surjective (stabilizedValue D₃₀ L₃₀)}
    {φ₁ : fredholmOrientation D₁} {φ₁₀ : fredholmOrientation D₁₀}
    {φ₂ : fredholmOrientation D₂} {φ₂₀ : fredholmOrientation D₂₀}
    {φ₃ : fredholmOrientation D₃} {φ₃₀ : fredholmOrientation D₃₀}
    {g : (stabilizedKernel D₁ L₁ × stabilizedKernel D₂ L₂) ≃ₗ[ℝ] stabilizedKernel D₃ L₃}
    {g₀ : (stabilizedKernel D₁₀ L₁₀ × stabilizedKernel D₂₀ L₂₀) ≃ₗ[ℝ] stabilizedKernel D₃₀ L₃₀}
    {V₁ V₂ : Type} [AddCommGroup V₁] [Module ℝ V₁] [AddCommGroup V₂] [Module ℝ V₂]
    (iso₁ : V₁ ≃ₗ[ℝ] stabilizedKernel D₁ L₁) (iso₂ : V₂ ≃ₗ[ℝ] stabilizedKernel D₂ L₂)
    (iso₁₀ : V₁ ≃ₗ[ℝ] stabilizedKernel D₁₀ L₁₀) (iso₂₀ : V₂ ≃ₗ[ℝ] stabilizedKernel D₂₀ L₂₀)
    (htr : ∀ (k₁ : DetFrame.Frame V₁) (f₁ : DetFrame.Frame (Aux n₁))
        (k₂ : DetFrame.Frame V₂) (f₂ : DetFrame.Frame (Aux n₂)),
        (φ₁.val ((stabilizationScalar D₁ hD₁ L₁ hs₁ (DetFrame.push k₁ iso₁) f₁).symm 1) =
          φ₁₀.val ((stabilizationScalar D₁₀ hD₁₀ L₁₀ hs₁₀ (DetFrame.push k₁ iso₁₀) f₁).symm 1)) ∧
        (φ₂.val ((stabilizationScalar D₂ hD₂ L₂ hs₂ (DetFrame.push k₂ iso₂) f₂).symm 1) =
          φ₂₀.val ((stabilizationScalar D₂₀ hD₂₀ L₂₀ hs₂₀ (DetFrame.push k₂ iso₂₀) f₂).symm 1)) ∧
        (φ₃.val ((stabilizationScalar D₃ hD₃ L₃ hs₃
            (joinedFrame g (DetFrame.push k₁ iso₁) (DetFrame.push k₂ iso₂))
            (joinedFrame (auxAddEquiv n₁ n₂) f₁ f₂)).symm 1) =
          φ₃₀.val ((stabilizationScalar D₃₀ hD₃₀ L₃₀ hs₃₀
            (joinedFrame g₀ (DetFrame.push k₁ iso₁₀) (DetFrame.push k₂ iso₂₀))
            (joinedFrame (auxAddEquiv n₁ n₂) f₁ f₂)).symm 1))) :
    (∀ k₁ f₁ k₂ f₂,
      (φ₃.val ((stabilizationScalar D₃ hD₃ L₃ hs₃ (joinedFrame g k₁ k₂)
          (joinedFrame (auxAddEquiv n₁ n₂) f₁ f₂)).symm 1) : ℝ) =
        (-1 : ℝ) ^ ((Module.finrank ℝ (stabilizedKernel D₁ L₁) + n₁) * n₂) *
          ((φ₁.val ((stabilizationScalar D₁ hD₁ L₁ hs₁ k₁ f₁).symm 1) : ℝ) *
           (φ₂.val ((stabilizationScalar D₂ hD₂ L₂ hs₂ k₂ f₂).symm 1) : ℝ))) ↔
    (∀ k₁ f₁ k₂ f₂,
      (φ₃₀.val ((stabilizationScalar D₃₀ hD₃₀ L₃₀ hs₃₀ (joinedFrame g₀ k₁ k₂)
          (joinedFrame (auxAddEquiv n₁ n₂) f₁ f₂)).symm 1) : ℝ) =
        (-1 : ℝ) ^ ((Module.finrank ℝ (stabilizedKernel D₁₀ L₁₀) + n₁) * n₂) *
          ((φ₁₀.val ((stabilizationScalar D₁₀ hD₁₀ L₁₀ hs₁₀ k₁ f₁).symm 1) : ℝ) *
           (φ₂₀.val ((stabilizationScalar D₂₀ hD₂₀ L₂₀ hs₂₀ k₂ f₂).symm 1) : ℝ))) := by
  have hrank : Module.finrank ℝ (stabilizedKernel D₁ L₁) =
      Module.finrank ℝ (stabilizedKernel D₁₀ L₁₀) :=
    (iso₁.symm.trans iso₁₀).finrank_eq
  constructor
  · intro hPt k₁₀ f₁ k₂₀ f₂
    obtain ⟨h1, h2, h3⟩ := htr (DetFrame.push k₁₀ iso₁₀.symm) f₁ (DetFrame.push k₂₀ iso₂₀.symm) f₂
    rw [push_symm_push k₁₀ iso₁₀] at h1 h3
    rw [push_symm_push k₂₀ iso₂₀] at h2 h3
    have hmain := hPt (DetFrame.push (DetFrame.push k₁₀ iso₁₀.symm) iso₁) f₁
      (DetFrame.push (DetFrame.push k₂₀ iso₂₀.symm) iso₂) f₂
    rw [h1, h2, h3, hrank] at hmain
    exact hmain
  · intro hPt₀ k₁t f₁ k₂t f₂
    obtain ⟨h1, h2, h3⟩ := htr (DetFrame.push k₁t iso₁.symm) f₁ (DetFrame.push k₂t iso₂.symm) f₂
    rw [push_symm_push k₁t iso₁] at h1 h3
    rw [push_symm_push k₂t iso₂] at h2 h3
    have hmain := hPt₀ (DetFrame.push (DetFrame.push k₁t iso₁.symm) iso₁₀) f₁
      (DetFrame.push (DetFrame.push k₂t iso₂.symm) iso₂₀) f₂
    rw [h1, h2, h3, hrank]
    exact hmain

private theorem push_stabilizedKernelEq_symm {W Y : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {D₁ D₂ : W →L[ℝ] Y} (h : D₁ = D₂)
    {n : ℕ} (L : Aux n →ₗ[ℝ] Y) (k : DetFrame.Frame (stabilizedKernel D₁ L)) :
    DetFrame.push (DetFrame.push k (stabilizedKernelEq h)) (stabilizedKernelEq h.symm) = k := by
  subst h
  refine Basis.eq_of_apply_eq fun i => ?_
  simp [DetFrame.push, stabilizedKernelEq]

end Helpers

section Main

private def kernelGlueEquiv {T : FloerTarget} {p q r : FloerEnd T} {k : ℕ} {δ : ℝ}
    {m₁ m₁' : FloerModelledDatum T p q k δ}
    {m₂ m₂' : FloerModelledDatum T q r k δ}
    {d₀ : FloerGluingDiagram m₁ m₂} {S₀ : FloerStabilization d₀}
    {κ₀ : (stabilizedKernel m₁.op S₀.L₁ × stabilizedKernel m₂.op S₀.L₂) ≃ₗ[ℝ]
      stabilizedKernel d₀.glued.op S₀.L₃}
    {d₁ : FloerGluingDiagram m₁' m₂'} {S₁ : FloerStabilization d₁}
    {κ₁ : (stabilizedKernel m₁'.op S₁.L₁ × stabilizedKernel m₂'.op S₁.L₂) ≃ₗ[ℝ]
      stabilizedKernel d₁.glued.op S₁.L₃}
    {t₁ : FloerTransport m₁ m₁'} {t₂ : FloerTransport m₂ m₂'}
    {t₃ : FloerTransport d₀.glued d₁.glued}
    (F : FloerGluingKernelFamily d₀ S₀ κ₀ d₁ S₁ κ₁ t₁ t₂ t₃) (t : unitInterval) :
    (stabilizedKernel (t₁.path t).1 (F.L₁ t).toLinearMap ×
     stabilizedKernel (t₂.path t).1 (F.L₂ t).toLinearMap) ≃ₗ[ℝ]
      stabilizedKernel (t₃.path t).1 (F.L₃ t).toLinearMap :=
  LinearEquiv.ofBijective
    { toFun := fun z => ⟨F.G t (z.1.1, z.2.1), F.G_maps t z.1 z.2⟩
      map_add' := fun a b => Subtype.ext (by simpa using map_add (F.G t) (a.1.1, a.2.1) (b.1.1, b.2.1))
      map_smul' := fun c a => Subtype.ext (by simpa using map_smul (F.G t) c (a.1.1, a.2.1)) }
    (F.G_bijective t)

private def gluePred {T : FloerTarget} {p q r : FloerEnd T} {k : ℕ} {δ : ℝ}
    {m₁ m₁' : FloerModelledDatum T p q k δ}
    {m₂ m₂' : FloerModelledDatum T q r k δ}
    {d₀ : FloerGluingDiagram m₁ m₂} {S₀ : FloerStabilization d₀}
    {κ₀ : (stabilizedKernel m₁.op S₀.L₁ × stabilizedKernel m₂.op S₀.L₂) ≃ₗ[ℝ]
      stabilizedKernel d₀.glued.op S₀.L₃}
    {d₁ : FloerGluingDiagram m₁' m₂'} {S₁ : FloerStabilization d₁}
    {κ₁ : (stabilizedKernel m₁'.op S₁.L₁ × stabilizedKernel m₂'.op S₁.L₂) ≃ₗ[ℝ]
      stabilizedKernel d₁.glued.op S₁.L₃}
    {t₁ : FloerTransport m₁ m₁'} {t₂ : FloerTransport m₂ m₂'}
    {t₃ : FloerTransport d₀.glued d₁.glued}
    (F : FloerGluingKernelFamily d₀ S₀ κ₀ d₁ S₁ κ₁ t₁ t₂ t₃)
    (φ₁ : ∀ t : unitInterval, fredholmOrientation (t₁.path t).1)
    (φ₂ : ∀ t : unitInterval, fredholmOrientation (t₂.path t).1)
    (φ₃ : ∀ t : unitInterval, fredholmOrientation (t₃.path t).1)
    (t : unitInterval) : Prop :=
  ∀ (k₁ : DetFrame.Frame (stabilizedKernel (t₁.path t).1 (F.L₁ t).toLinearMap))
    (f₁ : DetFrame.Frame (Aux F.n₁))
    (k₂ : DetFrame.Frame (stabilizedKernel (t₂.path t).1 (F.L₂ t).toLinearMap))
    (f₂ : DetFrame.Frame (Aux F.n₂)),
    ((φ₃ t).val ((stabilizationScalar (t₃.path t).1 (t₃.path t).2 (F.L₃ t).toLinearMap (F.surj₃ t)
        (joinedFrame (kernelGlueEquiv F t) k₁ k₂) (joinedFrame (auxAddEquiv F.n₁ F.n₂) f₁ f₂)).symm 1) : ℝ)
      = (-1 : ℝ) ^ ((Module.finrank ℝ (stabilizedKernel (t₁.path t).1 (F.L₁ t).toLinearMap) +
          F.n₁) * F.n₂)
        * (((φ₁ t).val ((stabilizationScalar (t₁.path t).1 (t₁.path t).2 (F.L₁ t).toLinearMap
            (F.surj₁ t) k₁ f₁).symm 1) : ℝ)
          * ((φ₂ t).val ((stabilizationScalar (t₂.path t).1 (t₂.path t).2 (F.L₂ t).toLinearMap
            (F.surj₂ t) k₂ f₂).symm 1) : ℝ))

private theorem gluePred_locally_constant (h : PathLifting)
    {T : FloerTarget} {p q r : FloerEnd T} {k : ℕ} {δ : ℝ}
    {m₁ m₁' : FloerModelledDatum T p q k δ}
    {m₂ m₂' : FloerModelledDatum T q r k δ}
    {d₀ : FloerGluingDiagram m₁ m₂} {S₀ : FloerStabilization d₀}
    {κ₀ : (stabilizedKernel m₁.op S₀.L₁ × stabilizedKernel m₂.op S₀.L₂) ≃ₗ[ℝ]
      stabilizedKernel d₀.glued.op S₀.L₃}
    {d₁ : FloerGluingDiagram m₁' m₂'} {S₁ : FloerStabilization d₁}
    {κ₁ : (stabilizedKernel m₁'.op S₁.L₁ × stabilizedKernel m₂'.op S₁.L₂) ≃ₗ[ℝ]
      stabilizedKernel d₁.glued.op S₁.L₃}
    {t₁ : FloerTransport m₁ m₁'} {t₂ : FloerTransport m₂ m₂'}
    {t₃ : FloerTransport d₀.glued d₁.glued}
    (F : FloerGluingKernelFamily d₀ S₀ κ₀ d₁ S₁ κ₁ t₁ t₂ t₃)
    (u₁ : unitInterval → IntegralTotal t₁.W t₁.Y)
    (hu₁_cont : @Continuous unitInterval (IntegralTotal t₁.W t₁.Y) _
      (integralTopology t₁.W t₁.Y) u₁)
    (hu₁_proj : ∀ t, (u₁ t).1 = t₁.path t)
    (u₂ : unitInterval → IntegralTotal t₂.W t₂.Y)
    (hu₂_cont : @Continuous unitInterval (IntegralTotal t₂.W t₂.Y) _
      (integralTopology t₂.W t₂.Y) u₂)
    (hu₂_proj : ∀ t, (u₂ t).1 = t₂.path t)
    (u₃ : unitInterval → IntegralTotal t₃.W t₃.Y)
    (hu₃_cont : @Continuous unitInterval (IntegralTotal t₃.W t₃.Y) _
      (integralTopology t₃.W t₃.Y) u₃)
    (hu₃_proj : ∀ t, (u₃ t).1 = t₃.path t) :
    let φ₁ : ∀ t : unitInterval, fredholmOrientation (t₁.path t).1 := fun t =>
      orientCast (congrArg Subtype.val (hu₁_proj t)) (u₁ t).2
    let φ₂ : ∀ t : unitInterval, fredholmOrientation (t₂.path t).1 := fun t =>
      orientCast (congrArg Subtype.val (hu₂_proj t)) (u₂ t).2
    let φ₃ : ∀ t : unitInterval, fredholmOrientation (t₃.path t).1 := fun t =>
      orientCast (congrArg Subtype.val (hu₃_proj t)) (u₃ t).2
    ∀ t₀ : unitInterval, ∃ U : Set unitInterval, IsOpen U ∧ t₀ ∈ U ∧
      ∀ t ∈ U, gluePred F φ₁ φ₂ φ₃ t ↔ gluePred F φ₁ φ₂ φ₃ t₀ := by
  intro φ₁ φ₂ φ₃ t₀
  letI := integralTopology t₁.W t₁.Y
  letI := integralTopology t₂.W t₂.Y
  letI := integralTopology t₃.W t₃.Y
  let g := kernelGlueEquiv F
  obtain ⟨Q₁, hQ₁⟩ := Correction.exists_right_inverse (t₁.path t₀).1 (t₁.path t₀).2
    (F.L₁ t₀).toLinearMap (F.surj₁ t₀)
  obtain ⟨Q₂, hQ₂⟩ := Correction.exists_right_inverse (t₂.path t₀).1 (t₂.path t₀).2
    (F.L₂ t₀).toLinearMap (F.surj₂ t₀)
  let A₁ : unitInterval → (Aux F.n₁ × t₁.W →L[ℝ] t₁.Y) := fun t =>
    augmented (t₁.path t).1 (F.L₁ t).toLinearMap
  let A₂ : unitInterval → (Aux F.n₂ × t₂.W →L[ℝ] t₂.Y) := fun t =>
    augmented (t₂.path t).1 (F.L₂ t).toLinearMap
  have hA₁_cont : Continuous A₁ :=
    continuous_augmented_varying (fun t => (t₁.path t).1)
      (continuous_subtype_val.comp t₁.path.continuous) F.L₁ F.continuous_L₁
  have hA₂_cont : Continuous A₂ :=
    continuous_augmented_varying (fun t => (t₂.path t).1)
      (continuous_subtype_val.comp t₂.path.continuous) F.L₂ F.continuous_L₂
  have hO₁ : IsOpen {t : unitInterval | CanCorrect (A₁ t) Q₁} :=
    (Correction.isOpen_canCorrect (W := Aux F.n₁ × t₁.W) (Y := t₁.Y)).preimage
      (hA₁_cont.prod_mk continuous_const)
  have hO₂ : IsOpen {t : unitInterval | CanCorrect (A₂ t) Q₂} :=
    (Correction.isOpen_canCorrect (W := Aux F.n₂ × t₂.W) (Y := t₂.Y)).preimage
      (hA₂_cont.prod_mk continuous_const)
  have hmem0 : t₀ ∈ {t : unitInterval | CanCorrect (A₁ t) Q₁} ∩
      {t : unitInterval | CanCorrect (A₂ t) Q₂} :=
    ⟨hQ₁.canCorrect, hQ₂.canCorrect⟩
  obtain ⟨ε, hε_pos, hε_sub⟩ := Metric.isOpen_iff.mp (hO₁.inter hO₂) t₀ hmem0
  refine ⟨Metric.ball t₀ ε, Metric.isOpen_ball, Metric.mem_ball_self hε_pos, fun t ht => ?_⟩
  have hdist_lt : |(t : ℝ) - (t₀ : ℝ)| < ε := by
    simpa [Subtype.dist_eq, Real.dist_eq] using Metric.mem_ball.mp ht
  have hseg_can : ∀ s : unitInterval,
      CanCorrect (A₁ (segMap t₀ t s)) Q₁ ∧ CanCorrect (A₂ (segMap t₀ t s)) Q₂ := fun s => by
    apply hε_sub
    rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
    exact (segMap_dist_le t₀ t s).trans_lt hdist_lt
  have hcan₁ : ∀ s, CanCorrect (A₁ (segMap t₀ t s)) Q₁ := fun s => (hseg_can s).1
  have hcan₂ : ∀ s, CanCorrect (A₂ (segMap t₀ t s)) Q₂ := fun s => (hseg_can s).2
  let V₁ := stabilizedKernel (t₁.path t₀).1 (F.L₁ t₀).toLinearMap
  let V₂ := stabilizedKernel (t₂.path t₀).1 (F.L₂ t₀).toLinearMap
  haveI : FiniteDimensional ℝ V₁ :=
    Correction.finiteDimensional_ker_augmented (t₁.path t₀).1 (t₁.path t₀).2 (F.L₁ t₀).toLinearMap
  haveI : FiniteDimensional ℝ V₂ :=
    Correction.finiteDimensional_ker_augmented (t₂.path t₀).1 (t₂.path t₀).2 (F.L₂ t₀).toLinearMap
  let Ψ₁ : unitInterval → (V₁ →L[ℝ] Aux F.n₁ × t₁.W) := fun s =>
    (project (A₁ (segMap t₀ t s)) (correct (A₁ (segMap t₀ t s)) Q₁)).comp
      (LinearMap.ker (stabilizedValue (t₁.path t₀).1 (F.L₁ t₀).toLinearMap)).subtypeL
  let Ψ₂ : unitInterval → (V₂ →L[ℝ] Aux F.n₂ × t₂.W) := fun s =>
    (project (A₂ (segMap t₀ t s)) (correct (A₂ (segMap t₀ t s)) Q₂)).comp
      (LinearMap.ker (stabilizedValue (t₂.path t₀).1 (F.L₂ t₀).toLinearMap)).subtypeL
  have hΨ₁_cont : Continuous Ψ₁ := by
    have hproj := (Correction.continuousOn_project (W := Aux F.n₁ × t₁.W) (Y := t₁.Y)).comp_continuous
      ((hA₁_cont.comp (continuous_segMap t₀ t)).prod_mk continuous_const) hcan₁
    exact hproj.clm_comp continuous_const
  have hΨ₂_cont : Continuous Ψ₂ := by
    have hproj := (Correction.continuousOn_project (W := Aux F.n₂ × t₂.W) (Y := t₂.Y)).comp_continuous
      ((hA₂_cont.comp (continuous_segMap t₀ t)).prod_mk continuous_const) hcan₂
    exact hproj.clm_comp continuous_const
  have hΨ₁_mem : ∀ s v, Ψ₁ s v ∈ LinearMap.ker
      (stabilizedValue ((subPath t₁.path t₀ t s).1) (F.L₁ (segMap t₀ t s)).toLinearMap) :=
    fun s v => (hcan₁ s).split.project_mem v.1
  have hΨ₂_mem : ∀ s v, Ψ₂ s v ∈ LinearMap.ker
      (stabilizedValue ((subPath t₂.path t₀ t s).1) (F.L₂ (segMap t₀ t s)).toLinearMap) :=
    fun s v => (hcan₂ s).split.project_mem v.1
  have hΨ₁_bij : ∀ s, Function.Bijective (fun v : V₁ =>
      (⟨Ψ₁ s v, hΨ₁_mem s v⟩ :
        stabilizedKernel (subPath t₁.path t₀ t s).1 (F.L₁ (segMap t₀ t s)).toLinearMap)) := by
    intro s
    have heq : (fun v : V₁ =>
        (⟨Ψ₁ s v, hΨ₁_mem s v⟩ :
          stabilizedKernel (subPath t₁.path t₀ t s).1 (F.L₁ (segMap t₀ t s)).toLinearMap)) =
        ((augKerEquiv (t₁.path t₀).1 (F.L₁ t₀).toLinearMap).symm.trans
          ((kernelChange hQ₁.canCorrect (hcan₁ s)).trans
            (augKerEquiv (subPath t₁.path t₀ t s).1 (F.L₁ (segMap t₀ t s)).toLinearMap))) :=
      funext fun _ => rfl
    rw [heq]
    exact LinearEquiv.bijective _
  have hΨ₂_bij : ∀ s, Function.Bijective (fun v : V₂ =>
      (⟨Ψ₂ s v, hΨ₂_mem s v⟩ :
        stabilizedKernel (subPath t₂.path t₀ t s).1 (F.L₂ (segMap t₀ t s)).toLinearMap)) := by
    intro s
    have heq : (fun v : V₂ =>
        (⟨Ψ₂ s v, hΨ₂_mem s v⟩ :
          stabilizedKernel (subPath t₂.path t₀ t s).1 (F.L₂ (segMap t₀ t s)).toLinearMap)) =
        ((augKerEquiv (t₂.path t₀).1 (F.L₂ t₀).toLinearMap).symm.trans
          ((kernelChange hQ₂.canCorrect (hcan₂ s)).trans
            (augKerEquiv (subPath t₂.path t₀ t s).1 (F.L₂ (segMap t₀ t s)).toLinearMap))) :=
      funext fun _ => rfl
    rw [heq]
    exact LinearEquiv.bijective _
  let Ψ₃ : unitInterval → ((V₁ × V₂) →L[ℝ] Aux (F.n₁ + F.n₂) × t₃.W) := fun s =>
    (F.G (segMap t₀ t s)).comp ((Ψ₁ s).prodMap (Ψ₂ s))
  have hΨ₃_cont : Continuous Ψ₃ :=
    (F.continuous_G.comp (continuous_segMap t₀ t)).clm_comp
      (continuous_prodMap_clm Ψ₁ hΨ₁_cont Ψ₂ hΨ₂_cont)
  have hΨ₃_mem : ∀ s (v : V₁ × V₂), Ψ₃ s v ∈ LinearMap.ker
      (stabilizedValue ((subPath t₃.path t₀ t s).1) (F.L₃ (segMap t₀ t s)).toLinearMap) :=
    fun s v => F.G_maps (segMap t₀ t s) ⟨Ψ₁ s v.1, hΨ₁_mem s v.1⟩ ⟨Ψ₂ s v.2, hΨ₂_mem s v.2⟩
  let e₁ : ∀ s, V₁ ≃ₗ[ℝ]
      stabilizedKernel (subPath t₁.path t₀ t s).1 (F.L₁ (segMap t₀ t s)).toLinearMap := fun s =>
    LinearEquiv.ofBijective ((Ψ₁ s).toLinearMap.codRestrict _ (hΨ₁_mem s)) (hΨ₁_bij s)
  let e₂ : ∀ s, V₂ ≃ₗ[ℝ]
      stabilizedKernel (subPath t₂.path t₀ t s).1 (F.L₂ (segMap t₀ t s)).toLinearMap := fun s =>
    LinearEquiv.ofBijective ((Ψ₂ s).toLinearMap.codRestrict _ (hΨ₂_mem s)) (hΨ₂_bij s)
  have hΨ₃_bij : ∀ s, Function.Bijective (fun v : V₁ × V₂ =>
      (⟨Ψ₃ s v, hΨ₃_mem s v⟩ :
        stabilizedKernel (subPath t₃.path t₀ t s).1 (F.L₃ (segMap t₀ t s)).toLinearMap)) := by
    intro s
    have heq : (fun v : V₁ × V₂ =>
        (⟨Ψ₃ s v, hΨ₃_mem s v⟩ :
          stabilizedKernel (subPath t₃.path t₀ t s).1 (F.L₃ (segMap t₀ t s)).toLinearMap)) =
        (((e₁ s).prod (e₂ s)).trans (g (segMap t₀ t s))) :=
      funext fun _ => rfl
    rw [heq]
    exact LinearEquiv.bijective _
  let e₃ : ∀ s, (V₁ × V₂) ≃ₗ[ℝ]
      stabilizedKernel (subPath t₃.path t₀ t s).1 (F.L₃ (segMap t₀ t s)).toLinearMap := fun s =>
    LinearEquiv.ofBijective ((Ψ₃ s).toLinearMap.codRestrict _ (hΨ₃_mem s)) (hΨ₃_bij s)
  have h0_eq : segMap t₀ t 0 = t₀ := segMap_zero t₀ t
  have h1_eq : segMap t₀ t 1 = t := segMap_one t₀ t
  have htr1 : ∀ (k₁ : DetFrame.Frame V₁) (f₁ : DetFrame.Frame (Aux F.n₁)),
      (φ₁ t).val
        ((stabilizationScalar (t₁.path t).1 (t₁.path t).2 (F.L₁ (segMap t₀ t 1)).toLinearMap
            (by rw [h1_eq]; exact F.surj₁ t)
            (DetFrame.push k₁ ((e₁ 1).trans (stabilizedKernelEq (congrArg Subtype.val (subPath t₁.path t₀ t).target)))) f₁).symm 1)
        = (φ₁ t₀).val
            ((stabilizationScalar (t₁.path t₀).1 (t₁.path t₀).2 (F.L₁ (segMap t₀ t 0)).toLinearMap
                (by rw [h0_eq]; exact F.surj₁ t₀)
                (DetFrame.push k₁ ((e₁ 0).trans (stabilizedKernelEq (congrArg Subtype.val (subPath t₁.path t₀ t).source)))) f₁).symm 1) := by
    intro k₁ f₁
    have hT := transport_along_stabilization h (subPath t₁.path t₀ t)
      (fun s => F.L₁ (segMap t₀ t s)) (F.continuous_L₁.comp (continuous_segMap t₀ t))
      (fun s => F.surj₁ (segMap t₀ t s)) Ψ₁ hΨ₁_cont hΨ₁_mem hΨ₁_bij k₁ f₁ (e₁ 0) (e₁ 1)
      (det_symm_comp_self (e₁ 0)) (det_symm_comp_self (e₁ 1))
      (by dsimp only; rw [h0_eq]; exact F.surj₁ t₀) (by dsimp only; rw [h1_eq]; exact F.surj₁ t) (φ₁ t₀)
    rwa [pathTransport_subPath h t₁.path u₁ hu₁_cont hu₁_proj t₀ t] at hT
  have htr2 : ∀ (k₂ : DetFrame.Frame V₂) (f₂ : DetFrame.Frame (Aux F.n₂)),
      (φ₂ t).val
        ((stabilizationScalar (t₂.path t).1 (t₂.path t).2 (F.L₂ (segMap t₀ t 1)).toLinearMap
            (by rw [h1_eq]; exact F.surj₂ t)
            (DetFrame.push k₂ ((e₂ 1).trans (stabilizedKernelEq (congrArg Subtype.val (subPath t₂.path t₀ t).target)))) f₂).symm 1)
        = (φ₂ t₀).val
            ((stabilizationScalar (t₂.path t₀).1 (t₂.path t₀).2 (F.L₂ (segMap t₀ t 0)).toLinearMap
                (by rw [h0_eq]; exact F.surj₂ t₀)
                (DetFrame.push k₂ ((e₂ 0).trans (stabilizedKernelEq (congrArg Subtype.val (subPath t₂.path t₀ t).source)))) f₂).symm 1) := by
    intro k₂ f₂
    have hT := transport_along_stabilization h (subPath t₂.path t₀ t)
      (fun s => F.L₂ (segMap t₀ t s)) (F.continuous_L₂.comp (continuous_segMap t₀ t))
      (fun s => F.surj₂ (segMap t₀ t s)) Ψ₂ hΨ₂_cont hΨ₂_mem hΨ₂_bij k₂ f₂ (e₂ 0) (e₂ 1)
      (det_symm_comp_self (e₂ 0)) (det_symm_comp_self (e₂ 1))
      (by dsimp only; rw [h0_eq]; exact F.surj₂ t₀) (by dsimp only; rw [h1_eq]; exact F.surj₂ t) (φ₂ t₀)
    rwa [pathTransport_subPath h t₂.path u₂ hu₂_cont hu₂_proj t₀ t] at hT
  have htr3 : ∀ (k₁ : DetFrame.Frame V₁) (k₂ : DetFrame.Frame V₂)
      (f₁ : DetFrame.Frame (Aux F.n₁)) (f₂ : DetFrame.Frame (Aux F.n₂)),
      (φ₃ t).val
        ((stabilizationScalar (t₃.path t).1 (t₃.path t).2 (F.L₃ (segMap t₀ t 1)).toLinearMap
            (by rw [h1_eq]; exact F.surj₃ t)
            (DetFrame.push (joinedFrame (LinearEquiv.refl ℝ (V₁ × V₂)) k₁ k₂)
              ((e₃ 1).trans (stabilizedKernelEq (congrArg Subtype.val (subPath t₃.path t₀ t).target))))
            (joinedFrame (auxAddEquiv F.n₁ F.n₂) f₁ f₂)).symm 1)
        = (φ₃ t₀).val
            ((stabilizationScalar (t₃.path t₀).1 (t₃.path t₀).2 (F.L₃ (segMap t₀ t 0)).toLinearMap
                (by rw [h0_eq]; exact F.surj₃ t₀)
                (DetFrame.push (joinedFrame (LinearEquiv.refl ℝ (V₁ × V₂)) k₁ k₂)
                  ((e₃ 0).trans (stabilizedKernelEq (congrArg Subtype.val (subPath t₃.path t₀ t).source))))
                (joinedFrame (auxAddEquiv F.n₁ F.n₂) f₁ f₂)).symm 1) := by
    intro k₁ k₂ f₁ f₂
    have hT := transport_along_stabilization h (subPath t₃.path t₀ t)
      (fun s => F.L₃ (segMap t₀ t s)) (F.continuous_L₃.comp (continuous_segMap t₀ t))
      (fun s => F.surj₃ (segMap t₀ t s)) Ψ₃ hΨ₃_cont hΨ₃_mem hΨ₃_bij
      (joinedFrame (LinearEquiv.refl ℝ (V₁ × V₂)) k₁ k₂)
      (joinedFrame (auxAddEquiv F.n₁ F.n₂) f₁ f₂) (e₃ 0) (e₃ 1)
      (det_symm_comp_self (e₃ 0)) (det_symm_comp_self (e₃ 1))
      (by dsimp only; rw [h0_eq]; exact F.surj₃ t₀) (by dsimp only; rw [h1_eq]; exact F.surj₃ t) (φ₃ t₀)
    rwa [pathTransport_subPath h t₃.path u₃ hu₃_cont hu₃_proj t₀ t] at hT
  let iso₁ : V₁ ≃ₗ[ℝ] stabilizedKernel (t₁.path t).1 (F.L₁ t).toLinearMap :=
    (e₁ 1).trans (kernelEqOfParam (fun x => (t₁.path x).1) F.L₁ h1_eq)
  let iso₂ : V₂ ≃ₗ[ℝ] stabilizedKernel (t₂.path t).1 (F.L₂ t).toLinearMap :=
    (e₂ 1).trans (kernelEqOfParam (fun x => (t₂.path x).1) F.L₂ h1_eq)
  let iso₁₀ : V₁ ≃ₗ[ℝ] V₁ :=
    (e₁ 0).trans (kernelEqOfParam (fun x => (t₁.path x).1) F.L₁ h0_eq)
  let iso₂₀ : V₂ ≃ₗ[ℝ] V₂ :=
    (e₂ 0).trans (kernelEqOfParam (fun x => (t₂.path x).1) F.L₂ h0_eq)
  let iso₃ : (V₁ × V₂) ≃ₗ[ℝ] stabilizedKernel (t₃.path t).1 (F.L₃ t).toLinearMap :=
    (e₃ 1).trans (kernelEqOfParam (fun x => (t₃.path x).1) F.L₃ h1_eq)
  let iso₃₀ : (V₁ × V₂) ≃ₗ[ℝ] stabilizedKernel (t₃.path t₀).1 (F.L₃ t₀).toLinearMap :=
    (e₃ 0).trans (kernelEqOfParam (fun x => (t₃.path x).1) F.L₃ h0_eq)
  have hiso₃ : ∀ v₁ v₂, iso₃ (v₁, v₂) = g t (iso₁ v₁, iso₂ v₂) := fun v₁ v₂ => by
    apply Subtype.ext
    change (kernelEqOfParam (fun x => (t₃.path x).1) F.L₃ h1_eq (e₃ 1 (v₁, v₂))).1 =
      F.G t ((kernelEqOfParam (fun x => (t₁.path x).1) F.L₁ h1_eq (e₁ 1 v₁)).1,
             (kernelEqOfParam (fun x => (t₂.path x).1) F.L₂ h1_eq (e₂ 1 v₂)).1)
    rw [kernelEqOfParam_val, kernelEqOfParam_val, kernelEqOfParam_val]
    exact congrArg (fun x => F.G x ((e₁ 1 v₁).1, (e₂ 1 v₂).1)) h1_eq
  have hiso₃₀ : ∀ v₁ v₂, iso₃₀ (v₁, v₂) = g t₀ (iso₁₀ v₁, iso₂₀ v₂) := fun v₁ v₂ => by
    apply Subtype.ext
    change (kernelEqOfParam (fun x => (t₃.path x).1) F.L₃ h0_eq (e₃ 0 (v₁, v₂))).1 =
      F.G t₀ ((kernelEqOfParam (fun x => (t₁.path x).1) F.L₁ h0_eq (e₁ 0 v₁)).1,
              (kernelEqOfParam (fun x => (t₂.path x).1) F.L₂ h0_eq (e₂ 0 v₂)).1)
    rw [kernelEqOfParam_val, kernelEqOfParam_val, kernelEqOfParam_val]
    exact congrArg (fun x => F.G x ((e₁ 0 v₁).1, (e₂ 0 v₂).1)) h0_eq
  have htr_equiv : ∀ (k₁ : DetFrame.Frame V₁) (f₁ : DetFrame.Frame (Aux F.n₁))
      (k₂ : DetFrame.Frame V₂) (f₂ : DetFrame.Frame (Aux F.n₂)),
      ((φ₁ t).val ((stabilizationScalar (t₁.path t).1 (t₁.path t).2 (F.L₁ t).toLinearMap
          (F.surj₁ t) (DetFrame.push k₁ iso₁) f₁).symm 1) =
        (φ₁ t₀).val ((stabilizationScalar (t₁.path t₀).1 (t₁.path t₀).2 (F.L₁ t₀).toLinearMap
          (F.surj₁ t₀) (DetFrame.push k₁ iso₁₀) f₁).symm 1)) ∧
      ((φ₂ t).val ((stabilizationScalar (t₂.path t).1 (t₂.path t).2 (F.L₂ t).toLinearMap
          (F.surj₂ t) (DetFrame.push k₂ iso₂) f₂).symm 1) =
        (φ₂ t₀).val ((stabilizationScalar (t₂.path t₀).1 (t₂.path t₀).2 (F.L₂ t₀).toLinearMap
          (F.surj₂ t₀) (DetFrame.push k₂ iso₂₀) f₂).symm 1)) ∧
      ((φ₃ t).val ((stabilizationScalar (t₃.path t).1 (t₃.path t).2 (F.L₃ t).toLinearMap
          (F.surj₃ t) (joinedFrame (g t) (DetFrame.push k₁ iso₁) (DetFrame.push k₂ iso₂))
          (joinedFrame (auxAddEquiv F.n₁ F.n₂) f₁ f₂)).symm 1) =
        (φ₃ t₀).val ((stabilizationScalar (t₃.path t₀).1 (t₃.path t₀).2 (F.L₃ t₀).toLinearMap
          (F.surj₃ t₀) (joinedFrame (g t₀) (DetFrame.push k₁ iso₁₀) (DetFrame.push k₂ iso₂₀))
          (joinedFrame (auxAddEquiv F.n₁ F.n₂) f₁ f₂)).symm 1)) := by
    intro k₁ f₁ k₂ f₂
    refine ⟨?_, ?_, ?_⟩
    · have h1 := htr1 k₁ f₁
      rw [← push_push_frame k₁ (e₁ 1), ← push_push_frame k₁ (e₁ 0)] at h1
      rw [stabilizationScalar_param_eq (fun x => t₁.path x) F.L₁ h1_eq _ _ (F.surj₁ t) _ f₁ (φ₁ t),
          stabilizationScalar_param_eq (fun x => t₁.path x) F.L₁ h0_eq _ _ (F.surj₁ t₀) _ f₁ (φ₁ t₀),
          push_push_frame, push_push_frame] at h1
      exact h1
    · have h2 := htr2 k₂ f₂
      rw [← push_push_frame k₂ (e₂ 1), ← push_push_frame k₂ (e₂ 0)] at h2
      rw [stabilizationScalar_param_eq (fun x => t₂.path x) F.L₂ h1_eq _ _ (F.surj₂ t) _ f₂ (φ₂ t),
          stabilizationScalar_param_eq (fun x => t₂.path x) F.L₂ h0_eq _ _ (F.surj₂ t₀) _ f₂ (φ₂ t₀),
          push_push_frame, push_push_frame] at h2
      exact h2
    · have h3 := htr3 k₁ k₂ f₁ f₂
      rw [← push_push_frame _ (e₃ 1), ← push_push_frame _ (e₃ 0)] at h3
      rw [stabilizationScalar_param_eq (fun x => t₃.path x) F.L₃ h1_eq _ _ (F.surj₃ t) _ _ (φ₃ t),
          stabilizationScalar_param_eq (fun x => t₃.path x) F.L₃ h0_eq _ _ (F.surj₃ t₀) _ _ (φ₃ t₀),
          push_push_frame, push_push_frame] at h3
      have hp3 := push_joinedFrame iso₁ iso₂ iso₃ (LinearEquiv.refl ℝ (V₁ × V₂)) (g t)
        hiso₃ k₁ k₂
      have hp3₀ := push_joinedFrame iso₁₀ iso₂₀ iso₃₀ (LinearEquiv.refl ℝ (V₁ × V₂)) (g t₀)
        hiso₃₀ k₁ k₂
      rw [hp3, hp3₀] at h3
      exact h3
  exact gluePred_iff_of_isos iso₁ iso₂ iso₁₀ iso₂₀ htr_equiv

private theorem gluePred_zero
    {T : FloerTarget} {p q r : FloerEnd T} {k : ℕ} {δ : ℝ}
    {m₁ m₁' : FloerModelledDatum T p q k δ}
    {m₂ m₂' : FloerModelledDatum T q r k δ}
    {d₀ : FloerGluingDiagram m₁ m₂} {S₀ : FloerStabilization d₀}
    {κ₀ : (stabilizedKernel m₁.op S₀.L₁ × stabilizedKernel m₂.op S₀.L₂) ≃ₗ[ℝ]
      stabilizedKernel d₀.glued.op S₀.L₃}
    {d₁ : FloerGluingDiagram m₁' m₂'} {S₁ : FloerStabilization d₁}
    {κ₁ : (stabilizedKernel m₁'.op S₁.L₁ × stabilizedKernel m₂'.op S₁.L₂) ≃ₗ[ℝ]
      stabilizedKernel d₁.glued.op S₁.L₃}
    {t₁ : FloerTransport m₁ m₁'} {t₂ : FloerTransport m₂ m₂'}
    {t₃ : FloerTransport d₀.glued d₁.glued}
    (F : FloerGluingKernelFamily d₀ S₀ κ₀ d₁ S₁ κ₁ t₁ t₂ t₃)
    (Φ₀ : (fredholmOrientation m₁.op ⊗[ℤ] fredholmOrientation m₂.op) ≃ₗ[ℤ]
      fredholmOrientation d₀.glued.op)
    (hΦ₀ : FloerGluingFormula d₀ S₀ κ₀ Φ₀)
    (x₁ : fredholmOrientation m₁.op) (x₂ : fredholmOrientation m₂.op)
    (φ₁ : ∀ t : unitInterval, fredholmOrientation (t₁.path t).1)
    (φ₂ : ∀ t : unitInterval, fredholmOrientation (t₂.path t).1)
    (φ₃ : ∀ t : unitInterval, fredholmOrientation (t₃.path t).1)
    (hφ₁0 : φ₁ 0 = orientCast (congrArg Subtype.val t₁.path.source).symm
      (t₁.conj.orientation m₁.op t₁.entry t₁.exit m₁.fredholm x₁))
    (hφ₂0 : φ₂ 0 = orientCast (congrArg Subtype.val t₂.path.source).symm
      (t₂.conj.orientation m₂.op t₂.entry t₂.exit m₂.fredholm x₂))
    (hφ₃0 : φ₃ 0 = orientCast (congrArg Subtype.val t₃.path.source).symm
      (t₃.conj.orientation d₀.glued.op t₃.entry t₃.exit d₀.glued.fredholm (Φ₀ (x₁ ⊗ₜ[ℤ] x₂)))) :
    gluePred F φ₁ φ₂ φ₃ 0 := by
  let φ₁₀ : fredholmOrientation (conjugated m₁.op t₁.entry t₁.exit) :=
    t₁.conj.orientation m₁.op t₁.entry t₁.exit m₁.fredholm x₁
  let φ₂₀ : fredholmOrientation (conjugated m₂.op t₂.entry t₂.exit) :=
    t₂.conj.orientation m₂.op t₂.entry t₂.exit m₂.fredholm x₂
  let φ₃₀ : fredholmOrientation (conjugated d₀.glued.op t₃.entry t₃.exit) :=
    t₃.conj.orientation d₀.glued.op t₃.entry t₃.exit d₀.glued.fredholm (Φ₀ (x₁ ⊗ₜ[ℤ] x₂))
  let g := kernelGlueEquiv F
  intro k₁ f₁ k₂ f₂
  have hsrc₁ : (t₁.path 0).1 = conjugated m₁.op t₁.entry t₁.exit :=
    congrArg Subtype.val t₁.path.source
  have hsrc₂ : (t₂.path 0).1 = conjugated m₂.op t₂.entry t₂.exit :=
    congrArg Subtype.val t₂.path.source
  have hsrc₃ : (t₃.path 0).1 = conjugated d₀.glued.op t₃.entry t₃.exit :=
    congrArg Subtype.val t₃.path.source
  have hs₁0 : Function.Surjective (stabilizedValue (conjugated m₁.op t₁.entry t₁.exit)
      (F.L₁ 0).toLinearMap) := hsrc₁ ▸ F.surj₁ 0
  have hs₂0 : Function.Surjective (stabilizedValue (conjugated m₂.op t₂.entry t₂.exit)
      (F.L₂ 0).toLinearMap) := hsrc₂ ▸ F.surj₂ 0
  have hs₃0 : Function.Surjective (stabilizedValue (conjugated d₀.glued.op t₃.entry t₃.exit)
      (F.L₃ 0).toLinearMap) := hsrc₃ ▸ F.surj₃ 0
  let c₁ := stabilizedKernelConj m₁.op t₁.entry t₁.exit S₀.L₁ (F.L₁ 0).toLinearMap
    (auxCast F.hn₁₀) (fun a => (F.L₁_zero a).symm)
  let c₂ := stabilizedKernelConj m₂.op t₂.entry t₂.exit S₀.L₂ (F.L₂ 0).toLinearMap
    (auxCast F.hn₂₀) (fun a => (F.L₂_zero a).symm)
  let c₃ := stabilizedKernelConj d₀.glued.op t₃.entry t₃.exit S₀.L₃ (F.L₃ 0).toLinearMap
    (auxCast (congrArg₂ (· + ·) F.hn₁₀ F.hn₂₀)) (fun a => (F.L₃_zero a).symm)
  let k₁₀ := DetFrame.push (DetFrame.push k₁ (stabilizedKernelEq hsrc₁)) c₁.symm
  let k₂₀ := DetFrame.push (DetFrame.push k₂ (stabilizedKernelEq hsrc₂)) c₂.symm
  let f₁₀ := DetFrame.push f₁ (auxCast F.hn₁₀).symm
  let f₂₀ := DetFrame.push f₂ (auxCast F.hn₂₀).symm
  have hev1 : (φ₁ 0).val ((stabilizationScalar (t₁.path 0).1 (t₁.path 0).2 (F.L₁ 0).toLinearMap
      (F.surj₁ 0) k₁ f₁).symm 1) =
      x₁.val ((stabilizationScalar m₁.op m₁.fredholm S₀.L₁ S₀.surj₁ k₁₀ f₁₀).symm 1) := by
    have hcast := stabilizationScalar_cast_eq hsrc₁.symm t₁.conj.fredholm (t₁.path 0).2
      (F.L₁ 0).toLinearMap hs₁0 (F.surj₁ 0) (DetFrame.push k₁ (stabilizedKernelEq hsrc₁)) f₁ φ₁₀
    have hpush1 : DetFrame.push (DetFrame.push k₁ (stabilizedKernelEq hsrc₁))
        (stabilizedKernelEq hsrc₁.symm) = k₁ :=
      push_stabilizedKernelEq_symm hsrc₁ (F.L₁ 0).toLinearMap k₁
    rw [hpush1, ← hφ₁0] at hcast
    rw [hcast]
    have hconj := stabilizationScalar_conj m₁.op m₁.fredholm t₁.entry t₁.exit t₁.conj
      S₀.L₁ (F.L₁ 0).toLinearMap S₀.surj₁ hs₁0 (auxCast F.hn₁₀) (fun a => (F.L₁_zero a).symm)
      k₁₀ f₁₀ x₁
    rw [push_symm_push _ c₁, push_symm_push _ (auxCast F.hn₁₀)] at hconj
    exact hconj
  have hev2 : (φ₂ 0).val ((stabilizationScalar (t₂.path 0).1 (t₂.path 0).2 (F.L₂ 0).toLinearMap
      (F.surj₂ 0) k₂ f₂).symm 1) =
      x₂.val ((stabilizationScalar m₂.op m₂.fredholm S₀.L₂ S₀.surj₂ k₂₀ f₂₀).symm 1) := by
    have hcast := stabilizationScalar_cast_eq hsrc₂.symm t₂.conj.fredholm (t₂.path 0).2
      (F.L₂ 0).toLinearMap hs₂0 (F.surj₂ 0) (DetFrame.push k₂ (stabilizedKernelEq hsrc₂)) f₂ φ₂₀
    have hpush2 : DetFrame.push (DetFrame.push k₂ (stabilizedKernelEq hsrc₂))
        (stabilizedKernelEq hsrc₂.symm) = k₂ :=
      push_stabilizedKernelEq_symm hsrc₂ (F.L₂ 0).toLinearMap k₂
    rw [hpush2, ← hφ₂0] at hcast
    rw [hcast]
    have hconj := stabilizationScalar_conj m₂.op m₂.fredholm t₂.entry t₂.exit t₂.conj
      S₀.L₂ (F.L₂ 0).toLinearMap S₀.surj₂ hs₂0 (auxCast F.hn₂₀) (fun a => (F.L₂_zero a).symm)
      k₂₀ f₂₀ x₂
    rw [push_symm_push _ c₂, push_symm_push _ (auxCast F.hn₂₀)] at hconj
    exact hconj
  have hev3 : (φ₃ 0).val ((stabilizationScalar (t₃.path 0).1 (t₃.path 0).2 (F.L₃ 0).toLinearMap
      (F.surj₃ 0) (joinedFrame (g 0) k₁ k₂)
      (joinedFrame (auxAddEquiv F.n₁ F.n₂) f₁ f₂)).symm 1) =
      (Φ₀ (x₁ ⊗ₜ[ℤ] x₂)).val ((stabilizationScalar d₀.glued.op d₀.glued.fredholm S₀.L₃ S₀.surj₃
        (joinedFrame κ₀ k₁₀ k₂₀) (joinedFrame S₀.e f₁₀ f₂₀)).symm 1) := by
    have hK_eq : DetFrame.push (joinedFrame κ₀ k₁₀ k₂₀)
        (c₃.trans (stabilizedKernelEq hsrc₃.symm)) = joinedFrame (g 0) k₁ k₂ := by
      have hcomp : ∀ z₁ z₂,
          (c₃.trans (stabilizedKernelEq hsrc₃.symm)) (κ₀ (z₁, z₂)) =
            g 0 ((c₁.trans (stabilizedKernelEq hsrc₁.symm)) z₁,
                 (c₂.trans (stabilizedKernelEq hsrc₂.symm)) z₂) := fun z₁ z₂ => by
        apply Subtype.ext
        exact (F.G_zero z₁ z₂).symm
      rw [push_joinedFrame (c₁.trans (stabilizedKernelEq hsrc₁.symm))
        (c₂.trans (stabilizedKernelEq hsrc₂.symm)) (c₃.trans (stabilizedKernelEq hsrc₃.symm))
        κ₀ (g 0) hcomp k₁₀ k₂₀]
      have hk1 : DetFrame.push k₁₀ (c₁.trans (stabilizedKernelEq hsrc₁.symm)) = k₁ := by
        rw [← push_push_frame, push_symm_push _ c₁]
        exact push_stabilizedKernelEq_symm hsrc₁ (F.L₁ 0).toLinearMap k₁
      have hk2 : DetFrame.push k₂₀ (c₂.trans (stabilizedKernelEq hsrc₂.symm)) = k₂ := by
        rw [← push_push_frame, push_symm_push _ c₂]
        exact push_stabilizedKernelEq_symm hsrc₂ (F.L₂ 0).toLinearMap k₂
      rw [hk1, hk2]
    have hF_eq : DetFrame.push (joinedFrame S₀.e f₁₀ f₂₀)
        (auxCast (congrArg₂ (· + ·) F.hn₁₀ F.hn₂₀)) =
        joinedFrame (auxAddEquiv F.n₁ F.n₂) f₁ f₂ := by
      rw [push_joinedFrame (auxCast F.hn₁₀) (auxCast F.hn₂₀)
        (auxCast (congrArg₂ (· + ·) F.hn₁₀ F.hn₂₀)) S₀.e (auxAddEquiv F.n₁ F.n₂)
        (auxCast_addCases F.hn₁₀ F.hn₂₀ S₀.e S₀.e_apply) f₁₀ f₂₀,
        push_symm_push _ (auxCast F.hn₁₀), push_symm_push _ (auxCast F.hn₂₀)]
    have hcast := stabilizationScalar_cast_eq hsrc₃.symm t₃.conj.fredholm (t₃.path 0).2
      (F.L₃ 0).toLinearMap hs₃0 (F.surj₃ 0)
      (DetFrame.push (joinedFrame κ₀ k₁₀ k₂₀) c₃)
      (joinedFrame (auxAddEquiv F.n₁ F.n₂) f₁ f₂) φ₃₀
    rw [push_push_frame, hK_eq, ← hφ₃0] at hcast
    rw [hcast]
    have hconj := stabilizationScalar_conj d₀.glued.op d₀.glued.fredholm t₃.entry t₃.exit t₃.conj
      S₀.L₃ (F.L₃ 0).toLinearMap S₀.surj₃ hs₃0 (auxCast (congrArg₂ (· + ·) F.hn₁₀ F.hn₂₀))
      (fun a => (F.L₃_zero a).symm) (joinedFrame κ₀ k₁₀ k₂₀) (joinedFrame S₀.e f₁₀ f₂₀)
      (Φ₀ (x₁ ⊗ₜ[ℤ] x₂))
    rw [hF_eq] at hconj
    exact hconj
  have hrank0 : Module.finrank ℝ (stabilizedKernel (t₁.path 0).1 (F.L₁ 0).toLinearMap) =
      Module.finrank ℝ (stabilizedKernel m₁.op S₀.L₁) :=
    (c₁.trans (stabilizedKernelEq hsrc₁.symm)).finrank_eq.symm
  rw [hev1, hev2, hev3, hrank0, ← F.hn₁₀, ← F.hn₂₀]
  exact hΦ₀ k₁₀ f₁₀ k₂₀ f₂₀ x₁ x₂

/-- Target proof of `FloerGluingDetFamilyNatural` (`XT3_FA2_HOFER_GLUE_NAT_DET`). -/
theorem proved : FloerGluingDetFamilyNatural := by
  intro h T p q r k δ m₁ m₁' m₂ m₂' d₀ S₀ κ₀ d₁ S₁ κ₁ t₁ t₂ t₃ F Φ₀ Φ₁ hΦ₀ hΦ₁ x₁ x₂
  -- Lift the three starting orientations continuously over `unitInterval`
  let φ₁₀ : fredholmOrientation (conjugated m₁.op t₁.entry t₁.exit) :=
    t₁.conj.orientation m₁.op t₁.entry t₁.exit m₁.fredholm x₁
  let φ₂₀ : fredholmOrientation (conjugated m₂.op t₂.entry t₂.exit) :=
    t₂.conj.orientation m₂.op t₂.entry t₂.exit m₂.fredholm x₂
  let φ₃₀ : fredholmOrientation (conjugated d₀.glued.op t₃.entry t₃.exit) :=
    t₃.conj.orientation d₀.glued.op t₃.entry t₃.exit d₀.glued.fredholm (Φ₀ (x₁ ⊗ₜ[ℤ] x₂))
  letI := integralTopology t₁.W t₁.Y
  letI := integralTopology t₂.W t₂.Y
  letI := integralTopology t₃.W t₃.Y
  obtain ⟨u₁, hu₁_cont, hu₁_proj, hu₁_0, hu₁_1⟩ :=
    (pathTransport_spec h t₁.path φ₁₀ (pathTransport h t₁.path φ₁₀)).mpr rfl
  obtain ⟨u₂, hu₂_cont, hu₂_proj, hu₂_0, hu₂_1⟩ :=
    (pathTransport_spec h t₂.path φ₂₀ (pathTransport h t₂.path φ₂₀)).mpr rfl
  obtain ⟨u₃, hu₃_cont, hu₃_proj, hu₃_0, hu₃_1⟩ :=
    (pathTransport_spec h t₃.path φ₃₀ (pathTransport h t₃.path φ₃₀)).mpr rfl
  let φ₁ : ∀ t : unitInterval, fredholmOrientation (t₁.path t).1 := fun t =>
    orientCast (congrArg Subtype.val (hu₁_proj t)) (u₁ t).2
  let φ₂ : ∀ t : unitInterval, fredholmOrientation (t₂.path t).1 := fun t =>
    orientCast (congrArg Subtype.val (hu₂_proj t)) (u₂ t).2
  let φ₃ : ∀ t : unitInterval, fredholmOrientation (t₃.path t).1 := fun t =>
    orientCast (congrArg Subtype.val (hu₃_proj t)) (u₃ t).2
  let g := kernelGlueEquiv F
  let P : unitInterval → Prop := gluePred F φ₁ φ₂ φ₃
  -- Step 1: `P` is locally constant on `unitInterval`
  have hlocal : ∀ t₀ : unitInterval, ∃ U : Set unitInterval, IsOpen U ∧ t₀ ∈ U ∧
      ∀ t ∈ U, P t ↔ P t₀ :=
    gluePred_locally_constant h F u₁ hu₁_cont hu₁_proj u₂ hu₂_cont hu₂_proj u₃ hu₃_cont hu₃_proj
  -- Step 2: `P 0` holds from `hΦ₀` and `stabilizationScalar_conj`
  have hP0 : P 0 :=
    gluePred_zero F Φ₀ hΦ₀ x₁ x₂ φ₁ φ₂ φ₃
      (lifted_section_endpoint t₁.path u₁ hu₁_proj t₁.path.source hu₁_0)
      (lifted_section_endpoint t₂.path u₂ hu₂_proj t₂.path.source hu₂_0)
      (lifted_section_endpoint t₃.path u₃ hu₃_proj t₃.path.source hu₃_0)
  -- Step 3: Connectedness of `unitInterval` propagates `P 0` to `P 1`
  have hP1 : P 1 := by
    let S : Set unitInterval := {t | P t}
    have hS_open : IsOpen S := isOpen_iff_forall_mem_open.mpr fun t₀ ht₀ => by
      obtain ⟨U, hU, ht₀U, hiff⟩ := hlocal t₀
      exact ⟨U, fun t ht => (hiff t ht).mpr ht₀, hU, ht₀U⟩
    have hSc_open : IsOpen Sᶜ := isOpen_iff_forall_mem_open.mpr fun t₀ ht₀ => by
      obtain ⟨U, hU, ht₀U, hiff⟩ := hlocal t₀
      exact ⟨U, fun t ht hPt => ht₀ ((hiff t ht).mp hPt), hU, ht₀U⟩
    have hclopen : IsClopen S := ⟨isOpen_compl_iff.mp hSc_open, hS_open⟩
    have huniv : S = Set.univ := hclopen.eq_univ ⟨0, hP0⟩
    have hmem : (1 : unitInterval) ∈ S := by rw [huniv]; trivial
    exact hmem
  -- Step 4: Translate `P 1` via `stabilizationScalar_conj` at `t = 1` and conclude by `orientationEvalEquiv`
  have htgt₁ : (t₁.path 1).1 = conjugated m₁'.op t₁.entry' t₁.exit' :=
    congrArg Subtype.val t₁.path.target
  have htgt₂ : (t₂.path 1).1 = conjugated m₂'.op t₂.entry' t₂.exit' :=
    congrArg Subtype.val t₂.path.target
  have htgt₃ : (t₃.path 1).1 = conjugated d₁.glued.op t₃.entry' t₃.exit' :=
    congrArg Subtype.val t₃.path.target
  have hφ₁1 : φ₁ 1 = orientCast htgt₁.symm (pathTransport h t₁.path φ₁₀) :=
    lifted_section_endpoint t₁.path u₁ hu₁_proj t₁.path.target hu₁_1
  have hφ₂1 : φ₂ 1 = orientCast htgt₂.symm (pathTransport h t₂.path φ₂₀) :=
    lifted_section_endpoint t₂.path u₂ hu₂_proj t₂.path.target hu₂_1
  have hφ₃1 : φ₃ 1 = orientCast htgt₃.symm (pathTransport h t₃.path φ₃₀) :=
    lifted_section_endpoint t₃.path u₃ hu₃_proj t₃.path.target hu₃_1
  have hs₁1 : Function.Surjective (stabilizedValue (conjugated m₁'.op t₁.entry' t₁.exit')
      (F.L₁ 1).toLinearMap) := htgt₁ ▸ F.surj₁ 1
  have hs₂1 : Function.Surjective (stabilizedValue (conjugated m₂'.op t₂.entry' t₂.exit')
      (F.L₂ 1).toLinearMap) := htgt₂ ▸ F.surj₂ 1
  have hs₃1 : Function.Surjective (stabilizedValue (conjugated d₁.glued.op t₃.entry' t₃.exit')
      (F.L₃ 1).toLinearMap) := htgt₃ ▸ F.surj₃ 1
  let c₁' := stabilizedKernelConj m₁'.op t₁.entry' t₁.exit' S₁.L₁ (F.L₁ 1).toLinearMap
    (auxCast F.hn₁₁) (fun a => (F.L₁_one a).symm)
  let c₂' := stabilizedKernelConj m₂'.op t₂.entry' t₂.exit' S₁.L₂ (F.L₂ 1).toLinearMap
    (auxCast F.hn₂₁) (fun a => (F.L₂_one a).symm)
  let c₃' := stabilizedKernelConj d₁.glued.op t₃.entry' t₃.exit' S₁.L₃ (F.L₃ 1).toLinearMap
    (auxCast (congrArg₂ (· + ·) F.hn₁₁ F.hn₂₁)) (fun a => (F.L₃_one a).symm)
  haveI : FiniteDimensional ℝ (stabilizedKernel m₁'.op S₁.L₁) :=
    Correction.finiteDimensional_ker_augmented m₁'.op m₁'.fredholm S₁.L₁
  haveI : FiniteDimensional ℝ (stabilizedKernel m₂'.op S₁.L₂) :=
    Correction.finiteDimensional_ker_augmented m₂'.op m₂'.fredholm S₁.L₂
  let k₁₁ : DetFrame.Frame (stabilizedKernel m₁'.op S₁.L₁) := Module.finBasis ℝ _
  let k₂₁ : DetFrame.Frame (stabilizedKernel m₂'.op S₁.L₂) := Module.finBasis ℝ _
  let f₁₁ : DetFrame.Frame (Aux S₁.n₁) := Module.finBasis ℝ _
  let f₂₁ : DetFrame.Frame (Aux S₁.n₂) := Module.finBasis ℝ _
  let k₁_t := DetFrame.push k₁₁ (c₁'.trans (stabilizedKernelEq htgt₁.symm))
  let k₂_t := DetFrame.push k₂₁ (c₂'.trans (stabilizedKernelEq htgt₂.symm))
  let f₁_t := DetFrame.push f₁₁ (auxCast F.hn₁₁)
  let f₂_t := DetFrame.push f₂₁ (auxCast F.hn₂₁)
  have h1_ev : (φ₁ 1).val ((stabilizationScalar (t₁.path 1).1 (t₁.path 1).2 (F.L₁ 1).toLinearMap
      (F.surj₁ 1) k₁_t f₁_t).symm 1) =
      (t₁.orientation h x₁).val
        ((stabilizationScalar m₁'.op m₁'.fredholm S₁.L₁ S₁.surj₁ k₁₁ f₁₁).symm 1) := by
    have hcast := stabilizationScalar_cast_eq htgt₁.symm t₁.conj'.fredholm (t₁.path 1).2
      (F.L₁ 1).toLinearMap hs₁1 (F.surj₁ 1) (DetFrame.push k₁₁ c₁') f₁_t
      (pathTransport h t₁.path φ₁₀)
    rw [push_push_frame, ← hφ₁1] at hcast
    rw [hcast]
    have hconj := stabilizationScalar_conj m₁'.op m₁'.fredholm t₁.entry' t₁.exit' t₁.conj'
      S₁.L₁ (F.L₁ 1).toLinearMap S₁.surj₁ hs₁1 (auxCast F.hn₁₁) (fun a => (F.L₁_one a).symm)
      k₁₁ f₁₁ (t₁.orientation h x₁)
    have htor : t₁.conj'.orientation m₁'.op t₁.entry' t₁.exit' m₁'.fredholm (t₁.orientation h x₁) =
        pathTransport h t₁.path φ₁₀ := by
      unfold FloerTransport.orientation
      simp only [LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply, φ₁₀]
    rw [htor] at hconj
    exact hconj
  have h2_ev : (φ₂ 1).val ((stabilizationScalar (t₂.path 1).1 (t₂.path 1).2 (F.L₂ 1).toLinearMap
      (F.surj₂ 1) k₂_t f₂_t).symm 1) =
      (t₂.orientation h x₂).val
        ((stabilizationScalar m₂'.op m₂'.fredholm S₁.L₂ S₁.surj₂ k₂₁ f₂₁).symm 1) := by
    have hcast := stabilizationScalar_cast_eq htgt₂.symm t₂.conj'.fredholm (t₂.path 1).2
      (F.L₂ 1).toLinearMap hs₂1 (F.surj₂ 1) (DetFrame.push k₂₁ c₂') f₂_t
      (pathTransport h t₂.path φ₂₀)
    rw [push_push_frame, ← hφ₂1] at hcast
    rw [hcast]
    have hconj := stabilizationScalar_conj m₂'.op m₂'.fredholm t₂.entry' t₂.exit' t₂.conj'
      S₁.L₂ (F.L₂ 1).toLinearMap S₁.surj₂ hs₂1 (auxCast F.hn₂₁) (fun a => (F.L₂_one a).symm)
      k₂₁ f₂₁ (t₂.orientation h x₂)
    have htor : t₂.conj'.orientation m₂'.op t₂.entry' t₂.exit' m₂'.fredholm (t₂.orientation h x₂) =
        pathTransport h t₂.path φ₂₀ := by
      unfold FloerTransport.orientation
      simp only [LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply, φ₂₀]
    rw [htor] at hconj
    exact hconj
  have h3_ev : (φ₃ 1).val ((stabilizationScalar (t₃.path 1).1 (t₃.path 1).2 (F.L₃ 1).toLinearMap
      (F.surj₃ 1) (joinedFrame (g 1) k₁_t k₂_t)
      (joinedFrame (auxAddEquiv F.n₁ F.n₂) f₁_t f₂_t)).symm 1) =
      (t₃.orientation h (Φ₀ (x₁ ⊗ₜ[ℤ] x₂))).val
        ((stabilizationScalar d₁.glued.op d₁.glued.fredholm S₁.L₃ S₁.surj₃
          (joinedFrame κ₁ k₁₁ k₂₁) (joinedFrame S₁.e f₁₁ f₂₁)).symm 1) := by
    have hK_eq : DetFrame.push (joinedFrame κ₁ k₁₁ k₂₁)
        (c₃'.trans (stabilizedKernelEq htgt₃.symm)) = joinedFrame (g 1) k₁_t k₂_t := by
      have hcomp : ∀ z₁ z₂,
          (c₃'.trans (stabilizedKernelEq htgt₃.symm)) (κ₁ (z₁, z₂)) =
            g 1 ((c₁'.trans (stabilizedKernelEq htgt₁.symm)) z₁,
                 (c₂'.trans (stabilizedKernelEq htgt₂.symm)) z₂) := fun z₁ z₂ => by
        apply Subtype.ext
        exact (F.G_one z₁ z₂).symm
      exact push_joinedFrame (c₁'.trans (stabilizedKernelEq htgt₁.symm))
        (c₂'.trans (stabilizedKernelEq htgt₂.symm)) (c₃'.trans (stabilizedKernelEq htgt₃.symm))
        κ₁ (g 1) hcomp k₁₁ k₂₁
    have hF_eq : DetFrame.push (joinedFrame S₁.e f₁₁ f₂₁)
        (auxCast (congrArg₂ (· + ·) F.hn₁₁ F.hn₂₁)) =
        joinedFrame (auxAddEquiv F.n₁ F.n₂) f₁_t f₂_t :=
      push_joinedFrame (auxCast F.hn₁₁) (auxCast F.hn₂₁)
        (auxCast (congrArg₂ (· + ·) F.hn₁₁ F.hn₂₁)) S₁.e (auxAddEquiv F.n₁ F.n₂)
        (auxCast_addCases F.hn₁₁ F.hn₂₁ S₁.e S₁.e_apply) f₁₁ f₂₁
    have hcast := stabilizationScalar_cast_eq htgt₃.symm t₃.conj'.fredholm (t₃.path 1).2
      (F.L₃ 1).toLinearMap hs₃1 (F.surj₃ 1)
      (DetFrame.push (joinedFrame κ₁ k₁₁ k₂₁) c₃')
      (joinedFrame (auxAddEquiv F.n₁ F.n₂) f₁_t f₂_t) (pathTransport h t₃.path φ₃₀)
    rw [push_push_frame, hK_eq, ← hφ₃1] at hcast
    rw [hcast]
    have hconj := stabilizationScalar_conj d₁.glued.op d₁.glued.fredholm t₃.entry' t₃.exit' t₃.conj'
      S₁.L₃ (F.L₃ 1).toLinearMap S₁.surj₃ hs₃1 (auxCast (congrArg₂ (· + ·) F.hn₁₁ F.hn₂₁))
      (fun a => (F.L₃_one a).symm) (joinedFrame κ₁ k₁₁ k₂₁) (joinedFrame S₁.e f₁₁ f₂₁)
      (t₃.orientation h (Φ₀ (x₁ ⊗ₜ[ℤ] x₂)))
    have htor : t₃.conj'.orientation d₁.glued.op t₃.entry' t₃.exit' d₁.glued.fredholm
        (t₃.orientation h (Φ₀ (x₁ ⊗ₜ[ℤ] x₂))) = pathTransport h t₃.path φ₃₀ := by
      unfold FloerTransport.orientation
      simp only [LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply, φ₃₀]
    rw [htor, hF_eq] at hconj
    exact hconj
  have hrank1 : Module.finrank ℝ (stabilizedKernel (t₁.path 1).1 (F.L₁ 1).toLinearMap) =
      Module.finrank ℝ (stabilizedKernel m₁'.op S₁.L₁) :=
    (c₁'.trans (stabilizedKernelEq htgt₁.symm)).finrank_eq.symm
  have hmain := hP1 k₁_t f₁_t k₂_t f₂_t
  rw [h1_ev, h2_ev, h3_ev, hrank1, ← F.hn₁₁, ← F.hn₂₁] at hmain
  have hformula1 := hΦ₁ k₁₁ f₁₁ k₂₁ f₂₁ (t₁.orientation h x₁) (t₂.orientation h x₂)
  set v : determinantModel d₁.glued.op :=
    (stabilizationScalar d₁.glued.op d₁.glued.fredholm S₁.L₃ S₁.surj₃
      (joinedFrame κ₁ k₁₁ k₂₁) (joinedFrame S₁.e f₁₁ f₂₁)).symm 1
  have hv : v ≠ 0 := by
    intro hv0
    have h1 : (1 : ℝ) = 0 := by
      have := congrArg (stabilizationScalar d₁.glued.op d₁.glued.fredholm S₁.L₃ S₁.surj₃
        (joinedFrame κ₁ k₁₁ k₂₁) (joinedFrame S₁.e f₁₁ f₂₁)) hv0
      simp [v] at this
    exact one_ne_zero h1
  have hfr : Module.finrank ℝ (determinantModel d₁.glued.op) = 1 :=
    determinantModel_rank d₁.glued.op d₁.glued.fredholm
  haveI : FiniteDimensional ℝ (determinantModel d₁.glued.op) :=
    FiniteDimensional.of_finrank_pos (by rw [hfr]; exact one_pos)
  apply (orientationEvalEquiv hfr v hv).injective
  exact Int.cast_injective (α := ℝ) (hformula1.trans hmain.symm)

end Main

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.DetFamily

end

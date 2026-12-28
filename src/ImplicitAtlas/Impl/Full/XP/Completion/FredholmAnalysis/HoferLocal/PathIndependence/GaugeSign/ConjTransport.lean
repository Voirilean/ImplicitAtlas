import ImplicitAtlas.Specs.Full.EL.DeterminantFamilies
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.Coherence.PathConjugation
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Stabilization.Core.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Stabilization.Naturality.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.DeterminantFamily.Basic

/-!
# Continuous conjugation transport on Fredholm determinant orientation lines

Given a Fredholm operator `D : W →L[ℝ] Y` and norm-continuous paths of Banach automorphisms
`E : Interval → (W ≃L[ℝ] W)` and `F : Interval → (Y ≃L[ℝ] Y)`, the orientation transport along the
path `t ↦ conjugated D (E t) (F t)` agrees with the canonical conjugation orientations at the
endpoints.

The proof shows that `t ↦ ⟨conjugated D (E t) (F t), (conjOfEquiv ...).orientation v⟩` is
continuous in `FamilyDet.integralTopology W Y` by comparing the fixed `Centre` chart `c₀` at
`t₀` with the pushed chart `pushCentre c₀ (E' t) (F' t)` via `chartNaturality_spec` applied to
an explicit continuous exact-sequence isomorphism `(id, Φ_t, Ψ_t, id)`.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.PathIndependence.GaugeSign

open Filter Topology
open ImplicitAtlas.Full.EL ImplicitAtlas.Full.EL.FamilyDet ImplicitAtlas.Full.EL.DetFrame
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.Coherence
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Stabilization.Core
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Stabilization.Naturality
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.DeterminantFamily

section ConjTransport

variable {W Y : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

/-- Push a `Centre` chart along `(e, f)` (public wrapper matching `PathConjugation.pushCentre`). -/
private def pushC {A : W →L[ℝ] Y} (c : Centre A) (e : W ≃L[ℝ] W) (f : Y ≃L[ℝ] Y) :
    Centre (conjugated A e f) where
  dim := c.dim
  aux := f.toLinearEquiv.toLinearMap.comp c.aux
  right := ((ContinuousLinearEquiv.refl ℝ (Aux c.dim)).prod e).toContinuousLinearMap.comp
    (c.right.comp f.symm.toContinuousLinearMap)
  split := fun y => by
    change f (c.aux (c.right (f.symm y)).1) + f (A (e.symm (e (c.right (f.symm y)).2))) = y
    rw [e.symm_apply_apply, ← map_add]
    have hs : c.aux (c.right (f.symm y)).1 + A (c.right (f.symm y)).2 = f.symm y :=
      c.split (f.symm y)
    rw [hs, f.apply_symm_apply]
  basisK := DetFrame.push c.basisK
    { toFun := fun x => ⟨(x.val.1, e x.val.2), by
        change f (c.aux x.val.1) + f (A (e.symm (e x.val.2))) = 0
        rw [e.symm_apply_apply, ← map_add]
        have hx : c.aux x.val.1 + A x.val.2 = 0 := x.property
        rw [hx, map_zero]⟩
      invFun := fun y => ⟨(y.val.1, e.symm y.val.2), by
        change c.aux y.val.1 + A (e.symm y.val.2) = 0
        have hy : f (c.aux y.val.1) + f (A (e.symm y.val.2)) = 0 := y.property
        rw [← map_add] at hy
        exact f.injective (hy.trans (map_zero f).symm)⟩
      left_inv := fun x => Subtype.ext (Prod.ext rfl (e.symm_apply_apply x.val.2))
      right_inv := fun y => Subtype.ext (Prod.ext rfl (e.apply_symm_apply y.val.2))
      map_add' := fun x₁ x₂ => Subtype.ext (Prod.ext rfl (map_add e x₁.val.2 x₂.val.2))
      map_smul' := fun r x => Subtype.ext (Prod.ext rfl (map_smul e r x.val.2)) }
  basisF := c.basisF

omit [CompleteSpace W] [CompleteSpace Y] in
private theorem mem_self {A : W →L[ℝ] Y} (c : Centre A) : A ∈ c.domain :=
  c.split.canCorrect

omit [CompleteSpace W] [CompleteSpace Y] in
private theorem pushC_integer_self {A : W →L[ℝ] Y} (c : Centre A)
    (e : W ≃L[ℝ] W) (f : Y ≃L[ℝ] Y) (hA : fredholmCondition A)
    (v : fredholmOrientation A) :
    let cg := conjOfEquiv A e f hA
    (pushC c e f).integer (mem_self (pushC c e f)) cg.fredholm (cg.orientation A e f hA v) =
      c.integer (mem_self c) hA v := by
  letI : FiniteDimensional ℝ (operatorKernel A) := hA.2.1
  letI : FiniteDimensional ℝ (operatorCokernel A) := hA.2.2
  let cg := conjOfEquiv A e f hA
  let stabE : stabilizedKernel A c.aux ≃ₗ[ℝ] stabilizedKernel (conjugated A e f) (pushC c e f).aux :=
    { toFun := fun x => ⟨(x.val.1, e x.val.2), by
        change f (c.aux x.val.1) + f (A (e.symm (e x.val.2))) = 0
        rw [e.symm_apply_apply, ← map_add]
        have hx : c.aux x.val.1 + A x.val.2 = 0 := x.property
        rw [hx, map_zero]⟩
      invFun := fun y => ⟨(y.val.1, e.symm y.val.2), by
        change c.aux y.val.1 + A (e.symm y.val.2) = 0
        have hy : f (c.aux y.val.1) + f (A (e.symm y.val.2)) = 0 := y.property
        rw [← map_add] at hy
        exact f.injective (hy.trans (map_zero f).symm)⟩
      left_inv := fun x => Subtype.ext (Prod.ext rfl (e.symm_apply_apply x.val.2))
      right_inv := fun y => Subtype.ext (Prod.ext rfl (e.apply_symm_apply y.val.2))
      map_add' := fun x₁ x₂ => Subtype.ext (Prod.ext rfl (map_add e x₁.val.2 x₂.val.2))
      map_smul' := fun r x => Subtype.ext (Prod.ext rfl (map_smul e r x.val.2)) }
  have hscale : ∀ x : determinantModel A,
      (pushC c e f).scale (mem_self (pushC c e f)) cg.fredholm
        (DetFrame.transport (Module.finBasis ℝ (operatorKernel A))
          (Module.finBasis ℝ (operatorCokernel A)) cg.ker cg.coker x) =
        c.scale (mem_self c) hA x := by
    intro x
    have hnat := chartNaturality_spec A c.aux hA c.split.onto
      (conjugated A e f) (pushC c e f).aux cg.fredholm (pushC c e f).split.onto
      cg.ker stabE (LinearEquiv.refl ℝ (Aux c.dim)) cg.coker
      (fun a => Subtype.ext (Prod.ext rfl (cg.ker_apply a).symm))
      (fun _ => rfl)
      (fun a => cg.coker_apply (c.aux a))
      (Module.finBasis ℝ (operatorKernel A))
      c.basisK c.basisF (Module.finBasis ℝ (operatorCokernel A)) x
    have hmoveA : c.move (mem_self c) = LinearEquiv.refl ℝ (stabilizedKernel A c.aux) :=
      LinearEquiv.ext fun x => kernelChange_self (mem_self c) x
    have hmoveB : (pushC c e f).move (mem_self (pushC c e f)) =
        LinearEquiv.refl ℝ (stabilizedKernel (conjugated A e f) (pushC c e f).aux) :=
      LinearEquiv.ext fun x => kernelChange_self (mem_self (pushC c e f)) x
    have hpush_refl : ∀ {V : Type} [AddCommGroup V] [Module ℝ V] (b : DetFrame.Frame V),
        DetFrame.push b (LinearEquiv.refl ℝ V) = b := fun b =>
      Basis.eq_of_apply_eq fun _ => by simp [DetFrame.push]
    unfold Centre.scale
    simp only [LinearEquiv.trans_apply, hmoveA, hmoveB, hpush_refl]
    rw [hnat]
    change coord (DetFrame.push c.basisK stabE) c.basisF
      (DetFrame.transport c.basisK c.basisF stabE (LinearEquiv.refl ℝ (Aux c.dim))
        (stabilizationChart A c.aux hA c.split.onto x)) =
      coord c.basisK c.basisF (stabilizationChart A c.aux hA c.split.onto x)
    simp only [DetFrame.transport, hpush_refl, LinearEquiv.trans_apply,
      LinearEquiv.apply_symm_apply]
  unfold Centre.integer Conjugation.orientation
  simp only [LinearEquiv.trans_apply, orientationEvalEquiv_apply, orientationTransport_apply]
  set tr := DetFrame.transport (Module.finBasis ℝ (operatorKernel A))
    (Module.finBasis ℝ (operatorCokernel A)) cg.ker cg.coker
  have h1 : (pushC c e f).scale (mem_self (pushC c e f)) cg.fredholm
      (tr ((c.scale (mem_self c) hA).symm 1)) = 1 := by
    rw [hscale, LinearEquiv.apply_symm_apply]
  have h2 : tr.symm (((pushC c e f).scale (mem_self (pushC c e f)) cg.fredholm).symm 1) =
      (c.scale (mem_self c) hA).symm 1 := by
    apply tr.injective
    rw [LinearEquiv.apply_symm_apply]
    apply ((pushC c e f).scale (mem_self (pushC c e f)) cg.fredholm).injective
    rw [LinearEquiv.apply_symm_apply, h1]
  exact congrArg v.val h2

omit [CompleteSpace W] [CompleteSpace Y] in
/-- If `c₀.scale` and `c₁.scale` agree up to a positive real scalar on `determinantModel A`, then
they assign the same integer to every `v : fredholmOrientation A`. -/
theorem integer_eq_of_scale_pos {A₀ A₁ A : W →L[ℝ] Y}
    (c₀ : Centre A₀) (c₁ : Centre A₁)
    (h₀ : A ∈ c₀.domain) (h₁ : A ∈ c₁.domain) (hA : fredholmCondition A)
    (s : ℝ) (hs : 0 < s)
    (hscale : ∀ x : determinantModel A, c₀.scale h₀ hA x = s * c₁.scale h₁ hA x)
    (v : fredholmOrientation A) :
    c₀.integer h₀ hA v = c₁.integer h₁ hA v := by
  change v.val ((c₀.scale h₀ hA).symm 1) = v.val ((c₁.scale h₁ hA).symm 1)
  have hvec : (c₀.scale h₀ hA).symm 1 = s⁻¹ • (c₁.scale h₁ hA).symm 1 := by
    apply (c₀.scale h₀ hA).injective
    rw [LinearEquiv.apply_symm_apply, map_smul, hscale, LinearEquiv.apply_symm_apply,
      smul_eq_mul, mul_one, inv_mul_cancel₀ hs.ne']
  rw [hvec, v.property.1 _ _ (inv_pos.mpr hs)]

omit [CompleteSpace W] [CompleteSpace Y] in
private lemma sigma_eq_orientCast_both {a b : Locus W Y} {A : W →L[ℝ] Y}
    (hab : a = b) (ha : A = a.val) (hb : A = b.val) (x : fredholmOrientation A) :
    (⟨a, orientCast ha x⟩ : IntegralTotal W Y) = ⟨b, orientCast hb x⟩ := by
  subst hab; rfl

private lemma det_push_push {V W : Type} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]
    (b : DetFrame.Frame V) (e₁ e₂ : V ≃ₗ[ℝ] W) :
    (DetFrame.push b e₁).det (DetFrame.push b e₂) =
      LinearMap.det (e₁.symm.toLinearMap.comp e₂.toLinearMap) := by
  have h : (DetFrame.push b e₂ : Fin (Module.finrank ℝ W) → W) =
      (e₂.toLinearMap.comp e₁.symm.toLinearMap) ∘ (DetFrame.push b e₁) := by
    funext i; simp [DetFrame.push]
  rw [h, Basis.det_comp, Basis.det_self, mul_one]
  rw [← LinearMap.det_conj (e₁.symm.toLinearMap.comp e₂.toLinearMap) e₁]
  congr 1; ext v; simp

private lemma continuousAt_clm_comp {T E F G : Type*} [TopologicalSpace T]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : T → (F →L[ℝ] G)} {g : T → (E →L[ℝ] F)} {t₀ : T}
    (hf : ContinuousAt f t₀) (hg : ContinuousAt g t₀) :
    ContinuousAt (fun t => (f t).comp (g t)) t₀ :=
  ((ContinuousLinearMap.compL ℝ E F G).isBoundedBilinearMap.continuous.continuousAt).comp
    (hf.prod hg)

private lemma bijective_of_det_ne_zero {n : ℕ} (f : Aux n →ₗ[ℝ] Aux n) (h : LinearMap.det f ≠ 0) :
    Function.Bijective f := by
  have hinj : Function.Injective f := by
    intro x y hxy
    by_contra hne
    have h0 : f (x - y) = 0 := by rw [map_sub, hxy, sub_self]
    have hne0 : x - y ≠ 0 := sub_ne_zero.mpr hne
    let b := Pi.basisFun ℝ (Fin n)
    have hmul : (LinearMap.toMatrix b b f).mulVec (x - y) = 0 := by
      have h1 := LinearMap.toMatrix_mulVec_repr b b f (x - y)
      rw [h0, map_zero] at h1
      simpa [b] using h1
    have hdet0 : (LinearMap.toMatrix b b f).det = 0 :=
      Matrix.exists_mulVec_eq_zero_iff.mp ⟨x - y, hne0, hmul⟩
    rw [LinearMap.det_toMatrix] at hdet0
    exact h hdet0
  exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩

omit [CompleteSpace W] [CompleteSpace Y] in
private lemma conj_orient_step (D : W →L[ℝ] Y) (hD : fredholmCondition D)
    (e₀ e₁ : W ≃L[ℝ] W) (f₀ f₁ : Y ≃L[ℝ] Y) (v : fredholmOrientation D) :
    let e' := e₀.symm.trans e₁
    let f' := f₀.symm.trans f₁
    have heq : conjugated (conjugated D e₀ f₀) e' f' = conjugated D e₁ f₁ := by
      rw [conjugated_trans]
      have hE : e₀.trans e' = e₁ := by ext x; simp [e']
      have hF : f₀.trans f' = f₁ := by ext y; simp [f']
      rw [hE, hF]
    orientCast heq
      ((conjOfEquiv (conjugated D e₀ f₀) e' f' (conjOfEquiv D e₀ f₀ hD).fredholm).orientation
        (conjugated D e₀ f₀) e' f' (conjOfEquiv D e₀ f₀ hD).fredholm
        ((conjOfEquiv D e₀ f₀ hD).orientation D e₀ f₀ hD v)) =
      (conjOfEquiv D e₁ f₁ hD).orientation D e₁ f₁ hD v := by
  intro e' f' heq
  have hE : e₀.trans e' = e₁ := by ext x; simp [e']
  have hF : f₀.trans f' = f₁ := by ext y; simp [f']
  have hstep : ∀ (e₁' : W ≃L[ℝ] W) (f₁' : Y ≃L[ℝ] Y) (he : e₀.trans e' = e₁') (hf : f₀.trans f' = f₁')
      (h_eq : conjugated (conjugated D e₀ f₀) e' f' = conjugated D e₁' f₁'),
      orientCast h_eq
        ((conjOfEquiv (conjugated D e₀ f₀) e' f' (conjOfEquiv D e₀ f₀ hD).fredholm).orientation
          (conjugated D e₀ f₀) e' f' (conjOfEquiv D e₀ f₀ hD).fredholm
          ((conjOfEquiv D e₀ f₀ hD).orientation D e₀ f₀ hD v)) =
      (conjOfEquiv D e₁' f₁' hD).orientation D e₁' f₁' hD v := by
    rintro _ _ rfl rfl h_eq
    have htr := conjugation_orientation_trans hD e₀ f₀ e' f'
      (conjOfEquiv D e₀ f₀ hD)
      (conjOfEquiv (conjugated D e₀ f₀) e' f' (conjOfEquiv D e₀ f₀ hD).fredholm)
      (conjOfEquiv D (e₀.trans e') (f₀.trans f') hD)
    have h1 := LinearEquiv.congr_fun htr v
    simp only [LinearEquiv.trans_apply] at h1
    exact h1
  exact hstep e₁ f₁ hE hF heq

omit [CompleteSpace W] [CompleteSpace Y] in
private lemma conj_orient_step_cast (D A₀ A₁ : W →L[ℝ] Y) (hD : fredholmCondition D)
    (hA₀ : fredholmCondition A₀)
    (e₀ e₁ : W ≃L[ℝ] W) (f₀ f₁ : Y ≃L[ℝ] Y)
    (h0 : A₀ = conjugated D e₀ f₀) (h1 : A₁ = conjugated D e₁ f₁)
    (h01 : A₁ = conjugated A₀ (e₀.symm.trans e₁) (f₀.symm.trans f₁))
    (v : fredholmOrientation D) :
    orientCast h1.symm ((conjOfEquiv D e₁ f₁ hD).orientation D e₁ f₁ hD v) =
      orientCast h01.symm
        ((conjOfEquiv A₀ (e₀.symm.trans e₁) (f₀.symm.trans f₁) hA₀).orientation
          A₀ (e₀.symm.trans e₁) (f₀.symm.trans f₁) hA₀
          (orientCast h0.symm ((conjOfEquiv D e₀ f₀ hD).orientation D e₀ f₀ hD v))) := by
  subst h0; subst h1
  simp only [orientCast_refl, LinearEquiv.refl_apply]
  exact (conj_orient_step D hD e₀ e₁ f₀ f₁ v).symm

omit [CompleteSpace W] [CompleteSpace Y] in
/-- Local chart integer comparison for a single conjugation `(e, f)` close to the identity. -/
private theorem local_integer_eq_of_conj
    (A₀ : W →L[ℝ] Y) (hA₀ : fredholmCondition A₀) (c₀ : Centre A₀)
    (e : W ≃L[ℝ] W) (f : Y ≃L[ℝ] Y)
    (ht' : conjugated A₀ e f ∈ c₀.domain)
    (Ldiff : Aux c₀.dim →L[ℝ] Y)
    (hLdiff : ∀ a, Ldiff a = c₀.aux a - f (c₀.aux a))
    (Ψ : Aux c₀.dim →L[ℝ] Aux c₀.dim)
    (hΨ : ∀ a, Ψ a = a - (correct (augmented (conjugated A₀ e f) c₀.aux) c₀.right (Ldiff a)).1)
    (Γ : stabilizedKernel A₀ c₀.aux →L[ℝ] stabilizedKernel A₀ c₀.aux)
    (hΓ : ∀ z, (Γ z).val = project (augmented A₀ c₀.aux) c₀.right
      ((z.val.1, e z.val.2) - correct (augmented (conjugated A₀ e f) c₀.aux) c₀.right (Ldiff z.val.1)))
    (hΨpos : 0 < LinearMap.det Ψ.toLinearMap)
    (hΓpos : 0 < LinearMap.det Γ.toLinearMap)
    (v₀ : fredholmOrientation A₀) :
    let cg := conjOfEquiv A₀ e f hA₀
    c₀.integer ht' cg.fredholm (cg.orientation A₀ e f hA₀ v₀) =
      c₀.integer (mem_self c₀) hA₀ v₀ := by
  intro cg
  let A := conjugated A₀ e f
  let fAux : Aux c₀.dim →ₗ[ℝ] Y := f.toLinearEquiv.toLinearMap.comp c₀.aux
  let c₁ := pushC c₀ e f
  have hAf : fredholmCondition A := cg.fredholm
  letI := stabilized_finite A₀ c₀.aux hA₀
  have hQ0_val : correct (augmented A₀ c₀.aux) c₀.right = c₀.right := c₀.split.correct_eq
  let Q₀ : Y →L[ℝ] Aux c₀.dim × W := correct (augmented A c₀.aux) c₀.right
  have hQ₀_split : SplitBy (augmented A c₀.aux) Q₀ := ht'.split
  have hΨ_bij : Function.Bijective Ψ.toLinearMap :=
    bijective_of_det_ne_zero Ψ.toLinearMap hΨpos.ne'
  let Ψe : Aux c₀.dim ≃ₗ[ℝ] Aux c₀.dim := LinearEquiv.ofBijective Ψ.toLinearMap hΨ_bij
  let Φ_map : stabilizedKernel A fAux →ₗ[ℝ] stabilizedKernel A c₀.aux :=
    { toFun := fun x => ⟨x.val - Q₀ (Ldiff x.val.1), by
        change augmented A c₀.aux (x.val - Q₀ (Ldiff x.val.1)) = 0
        rw [map_sub, hQ₀_split, hLdiff]
        have hx : f (c₀.aux x.val.1) + A x.val.2 = 0 := x.property
        have hcalc : (c₀.aux x.val.1 + A x.val.2) - (c₀.aux x.val.1 - f (c₀.aux x.val.1)) =
            f (c₀.aux x.val.1) + A x.val.2 := by abel
        exact hcalc.trans hx⟩
      map_add' := fun x₁ x₂ => Subtype.ext (by
        change (x₁.val + x₂.val) - Q₀ (Ldiff (x₁.val.1 + x₂.val.1)) =
          (x₁.val - Q₀ (Ldiff x₁.val.1)) + (x₂.val - Q₀ (Ldiff x₂.val.1))
        rw [map_add, map_add]; abel)
      map_smul' := fun r x => Subtype.ext (by
        change r • x.val - Q₀ (Ldiff (r • x.val.1)) =
          r • (x.val - Q₀ (Ldiff x.val.1))
        rw [map_smul, map_smul, smul_sub]) }
  have hΦ_inj : Function.Injective Φ_map := by
    intro x₁ x₂ h12
    have hval : x₁.val - Q₀ (Ldiff x₁.val.1) = x₂.val - Q₀ (Ldiff x₂.val.1) :=
      congrArg Subtype.val h12
    have hfst : x₁.val.1 - (Q₀ (Ldiff x₁.val.1)).1 = x₂.val.1 - (Q₀ (Ldiff x₂.val.1)).1 :=
      congrArg Prod.fst hval
    have hΨeq : Ψe x₁.val.1 = Ψe x₂.val.1 := by
      change Ψ x₁.val.1 = Ψ x₂.val.1
      rw [hΨ, hΨ]
      exact hfst
    have ha : x₁.val.1 = x₂.val.1 := Ψe.injective hΨeq
    apply Subtype.ext
    rw [ha] at hval
    exact sub_left_inj.mp hval
  have hdim_eq : Module.finrank ℝ (stabilizedKernel A fAux) =
      Module.finrank ℝ (stabilizedKernel A c₀.aux) := by
    have h1 := stabilized_dimension A fAux hAf c₁.split.onto
    have h2 := stabilized_dimension A c₀.aux hAf hQ₀_split.onto
    omega
  letI := stabilized_finite A fAux hAf
  letI := stabilized_finite A c₀.aux hAf
  have hΦ_bij : Function.Bijective Φ_map :=
    ⟨hΦ_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim_eq).mp hΦ_inj⟩
  let Φe : stabilizedKernel A fAux ≃ₗ[ℝ] stabilizedKernel A c₀.aux :=
    LinearEquiv.ofBijective Φ_map hΦ_bij
  have hscale_rel : ∀ x : determinantModel A,
      c₀.scale ht' hAf x =
        ((LinearMap.det Γ.toLinearMap) * (LinearMap.det Ψ.toLinearMap)⁻¹) *
          c₁.scale (mem_self c₁) hAf x := by
    intro x
    letI : FiniteDimensional ℝ (operatorKernel A) := hAf.2.1
    letI : FiniteDimensional ℝ (operatorCokernel A) := hAf.2.2
    have hnat := chartNaturality_spec A fAux hAf c₁.split.onto
      A c₀.aux hAf hQ₀_split.onto
      (LinearEquiv.refl ℝ (operatorKernel A)) Φe Ψe
      (LinearEquiv.refl ℝ (operatorCokernel A))
      (fun a => Subtype.ext (by
        change (0, a.val) - Q₀ (Ldiff 0) = (0, a.val)
        simp))
      (fun k => by
        change Ψ k.val.1 = k.val.1 - (Q₀ (Ldiff k.val.1)).1
        exact hΨ k.val.1)
      (fun a => by
        change (LinearMap.range A.toLinearMap).mkQ (f (c₀.aux a)) =
          (LinearMap.range A.toLinearMap).mkQ (c₀.aux (Ψ a))
        rw [hΨ, map_sub]
        have hsp : c₀.aux (Q₀ (Ldiff a)).1 + A (Q₀ (Ldiff a)).2 = Ldiff a := hQ₀_split (Ldiff a)
        have hdiff : f (c₀.aux a) - (c₀.aux a - c₀.aux (Q₀ (Ldiff a)).1) = A (-(Q₀ (Ldiff a)).2) := by
          rw [map_neg]
          exact eq_of_sub_eq_zero (by
            have h1 : f (c₀.aux a) - (c₀.aux a - c₀.aux (Q₀ (Ldiff a)).1) - -A (Q₀ (Ldiff a)).2 =
                (c₀.aux (Q₀ (Ldiff a)).1 + A (Q₀ (Ldiff a)).2) - (c₀.aux a - f (c₀.aux a)) := by abel
            rw [h1, hsp, hLdiff, sub_self])
        exact (Submodule.Quotient.eq _).mpr ⟨-(Q₀ (Ldiff a)).2, hdiff.symm⟩)
      (Module.finBasis ℝ (operatorKernel A))
      c₁.basisK c₁.basisF (Module.finBasis ℝ (operatorCokernel A)) x
    have hpush_refl : ∀ {V : Type} [AddCommGroup V] [Module ℝ V] (b : DetFrame.Frame V),
        DetFrame.push b (LinearEquiv.refl ℝ V) = b := fun b =>
      Basis.eq_of_apply_eq fun _ => by simp [DetFrame.push]
    have htr_id : DetFrame.transport (Module.finBasis ℝ (operatorKernel A))
        (Module.finBasis ℝ (operatorCokernel A))
        (LinearEquiv.refl ℝ _) (LinearEquiv.refl ℝ _) x = x := by
      simp [DetFrame.transport, hpush_refl]
    rw [htr_id] at hnat
    have hc₁_move : c₁.move (mem_self c₁) = LinearEquiv.refl ℝ _ :=
      LinearEquiv.ext fun z => kernelChange_self (mem_self c₁) z
    unfold Centre.scale
    simp only [LinearEquiv.trans_apply, hc₁_move, hpush_refl]
    rw [hnat, coord_frameChange (DetFrame.push c₁.basisK Φe) (DetFrame.push c₀.basisK (c₀.move ht'))
      (DetFrame.push c₁.basisF Ψe) c₀.basisF]
    simp only [DetFrame.transport, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply, smul_eq_mul]
    congr 1
    have hf1 : (DetFrame.push c₀.basisK (c₀.move ht')).det (DetFrame.push c₁.basisK Φe) =
        LinearMap.det Γ.toLinearMap := by
      let stabE : stabilizedKernel A₀ c₀.aux ≃ₗ[ℝ] stabilizedKernel A c₁.aux :=
        { toFun := fun z => ⟨(z.val.1, e z.val.2), by
            change f (c₀.aux z.val.1) + f (A₀ (e.symm (e z.val.2))) = 0
            rw [e.symm_apply_apply, ← map_add]
            have hz : c₀.aux z.val.1 + A₀ z.val.2 = 0 := z.property
            rw [hz, map_zero]⟩
          invFun := fun z => ⟨(z.val.1, e.symm z.val.2), by
            change c₀.aux z.val.1 + A₀ (e.symm z.val.2) = 0
            have hz : f (c₀.aux z.val.1) + f (A₀ (e.symm z.val.2)) = 0 := z.property
            rw [← map_add] at hz
            exact f.injective (hz.trans (map_zero f).symm)⟩
          left_inv := fun z => Subtype.ext (Prod.ext rfl (e.symm_apply_apply z.val.2))
          right_inv := fun z => Subtype.ext (Prod.ext rfl (e.apply_symm_apply z.val.2))
          map_add' := fun z₁ z₂ => Subtype.ext (Prod.ext rfl (map_add e z₁.val.2 z₂.val.2))
          map_smul' := fun r z => Subtype.ext (Prod.ext rfl (map_smul e r z.val.2)) }
      have hc1K : c₁.basisK = DetFrame.push c₀.basisK stabE := rfl
      rw [hc1K, push_push, det_push_push]
      congr 1
      apply LinearMap.ext
      intro z
      apply Subtype.ext
      change project (augmented A₀ c₀.aux) (correct (augmented A₀ c₀.aux) c₀.right)
        ((z.val.1, e z.val.2) - Q₀ (Ldiff z.val.1)) = (Γ z).val
      rw [hQ0_val, hΓ z]
    have hf2 : (DetFrame.push c₁.basisF Ψe).det c₀.basisF = (LinearMap.det Ψ.toLinearMap)⁻¹ := by
      have hc1F : c₁.basisF = c₀.basisF := rfl
      rw [hc1F]
      have hmul := det_frame_swap (DetFrame.push c₀.basisF Ψe) c₀.basisF
      have hdet_fwd : c₀.basisF.det (DetFrame.push c₀.basisF Ψe) = LinearMap.det Ψ.toLinearMap := by
        have h1 := det_push_push c₀.basisF (LinearEquiv.refl ℝ (Aux c₀.dim)) Ψe
        rw [hpush_refl] at h1
        exact h1
      rw [hdet_fwd] at hmul
      exact eq_inv_of_mul_eq_one_left hmul
    rw [hf1, hf2]
  have hspos : 0 < LinearMap.det Γ.toLinearMap * (LinearMap.det Ψ.toLinearMap)⁻¹ :=
    mul_pos hΓpos (inv_pos.mpr hΨpos)
  rw [integer_eq_of_scale_pos c₀ c₁ ht' (mem_self c₁) hAf _ hspos hscale_rel]
  exact pushC_integer_self c₀ e f hA₀ v₀

lemma continuousAt_subtype_mk {T X : Type*} [TopologicalSpace T] [TopologicalSpace X]
    {P : X → Prop} {f : T → {x : X // P x}} {t₀ : T}
    (h : ContinuousAt (fun t => (f t).val) t₀) : ContinuousAt f t₀ := by
  rw [ContinuousAt, nhds_induced, Filter.tendsto_comap_iff]
  exact h

private lemma continuousAt_subspace_det {T E : Type} [TopologicalSpace T]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Submodule ℝ E} [FiniteDimensional ℝ K]
    (b : DetFrame.Frame ↥K) {t₀ : T}
    (F : T → (↥K →L[ℝ] ↥K))
    (hF : ∀ j, ContinuousAt (fun t => (F t (b j)).val) t₀) :
    ContinuousAt (fun t => LinearMap.det (F t).toLinearMap) t₀ := by
  have hmat : ContinuousAt (fun t => LinearMap.toMatrix b b (F t).toLinearMap) t₀ := by
    refine continuousAt_pi.mpr fun i => continuousAt_pi.mpr fun j => ?_
    have heq : (fun t => LinearMap.toMatrix b b (F t).toLinearMap i j) =
        fun t => (b.coord i).toContinuousLinearMap (F t (b j)) := by
      funext t; exact LinearMap.toMatrix_apply b b (F t).toLinearMap i j
    rw [heq]
    exact ((b.coord i).toContinuousLinearMap.continuous.continuousAt).comp
      (continuousAt_subtype_mk (hF j))
  have hdet : (fun t => LinearMap.det (F t).toLinearMap) =
      fun t => (LinearMap.toMatrix b b (F t).toLinearMap).det := by
    funext t; exact (LinearMap.det_toMatrix b (F t).toLinearMap).symm
  rw [hdet]
  exact (continuous_id.matrix_det.continuousAt).comp hmat

set_option maxHeartbeats 800000 in
/-- Continuous conjugation transport: along a path `t ↦ conjugated D (E t) (F t)` induced by
norm-continuous families of Banach automorphisms `(E t, F t)`, `pathTransport h p` coincides with
conjugation at the endpoints. -/
theorem pathTransport_conj_continuous (h : PathLifting)
    (D : W →L[ℝ] Y) (hD : fredholmCondition D)
    (E : Interval → (W ≃L[ℝ] W)) (F : Interval → (Y ≃L[ℝ] Y))
    (hE : Continuous (fun t => (E t : W →L[ℝ] W)))
    (hEs : Continuous (fun t => ((E t).symm : W →L[ℝ] W)))
    (hF : Continuous (fun t => (F t : Y →L[ℝ] Y)))
    (hFs : Continuous (fun t => ((F t).symm : Y →L[ℝ] Y)))
    (a b : Locus W Y) (p : Path a b)
    (hp : ∀ t, (p t).val = conjugated D (E t) (F t)) :
    pathTransport h p =
      (orientCast (show a.val = conjugated D (E 0) (F 0) by rw [← p.source]; exact hp 0)).trans
        (((conjOfEquiv D (E 0) (F 0) hD).orientation D (E 0) (F 0) hD).symm.trans
          (((conjOfEquiv D (E 1) (F 1) hD).orientation D (E 1) (F 1) hD).trans
            (orientCast (show conjugated D (E 1) (F 1) = b.val by rw [← p.target]; exact (hp 1).symm)))) := by
  let _ := hEs; let _ := hFs
  obtain ⟨_, hCorr, hChart, _⟩ := determinantFamilyAnalysis
  let cOr : ∀ t : Interval, fredholmOrientation D ≃ₗ[ℤ] fredholmOrientation (p t).val := fun t =>
    ((conjOfEquiv D (E t) (F t) hD).orientation D (E t) (F t) hD).trans (orientCast (hp t).symm)
  have hp0 : a.val = conjugated D (E 0) (F 0) := by rw [← p.source]; exact hp 0
  have hp1 : conjugated D (E 1) (F 1) = b.val := by rw [← p.target]; exact (hp 1).symm
  apply LinearEquiv.ext
  intro w0
  set v : fredholmOrientation D :=
    ((conjOfEquiv D (E 0) (F 0) hD).orientation D (E 0) (F 0) hD).symm (orientCast hp0 w0) with hv_def
  apply (pathTransport_spec h p w0 _).mp
  letI : TopologicalSpace (IntegralTotal W Y) := integralTopology W Y
  let u : Interval → IntegralTotal W Y := fun t => ⟨p t, cOr t v⟩
  refine ⟨u, ?_, fun _ => rfl, ?_, ?_⟩
  · rw [continuous_iff_continuousAt]
    intro t₀
    obtain ⟨c₀⟩ := (hChart W Y).1 (p t₀)
    have hpatchOpen : IsOpen c₀.patch := ((hChart W Y).2.1 (p t₀) c₀).2.1
    have hmem₀ : p t₀ ∈ c₀.patch := mem_self c₀
    letI : FiniteDimensional ℝ (stabilizedKernel (p t₀).val c₀.aux) :=
      stabilized_finite (p t₀).val c₀.aux (p t₀).property
    let E' : Interval → (W ≃L[ℝ] W) := fun t => (E t₀).symm.trans (E t)
    let F' : Interval → (Y ≃L[ℝ] Y) := fun t => (F t₀).symm.trans (F t)
    have hE' : Continuous (fun t => (E' t : W →L[ℝ] W)) := by
      change Continuous (fun t => (E t : W →L[ℝ] W).comp ((E t₀).symm : W →L[ℝ] W))
      exact hE.clm_comp continuous_const
    have hF' : Continuous (fun t => (F' t : Y →L[ℝ] Y)) := by
      change Continuous (fun t => (F t : Y →L[ℝ] Y).comp ((F t₀).symm : Y →L[ℝ] Y))
      exact hF.clm_comp continuous_const
    have hp_conj : ∀ t, (p t).val = conjugated (p t₀).val (E' t) (F' t) := by
      intro t
      rw [hp t, hp t₀, conjugated_trans]
      have hEe : (E t₀).trans (E' t) = E t := by ext x; simp [E']
      have hFe : (F t₀).trans (F' t) = F t := by ext y; simp [F']
      rw [hEe, hFe]
    have hQcont : ContinuousAt
        (fun t : Interval => correct (augmented (p t).val c₀.aux) c₀.right) t₀ := by
      have hU := (hCorr (Aux c₀.dim × W) Y).1
      have hc := (hCorr (Aux c₀.dim × W) Y).2.1
      have haug : Continuous (fun t : Interval => augmented (p t).val c₀.aux) := by
        have heq : (fun t : Interval => augmented (p t).val c₀.aux) =
            fun t => (LinearMap.toContinuousLinearMap c₀.aux).comp
              (ContinuousLinearMap.fst ℝ (Aux c₀.dim) W) +
              (p t).val.comp (ContinuousLinearMap.snd ℝ (Aux c₀.dim) W) := by
          funext t
          exact ContinuousLinearMap.ext fun z => rfl
        rw [heq]
        exact continuous_const.add ((continuous_subtype_val.comp p.continuous).clm_comp continuous_const)
      have hpair : Continuous (fun t : Interval => (augmented (p t).val c₀.aux, c₀.right)) :=
        haug.prod_mk continuous_const
      exact (hc.continuousAt (hU.mem_nhds hmem₀)).comp hpair.continuousAt
    let L₀_clm : Aux c₀.dim →L[ℝ] Y := LinearMap.toContinuousLinearMap c₀.aux
    let Ldiff : Interval → (Aux c₀.dim →L[ℝ] Y) := fun t =>
      L₀_clm - (F' t : Y →L[ℝ] Y).comp L₀_clm
    have hLdiff_cont : Continuous Ldiff :=
      continuous_const.sub (hF'.clm_comp continuous_const)
    have hLdiff_0 : Ldiff t₀ = 0 := by
      ext a
      change c₀.aux a - F' t₀ (c₀.aux a) = 0
      simp [F']
    let Ψ : Interval → (Aux c₀.dim →L[ℝ] Aux c₀.dim) := fun t =>
      ContinuousLinearMap.id ℝ (Aux c₀.dim) -
        (ContinuousLinearMap.fst ℝ (Aux c₀.dim) W).comp
          ((correct (augmented (p t).val c₀.aux) c₀.right).comp (Ldiff t))
    have hΨ_cont : ContinuousAt Ψ t₀ :=
      continuousAt_const.sub
        (continuousAt_clm_comp continuousAt_const
          (continuousAt_clm_comp hQcont hLdiff_cont.continuousAt))
    have hΨ_0 : Ψ t₀ = ContinuousLinearMap.id ℝ (Aux c₀.dim) := by
      ext a
      simp [Ψ, hLdiff_0]
    have hΨ_det_cont : ContinuousAt (fun t => LinearMap.det (Ψ t).toLinearMap) t₀ :=
      (ContinuousLinearMap.continuous_det.continuousAt.comp hΨ_cont)
    have hΨ_det_0 : LinearMap.det (Ψ t₀).toLinearMap = 1 := by
      rw [hΨ_0]; exact LinearMap.det_id
    let incK : stabilizedKernel (p t₀).val c₀.aux →L[ℝ] Aux c₀.dim × W :=
      (LinearMap.ker (stabilizedValue (p t₀).val c₀.aux)).subtype.toContinuousLinearMap
    let projK : Aux c₀.dim × W →L[ℝ] Aux c₀.dim × W :=
      project (augmented (p t₀).val c₀.aux) c₀.right
    have hprojK_mem : ∀ z, projK z ∈ LinearMap.ker (stabilizedValue (p t₀).val c₀.aux) :=
      fun z => c₀.split.project_mem z
    let Γ_raw : Interval → (Aux c₀.dim × W →L[ℝ] Aux c₀.dim × W) := fun t =>
      projK.comp ((((ContinuousLinearEquiv.refl ℝ (Aux c₀.dim)).prod (E' t)).toContinuousLinearMap) -
        (correct (augmented (p t).val c₀.aux) c₀.right).comp
          ((Ldiff t).comp (ContinuousLinearMap.fst ℝ (Aux c₀.dim) W)))
    have hΓ_raw_cont : ContinuousAt Γ_raw t₀ := by
      refine continuousAt_clm_comp continuousAt_const (ContinuousAt.sub ?_ ?_)
      · have heq : (fun t => ((ContinuousLinearEquiv.refl ℝ (Aux c₀.dim)).prod (E' t)).toContinuousLinearMap) =
            fun t => (ContinuousLinearMap.inl ℝ (Aux c₀.dim) W).comp
              (ContinuousLinearMap.fst ℝ (Aux c₀.dim) W) +
              (ContinuousLinearMap.inr ℝ (Aux c₀.dim) W).comp
                ((E' t : W →L[ℝ] W).comp (ContinuousLinearMap.snd ℝ (Aux c₀.dim) W)) := by
          funext t
          exact ContinuousLinearMap.ext fun z => Prod.ext (by simp) (by simp)
        rw [heq]
        exact (continuous_const.add
          (continuous_const.clm_comp (hE'.clm_comp continuous_const))).continuousAt
      · exact continuousAt_clm_comp hQcont
          (continuousAt_clm_comp hLdiff_cont.continuousAt continuousAt_const)
    let Γ : Interval → (stabilizedKernel (p t₀).val c₀.aux →L[ℝ] stabilizedKernel (p t₀).val c₀.aux) := fun t =>
      (LinearMap.codRestrict (LinearMap.ker (stabilizedValue (p t₀).val c₀.aux))
        ((Γ_raw t).comp incK).toLinearMap (fun x => hprojK_mem _)).toContinuousLinearMap
    have hΓ_cont : ContinuousAt (fun t => LinearMap.det (Γ t).toLinearMap) t₀ :=
      continuousAt_subspace_det c₀.basisK Γ fun j =>
        ((ContinuousLinearMap.apply ℝ (Aux c₀.dim × W) (c₀.basisK j).val).continuous.continuousAt).comp
          hΓ_raw_cont
    have hΓ_0 : (Γ t₀).toLinearMap = LinearMap.id := by
      refine LinearMap.ext fun x => Subtype.ext ?_
      have hval : ((Γ t₀).toLinearMap x).val = Γ_raw t₀ x.val := rfl
      rw [hval]
      change project (augmented (p t₀).val c₀.aux) c₀.right
        ((x.val.1, E t₀ ((E t₀).symm x.val.2)) -
          correct (augmented (p t₀).val c₀.aux) c₀.right (Ldiff t₀ x.val.1)) = x.val
      rw [(E t₀).apply_symm_apply, hLdiff_0, ContinuousLinearMap.zero_apply, map_zero, sub_zero,
        Prod.mk.eta]
      exact project_fix (show augmented (p t₀).val c₀.aux x.val = 0 from x.property)
    have hΓ_det_0 : LinearMap.det (Γ t₀).toLinearMap = 1 := by
      rw [hΓ_0, LinearMap.det_id]
    have hp_nhds : ∀ᶠ t in 𝓝 t₀, p t ∈ c₀.patch :=
      p.continuous.continuousAt.preimage_mem_nhds (hpatchOpen.mem_nhds hmem₀)
    have hnhds : ∀ᶠ t in 𝓝 t₀, p t ∈ c₀.patch ∧
        0 < LinearMap.det (Ψ t).toLinearMap ∧ 0 < LinearMap.det (Γ t).toLinearMap :=
      hp_nhds.and ((hΨ_det_cont.eventually (Ioi_mem_nhds (by dsimp only; rw [hΨ_det_0]; exact zero_lt_one))).and
        (hΓ_cont.eventually (Ioi_mem_nhds (by dsimp only; rw [hΓ_det_0]; exact zero_lt_one))))
    set z₀ : ℤ := c₀.integer hmem₀ (p t₀).property (cOr t₀ v) with hz₀_def
    classical
    let pt_in : Interval → c₀.patch := fun t =>
      if h : p t ∈ c₀.patch then ⟨p t, h⟩ else ⟨p t₀, hmem₀⟩
    have hconst : ∀ᶠ t in 𝓝 t₀, u t = c₀.integralPoint (pt_in t, z₀) := by
      filter_upwards [hnhds] with t ⟨ht, hΨpos, hΓpos⟩
      simp only [pt_in, ht, ↓reduceDIte]
      refine Sigma.ext rfl (heq_of_eq ?_)
      apply (c₀.integer ht (p t).property).injective
      dsimp only [u, Centre.integralPoint]
      rw [LinearEquiv.apply_symm_apply]
      have hloc := local_integer_eq_of_conj (p t₀).val (p t₀).property c₀ (E' t) (F' t)
        (hp_conj t ▸ ht) (Ldiff t) (fun _ => rfl)
        (Ψ t) (fun a => by change a - (correct (augmented (p t).val c₀.aux) c₀.right (Ldiff t a)).1 = _; rw [hp_conj t])
        (Γ t) (fun z => by
          change project (augmented (p t₀).val c₀.aux) c₀.right
            ((z.val.1, E' t z.val.2) - correct (augmented (p t).val c₀.aux) c₀.right (Ldiff t z.val.1)) = _
          rw [hp_conj t])
        hΨpos hΓpos (cOr t₀ v)
      have hrel := conj_orient_step_cast D (p t₀).val (p t).val hD (p t₀).property
        (E t₀) (E t) (F t₀) (F t) (hp t₀) (hp t) (hp_conj t) v
      change c₀.integer ht (p t).property (cOr t v) = z₀
      rw [show cOr t v = orientCast (hp_conj t).symm
          ((conjOfEquiv (p t₀).val (E' t) (F' t) (p t₀).property).orientation
            (p t₀).val (E' t) (F' t) (p t₀).property (cOr t₀ v)) from hrel]
      have hcast_int : ∀ (B : W →L[ℝ] Y) (hB : B ∈ c₀.domain) (hBf : fredholmCondition B)
          (heq : B = conjugated (p t₀).val (E' t) (F' t))
          (w : fredholmOrientation (conjugated (p t₀).val (E' t) (F' t))),
          c₀.integer hB hBf (orientCast heq.symm w) =
            c₀.integer (heq ▸ hB) (conjOfEquiv (p t₀).val (E' t) (F' t) (p t₀).property).fredholm w := by
        rintro _ hB hBf rfl w; rfl
      rw [hcast_int (p t).val ht (p t).property (hp_conj t)]
      exact hloc
    have hpt_cont : ContinuousAt pt_in t₀ := by
      refine continuousAt_subtype_mk (p.continuous.continuousAt.congr ?_)
      filter_upwards [hp_nhds] with t ht
      simp only [pt_in, ht, ↓reduceDIte]
    have hci : Continuous c₀.integralPoint :=
      continuous_iff_coinduced_le.mpr (le_iSup₂_of_le (p t₀) c₀ le_rfl)
    exact (hci.continuousAt.comp (hpt_cont.prod continuousAt_const)).congr
      (hconst.mono fun t ht => ht.symm)
  · have h0 : cOr 0 v = orientCast (hp 0).symm (orientCast hp0 w0) := by
      simp only [cOr, hv_def, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
    have hw0_eq : w0 = orientCast hp0.symm (orientCast hp0 w0) := by
      have hinv : ∀ {A B : W →L[ℝ] Y} (heq : A = B) (x : fredholmOrientation A),
          x = orientCast heq.symm (orientCast heq x) := by rintro _ _ rfl x; rfl
      exact hinv hp0 w0
    show (⟨p 0, cOr 0 v⟩ : IntegralTotal W Y) = ⟨a, w0⟩
    rw [h0]
    conv_rhs => rw [hw0_eq]
    exact sigma_eq_orientCast_both p.source (hp 0).symm hp0.symm (orientCast hp0 w0)
  · set w1 : fredholmOrientation (conjugated D (E 1) (F 1)) :=
      (conjOfEquiv D (E 1) (F 1) hD).orientation D (E 1) (F 1) hD v
    exact sigma_eq_orientCast_both p.target (hp 1).symm hp1 w1

end ConjTransport

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.PathIndependence.GaugeSign
end

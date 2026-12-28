import ImplicitAtlas.Specs.Full.EL.FloerHoferOrientation
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferAlgebra.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Stabilization.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.DeterminantFamily.Basic

/-!
# Path transport under reversal, concatenation, and conjugation

Establishes the basic algebraic functoriality of `FamilyDet.pathTransport` and
`Conjugation.orientation` needed for `FloerOrientationCoherent` and reverse Floer transports:
- `pathTransport_symm`: reversal inverts `pathTransport`;
- `pathTransport_trans`: concatenation composes `pathTransport`;
- `pathTransport_conjPath`: conjugation by Banach isomorphisms `(e, f)` intertwines
  `pathTransport` via `Conjugation.orientation`, proved by showing that conjugation induces a
  continuous map on `FamilyDet.IntegralTotal` for `FamilyDet.integralTopology`.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.Coherence

open ImplicitAtlas.Full.EL ImplicitAtlas.Full.EL.FamilyDet ImplicitAtlas.Full.EL.DetFrame
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferAlgebra
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Stabilization.Naturality
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.DeterminantFamily

section ConjugationHelpers

variable {W₁ Y₁ W Y W₂ Y₂ : Type}
  [NormedAddCommGroup W₁] [NormedSpace ℝ W₁]
  [NormedAddCommGroup Y₁] [NormedSpace ℝ Y₁]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup W₂] [NormedSpace ℝ W₂]
  [NormedAddCommGroup Y₂] [NormedSpace ℝ Y₂]

theorem conjugated_apply (D : W₁ →L[ℝ] Y₁) (e : W₁ ≃L[ℝ] W) (f : Y₁ ≃L[ℝ] Y) (w : W) :
    conjugated D e f w = f (D (e.symm w)) := rfl

theorem conjugated_trans (D : W₁ →L[ℝ] Y₁) (e₁ : W₁ ≃L[ℝ] W) (f₁ : Y₁ ≃L[ℝ] Y)
    (e₂ : W ≃L[ℝ] W₂) (f₂ : Y ≃L[ℝ] Y₂) :
    conjugated (conjugated D e₁ f₁) e₂ f₂ = conjugated D (e₁.trans e₂) (f₁.trans f₂) := by
  ext w
  rfl

/-- Cast between `fredholmOrientation D₁` and `fredholmOrientation D₂` along `D₁ = D₂`. -/
def orientCast {D₁ D₂ : W →L[ℝ] Y} (h : D₁ = D₂) :
    fredholmOrientation D₁ ≃ₗ[ℤ] fredholmOrientation D₂ := by
  subst h
  exact LinearEquiv.refl ℤ _

@[simp] theorem orientCast_refl (D : W →L[ℝ] Y) :
    orientCast (rfl : D = D) = LinearEquiv.refl ℤ _ := rfl

/-- Canonical `Conjugation` induced by continuous linear equivalences `(e, f)`. -/
def conjOfEquiv (D : W₁ →L[ℝ] Y₁) (e : W₁ ≃L[ℝ] W) (f : Y₁ ≃L[ℝ] Y)
    (hD : fredholmCondition D) : Conjugation D e f := by
  let kerEquiv : operatorKernel D ≃ₗ[ℝ] operatorKernel (conjugated D e f) :=
    { toFun := fun a => ⟨e a.val, by
        change f (D (e.symm (e a.val))) = 0
        rw [e.symm_apply_apply]
        have ha : D a.val = 0 := a.property
        rw [ha, map_zero]⟩
      invFun := fun b => ⟨e.symm b.val, by
        change D (e.symm b.val) = 0
        have hb : f (D (e.symm b.val)) = 0 := b.property
        exact f.injective (hb.trans (map_zero f).symm)⟩
      left_inv := fun a => Subtype.ext (e.symm_apply_apply a.val)
      right_inv := fun b => Subtype.ext (e.apply_symm_apply b.val)
      map_add' := fun a b => Subtype.ext (map_add e a.val b.val)
      map_smul' := fun r a => Subtype.ext (map_smul e r a.val) }
  have hmap : Submodule.map f.toLinearEquiv.toLinearMap (LinearMap.range D.toLinearMap) =
      LinearMap.range (conjugated D e f).toLinearMap := by
    ext y
    simp only [Submodule.mem_map, LinearMap.mem_range, ContinuousLinearMap.coe_coe,
      ContinuousLinearEquiv.coe_toLinearEquiv]
    constructor
    · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
      exact ⟨e x, by rw [conjugated_apply, e.symm_apply_apply]; rfl⟩
    · rintro ⟨w, rfl⟩
      exact ⟨D (e.symm w), ⟨e.symm w, rfl⟩, rfl⟩
  let cokerEquiv : operatorCokernel D ≃ₗ[ℝ] operatorCokernel (conjugated D e f) :=
    Submodule.Quotient.equiv (LinearMap.range D.toLinearMap)
      (LinearMap.range (conjugated D e f).toLinearMap) f.toLinearEquiv hmap
  have hrange : Set.range (conjugated D e f) = f.symm ⁻¹' Set.range D := by
    ext y
    simp only [Set.mem_range, Set.mem_preimage]
    constructor
    · rintro ⟨w, rfl⟩
      exact ⟨e.symm w, (f.symm_apply_apply (D (e.symm w))).symm⟩
    · rintro ⟨x, hx⟩
      refine ⟨e x, ?_⟩
      rw [conjugated_apply, e.symm_apply_apply, hx, f.apply_symm_apply]
  have hclosed : IsClosed (Set.range (conjugated D e f)) := by
    rw [hrange]
    exact hD.1.preimage f.symm.continuous
  letI : FiniteDimensional ℝ (operatorKernel D) := hD.2.1
  letI : FiniteDimensional ℝ (operatorCokernel D) := hD.2.2
  have hfinKer : FiniteDimensional ℝ (operatorKernel (conjugated D e f)) :=
    Module.Finite.equiv kerEquiv
  have hfinCoker : FiniteDimensional ℝ (operatorCokernel (conjugated D e f)) :=
    Module.Finite.equiv cokerEquiv
  exact
    { ker := kerEquiv
      ker_apply := fun _ => rfl
      coker := cokerEquiv
      coker_apply := fun _ => rfl
      fredholm := ⟨hclosed, hfinKer, hfinCoker⟩ }

theorem conjugation_ker_eq {D : W₁ →L[ℝ] Y₁} {e : W₁ ≃L[ℝ] W} {f : Y₁ ≃L[ℝ] Y}
    (c₁ c₂ : Conjugation D e f) : c₁.ker = c₂.ker := by
  ext a
  exact (c₁.ker_apply a).trans (c₂.ker_apply a).symm

theorem conjugation_coker_eq {D : W₁ →L[ℝ] Y₁} {e : W₁ ≃L[ℝ] W} {f : Y₁ ≃L[ℝ] Y}
    (c₁ c₂ : Conjugation D e f) : c₁.coker = c₂.coker := by
  apply LinearEquiv.ext
  intro q
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  exact (c₁.coker_apply y).trans (c₂.coker_apply y).symm

theorem conjugation_orientation_eq {D : W₁ →L[ℝ] Y₁} {e : W₁ ≃L[ℝ] W} {f : Y₁ ≃L[ℝ] Y}
    (c₁ c₂ : Conjugation D e f) (hD : fredholmCondition D) :
    c₁.orientation D e f hD = c₂.orientation D e f hD := by
  unfold Conjugation.orientation
  rw [conjugation_ker_eq c₁ c₂, conjugation_coker_eq c₁ c₂]

theorem push_push {A B C : Type} [AddCommGroup A] [Module ℝ A] [AddCommGroup B] [Module ℝ B]
    [AddCommGroup C] [Module ℝ C] (a : DetFrame.Frame A) (u : A ≃ₗ[ℝ] B) (v : B ≃ₗ[ℝ] C) :
    DetFrame.push (DetFrame.push a u) v = DetFrame.push a (u.trans v) := by
  refine Basis.eq_of_apply_eq fun i => ?_
  simp only [DetFrame.push, Basis.reindex_apply, Basis.map_apply, LinearEquiv.trans_apply]
  congr 1

theorem detFrame_transport_trans {A B C A' B' C' : Type}
    [AddCommGroup A] [Module ℝ A] [AddCommGroup B] [Module ℝ B] [AddCommGroup C] [Module ℝ C]
    [AddCommGroup A'] [Module ℝ A'] [AddCommGroup B'] [Module ℝ B'] [AddCommGroup C'] [Module ℝ C']
    (a : DetFrame.Frame A) (a' : DetFrame.Frame A')
    (u₁ : A ≃ₗ[ℝ] B) (v₁ : A' ≃ₗ[ℝ] B') (u₂ : B ≃ₗ[ℝ] C) (v₂ : B' ≃ₗ[ℝ] C') :
    (DetFrame.transport a a' u₁ v₁).trans
        (DetFrame.transport (DetFrame.push a u₁) (DetFrame.push a' v₁) u₂ v₂) =
      DetFrame.transport a a' (u₁.trans u₂) (v₁.trans v₂) := by
  apply LinearEquiv.ext
  intro x
  simp only [DetFrame.transport, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply,
    push_push]

private theorem orientCast_transport_eq {D : W₁ →L[ℝ] Y₁} {D₁ D₂ : W₂ →L[ℝ] Y₂}
    (g : Y₁ → Y₂) (heq : D₁ = D₂)
    (a : DetFrame.Frame (operatorKernel D)) (b : DetFrame.Frame (operatorCokernel D))
    (u₁ : operatorKernel D ≃ₗ[ℝ] operatorKernel D₁)
    (v₁ : operatorCokernel D ≃ₗ[ℝ] operatorCokernel D₁)
    (u₂ : operatorKernel D ≃ₗ[ℝ] operatorKernel D₂)
    (v₂ : operatorCokernel D ≃ₗ[ℝ] operatorCokernel D₂)
    (hu : ∀ x, (u₁ x).val = (u₂ x).val)
    (hv : ∀ y, v₁ ((LinearMap.range D.toLinearMap).mkQ y) =
      (LinearMap.range D₁.toLinearMap).mkQ (g y))
    (hv₂ : ∀ y, v₂ ((LinearMap.range D.toLinearMap).mkQ y) =
      (LinearMap.range D₂.toLinearMap).mkQ (g y)) :
    (orientationTransport (DetFrame.transport a b u₁ v₁)).trans (orientCast heq) =
      orientationTransport (DetFrame.transport a b u₂ v₂) := by
  subst heq
  simp only [orientCast_refl, LinearEquiv.trans_refl]
  have hkeq : u₁ = u₂ := LinearEquiv.ext fun x => Subtype.ext (hu x)
  have hceq : v₁ = v₂ := by
    apply LinearEquiv.ext
    intro q
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    exact (hv y).trans (hv₂ y).symm
  rw [hkeq, hceq]

theorem conjugation_orientation_trans {D : W₁ →L[ℝ] Y₁} (hD : fredholmCondition D)
    (e₁ : W₁ ≃L[ℝ] W) (f₁ : Y₁ ≃L[ℝ] Y) (e₂ : W ≃L[ℝ] W₂) (f₂ : Y ≃L[ℝ] Y₂)
    (c₁ : Conjugation D e₁ f₁) (c₂ : Conjugation (conjugated D e₁ f₁) e₂ f₂)
    (c₁₂ : Conjugation D (e₁.trans e₂) (f₁.trans f₂)) :
    ((c₁.orientation D e₁ f₁ hD).trans
        (c₂.orientation (conjugated D e₁ f₁) e₂ f₂ c₁.fredholm)).trans
        (orientCast (conjugated_trans D e₁ f₁ e₂ f₂)) =
      c₁₂.orientation D (e₁.trans e₂) (f₁.trans f₂) hD := by
  letI : FiniteDimensional ℝ (operatorKernel D) := hD.2.1
  letI : FiniteDimensional ℝ (operatorCokernel D) := hD.2.2
  let a := Module.finBasis ℝ (operatorKernel D)
  let b := Module.finBasis ℝ (operatorCokernel D)
  rw [frameIndependent D e₁ f₁ c₁ hD a b,
    frameIndependent (conjugated D e₁ f₁) e₂ f₂ c₂ c₁.fredholm
      (DetFrame.push a c₁.ker) (DetFrame.push b c₁.coker),
    ← orientationTransport_trans, detFrame_transport_trans,
    frameIndependent D (e₁.trans e₂) (f₁.trans f₂) c₁₂ hD a b]
  refine orientCast_transport_eq (fun y => f₂ (f₁ y)) (conjugated_trans D e₁ f₁ e₂ f₂) a b
    (c₁.ker.trans c₂.ker) (c₁.coker.trans c₂.coker) c₁₂.ker c₁₂.coker ?_ ?_ ?_
  · intro x
    change (c₂.ker (c₁.ker x)).val = (c₁₂.ker x).val
    rw [c₂.ker_apply, c₁.ker_apply, c₁₂.ker_apply]
    rfl
  · intro y
    change c₂.coker (c₁.coker ((LinearMap.range D.toLinearMap).mkQ y)) = _
    rw [c₁.coker_apply, c₂.coker_apply]
  · intro y
    exact c₁₂.coker_apply y

end ConjugationHelpers

section ConjContinuity

variable {W₁ Y₁ W Y : Type}
  [NormedAddCommGroup W₁] [NormedSpace ℝ W₁]
  [NormedAddCommGroup Y₁] [NormedSpace ℝ Y₁]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Conjugation of the Fredholm locus by Banach isomorphisms `(e, f)`. -/
def conjLocus (e : W₁ ≃L[ℝ] W) (f : Y₁ ≃L[ℝ] Y) (a : Locus W₁ Y₁) : Locus W Y :=
  ⟨conjugated a.val e f, (conjOfEquiv a.val e f a.property).fredholm⟩

theorem continuous_conjLocus (e : W₁ ≃L[ℝ] W) (f : Y₁ ≃L[ℝ] Y) :
    Continuous (conjLocus e f) := by
  refine Continuous.subtype_mk ?_ _
  exact continuous_const.clm_comp (continuous_subtype_val.clm_comp continuous_const)

/-- Conjugation of a path in the Fredholm locus. -/
def conjPath (e : W₁ ≃L[ℝ] W) (f : Y₁ ≃L[ℝ] Y) {a b : Locus W₁ Y₁} (p : Path a b) :
    Path (conjLocus e f a) (conjLocus e f b) :=
  p.map (continuous_conjLocus e f)

/-- Conjugation on the integral total space `IntegralTotal`. -/
def conjTotal (e : W₁ ≃L[ℝ] W) (f : Y₁ ≃L[ℝ] Y) (z : IntegralTotal W₁ Y₁) : IntegralTotal W Y :=
  ⟨conjLocus e f z.1, (conjOfEquiv z.1.val e f z.1.property).orientation z.1.val e f z.1.property z.2⟩

private def prodAuxEquiv (n : ℕ) (e : W₁ ≃L[ℝ] W) : (Aux n × W₁) ≃L[ℝ] (Aux n × W) where
  toFun p := (p.1, e p.2)
  invFun p := (p.1, e.symm p.2)
  left_inv p := Prod.ext rfl (e.symm_apply_apply p.2)
  right_inv p := Prod.ext rfl (e.apply_symm_apply p.2)
  map_add' p q := Prod.ext rfl (map_add e p.2 q.2)
  map_smul' r p := Prod.ext rfl (map_smul e r p.2)
  continuous_toFun := continuous_fst.prod_mk (e.continuous.comp continuous_snd)
  continuous_invFun := continuous_fst.prod_mk (e.symm.continuous.comp continuous_snd)

private theorem augmented_conjugated (D : W₁ →L[ℝ] Y₁) (e : W₁ ≃L[ℝ] W) (f : Y₁ ≃L[ℝ] Y)
    {n : ℕ} (L : Aux n →ₗ[ℝ] Y₁) :
    augmented (conjugated D e f) (f.toLinearEquiv.toLinearMap.comp L) =
      f.toContinuousLinearMap.comp
        ((augmented D L).comp (prodAuxEquiv n e).symm.toContinuousLinearMap) := by
  apply ContinuousLinearMap.ext
  rintro ⟨a, w⟩
  change f (L a) + f (D (e.symm w)) = f (L a + D (e.symm w))
  rw [map_add]

private def stabKerEquiv (D : W₁ →L[ℝ] Y₁) (e : W₁ ≃L[ℝ] W) (f : Y₁ ≃L[ℝ] Y)
    {n : ℕ} (L : Aux n →ₗ[ℝ] Y₁) :
    stabilizedKernel D L ≃ₗ[ℝ]
      stabilizedKernel (conjugated D e f) (f.toLinearEquiv.toLinearMap.comp L) where
  toFun z := ⟨(z.val.1, e z.val.2), by
    change f (L z.val.1) + f (D (e.symm (e z.val.2))) = 0
    rw [e.symm_apply_apply, ← map_add]
    have hz : L z.val.1 + D z.val.2 = 0 := z.property
    rw [hz, map_zero]⟩
  invFun z := ⟨(z.val.1, e.symm z.val.2), by
    change L z.val.1 + D (e.symm z.val.2) = 0
    have hz : f (L z.val.1) + f (D (e.symm z.val.2)) = 0 := z.property
    rw [← map_add] at hz
    exact f.injective (hz.trans (map_zero f).symm)⟩
  left_inv z := Subtype.ext (Prod.ext rfl (e.symm_apply_apply z.val.2))
  right_inv z := Subtype.ext (Prod.ext rfl (e.apply_symm_apply z.val.2))
  map_add' _ _ := Subtype.ext (Prod.ext rfl (map_add e _ _))
  map_smul' _ _ := Subtype.ext (Prod.ext rfl (map_smul e _ _))

private def pushCentre {A : W₁ →L[ℝ] Y₁} (c : Centre A) (e : W₁ ≃L[ℝ] W) (f : Y₁ ≃L[ℝ] Y) :
    Centre (conjugated A e f) where
  dim := c.dim
  aux := f.toLinearEquiv.toLinearMap.comp c.aux
  right := (prodAuxEquiv c.dim e).toContinuousLinearMap.comp
    (c.right.comp f.symm.toContinuousLinearMap)
  split := fun y => by
    have haug := augmented_conjugated A e f c.aux
    change (augmented (conjugated A e f) (f.toLinearEquiv.toLinearMap.comp c.aux))
      ((prodAuxEquiv c.dim e) (c.right (f.symm y))) = y
    rw [haug]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.symm_apply_apply]
    rw [c.split (f.symm y), f.apply_symm_apply]
  basisK := DetFrame.push c.basisK (stabKerEquiv A e f c.aux)
  basisF := c.basisF

private theorem pushCentre_comp_right {A D : W₁ →L[ℝ] Y₁} (c : Centre A)
    (e : W₁ ≃L[ℝ] W) (f : Y₁ ≃L[ℝ] Y) :
    (augmented (conjugated D e f) (pushCentre c e f).aux).comp (pushCentre c e f).right =
      f.toContinuousLinearMap.comp
        (((augmented D c.aux).comp c.right).comp f.symm.toContinuousLinearMap) := by
  ext y
  change (augmented (conjugated D e f) (f.toLinearEquiv.toLinearMap.comp c.aux))
    ((prodAuxEquiv c.dim e) (c.right (f.symm y))) = _
  rw [augmented_conjugated]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.symm_apply_apply]

private theorem pushCentre_mem {A D : W₁ →L[ℝ] Y₁} (c : Centre A)
    (e : W₁ ≃L[ℝ] W) (f : Y₁ ≃L[ℝ] Y) (h : D ∈ c.domain) :
    conjugated D e f ∈ (pushCentre c e f).domain := by
  obtain ⟨r, hr⟩ := h
  refine ⟨f.symm.trans (r.trans f), ?_⟩
  rw [pushCentre_comp_right, hr]
  ext y
  rfl

private theorem pushCentre_correct {A D : W₁ →L[ℝ] Y₁} (c : Centre A)
    (e : W₁ ≃L[ℝ] W) (f : Y₁ ≃L[ℝ] Y) (h : D ∈ c.domain) :
    correct (augmented (conjugated D e f) (pushCentre c e f).aux) (pushCentre c e f).right =
      (prodAuxEquiv c.dim e).toContinuousLinearMap.comp
        ((correct (augmented D c.aux) c.right).comp f.symm.toContinuousLinearMap) := by
  obtain ⟨r, hr⟩ := h
  have hr' : (augmented (conjugated D e f) (pushCentre c e f).aux).comp (pushCentre c e f).right =
      (f.symm.trans (r.trans f)).toContinuousLinearMap := by
    rw [pushCentre_comp_right, hr]
    ext y
    rfl
  apply ContinuousLinearMap.ext
  intro y
  unfold correct
  simp only [ContinuousLinearMap.comp_apply]
  rw [hr', hr, ContinuousLinearMap.inverse_equiv, ContinuousLinearMap.inverse_equiv]
  change (prodAuxEquiv c.dim e) (c.right (f.symm (f (r.symm (f.symm y))))) =
    (prodAuxEquiv c.dim e) (c.right (r.symm (f.symm y)))
  rw [f.symm_apply_apply]

private theorem pushCentre_move {A D : W₁ →L[ℝ] Y₁} (c : Centre A)
    (e : W₁ ≃L[ℝ] W) (f : Y₁ ≃L[ℝ] Y) (h : D ∈ c.domain) (x : stabilizedKernel A c.aux) :
    stabKerEquiv D e f c.aux (c.move h x) =
      (pushCentre c e f).move (pushCentre_mem c e f h) (stabKerEquiv A e f c.aux x) := by
  apply Subtype.ext
  have hL : (stabKerEquiv D e f c.aux (c.move h x)).val =
      prodAuxEquiv c.dim e (project (augmented D c.aux) (correct (augmented D c.aux) c.right) x.val) :=
    rfl
  have hR : ((pushCentre c e f).move (pushCentre_mem c e f h) (stabKerEquiv A e f c.aux x)).val =
      project (augmented (conjugated D e f) (pushCentre c e f).aux)
        (correct (augmented (conjugated D e f) (pushCentre c e f).aux) (pushCentre c e f).right)
        (prodAuxEquiv c.dim e x.val) :=
    rfl
  rw [hL, hR, project_apply, project_apply, map_sub, pushCentre_correct c e f h]
  congr 1
  change prodAuxEquiv c.dim e (correct (augmented D c.aux) c.right (augmented D c.aux x.val)) =
    prodAuxEquiv c.dim e (correct (augmented D c.aux) c.right
      (f.symm (augmented (conjugated D e f) (f.toLinearEquiv.toLinearMap.comp c.aux)
        (prodAuxEquiv c.dim e x.val))))
  rw [augmented_conjugated]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.symm_apply_apply]

private theorem pushCentre_scale {A D : W₁ →L[ℝ] Y₁} (c : Centre A)
    (e : W₁ ≃L[ℝ] W) (f : Y₁ ≃L[ℝ] Y) (h : D ∈ c.domain) (hD : fredholmCondition D)
    (x : determinantModel D) :
    letI : FiniteDimensional ℝ (operatorKernel D) := hD.2.1
    letI : FiniteDimensional ℝ (operatorCokernel D) := hD.2.2
    let cg := conjOfEquiv D e f hD
    (pushCentre c e f).scale (pushCentre_mem c e f h) cg.fredholm
      (DetFrame.transport (Module.finBasis ℝ (operatorKernel D))
        (Module.finBasis ℝ (operatorCokernel D)) cg.ker cg.coker x) =
      c.scale h hD x := by
  letI : FiniteDimensional ℝ (operatorKernel D) := hD.2.1
  letI : FiniteDimensional ℝ (operatorCokernel D) := hD.2.2
  let cg := conjOfEquiv D e f hD
  let v := stabKerEquiv D e f c.aux
  have hnat := chartNaturality_spec D c.aux hD (CanCorrect.split h).onto
    (conjugated D e f) (pushCentre c e f).aux cg.fredholm
    (CanCorrect.split (pushCentre_mem c e f h)).onto
    cg.ker v (LinearEquiv.refl ℝ (Aux c.dim)) cg.coker
    (fun a => Subtype.ext (Prod.ext rfl (cg.ker_apply a).symm))
    (fun k => rfl)
    (fun a => cg.coker_apply (c.aux a))
    (Module.finBasis ℝ (operatorKernel D))
    (DetFrame.push c.basisK (c.move h)) c.basisF
    (Module.finBasis ℝ (operatorCokernel D)) x
  have hpushK : DetFrame.push (DetFrame.push c.basisK (c.move h)) v =
      DetFrame.push (pushCentre c e f).basisK ((pushCentre c e f).move (pushCentre_mem c e f h)) := by
    change DetFrame.push (DetFrame.push c.basisK (c.move h)) v =
      DetFrame.push (DetFrame.push c.basisK (stabKerEquiv A e f c.aux))
        ((pushCentre c e f).move (pushCentre_mem c e f h))
    rw [push_push, push_push]
    congr 1
    exact LinearEquiv.ext fun z => pushCentre_move c e f h z
  have hpushF : DetFrame.push c.basisF (LinearEquiv.refl ℝ (Aux c.dim)) = c.basisF := by
    refine Basis.eq_of_apply_eq fun i => ?_
    simp [DetFrame.push]
  unfold Centre.scale
  simp only [LinearEquiv.trans_apply]
  rw [hnat, ← hpushK]
  conv_lhs => rw [show (pushCentre c e f).basisF = DetFrame.push c.basisF (LinearEquiv.refl ℝ (Aux c.dim))
    from hpushF.symm]
  simp only [DetFrame.transport, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]

private theorem pushCentre_integer {A D : W₁ →L[ℝ] Y₁} (c : Centre A)
    (e : W₁ ≃L[ℝ] W) (f : Y₁ ≃L[ℝ] Y) (h : D ∈ c.domain) (hD : fredholmCondition D)
    (v : fredholmOrientation D) :
    let cg := conjOfEquiv D e f hD
    (pushCentre c e f).integer (pushCentre_mem c e f h) cg.fredholm
      (cg.orientation D e f hD v) = c.integer h hD v := by
  letI : FiniteDimensional ℝ (operatorKernel D) := hD.2.1
  letI : FiniteDimensional ℝ (operatorCokernel D) := hD.2.2
  let cg := conjOfEquiv D e f hD
  unfold Centre.integer Conjugation.orientation
  simp only [LinearEquiv.trans_apply, orientationEvalEquiv_apply, orientationTransport_apply]
  set tr := DetFrame.transport (Module.finBasis ℝ (operatorKernel D))
    (Module.finBasis ℝ (operatorCokernel D)) cg.ker cg.coker
  have h1 : (pushCentre c e f).scale (pushCentre_mem c e f h) cg.fredholm
      (tr ((c.scale h hD).symm 1)) = 1 := by
    rw [pushCentre_scale c e f h hD, LinearEquiv.apply_symm_apply]
  have h2 : tr.symm (((pushCentre c e f).scale (pushCentre_mem c e f h) cg.fredholm).symm 1) =
      (c.scale h hD).symm 1 := by
    apply tr.injective
    rw [LinearEquiv.apply_symm_apply]
    apply ((pushCentre c e f).scale (pushCentre_mem c e f h) cg.fredholm).injective
    rw [LinearEquiv.apply_symm_apply, h1]
  exact congrArg v.val h2

/-- Conjugation is continuous on `IntegralTotal` with respect to `integralTopology`. -/
theorem continuous_conjTotal (e : W₁ ≃L[ℝ] W) (f : Y₁ ≃L[ℝ] Y) :
    @Continuous (IntegralTotal W₁ Y₁) (IntegralTotal W Y)
      (integralTopology W₁ Y₁) (integralTopology W Y) (conjTotal e f) := by
  letI : TopologicalSpace (IntegralTotal W₁ Y₁) := integralTopology W₁ Y₁
  letI : TopologicalSpace (IntegralTotal W Y) := integralTopology W Y
  rw [continuous_iff_le_induced]
  refine iSup_le fun a => iSup_le fun c => ?_
  rw [← continuous_iff_le_induced, continuous_coinduced_dom]
  have hcont_push : @Continuous _ _ inferInstance (integralTopology W Y)
      (pushCentre c e f).integralPoint :=
    continuous_iff_coinduced_le.mpr (le_iSup₂_of_le (conjLocus e f a) (pushCentre c e f) le_rfl)
  let g : c.patch × ℤ → (pushCentre c e f).patch × ℤ :=
    fun z => (⟨conjLocus e f z.1.val, pushCentre_mem c e f z.1.property⟩, z.2)
  have hg : Continuous g := by
    refine Continuous.prod_mk ?_ continuous_snd
    exact ((continuous_conjLocus e f).comp (continuous_subtype_val.comp continuous_fst)).subtype_mk _
  have hcomp : conjTotal e f ∘ c.integralPoint = (pushCentre c e f).integralPoint ∘ g := by
    funext ⟨⟨z, hz⟩, n⟩
    simp only [Function.comp_apply, conjTotal, Centre.integralPoint, g]
    refine Sigma.ext rfl (heq_of_eq ?_)
    apply ((pushCentre c e f).integer (pushCentre_mem c e f hz)
      (conjOfEquiv z.val e f z.property).fredholm).injective
    rw [pushCentre_integer c e f hz z.property, LinearEquiv.apply_symm_apply]
    dsimp only
    exact (LinearEquiv.apply_symm_apply _ n).symm
  rw [hcomp]
  exact hcont_push.comp hg

end ConjContinuity

section PathTransportLaws

variable {W₁ Y₁ W Y : Type}
  [NormedAddCommGroup W₁] [NormedSpace ℝ W₁] [CompleteSpace W₁]
  [NormedAddCommGroup Y₁] [NormedSpace ℝ Y₁] [CompleteSpace Y₁]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

private theorem continuous_unitSymm : Continuous (unitInterval.symm : Interval → Interval) :=
  (continuous_const.sub continuous_subtype_val).subtype_mk _

/-- Reversal of a path inverts `pathTransport`. -/
theorem pathTransport_symm (h : PathLifting) {a b : Locus W Y} (p : Path a b) :
    pathTransport h p.symm = (pathTransport h p).symm := by
  refine carries_unique (pathTransport_spec h p.symm) ?_
  intro v w
  have hiff : (pathTransport h p).symm v = w ↔ Lifted p w v := by
    rw [LinearEquiv.symm_apply_eq, eq_comm]
    exact (pathTransport_spec h p w v).symm
  rw [hiff]
  letI := integralTopology W Y
  constructor
  · rintro ⟨u, hu, hproj, h0, h1⟩
    refine ⟨fun t => u (unitInterval.symm t), hu.comp continuous_unitSymm, fun t => ?_, ?_, ?_⟩
    · rw [hproj (unitInterval.symm t)]
      change p (unitInterval.symm (unitInterval.symm t)) = p t
      simp
    · simpa using h1
    · simpa using h0
  · rintro ⟨u, hu, hproj, h0, h1⟩
    refine ⟨fun t => u (unitInterval.symm t), hu.comp continuous_unitSymm, fun t => ?_, ?_, ?_⟩
    · exact hproj (unitInterval.symm t)
    · simpa using h1
    · simpa using h0

/-- Concatenation of paths composes `pathTransport`. -/
theorem pathTransport_trans (h : PathLifting) {a b c : Locus W Y} (p : Path a b) (q : Path b c) :
    pathTransport h (p.trans q) = (pathTransport h p).trans (pathTransport h q) := by
  obtain ⟨_, _, _, h₀, _, hl₀⟩ := determinantFamilyAnalysis
  have hp : pathTransport h p = pathTransport h₀ p :=
    carries_unique (pathTransport_spec h p) (pathTransport_spec h₀ p)
  have hq : pathTransport h q = pathTransport h₀ q :=
    carries_unique (pathTransport_spec h q) (pathTransport_spec h₀ q)
  have hpq : pathTransport h (p.trans q) = pathTransport h₀ (p.trans q) :=
    carries_unique (pathTransport_spec h (p.trans q)) (pathTransport_spec h₀ (p.trans q))
  rw [hp, hq, hpq]
  exact (hl₀ a b p).1 c q

/-- Naturality of `pathTransport` under conjugation by Banach isomorphisms. -/
theorem pathTransport_conjPath (h : PathLifting) (e : W₁ ≃L[ℝ] W) (f : Y₁ ≃L[ℝ] Y)
    {a b : Locus W₁ Y₁} (p : Path a b) :
    pathTransport h (conjPath e f p) =
      ((conjOfEquiv a.val e f a.property).orientation a.val e f a.property).symm.trans
        ((pathTransport h p).trans
          ((conjOfEquiv b.val e f b.property).orientation b.val e f b.property)) := by
  let ca := (conjOfEquiv a.val e f a.property).orientation a.val e f a.property
  let cb := (conjOfEquiv b.val e f b.property).orientation b.val e f b.property
  apply LinearEquiv.ext
  intro v
  apply (pathTransport_spec h (conjPath e f p) v (cb (pathTransport h p (ca.symm v)))).mp
  letI : TopologicalSpace (IntegralTotal W₁ Y₁) := integralTopology W₁ Y₁
  letI : TopologicalSpace (IntegralTotal W Y) := integralTopology W Y
  obtain ⟨u, hu, hproj, h0, h1⟩ :=
    (pathTransport_spec h p (ca.symm v) (pathTransport h p (ca.symm v))).mpr rfl
  refine ⟨fun t => conjTotal e f (u t), (continuous_conjTotal e f).comp hu, fun t => ?_, ?_, ?_⟩
  · change conjLocus e f (u t).1 = conjLocus e f (p t)
    rw [hproj t]
  · dsimp only
    rw [h0]
    exact Sigma.ext rfl (heq_of_eq (ca.apply_symm_apply v))
  · dsimp only
    rw [h1]
    rfl

end PathTransportLaws

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.Coherence
end

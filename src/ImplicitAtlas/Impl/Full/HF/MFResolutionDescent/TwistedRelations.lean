import ImplicitAtlas.Impl.Full.HF.MFResolutionDescent.DiagonalUnit

/-!
# MF resolution descent: coefficient relations

Relation (7.6.1) for `EQ.mfCoefficient` and the value `1` of diagonal coefficients on loops.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open scoped Classical TensorProduct

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 1000000

namespace ImplicitAtlas.Full.HF.MFResolutionDescent

open ImplicitAtlas ImplicitAtlas.Full
open ImplicitAtlas.Full.HF
open ImplicitAtlas.Full.EQ
open ImplicitAtlas.Full.FA
open ImplicitAtlas.Full.FA.DgModule
open ImplicitAtlas.Full.FA.AugmentedFlow
open ImplicitAtlas.Full.FA.DiagonalUnit
open ImplicitAtlas.Full.FA.DescentAlgebra
open ImplicitAtlas.Full.FA.TwistedRelations

section MFTwistedRelations

variable {X : SimpBase.{0}} {P : Generators.{0, 0} X.toSemiBase} {H : Type} [Group H]
  {E : EquivariantFlowCategoryDiagram X.toSemiBase P H} {A : EquivariantCornerAtlas E}
  {ω : CornerAtlas.EquivariantCoherentOrientation E A} {R : Type} [CommRing R]

section CoefRel

variable {n : ℕ} (ρ : MFAugmentedResolutionCell E A ω R n)

/-- `[[E]]` on degree-`0` chains of `ρ.replacement.Q`, read in `R`. -/
private def mfEvalL (t : FlowTriple (Generators.pullback ρ.toSemiMap.toHom P)) (m : ℤ) :
    (ρ.replacement.Q.obj t).X m →ₗ[R] R :=
  if h : m = 0 then
    (ρ.constIso t).symm.toLinearMap ∘ₗ ((ρ.fundamentalMap.app t).f 0).hom ∘ₗ
      ((ρ.replacement.Q.obj t).XIsoOfEq h).hom.hom
  else 0

private theorem mfEvalL_zero_deg (t : FlowTriple (Generators.pullback ρ.toSemiMap.toHom P))
    (x : (ρ.replacement.Q.obj t).X 0) :
    mfEvalL ρ t 0 x = (ρ.constIso t).symm (((ρ.fundamentalMap.app t).f 0).hom x) := by
  unfold mfEvalL
  rw [dif_pos rfl]
  simp

private theorem mfEvalL_of_ne (t : FlowTriple (Generators.pullback ρ.toSemiMap.toHom P)) (m : ℤ)
    (h : m ≠ 0) (x : (ρ.replacement.Q.obj t).X m) : mfEvalL ρ t m x = 0 := by
  unfold mfEvalL
  rw [dif_neg h]
  rfl

private theorem mfEvalL_XIsoOfEq (t : FlowTriple (Generators.pullback ρ.toSemiMap.toHom P))
    {m m' : ℤ} (h : m = m') (x : (ρ.replacement.Q.obj t).X m) :
    mfEvalL ρ t m' (((ρ.replacement.Q.obj t).XIsoOfEq h).hom.hom x) = mfEvalL ρ t m x := by
  subst h
  simp

private theorem mfCoef_eq (t : FlowTriple (Generators.pullback ρ.toSemiMap.toHom P)) :
    mfCoefficient ρ t = mfEvalL ρ t (FreeResolution.cochainDegree t) (ρ.lamTilde t) := by
  unfold mfCoefficient mfEvalL
  by_cases h : t.vdim = 0
  · have h' : FreeResolution.cochainDegree t = 0 := by unfold FreeResolution.cochainDegree; omega
    rw [dif_pos h, dif_pos h']
    rfl
  · have h' : ¬ FreeResolution.cochainDegree t = 0 := by unfold FreeResolution.cochainDegree; omega
    rw [dif_neg h, dif_neg h']
    rfl

private theorem mfEvalL_d (t : FlowTriple (Generators.pullback ρ.toSemiMap.toHom P)) (m m' : ℤ)
    (h : m + 1 = m') (x : (ρ.replacement.Q.obj t).X m) :
    mfEvalL ρ t m' (((ρ.replacement.Q.obj t).d m m').hom x) = 0 := by
  by_cases h0 : m' = 0
  · subst h0
    rw [mfEvalL_zero_deg]
    have hx : ((ρ.fundamentalMap.app t).f m).hom x = 0 := by
      have : Subsingleton ((ρ.const.obj t).X m) := ρ.const_vanish t m (by omega)
      exact Subsingleton.elim _ _
    have hc := congrArg (fun φ => φ.hom x) ((ρ.fundamentalMap.app t).comm m 0)
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hc
    rw [← hc, hx, map_zero, map_zero]
  · rw [mfEvalL_of_ne ρ t m' h0]

private theorem mfEvalL_prod (t : FlowTriple (Generators.pullback ρ.toSemiMap.toHom P))
    (k : Fin (t.n + 1))
    (q : (Generators.pullback ρ.toSemiMap.toHom P).gen ((SemiBase.stdSimplex n).vertexAt t.σ k))
    (hl : 0 < k.val ∨ (Generators.pullback ρ.toSemiMap.toHom P).action _ t.p <
      (Generators.pullback ρ.toSemiMap.toHom P).action _ q)
    (hr : k.val < t.n ∨ (Generators.pullback ρ.toSemiMap.toHom P).action _ q <
      (Generators.pullback ρ.toSemiMap.toHom P).action _ t.q)
    (i j m : ℤ) (h : i + j = m) (hm : m = 0)
    (x : (ρ.replacement.Q.obj (t.left k q hl)).X i)
    (y : (ρ.replacement.Q.obj (t.right k q hr)).X j) :
    mfEvalL ρ t m (((ρ.replacement.Q.prod t k q hl hr).f m).hom
        (FreeResolution.tensorElem _ _ i j m h x y)) =
      mfEvalL ρ (t.left k q hl) i x * mfEvalL ρ (t.right k q hr) j y := by
  subst hm
  rw [mfEvalL_zero_deg]
  have hc := congrArg (fun φ => (φ.f 0).hom (FreeResolution.tensorElem _ _ i j 0 h x y))
    (ρ.fundamentalMap.comm_prod t k q hl hr)
  simp only [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply] at hc
  rw [tensorElem_map] at hc
  rw [← hc]
  by_cases hi : i = 0
  · have hj : j = 0 := by omega
    subst hi hj
    rw [mfEvalL_zero_deg, mfEvalL_zero_deg]
    obtain ⟨a, ha⟩ := (ρ.constIso (t.left k q hl)).surjective
      (((ρ.fundamentalMap.app (t.left k q hl)).f 0).hom x)
    obtain ⟨b, hb⟩ := (ρ.constIso (t.right k q hr)).surjective
      (((ρ.fundamentalMap.app (t.right k q hr)).f 0).hom y)
    rw [← ha, ← hb, ρ.const_prod, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply,
      LinearEquiv.symm_apply_apply]
  · have hx : ((ρ.fundamentalMap.app (t.left k q hl)).f i).hom x = 0 := by
      have : Subsingleton ((ρ.const.obj (t.left k q hl)).X i) :=
        ρ.const_vanish (t.left k q hl) i hi
      exact Subsingleton.elim _ _
    rw [hx, tensorElem_zero_left, map_zero, map_zero, mfEvalL_of_ne ρ _ i hi, zero_mul]

private theorem mfEvalL_face (t : FlowTriple (Generators.pullback ρ.toSemiMap.toHom P))
    (k : Fin (t.n + 1)) (h0 : 0 < k.val) (hn : k.val < t.n) (m : ℤ)
    (x : (ρ.replacement.Q.obj (t.omit k h0 hn)).X m) :
    mfEvalL ρ t m (((ρ.replacement.Q.face t k h0 hn).f m).hom x) =
      mfEvalL ρ (t.omit k h0 hn) m x := by
  by_cases hm : m = 0
  · subst hm
    rw [mfEvalL_zero_deg, mfEvalL_zero_deg]
    have hc := congrArg (fun φ => (φ.f 0).hom x) (ρ.fundamentalMap.comm_face t k h0 hn)
    simp only [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply] at hc
    rw [← hc]
    obtain ⟨a, ha⟩ := (ρ.constIso (t.omit k h0 hn)).surjective
      (((ρ.fundamentalMap.app (t.omit k h0 hn)).f 0).hom x)
    rw [← ha, ρ.const_face, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]
  · rw [mfEvalL_of_ne ρ _ m hm, mfEvalL_of_ne ρ _ m hm]

private theorem mf_vdim_of_ne (t : FlowTriple (Generators.pullback ρ.toSemiMap.toHom P))
    (h : mfCoefficient ρ t ≠ 0) : t.vdim = 0 := by
  unfold mfCoefficient at h
  by_contra hc
  exact h (dif_neg hc)

/-- (7.6.1) for `EQ.mfCoefficient` on one flow triple `(σ, p, r)`. -/
theorem mf_coef_relation (t : FlowTriple (Generators.pullback ρ.toSemiMap.toHom P)) :
    (∑ k : Fin (t.n + 1), (-1 : R) ^ (k : ℕ) *
      ∑ᶠ q : (Generators.pullback ρ.toSemiMap.toHom P).gen
          ((SemiBase.stdSimplex n).vertexAt t.σ k),
        if h : (0 < k.val ∨ (Generators.pullback ρ.toSemiMap.toHom P).action _ t.p <
              (Generators.pullback ρ.toSemiMap.toHom P).action _ q) ∧
            (k.val < t.n ∨ (Generators.pullback ρ.toSemiMap.toHom P).action _ q <
              (Generators.pullback ρ.toSemiMap.toHom P).action _ t.q) then
          mfCoefficient ρ (t.left k q h.1) * mfCoefficient ρ (t.right k q h.2)
        else 0) =
      ∑ k ∈ Finset.Ico 1 t.n, (-1 : R) ^ k *
        (if h : 0 < k ∧ k < t.n then
          mfCoefficient ρ (t.omit ⟨k, by omega⟩ h.1 h.2) else 0) := by
  have hd := FreeResolution.cochainDegree_homogeneous (P := Generators.pullback ρ.toSemiMap.toHom P)
  by_cases hv : t.vdim = 1
  swap
  · have h1 : ∀ (k : Fin (t.n + 1)) (q : (Generators.pullback ρ.toSemiMap.toHom P).gen
          ((SemiBase.stdSimplex n).vertexAt t.σ k)),
        (if h : (0 < k.val ∨ (Generators.pullback ρ.toSemiMap.toHom P).action _ t.p <
              (Generators.pullback ρ.toSemiMap.toHom P).action _ q) ∧
            (k.val < t.n ∨ (Generators.pullback ρ.toSemiMap.toHom P).action _ q <
              (Generators.pullback ρ.toSemiMap.toHom P).action _ t.q) then
          mfCoefficient ρ (t.left k q h.1) * mfCoefficient ρ (t.right k q h.2)
        else 0) = 0 := by
      intro k q
      split_ifs with h
      · by_contra hne
        have hl := mf_vdim_of_ne ρ _ (left_ne_zero_of_mul hne)
        have hr := mf_vdim_of_ne ρ _ (right_ne_zero_of_mul hne)
        have := hd.prod t k q h.1 h.2
        unfold FreeResolution.cochainDegree at this
        omega
      · rfl
    have h2 : ∀ k : ℕ, (if h : 0 < k ∧ k < t.n then
        mfCoefficient ρ (t.omit ⟨k, by omega⟩ h.1 h.2) else 0) = 0 := by
      intro k
      split_ifs with h
      · by_contra hne
        have ho := mf_vdim_of_ne ρ _ hne
        have := hd.face t ⟨k, by omega⟩ h.1 h.2
        unfold FreeResolution.cochainDegree at this
        omega
      · rfl
    simp only [h1, h2, finsum_zero, mul_zero, Finset.sum_const_zero]
  have hm : FreeResolution.cochainDegree t + 1 = 0 := by unfold FreeResolution.cochainDegree; omega
  have hS : ∀ k : Fin (t.n + 1),
      mfEvalL ρ t (FreeResolution.cochainDegree t + 1)
        ((ρ.lamSystem.products t k.val).sum fun _ x => x) =
      ∑ᶠ q : (Generators.pullback ρ.toSemiMap.toHom P).gen
          ((SemiBase.stdSimplex n).vertexAt t.σ k),
        if h : (0 < k.val ∨ (Generators.pullback ρ.toSemiMap.toHom P).action _ t.p <
              (Generators.pullback ρ.toSemiMap.toHom P).action _ q) ∧
            (k.val < t.n ∨ (Generators.pullback ρ.toSemiMap.toHom P).action _ q <
              (Generators.pullback ρ.toSemiMap.toHom P).action _ t.q) then
          mfCoefficient ρ (t.left k q h.1) * mfCoefficient ρ (t.right k q h.2)
        else 0 := by
    intro k
    have hterm : ∀ q : (Generators.pullback ρ.toSemiMap.toHom P).gen
          ((SemiBase.stdSimplex n).vertexAt t.σ k),
        (if h : (0 < k.val ∨ (Generators.pullback ρ.toSemiMap.toHom P).action _ t.p <
              (Generators.pullback ρ.toSemiMap.toHom P).action _ q) ∧
            (k.val < t.n ∨ (Generators.pullback ρ.toSemiMap.toHom P).action _ q <
              (Generators.pullback ρ.toSemiMap.toHom P).action _ t.q) then
          mfCoefficient ρ (t.left k q h.1) * mfCoefficient ρ (t.right k q h.2)
        else 0) =
        mfEvalL ρ t (FreeResolution.cochainDegree t + 1) (ρ.lamSystem.products t k.val ⟨k.isLt, q⟩) := by
      intro q
      split_ifs with h
      · rw [ρ.lamSystem.products_eq hd t k q h.1 h.2,
          mfEvalL_prod ρ t k q h.1 h.2 _ _ _ (hd.prod t k q h.1 h.2) hm, mfCoef_eq, mfCoef_eq]
        rfl
      · have : ρ.lamSystem.products t k.val ⟨k.isLt, q⟩ = 0 := by
          by_contra hne
          exact h (ρ.lamSystem.products_mem t k.val _ (Finsupp.mem_support_iff.mpr hne))
        rw [this, map_zero]
    let e : (Generators.pullback ρ.toSemiMap.toHom P).gen
          ((SemiBase.stdSimplex n).vertexAt t.σ k) ≃ Resolution.MiddleIndexR t k.val :=
      { toFun := fun q => ⟨k.isLt, q⟩
        invFun := fun i => i.2
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [finsum_congr hterm, Finsupp.sum, map_sum]
    refine Eq.symm (Eq.trans (finsum_comp_equiv e
      (f := fun i => mfEvalL ρ t (FreeResolution.cochainDegree t + 1)
        (ρ.lamSystem.products t k.val i))) ?_)
    refine finsum_eq_sum_of_support_subset _ fun i hi => ?_
    exact Finsupp.mem_support_iff.mpr fun h => hi (by
      show mfEvalL ρ t (FreeResolution.cochainDegree t + 1) (ρ.lamSystem.products t k.val i) = 0
      rw [h, map_zero])
  have hF : ∀ k ∈ Finset.Ico 1 t.n,
      mfEvalL ρ t (FreeResolution.cochainDegree t + 1) (ρ.lamSystem.faces t k) =
        (if h : 0 < k ∧ k < t.n then
          mfCoefficient ρ (t.omit ⟨k, by omega⟩ h.1 h.2) else 0) := by
    intro k hk
    obtain ⟨h0, hn⟩ := Finset.mem_Ico.mp hk
    have h' : 0 < k ∧ k < t.n := ⟨h0, hn⟩
    rw [dif_pos h', ρ.lamSystem.faces_eq hd t ⟨k, by omega⟩ h0 hn, mfEvalL_face,
      mfEvalL_XIsoOfEq ρ _ (hd.face t ⟨k, by omega⟩ h0 hn), mfCoef_eq]
    rfl
  have hb := congrArg (mfEvalL ρ t (FreeResolution.cochainDegree t + 1)) (ρ.lamSystem.boundary t)
  rw [mfEvalL_d ρ t _ _ rfl] at hb
  unfold Resolution.systemBoundaryR at hb
  rw [map_sub, map_sum, map_sum] at hb
  simp only [map_zsmul, zsmul_eq_mul] at hb
  rw [Finset.sum_range (fun k => (flowSign k ((Generators.pullback ρ.toSemiMap.toHom P).grade _
      t.p) : R) * mfEvalL ρ t (FreeResolution.cochainDegree t + 1)
        ((ρ.lamSystem.products t k).sum fun _ x => x))] at hb
  have key : ∀ (k : ℕ) (g : ℤ) (x : R),
      (flowSign 0 g : R) * ((flowSign k g : R) * x) = (-1) ^ k * x := by
    intro k g x
    rw [← mul_assoc, ← Int.cast_mul, flowSign_mul]
    push_cast
    rfl
  have := congrArg ((flowSign 0 ((Generators.pullback ρ.toSemiMap.toHom P).grade _ t.p) : R)
    * ·) hb
  simp only [mul_zero, mul_sub, Finset.mul_sum, key] at this
  refine Eq.trans ?_ (Eq.trans (sub_eq_zero.mp this.symm) ?_)
  · exact Finset.sum_congr rfl fun k _ => by rw [hS k]
  · exact Finset.sum_congr rfl fun k hk => by rw [hF k hk]

end CoefRel

section DiagOne

private theorem mf_app_const {n : ℕ} (f : SemiBase.Hom (SemiBase.stdSimplex n) X.toSemiBase)
    (v : X.cell 0) (hf : f.app (topStdSimplex n) = degenerateSimplex X v n) {m : ℕ}
    (σ : (SemiBase.stdSimplex n).cell m) : f.app σ = degenerateSimplex X v m := by
  have e : σ = (SemiBase.stdSimplex n).face (topStdSimplex n) σ.1 σ.2 := Subtype.ext rfl
  refine (congrArg (fun s => f.app s) e).trans ((f.comm _ _ _).trans ?_)
  rw [hf]
  show X.map (X.map v (fun _ => 0) monotone_const) σ.1 σ.2.monotone =
    X.map v (fun _ => 0) monotone_const
  rw [X.map_comp]
  rfl

private theorem mf_face_const (v : X.cell 0) {m n : ℕ} (f : Fin (m + 1) → Fin (n + 1))
    (hf : StrictMono f) :
    X.toSemiBase.face (degenerateSimplex X v n) f hf = degenerateSimplex X v m := by
  show X.map (X.map v (fun _ => 0) monotone_const) f hf.monotone =
    X.map v (fun _ => 0) monotone_const
  rw [X.map_comp]
  rfl

private def MFIsConst {n : ℕ} (ρ : MFAugmentedResolutionCell E A ω R n) (v : X.cell 0) : Prop :=
  ρ.toSemiMap.toHom.app (topStdSimplex n) = degenerateSimplex X v n

private theorem mf_vert {n : ℕ} (ρ : MFAugmentedResolutionCell E A ω R n) {v : X.cell 0}
    (hρ : MFIsConst ρ v) (y : (SemiBase.stdSimplex n).cell 0) : ρ.toSemiMap.toHom.app y = v :=
  (mf_app_const ρ.toSemiMap.toHom v hρ y).trans (deg_zero v)

private def MFMx {n : ℕ} (ρ : MFAugmentedResolutionCell E A ω R n) {v : X.cell 0}
    (hρ : MFIsConst ρ v) {m : ℕ} (σ : (SemiBase.stdSimplex n).cell m) (a b : P.gen v) : R :=
  mfCoefficientAt ρ σ (cast (congrArg P.gen (mf_vert ρ hρ _).symm) a)
    (cast (congrArg P.gen (mf_vert ρ hρ _).symm) b)

private theorem mfCoefAt_congr {n m : ℕ} (ρ : MFAugmentedResolutionCell E A ω R n)
    (σ : (SemiBase.stdSimplex n).cell m)
    {p p' : (Generators.pullback ρ.toSemiMap.toHom P).gen ((SemiBase.stdSimplex n).vertex σ)}
    {q q' : (Generators.pullback ρ.toSemiMap.toHom P).gen ((SemiBase.stdSimplex n).lastVertex σ)}
    (hp : p = p') (hq : q = q') : mfCoefficientAt ρ σ p q = mfCoefficientAt ρ σ p' q' := by
  rw [hp, hq]

private theorem mfCoefAt_congr_sigma {n m m' : ℕ} (ρ : MFAugmentedResolutionCell E A ω R n)
    {σ : (SemiBase.stdSimplex n).cell m} {σ' : (SemiBase.stdSimplex n).cell m'}
    (h : (⟨m, σ⟩ : Σ k, (SemiBase.stdSimplex n).cell k) = ⟨m', σ'⟩)
    {p : (Generators.pullback ρ.toSemiMap.toHom P).gen ((SemiBase.stdSimplex n).vertex σ)}
    {q : (Generators.pullback ρ.toSemiMap.toHom P).gen ((SemiBase.stdSimplex n).lastVertex σ)}
    {p' : (Generators.pullback ρ.toSemiMap.toHom P).gen ((SemiBase.stdSimplex n).vertex σ')}
    {q' : (Generators.pullback ρ.toSemiMap.toHom P).gen ((SemiBase.stdSimplex n).lastVertex σ')}
    (hp : HEq p p') (hq : HEq q q') : mfCoefficientAt ρ σ p q = mfCoefficientAt ρ σ' p' q' := by
  obtain ⟨rfl, hσ⟩ := Sigma.mk.inj_iff.mp h
  obtain rfl := eq_of_heq hσ
  obtain rfl := eq_of_heq hp
  obtain rfl := eq_of_heq hq
  rfl

private theorem MFMx_face (F : MFResolutionFaceData (E := E) (A := A) (ω := ω) (R := R))
    {n m : ℕ} (τ : MFAugmentedResolutionCell E A ω R n) {v : X.cell 0} (hτ : MFIsConst τ v)
    (σ : (SemiBase.stdSimplex n).cell m) (ρ' : MFAugmentedResolutionCell E A ω R m)
    (hρ' : F.face τ σ.1 σ.2 = ρ') (hc : MFIsConst ρ' v) (a b : P.gen v) :
    MFMx τ hτ σ a b = MFMx ρ' hc (topStdSimplex m) a b := by
  subst hρ'
  unfold MFMx
  rw [F.coefficient_face]
  exact mfCoefAt_congr τ σ
    (eq_of_heq ((cast_heq _ _).trans ((cast_heq _ _).trans (cast_heq _ _)).symm))
    (eq_of_heq ((cast_heq _ _).trans ((cast_heq _ _).trans (cast_heq _ _)).symm))

private theorem MFMx_ne {n m : ℕ} (ρ : MFAugmentedResolutionCell E A ω R n) {v : X.cell 0}
    (hρ : MFIsConst ρ v) (σ : (SemiBase.stdSimplex n).cell m) (a b : P.gen v)
    (h : MFMx ρ hρ σ a b ≠ 0) :
    Nonempty (degenerateFlowSpace E (degenerateSimplex X v)
      (degenerateSimplex_vertex X v) (degenerateSimplex_lastVertex X v) m a b) := by
  unfold MFMx mfCoefficientAt at h
  split_ifs at h with hadm
  · have hadm' : 0 < m ∨
        P.action (X.toSemiBase.vertex (degenerateSimplex X v m))
          (cast (congrArg P.gen (degenerateSimplex_vertex X v m).symm) a) <
        P.action (X.toSemiBase.lastVertex (degenerateSimplex X v m))
          (cast (congrArg P.gen (degenerateSimplex_lastVertex X v m).symm) b) := by
      refine hadm.imp id (fun hlt => ?_)
      have e1 := FA.DiagonalUnit.action_cast (P := P)
        (mf_vert ρ hρ ((SemiBase.stdSimplex n).vertex σ)).symm a
      have e2 := FA.DiagonalUnit.action_cast (P := P)
        (mf_vert ρ hρ ((SemiBase.stdSimplex n).lastVertex σ)).symm b
      have e3 := FA.DiagonalUnit.action_cast (P := P) (degenerateSimplex_vertex X v m).symm a
      have e4 := FA.DiagonalUnit.action_cast (P := P) (degenerateSimplex_lastVertex X v m).symm b
      rw [e3, e4]
      exact lt_of_eq_of_lt e1.symm (lt_of_lt_of_eq hlt e2)
    unfold degenerateFlowSpace FModule.space
    rw [dif_pos hadm']
    by_contra hne
    refine h (mfCoefficient_eq_zero_of_isEmpty ρ _ ⟨fun x => hne ⟨?_⟩⟩)
    refine cast ?_ x
    refine congrArg (fun T : TopCat => ↥T) ?_
    rw [ρ.toResolutionAtlasData.pullback_fmodule]
    refine congrArg E.toFlowCategoryDiagram.X.obj ?_
    refine flowTriple_ext (P := P) rfl (heq_of_eq (mf_app_const ρ.toSemiMap.toHom v hρ σ)) ?_ ?_
    · exact (cast_heq _ _).trans ((cast_heq _ _).trans (cast_heq _ _).symm)
    · exact (cast_heq _ _).trans ((cast_heq _ _).trans (cast_heq _ _).symm)
  · exact absurd rfl h

private def mfBdPart (ρ : MFAugmentedResolutionCell E A ω R 1)
    (w : MFAugmentedResolutionCell E A ω R 0) :
    ∀ m : ℕ, m + 1 ≤ 2 → MFAugmentedResolutionCell E A ω R m
  | 0, _ => w
  | 1, _ => ρ
  | _ + 2, h => absurd h (by omega)

private theorem mf_strictMono_three (f : Fin 3 → Fin 3) (hf : StrictMono f) : f = id := by
  revert hf
  revert f
  unfold StrictMono
  decide

/-- **Proposition 7.7.4 / §8.7.4**: on a loop `ρ` of `mfResolutionSemiBase F` over a degenerate
edge at `v`, every diagonal MF coefficient equals `1`. -/
theorem mf_degenerateDiagonalUnit
    (F : MFResolutionFaceData (E := E) (A := A) (ω := ω) (R := R))
    (π : SemiMap (mfResolutionSemiBase F) X.toSemiBase)
    (hπ : ∀ {n : ℕ} (ρ : (mfResolutionSemiBase F).cell n),
      π.app n ρ = ρ.toSemiMap.app n (topStdSimplex n))
    (hb : boundaryLifting π) (hreg : DegenerateDiagonalRegular E A ω)
    (v : X.cell 0) (ρ : (mfResolutionSemiBase F).cell 1)
    (hv : (mfResolutionSemiBase F).vertex (n := 1) ρ =
      (mfResolutionSemiBase F).lastVertex (n := 1) ρ)
    (hf : ρ.toSemiMap.app 1 (topStdSimplex 1) = degenerateSimplex X v 1)
    (p : (Generators.pullback ρ.toSemiMap.toHom P).gen
      ((SemiBase.stdSimplex 1).vertex (topStdSimplex 1)))
    (q : (Generators.pullback ρ.toSemiMap.toHom P).gen
      ((SemiBase.stdSimplex 1).lastVertex (topStdSimplex 1)))
    (hpq : HEq p q) :
    mfCoefficientAt ρ (topStdSimplex 1) p q = 1 := by
  have hρ : MFIsConst ρ v := hf
  obtain ⟨w, hw⟩ : ∃ w : MFAugmentedResolutionCell E A ω R 0,
      w = (mfResolutionSemiBase F).vertex (n := 1) ρ := ⟨_, rfl⟩
  have hface : ∀ (g : Fin 1 → Fin 2) (hg : StrictMono g), F.face ρ g hg = w := by
    intro g hg
    have two : ∀ x : Fin 2, x = 0 ∨ x = Fin.last 1 := by decide
    rcases two (g 0) with h | h
    · have e : g = fun _ => 0 := funext fun i => by rw [Fin.eq_zero i]; exact h
      subst e
      exact hw.symm
    · have e : g = fun _ => Fin.last 1 := funext fun i => by rw [Fin.eq_zero i]; exact h
      subst e
      exact hv.symm.trans hw.symm
  have hwc : MFIsConst w v := by
    unfold MFIsConst
    rw [← hface (fun _ => 0) (strictMono_fin_one _)]
    exact (F.base_face ρ (fun _ => 0) (strictMono_fin_one _) (topStdSimplex 0)).trans
      (mf_app_const ρ.toSemiMap.toHom v hρ _)
  let lift : LiftBoundary π (degenerateSimplex X v 2) :=
    { part := fun m h _ _ => mfBdPart ρ w m h
      part_app := fun m h f hf => by
        rw [hπ, mf_face_const]
        match m, h with
        | 0, _ => exact hwc
        | 1, _ => exact hρ
        | _ + 2, h => omega
      part_face := fun {m k} h hk hmk f hf g hg => by
        have hk1 : k = 1 := by omega
        have hm0 : m = 0 := by omega
        subst hk1 hm0
        exact hface g hg }
  obtain ⟨τ, hτ1, hτ2⟩ := hb 2 (degenerateSimplex X v 2) lift
  have hτ : MFIsConst τ v := (hπ τ).symm.trans hτ1
  have hedgeF : ∀ (f : Fin 2 → Fin 3) (hf : StrictMono f), F.face τ f hf = ρ :=
    fun f hf => hτ2 1 (by omega) f hf
  have hvtxF : ∀ (f : Fin 1 → Fin 3) (hf : StrictMono f), F.face τ f hf = w :=
    fun f hf => hτ2 0 (by omega) f hf
  set c : P.gen v → P.gen v → R := MFMx ρ hρ (topStdSimplex 1) with hcd
  set d : P.gen v → P.gen v → R := MFMx w hwc (topStdSimplex 0) with hdd
  set hm2 : P.gen v → P.gen v → R := MFMx τ hτ (topStdSimplex 2) with hhd
  have hedge : ∀ (σ : (SemiBase.stdSimplex 2).cell 1) (a b : P.gen v),
      MFMx τ hτ σ a b = c a b := fun σ a b => by
    rw [hcd]; exact MFMx_face F τ hτ σ ρ (hedgeF σ.1 σ.2) hρ a b
  have hvtx : ∀ (σ : (SemiBase.stdSimplex 2).cell 0) (a b : P.gen v),
      MFMx τ hτ σ a b = d a b := fun σ a b => by
    rw [hdd]; exact MFMx_face F τ hτ σ w (hvtxF σ.1 σ.2) hwc a b
  have htop : ∀ (σ : (SemiBase.stdSimplex 2).cell 2) (a b : P.gen v),
      MFMx τ hτ σ a b = hm2 a b := fun σ a b => by
    have e : σ = topStdSimplex 2 := Subtype.ext (mf_strictMono_three σ.1 σ.2)
    rw [hhd, e]
  -- Evaluate (7.6.1) on the top triple of `τ` for `(a, b)`.
  let vtx2 : Fin 3 → (SemiBase.stdSimplex 2).cell 0 := fun i => ⟨fun _ => i, strictMono_fin_one _⟩
  let eG : ∀ i : Fin 3, P.gen v → (Generators.pullback τ.toSemiMap.toHom P).gen (vtx2 i) :=
    fun i a => cast (congrArg P.gen (mf_vert τ hτ (vtx2 i)).symm) a
  have eG_heq : ∀ (i : Fin 3) (a : P.gen v), HEq (eG i a) a := fun i a => cast_heq _ _
  have hrel : ∀ a b : P.gen v,
      (∑ᶠ q', d a q' * hm2 q' b) - (∑ᶠ q', c a q' * c q' b) + (∑ᶠ q', hm2 a q' * d q' b) =
        - c a b := by
    intro a b
    let t : FlowTriple (Generators.pullback τ.toSemiMap.toHom P) :=
      ⟨2, topStdSimplex 2, eG 0 a, eG (Fin.last 2) b, Or.inl Nat.two_pos⟩
    have hr := mf_coef_relation τ t
    rw [show Finset.Ico 1 t.n = {1} from rfl, Finset.sum_singleton,
      dif_pos (show 0 < 1 ∧ 1 < t.n from ⟨Nat.zero_lt_one, Nat.one_lt_two⟩)] at hr
    let k1 : Fin (t.n + 1) := ⟨1, Nat.succ_lt_succ Nat.zero_lt_two⟩
    have hk1_0 : 0 < k1.val := Nat.zero_lt_one
    have hk1_n : k1.val < t.n := Nat.one_lt_two
    have hRHS : mfCoefficient τ (t.omit k1 hk1_0 hk1_n) = c a b := by
      have h1 : mfCoefficient τ (t.omit k1 hk1_0 hk1_n) =
          mfCoefficientAt τ (t.omit k1 hk1_0 hk1_n).σ
            (t.omit k1 hk1_0 hk1_n).p (t.omit k1 hk1_0 hk1_n).q := by
        unfold mfCoefficientAt
        rw [dif_pos (t.omit k1 hk1_0 hk1_n).allowed]
      rw [h1]
      have hσ : (⟨(t.omit k1 hk1_0 hk1_n).n, (t.omit k1 hk1_0 hk1_n).σ⟩ :
          Σ m, (SemiBase.stdSimplex 2).cell m) =
          ⟨1, ⟨Fin.succAbove (1 : Fin 3), Fin.strictMono_succAbove _⟩⟩ := rfl
      refine (mfCoefAt_congr_sigma τ hσ ?_ ?_).trans
        (hedge ⟨Fin.succAbove (1 : Fin 3), Fin.strictMono_succAbove _⟩ a b)
      · exact (Sigma.mk.inj_iff.1 (t.omit_p_total k1 hk1_0 hk1_n)).2.trans
          ((eG_heq 0 a).trans (cast_heq _ _).symm)
      · exact (Sigma.mk.inj_iff.1 (t.omit_q_total k1 hk1_0 hk1_n)).2.trans
          ((eG_heq (Fin.last 2) b).trans (cast_heq _ _).symm)
    have hterm_k : ∀ (k : Fin 3) (x : P.gen v),
        (if h : (0 < k.val ∨ (Generators.pullback τ.toSemiMap.toHom P).action _ t.p <
              (Generators.pullback τ.toSemiMap.toHom P).action _ (eG k x)) ∧
            (k.val < t.n ∨ (Generators.pullback τ.toSemiMap.toHom P).action _ (eG k x) <
              (Generators.pullback τ.toSemiMap.toHom P).action _ t.q) then
          mfCoefficient τ (t.left k (eG k x) h.1) * mfCoefficient τ (t.right k (eG k x) h.2)
        else 0) =
        MFMx τ hτ ⟨intervalEmb 0 k, intervalEmb_strictMono _ _⟩ a x *
        MFMx τ hτ ⟨intervalEmb k (Fin.last 2), intervalEmb_strictMono _ _⟩ x b := by
      intro k x
      have hL_eq : ∀ hl, mfCoefficient τ (t.left k (eG k x) hl) =
          MFMx τ hτ ⟨intervalEmb 0 k, intervalEmb_strictMono _ _⟩ a x := fun hl => by
        have h1 : mfCoefficient τ (t.left k (eG k x) hl) =
            mfCoefficientAt τ (t.left k (eG k x) hl).σ (t.left k (eG k x) hl).p
              (t.left k (eG k x) hl).q := by
          unfold mfCoefficientAt
          rw [dif_pos (t.left k (eG k x) hl).allowed]
        rw [h1]
        have hσ : (⟨(t.left k (eG k x) hl).n, (t.left k (eG k x) hl).σ⟩ :
            Σ m, (SemiBase.stdSimplex 2).cell m) =
            ⟨_, ⟨intervalEmb 0 k, intervalEmb_strictMono _ _⟩⟩ := by
          refine Sigma.ext rfl (heq_of_eq (Subtype.ext (funext fun i => Fin.ext ?_)))
          exact (Nat.zero_add _).symm
        exact mfCoefAt_congr_sigma τ hσ
          ((Sigma.mk.inj_iff.1 (t.left_p_total k (eG k x) hl)).2.trans
            ((eG_heq 0 a).trans (cast_heq _ _).symm))
          ((Sigma.mk.inj_iff.1 (t.left_q_total k (eG k x) hl)).2.trans
            ((eG_heq k x).trans (cast_heq _ _).symm))
      have hR_eq : ∀ hr', mfCoefficient τ (t.right k (eG k x) hr') =
          MFMx τ hτ ⟨intervalEmb k (Fin.last 2), intervalEmb_strictMono _ _⟩ x b := fun hr' => by
        have h1 : mfCoefficient τ (t.right k (eG k x) hr') =
            mfCoefficientAt τ (t.right k (eG k x) hr').σ (t.right k (eG k x) hr').p
              (t.right k (eG k x) hr').q := by
          unfold mfCoefficientAt
          rw [dif_pos (t.right k (eG k x) hr').allowed]
        rw [h1]
        have hσ : (⟨(t.right k (eG k x) hr').n, (t.right k (eG k x) hr').σ⟩ :
            Σ m, (SemiBase.stdSimplex 2).cell m) =
            ⟨_, ⟨intervalEmb k (Fin.last 2), intervalEmb_strictMono _ _⟩⟩ := rfl
        exact mfCoefAt_congr_sigma τ hσ
          ((Sigma.mk.inj_iff.1 (t.right_p_total k (eG k x) hr')).2.trans
            ((eG_heq k x).trans (cast_heq _ _).symm))
          ((Sigma.mk.inj_iff.1 (t.right_q_total k (eG k x) hr')).2.trans
            ((eG_heq (Fin.last 2) b).trans (cast_heq _ _).symm))
      split_ifs with h
      · rw [hL_eq h.1, hR_eq h.2]
      · symm
        by_contra hne
        apply h
        have hneL : MFMx τ hτ ⟨intervalEmb 0 k, intervalEmb_strictMono _ _⟩ a x ≠ 0 :=
          left_ne_zero_of_mul hne
        have hneR : MFMx τ hτ ⟨intervalEmb k (Fin.last 2), intervalEmb_strictMono _ _⟩ x b ≠ 0 :=
          right_ne_zero_of_mul hne
        unfold MFMx mfCoefficientAt at hneL hneR
        constructor
        · by_contra hno
          rw [not_or] at hno
          apply hneL
          rw [dif_neg]
          rintro (hpos | hlt)
          · exact hno.1 (by simpa using hpos)
          · have e1 := FA.DiagonalUnit.action_cast (P := P)
              (mf_vert τ hτ ((SemiBase.stdSimplex 2).vertex
                ⟨intervalEmb 0 k, intervalEmb_strictMono _ _⟩)).symm a
            have e2 := FA.DiagonalUnit.action_cast (P := P)
              (mf_vert τ hτ ((SemiBase.stdSimplex 2).lastVertex
                ⟨intervalEmb 0 k, intervalEmb_strictMono _ _⟩)).symm x
            have e3 := FA.DiagonalUnit.action_cast (P := P)
              (mf_vert τ hτ (vtx2 0)).symm a
            have e4 := FA.DiagonalUnit.action_cast (P := P)
              (mf_vert τ hτ (vtx2 k)).symm x
            exact hno.2 (by
              change (Generators.pullback τ.toSemiMap.toHom P).action (vtx2 0) (eG 0 a) <
                (Generators.pullback τ.toSemiMap.toHom P).action (vtx2 k) (eG k x)
              change P.action _ _ < P.action _ _
              rw [e3, e4]
              exact lt_of_eq_of_lt e1.symm (lt_of_lt_of_eq hlt e2))
        · by_contra hno
          rw [not_or] at hno
          apply hneR
          rw [dif_neg]
          rintro (hpos | hlt)
          · exact hno.1 (by
              change k.val < 2
              have : 0 < (Fin.last 2 : Fin 3).val - k.val := hpos
              simp only [Fin.val_last] at this
              omega)
          · have e1 := FA.DiagonalUnit.action_cast (P := P)
              (mf_vert τ hτ ((SemiBase.stdSimplex 2).vertex
                ⟨intervalEmb k (Fin.last 2), intervalEmb_strictMono _ _⟩)).symm x
            have e2 := FA.DiagonalUnit.action_cast (P := P)
              (mf_vert τ hτ ((SemiBase.stdSimplex 2).lastVertex
                ⟨intervalEmb k (Fin.last 2), intervalEmb_strictMono _ _⟩)).symm b
            have e3 := FA.DiagonalUnit.action_cast (P := P)
              (mf_vert τ hτ (vtx2 k)).symm x
            have e4 := FA.DiagonalUnit.action_cast (P := P)
              (mf_vert τ hτ (vtx2 (Fin.last 2))).symm b
            exact hno.2 (by
              change (Generators.pullback τ.toSemiMap.toHom P).action (vtx2 k) (eG k x) <
                (Generators.pullback τ.toSemiMap.toHom P).action (vtx2 (Fin.last 2)) (eG (Fin.last 2) b)
              change P.action _ _ < P.action _ _
              rw [e3, e4]
              exact lt_of_eq_of_lt e1.symm (lt_of_lt_of_eq hlt e2))
    have hsum_k : ∀ k : Fin 3,
        (∑ᶠ q' : (Generators.pullback τ.toSemiMap.toHom P).gen
            ((SemiBase.stdSimplex 2).vertexAt t.σ k),
          if h : (0 < k.val ∨ (Generators.pullback τ.toSemiMap.toHom P).action _ t.p <
                (Generators.pullback τ.toSemiMap.toHom P).action _ q') ∧
              (k.val < t.n ∨ (Generators.pullback τ.toSemiMap.toHom P).action _ q' <
                (Generators.pullback τ.toSemiMap.toHom P).action _ t.q) then
            mfCoefficient τ (t.left k q' h.1) * mfCoefficient τ (t.right k q' h.2)
          else 0) =
        ∑ᶠ x : P.gen v,
          MFMx τ hτ ⟨intervalEmb 0 k, intervalEmb_strictMono _ _⟩ a x *
          MFMx τ hτ ⟨intervalEmb k (Fin.last 2), intervalEmb_strictMono _ _⟩ x b := by
      intro k
      let eqv : P.gen v ≃ (Generators.pullback τ.toSemiMap.toHom P).gen (vtx2 k) :=
        Equiv.cast (congrArg P.gen (mf_vert τ hτ (vtx2 k)).symm)
      change (∑ᶠ q' : (Generators.pullback τ.toSemiMap.toHom P).gen (vtx2 k),
          if h : (0 < k.val ∨ (Generators.pullback τ.toSemiMap.toHom P).action _ t.p <
                (Generators.pullback τ.toSemiMap.toHom P).action (vtx2 k) q') ∧
              (k.val < t.n ∨ (Generators.pullback τ.toSemiMap.toHom P).action (vtx2 k) q' <
                (Generators.pullback τ.toSemiMap.toHom P).action _ t.q) then
            mfCoefficient τ (t.left k q' h.1) * mfCoefficient τ (t.right k q' h.2)
          else 0) = _
      rw [← finsum_comp_equiv eqv]
      exact finsum_congr fun x => hterm_k k x
    have hsum_all :
        (∑ k : Fin 3, (-1 : R) ^ (k : ℕ) *
          ∑ᶠ q' : (Generators.pullback τ.toSemiMap.toHom P).gen
              ((SemiBase.stdSimplex 2).vertexAt t.σ k),
            if h : (0 < k.val ∨ (Generators.pullback τ.toSemiMap.toHom P).action _ t.p <
                  (Generators.pullback τ.toSemiMap.toHom P).action _ q') ∧
                (k.val < t.n ∨ (Generators.pullback τ.toSemiMap.toHom P).action _ q' <
                  (Generators.pullback τ.toSemiMap.toHom P).action _ t.q) then
              mfCoefficient τ (t.left k q' h.1) * mfCoefficient τ (t.right k q' h.2)
            else 0) =
        ∑ k : Fin 3, (-1 : R) ^ (k : ℕ) *
          ∑ᶠ x : P.gen v,
            MFMx τ hτ ⟨intervalEmb 0 k, intervalEmb_strictMono _ _⟩ a x *
            MFMx τ hτ ⟨intervalEmb k (Fin.last 2), intervalEmb_strictMono _ _⟩ x b :=
      Finset.sum_congr rfl fun k _ => congrArg _ (hsum_k k)
    have hr' := hsum_all.symm.trans (hr.trans (congrArg ((-1 : R) ^ 1 * ·) hRHS))
    rw [Fin.sum_univ_three] at hr'
    have h0L : ∀ x, MFMx τ hτ ⟨intervalEmb (0 : Fin 3) 0, intervalEmb_strictMono _ _⟩ a x = d a x :=
      fun x => hvtx _ a x
    have h0R : ∀ x, MFMx τ hτ ⟨intervalEmb (0 : Fin 3) (Fin.last 2), intervalEmb_strictMono _ _⟩ x b =
        hm2 x b := fun x => htop _ x b
    have h1L : ∀ x, MFMx τ hτ ⟨intervalEmb (0 : Fin 3) 1, intervalEmb_strictMono _ _⟩ a x = c a x :=
      fun x => hedge _ a x
    have h1R : ∀ x, MFMx τ hτ ⟨intervalEmb (1 : Fin 3) (Fin.last 2), intervalEmb_strictMono _ _⟩ x b =
        c x b := fun x => hedge _ x b
    have h2L : ∀ x, MFMx τ hτ ⟨intervalEmb (0 : Fin 3) 2, intervalEmb_strictMono _ _⟩ a x = hm2 a x :=
      fun x => htop _ a x
    have h2R : ∀ x, MFMx τ hτ ⟨intervalEmb (2 : Fin 3) (Fin.last 2), intervalEmb_strictMono _ _⟩ x b =
        d x b := fun x => hvtx _ x b
    have hfin0 : (∑ᶠ x, MFMx τ hτ ⟨intervalEmb (0 : Fin 3) 0, intervalEmb_strictMono _ _⟩ a x *
        MFMx τ hτ ⟨intervalEmb (0 : Fin 3) (Fin.last 2), intervalEmb_strictMono _ _⟩ x b) =
        ∑ᶠ x, d a x * hm2 x b := finsum_congr fun x => by rw [h0L x, h0R x]
    have hfin1 : (∑ᶠ x, MFMx τ hτ ⟨intervalEmb (0 : Fin 3) 1, intervalEmb_strictMono _ _⟩ a x *
        MFMx τ hτ ⟨intervalEmb (1 : Fin 3) (Fin.last 2), intervalEmb_strictMono _ _⟩ x b) =
        ∑ᶠ x, c a x * c x b := finsum_congr fun x => by rw [h1L x, h1R x]
    have hfin2 : (∑ᶠ x, MFMx τ hτ ⟨intervalEmb (0 : Fin 3) 2, intervalEmb_strictMono _ _⟩ a x *
        MFMx τ hτ ⟨intervalEmb (2 : Fin 3) (Fin.last 2), intervalEmb_strictMono _ _⟩ x b) =
        ∑ᶠ x, hm2 a x * d x b := finsum_congr fun x => by rw [h2L x, h2R x]
    rw [hfin0, hfin1, hfin2] at hr'
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two] at hr'
    linear_combination hr'
  set p₀' : P.gen v :=
    cast (congrArg P.gen (mf_vert ρ hρ ((SemiBase.stdSimplex 1).vertex (topStdSimplex 1)))) p with hp₀'
  have hp₀p : HEq p₀' p := cast_heq _ _
  have hc1 : c p₀' p₀' = mfCoefficientAt ρ (topStdSimplex 1) p q := by
    rw [hcd]
    exact mfCoefAt_congr ρ _ (eq_of_heq ((cast_heq _ _).trans hp₀p))
      (eq_of_heq ((cast_heq _ _).trans (hp₀p.trans hpq)))
  have hc2 : mfCoefficientAt ρ (topStdSimplex 1) p q =
      mfCoefficient ρ (diagT ρ.toSemiMap.toHom p q) := by
    unfold mfCoefficientAt
    rw [dif_pos (Or.inl Nat.one_pos)]
    rfl
  have hunit : IsUnit (c p₀' p₀') := by
    rw [hc1, hc2]
    exact isUnit_mf_diag ρ v hf hreg p q hpq
  rw [← hc1]
  have hV : ∀ x y : P.gen v, Nonempty (degenerateFlowSpace E (degenerateSimplex X v)
      (degenerateSimplex_vertex X v) (degenerateSimplex_lastVertex X v) 0 x y) →
      P.action v x < P.action v y := by
    intro x y hne
    by_cases hadm : 0 < 0 ∨
        P.action (X.toSemiBase.vertex (degenerateSimplex X v 0))
          (cast (congrArg P.gen (degenerateSimplex_vertex X v 0).symm) x) <
        P.action (X.toSemiBase.lastVertex (degenerateSimplex X v 0))
          (cast (congrArg P.gen (degenerateSimplex_lastVertex X v 0).symm) y)
    · rcases hadm with h | h
      · exact absurd h (lt_irrefl 0)
      · have e3 := FA.DiagonalUnit.action_cast (P := P) (degenerateSimplex_vertex X v 0).symm x
        have e4 := FA.DiagonalUnit.action_cast (P := P) (degenerateSimplex_lastVertex X v 0).symm y
        rw [e3, e4] at h
        exact h
    · unfold degenerateFlowSpace FModule.space at hne
      rw [dif_neg hadm] at hne
      obtain ⟨z⟩ := hne
      exact z.elim
  have hstep : ∀ (i : ℕ) (x y : P.gen v), x ≠ y →
      Nonempty (degenerateFlowSpace E (degenerateSimplex X v)
        (degenerateSimplex_vertex X v) (degenerateSimplex_lastVertex X v) i x y) →
      Nonempty (degenerateFlowSpace E (degenerateSimplex X v)
        (degenerateSimplex_vertex X v) (degenerateSimplex_lastVertex X v) 0 x y) := by
    intro i x y hxy hne
    by_contra h0
    exact not_isEmpty_of_nonempty _ (hreg.1 v x y hxy (not_nonempty_iff.mp h0) i)
  refine diagonal_coefficient_eq_one (P.action v) _ _ _ c hm2 d hV (hstep 1) (hstep 2)
    (fun x y h => ?_) (fun x y h => ?_) (fun x y h => ?_) p₀' (-1) (-1) ?_ hunit
  · rw [hcd] at h
    exact MFMx_ne ρ hρ _ x y h
  · rw [hhd] at h
    exact MFMx_ne τ hτ _ x y h
  · rw [hdd] at h
    exact MFMx_ne w hwc _ x y h
  · linear_combination hrel p₀' p₀'

end DiagOne

end MFTwistedRelations

end ImplicitAtlas.Full.HF.MFResolutionDescent
end

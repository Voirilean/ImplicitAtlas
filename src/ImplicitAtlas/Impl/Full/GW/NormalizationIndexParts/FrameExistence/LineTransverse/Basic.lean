import ImplicitAtlas.Specs.Full.GW.NormalizationFrameParts
import VirtualFundamentalClass.Impl.Transversality.EuclideanSard

/-!
# A transverse section of a smooth complex line subbundle (Pardon, Lemma B.5.2)

Every smooth complex line subbundle `L` of a compact normalized bundle has a smooth section with
finitely many zeros, all transverse, surrounded by pairwise disjoint coordinate discs.

The section is chosen in a finite-dimensional family `σ_c = ∑ cᵢ χᵢ eᵢ`, where the `eᵢ` are local
frames of `L` and the `χᵢ` cutoffs.  Sard's theorem, applied once on each of finitely many discs,
gives a parameter `c` for which every zero is transverse.
-/

noncomputable section

open scoped Manifold ContDiff Topology Matrix
open MeasureTheory Set
open ImplicitAtlas.Full.EL ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.NodalIndex
open ImplicitAtlas.Full.GW.NodalIndex.FrameParts
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.Components

namespace ImplicitAtlas.Impl.Full.GW.NormalizationIndexParts.FrameExistence.LineTransverse.Basic

/-! ### 1. Linear algebra of a complex line in `ι → ℝ` -/

section Linear

variable {ι : Type} [Fintype ι] [DecidableEq ι]

lemma cSmul_add (M : Matrix ι ι ℝ) (c d : ℂ) (x : ι → ℝ) :
    cSmul M (c + d) x = cSmul M c x + cSmul M d x := by
  simp only [cSmul, Complex.add_re, Complex.add_im, add_smul]
  abel

lemma cSmul_zero_left (M : Matrix ι ι ℝ) (x : ι → ℝ) : cSmul M 0 x = 0 := by
  simp [cSmul]

lemma cSmul_zero_right (M : Matrix ι ι ℝ) (c : ℂ) : cSmul M c 0 = 0 := by
  simp [cSmul]

lemma cSmul_ofReal (M : Matrix ι ι ℝ) (r : ℝ) (x : ι → ℝ) : cSmul M (r : ℂ) x = r • x := by
  simp [cSmul]

lemma cSmul_one (M : Matrix ι ι ℝ) (x : ι → ℝ) : cSmul M 1 x = x := by
  simp [cSmul]

lemma cSmul_sum (M : Matrix ι ι ℝ) {κ : Type} (s : Finset κ) (c : κ → ℂ) (x : ι → ℝ) :
    cSmul M (∑ i ∈ s, c i) x = ∑ i ∈ s, cSmul M (c i) x :=
  map_sum (AddMonoidHom.mk' (fun c => cSmul M c x) (fun c d => cSmul_add M c d x)) c s

lemma cSmul_mul {M : Matrix ι ι ℝ} (hM : M * M = -1) (c d : ℂ) (x : ι → ℝ) :
    cSmul M c (cSmul M d x) = cSmul M (c * d) x := by
  have hMM : M *ᵥ (M *ᵥ x) = -x := by
    rw [Matrix.mulVec_mulVec, hM, Matrix.neg_mulVec, Matrix.one_mulVec]
  ext k
  simp only [cSmul, Matrix.mulVec_add, Matrix.mulVec_smul, hMM, Complex.mul_re, Complex.mul_im,
    Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]
  ring

lemma mulVec_cSmul {T M M' : Matrix ι ι ℝ} (h : T * M = M' * T) (c : ℂ) (x : ι → ℝ) :
    T *ᵥ cSmul M c x = cSmul M' c (T *ᵥ x) := by
  simp only [cSmul, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_mulVec, h]

lemma cSmul_eq_zero {M : Matrix ι ι ℝ} (hM : M * M = -1) {c : ℂ} {x : ι → ℝ} (hx : x ≠ 0)
    (h : cSmul M c x = 0) : c = 0 := by
  have h1 : cSmul M ((starRingEnd ℂ) c * c) x = 0 := by
    rw [← cSmul_mul hM, h, cSmul_zero_right]
  rw [← Complex.normSq_eq_conj_mul_self, cSmul_ofReal] at h1
  exact Complex.normSq_eq_zero.1 ((smul_eq_zero.1 h1).resolve_right hx)

/-- The Gram determinant of `e, M e`. -/
def gram (M : Matrix ι ι ℝ) (e : ι → ℝ) : ℝ :=
  (e ⬝ᵥ e) * ((M *ᵥ e) ⬝ᵥ (M *ᵥ e)) - (e ⬝ᵥ (M *ᵥ e)) * (e ⬝ᵥ (M *ᵥ e))

/-- The complex coordinate of `w` in the frame `e` of the complex line `span {e, M e}`. -/
def coef (M : Matrix ι ι ℝ) (e w : ι → ℝ) : ℂ :=
  ⟨((w ⬝ᵥ e) * ((M *ᵥ e) ⬝ᵥ (M *ᵥ e)) - (w ⬝ᵥ (M *ᵥ e)) * (e ⬝ᵥ (M *ᵥ e))) / gram M e,
   ((w ⬝ᵥ (M *ᵥ e)) * (e ⬝ᵥ e) - (w ⬝ᵥ e) * (e ⬝ᵥ (M *ᵥ e))) / gram M e⟩

lemma dot_self_pos {v : ι → ℝ} (hv : v ≠ 0) : 0 < v ⬝ᵥ v := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hv
  exact Finset.sum_pos' (fun j _ => mul_self_nonneg (v j))
    ⟨i, Finset.mem_univ _, mul_self_pos.2 hi⟩

lemma gram_pos {M : Matrix ι ι ℝ} (hM : M * M = -1) {e : ι → ℝ} (he : e ≠ 0) : 0 < gram M e := by
  have hee := dot_self_pos he
  have hv : (e ⬝ᵥ e) • (M *ᵥ e) - (e ⬝ᵥ (M *ᵥ e)) • e ≠ 0 := by
    intro h
    have h' : cSmul M ⟨-(e ⬝ᵥ (M *ᵥ e)), e ⬝ᵥ e⟩ e =
        (e ⬝ᵥ e) • (M *ᵥ e) - (e ⬝ᵥ (M *ᵥ e)) • e := by
      show (-(e ⬝ᵥ (M *ᵥ e))) • e + (e ⬝ᵥ e) • (M *ᵥ e) = _
      rw [neg_smul]
      abel
    rw [h] at h'
    have him := congrArg Complex.im (cSmul_eq_zero hM he h')
    exact hee.ne' him
  have hvv := dot_self_pos hv
  have key : ((e ⬝ᵥ e) • (M *ᵥ e) - (e ⬝ᵥ (M *ᵥ e)) • e) ⬝ᵥ
      ((e ⬝ᵥ e) • (M *ᵥ e) - (e ⬝ᵥ (M *ᵥ e)) • e) = (e ⬝ᵥ e) * gram M e := by
    simp only [gram, sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul,
      smul_eq_mul, dotProduct_comm (M *ᵥ e) e]
    ring
  rw [key] at hvv
  exact pos_of_mul_pos_right hvv hee.le

lemma coef_cSmul {M : Matrix ι ι ℝ} (hM : M * M = -1) {e : ι → ℝ} (he : e ≠ 0) (c : ℂ) :
    coef M e (cSmul M c e) = c := by
  have hg : gram M e ≠ 0 := (gram_pos hM he).ne'
  apply Complex.ext
  · show _ / _ = c.re
    rw [div_eq_iff hg]
    simp only [cSmul, gram, add_dotProduct, smul_dotProduct, smul_eq_mul,
      dotProduct_comm (M *ᵥ e) e]
    ring
  · show _ / _ = c.im
    rw [div_eq_iff hg]
    simp only [cSmul, gram, add_dotProduct, smul_dotProduct, smul_eq_mul,
      dotProduct_comm (M *ᵥ e) e]
    ring

lemma eq_cSmul_coef {M P : Matrix ι ι ℝ} (hM : M * M = -1) (hPM : P * M = M * P)
    (hr : Module.finrank ℝ (LinearMap.range P.mulVecLin) = 2)
    {e w : ι → ℝ} (he : e ≠ 0) (hPe : P *ᵥ e = e) (hPw : P *ᵥ w = w) :
    w = cSmul M (coef M e w) e := by
  let Φ : ℂ →ₗ[ℝ] (ι → ℝ) :=
    { toFun := fun c => cSmul M c e
      map_add' := fun c d => cSmul_add M c d e
      map_smul' := fun r c => by
        simp only [cSmul, Complex.smul_re, Complex.smul_im, smul_eq_mul, RingHom.id_apply,
          smul_add, smul_smul] }
  have hinj : Function.Injective Φ :=
    (injective_iff_map_eq_zero Φ).2 fun c hc => cSmul_eq_zero hM he hc
  have hle : LinearMap.range Φ ≤ LinearMap.range P.mulVecLin := by
    rintro _ ⟨c, rfl⟩
    refine ⟨cSmul M c e, ?_⟩
    show P *ᵥ cSmul M c e = cSmul M c e
    rw [mulVec_cSmul hPM, hPe]
  have heq : LinearMap.range Φ = LinearMap.range P.mulVecLin :=
    Submodule.eq_of_le_of_finrank_eq hle (by
      rw [LinearMap.finrank_range_of_inj hinj, hr, Complex.finrank_real_complex])
  have hw : w ∈ LinearMap.range Φ := by
    rw [heq]
    exact ⟨w, hPw⟩
  obtain ⟨c, hc⟩ := hw
  have hc' : cSmul M c e = w := hc
  rw [← hc', coef_cSmul hM he]

lemma exists_fixed_ne_zero {P : Matrix ι ι ℝ} (hP : P * P = P)
    (hr : Module.finrank ℝ (LinearMap.range P.mulVecLin) = 2) :
    ∃ v : ι → ℝ, v ≠ 0 ∧ P *ᵥ v = v := by
  have h : LinearMap.range P.mulVecLin ≠ ⊥ := by
    intro h
    rw [h, finrank_bot] at hr
    exact absurd hr (by norm_num)
  obtain ⟨v, ⟨u, hu⟩, hv⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  refine ⟨v, hv, ?_⟩
  have hu' : P *ᵥ u = v := hu
  rw [← hu', Matrix.mulVec_mulVec, hP]

/-! ### 2. Smooth dependence -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {s : Set E}

lemma contDiffOn_mulVec {M : E → Matrix ι ι ℝ} {v : E → ι → ℝ}
    (hM : ContDiffOn ℝ ∞ (fun x => fun i j => M x i j) s) (hv : ContDiffOn ℝ ∞ v s) :
    ContDiffOn ℝ ∞ (fun x => M x *ᵥ v x) s := by
  refine contDiffOn_pi.2 fun i => ?_
  simp only [Matrix.mulVec, dotProduct]
  exact ContDiffOn.sum fun j _ =>
    (contDiffOn_pi.1 (contDiffOn_pi.1 hM i) j).mul (contDiffOn_pi.1 hv j)

lemma contDiffOn_dot {v w : E → ι → ℝ} (hv : ContDiffOn ℝ ∞ v s) (hw : ContDiffOn ℝ ∞ w s) :
    ContDiffOn ℝ ∞ (fun x => v x ⬝ᵥ w x) s := by
  simp only [dotProduct]
  exact ContDiffOn.sum fun j _ => (contDiffOn_pi.1 hv j).mul (contDiffOn_pi.1 hw j)

lemma contDiffOn_coef {M : E → Matrix ι ι ℝ} {e w : E → ι → ℝ}
    (hM : ContDiffOn ℝ ∞ (fun x => fun i j => M x i j) s) (he : ContDiffOn ℝ ∞ e s)
    (hw : ContDiffOn ℝ ∞ w s) (hg : ∀ x ∈ s, gram (M x) (e x) ≠ 0) :
    ContDiffOn ℝ ∞ (fun x => coef (M x) (e x) (w x)) s := by
  have hMe := contDiffOn_mulVec hM he
  have hG : ContDiffOn ℝ ∞ (fun x => gram (M x) (e x)) s :=
    ((contDiffOn_dot he he).mul (contDiffOn_dot hMe hMe)).sub
      ((contDiffOn_dot he hMe).mul (contDiffOn_dot he hMe))
  have hre : ContDiffOn ℝ ∞ (fun x => (coef (M x) (e x) (w x)).re) s :=
    (((contDiffOn_dot hw he).mul (contDiffOn_dot hMe hMe)).sub
      ((contDiffOn_dot hw hMe).mul (contDiffOn_dot he hMe))).div hG hg
  have him : ContDiffOn ℝ ∞ (fun x => (coef (M x) (e x) (w x)).im) s :=
    (((contDiffOn_dot hw hMe).mul (contDiffOn_dot he he)).sub
      ((contDiffOn_dot hw he).mul (contDiffOn_dot he hMe))).div hG hg
  exact Complex.equivRealProdCLM.symm.contDiff.comp_contDiffOn (hre.prod him)

end Linear

/-! ### 3. A generic member of a finite-dimensional family is transverse -/

lemma exists_generic {J E : Type} [Fintype J] [DecidableEq J] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (Ω : J → Set E) (hΩ : ∀ j, IsOpen (Ω j)) (h : J → J → E → ℂ)
    (hh : ∀ j i, ContDiffOn ℝ ∞ (h j i) (Ω j)) (hdiag : ∀ j, ∀ y ∈ Ω j, h j j y = 1) :
    ∃ c : J → ℂ, ∀ j, ∀ y ∈ Ω j, (∑ i, c i * h j i y) = 0 →
      Function.Surjective (fderiv ℝ (fun y => ∑ i, c i * h j i y) y) := by
  classical
  let d := Module.finrank ℝ (E × (J → ℂ))
  let n := Module.finrank ℝ (J → ℂ)
  let e₁ : VFC.Rn d ≃L[ℝ] E × (J → ℂ) :=
    ContinuousLinearEquiv.ofFinrankEq (by simp [d])
  let e₂ : (J → ℂ) ≃L[ℝ] VFC.Rn n :=
    ContinuousLinearEquiv.ofFinrankEq (by simp [n])
  let ins : J → (ℂ →L[ℝ] (J → ℂ)) := fun j =>
    LinearMap.toContinuousLinearMap (LinearMap.single ℝ (fun _ : J => ℂ) j)
  let H : J → E × (J → ℂ) → ℂ := fun j p => ∑ i, p.2 i * h j i p.1
  let G : J → E × (J → ℂ) → (J → ℂ) := fun j p => p.2 - Pi.single j (H j p)
  let g : J → VFC.Rn d → VFC.Rn n := fun j x => e₂ (G j (e₁ x))
  let V : J → Set (VFC.Rn d) := fun j => e₁ ⁻¹' (Ω j ×ˢ univ)
  have hV : ∀ j, IsOpen (V j) := fun j => ((hΩ j).prod isOpen_univ).preimage e₁.continuous
  have hH : ∀ j, ContDiffOn ℝ ∞ (H j) (Ω j ×ˢ univ) := by
    intro j
    refine ContDiffOn.sum fun i _ => ?_
    have h1 : ContDiffOn ℝ ∞ (fun p : E × (J → ℂ) => p.2 i) (Ω j ×ˢ univ) :=
      ((contDiff_apply ℝ ℂ i).comp contDiff_snd).contDiffOn
    exact h1.mul ((hh j i).comp contDiffOn_fst fun p hp => hp.1)
  have hG : ∀ j, ContDiffOn ℝ ∞ (G j) (Ω j ×ˢ univ) := fun j =>
    contDiffOn_snd.sub
      ((ins j).contDiff.comp_contDiffOn (hH j))
  have hg : ∀ j, ContDiffOn ℝ ∞ (g j) (V j) := fun j =>
    e₂.contDiff.comp_contDiffOn
      ((hG j).comp e₁.contDiff.contDiffOn fun x hx => hx)
  let S : J → Set (VFC.Rn n) := fun j =>
    g j '' {x | x ∈ V j ∧ ¬ Function.Surjective (fderiv ℝ (g j) x)}
  have hS : volume (⋃ j, S j) = 0 :=
    measure_iUnion_null fun j => VFC.volume_critical_values_eq_zero (V j) (g j) (hV j) (hg j)
  obtain ⟨c', hc'⟩ : ∃ c' : VFC.Rn n, c' ∉ ⋃ j, S j := by
    by_contra hcon
    push_neg at hcon
    rw [eq_univ_of_forall hcon] at hS
    exact (isOpen_univ.measure_pos volume univ_nonempty).ne' hS
  refine ⟨e₂.symm c', fun j y hy hzero => ?_⟩
  set c := e₂.symm c' with hc
  have hHyc : H j (y, c) = 0 := hzero
  have hGyc : G j (y, c) = c := by
    simp only [G, hHyc, Pi.single_zero, sub_zero]
  set x := e₁.symm (y, c) with hx
  have hx1 : e₁ x = (y, c) := e₁.apply_symm_apply _
  have hxV : x ∈ V j := by
    show e₁ x ∈ Ω j ×ˢ univ
    rw [hx1]
    exact ⟨hy, trivial⟩
  have hgx : g j x = c' := by
    show e₂ (G j (e₁ x)) = c'
    rw [hx1, hGyc, hc, e₂.apply_symm_apply]
  have hsurj : Function.Surjective (fderiv ℝ (g j) x) := by
    by_contra hns
    exact hc' (mem_iUnion.2 ⟨j, x, ⟨hxV, hns⟩, hgx⟩)
  have hmem : Ω j ×ˢ (univ : Set (J → ℂ)) ∈ 𝓝 (y, c) :=
    ((hΩ j).prod isOpen_univ).mem_nhds ⟨hy, trivial⟩
  have hHd : HasFDerivAt (H j) (fderiv ℝ (H j) (y, c)) (y, c) :=
    (((hH j).contDiffAt hmem).differentiableAt (mod_cast le_top)).hasFDerivAt
  set DH := fderiv ℝ (H j) (y, c) with hDH
  have hGd : HasFDerivAt (G j)
      (ContinuousLinearMap.snd ℝ E (J → ℂ) -
        (ins j).comp DH) (y, c) :=
    hasFDerivAt_snd.sub ((ins j).hasFDerivAt.comp (y, c) hHd)
  have hgd : HasFDerivAt (g j)
      ((e₂ : (J → ℂ) →L[ℝ] VFC.Rn n).comp
        ((ContinuousLinearMap.snd ℝ E (J → ℂ) -
          (ins j).comp DH).comp
          (e₁ : VFC.Rn d →L[ℝ] E × (J → ℂ)))) x := by
    have hGd' : HasFDerivAt (G j)
        (ContinuousLinearMap.snd ℝ E (J → ℂ) - (ins j).comp DH) (e₁ x) := by
      rw [hx1]
      exact hGd
    have hin := HasFDerivAt.comp x hGd' (e₁.hasFDerivAt (x := x))
    exact HasFDerivAt.comp x (e₂.hasFDerivAt (x := G j (e₁ x))) hin
  -- the two partial derivatives of `H`
  have hpart1 : HasFDerivAt (fun y' => ∑ i, c i * h j i y')
      (DH.comp (ContinuousLinearMap.inl ℝ E (J → ℂ))) y :=
    HasFDerivAt.comp (f := fun e : E => (e, c)) y hHd (hasFDerivAt_prod_mk_left y c)
  have hpart2 : ∀ δc : J → ℂ, DH (0, δc) = ∑ i, h j i y * δc i := by
    intro δc
    have h1 : HasFDerivAt (fun c₁ : J → ℂ => ∑ i, c₁ i * h j i y)
        (DH.comp (ContinuousLinearMap.inr ℝ E (J → ℂ))) c :=
      HasFDerivAt.comp (f := fun f : J → ℂ => (y, f)) c hHd (hasFDerivAt_prod_mk_right y c)
    have h2 : HasFDerivAt (fun c₁ : J → ℂ => ∑ i, c₁ i * h j i y)
        (∑ i, h j i y • (ContinuousLinearMap.proj i : (J → ℂ) →L[ℝ] ℂ)) c :=
      HasFDerivAt.sum fun i _ => (hasFDerivAt_apply i c).mul_const (h j i y)
    have h3 := congrArg (fun L : (J → ℂ) →L[ℝ] ℂ => L δc) (h1.unique h2)
    simpa using h3
  intro lam
  obtain ⟨q, hq⟩ := hsurj (e₂ (Pi.single j lam))
  rw [hgd.fderiv] at hq
  have hq' := e₂.injective hq
  set δy := (e₁ q).1 with hδy
  set δc := (e₁ q).2 with hδc
  have hpair : e₁ q = (δy, δc) := rfl
  have hcomp : ∀ i, δc i - (Pi.single j (DH (δy, δc)) : J → ℂ) i = (Pi.single j lam : J → ℂ) i := by
    intro i
    have := congrFun hq' i
    exact this
  have hzero' : ∀ i, i ≠ j → δc i = 0 := by
    intro i hi
    have := hcomp i
    rwa [Pi.single_eq_of_ne hi, Pi.single_eq_of_ne hi, sub_zero] at this
  have hsum : ∑ i, h j i y * δc i = δc j := by
    rw [Finset.sum_eq_single j]
    · rw [hdiag j y hy, one_mul]
    · intro i _ hi
      rw [hzero' i hi, mul_zero]
    · exact fun hj => absurd (Finset.mem_univ j) hj
  have hsplit : DH (δy, δc) = DH (δy, 0) + δc j := by
    rw [← hsum, ← hpart2, ← map_add]
    simp
  have hj := hcomp j
  rw [Pi.single_eq_same, Pi.single_eq_same, hsplit] at hj
  refine ⟨-δy, ?_⟩
  rw [hpart1.fderiv, map_neg]
  show -(DH (δy, 0)) = lam
  rw [← hj]
  ring

/-! ### 4. The family of sections -/

/-- The plane coordinates of a complex number. -/
def toPlane (w : ℂ) : PlaneCoord := ![w.re, w.im]

/-- The complex number with the given plane coordinates. -/
def toC (y : PlaneCoord) : ℂ := (y 0 : ℂ) + (y 1 : ℂ) * Complex.I

lemma toPlane_toC (y : PlaneCoord) : toPlane (toC y) = y := by
  ext i
  fin_cases i <;> simp [toPlane, toC]

lemma contDiff_toPlane : ContDiff ℝ ∞ toPlane := by
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i
  · exact Complex.reCLM.contDiff
  · exact Complex.imCLM.contDiff

lemma contDiff_toC : ContDiff ℝ ∞ toC := by
  have h : ∀ i : Fin 2, ContDiff ℝ ∞ (fun y : PlaneCoord => y i) := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
  exact (Complex.ofRealCLM.contDiff.comp (h 0)).add
    ((Complex.ofRealCLM.contDiff.comp (h 1)).mul contDiff_const)

section Geometry

variable {Γ : NodalCurve} {A ι : Type} [Fintype A] [Fintype ι] [DecidableEq ι]
  {B : CompactNormalizedBundle Γ.N A ι}

lemma continuousOn_symm (hB : HolomorphicCharts Γ B) (a : A) :
    ContinuousOn (B.S.chart a).symm (B.S.chart a).target := by
  have h := (hB a).2.2.continuousOn
  have h' := h.comp (s := (B.S.chart a).target) contDiff_toC.continuous.continuousOn
    (fun y hy => by
      show toPlane (toC y) ∈ (B.S.chart a).target
      rwa [toPlane_toC])
  refine h'.congr fun y _ => ?_
  show (B.S.chart a).symm y = (B.S.chart a).symm (toPlane (toC y))
  rw [toPlane_toC]

lemma continuousOn_chart (hB : HolomorphicCharts Γ B) (a : A) :
    ContinuousOn (B.S.chart a) (B.S.chart a).source := by
  have h := (hB a).2.1.continuousOn
  refine (contDiff_toPlane.continuous.comp_continuousOn h).congr fun z _ => ?_
  exact (toPlane_toC _).symm

/-- A local frame vector of `L` together with a cutoff in one bundle chart. -/
structure Datum (L : SmoothLineSubbundle Γ B) where
  a : A
  v : ι → ℝ
  y0 : PlaneCoord
  ρ : ContDiffBump y0
  sub : Metric.closedBall y0 ρ.rOut ⊆ (B.S.chart a).target
  ne : ∀ y ∈ Metric.closedBall y0 ρ.rOut, L.proj a ((B.S.chart a).symm y) *ᵥ v ≠ 0

variable {L : SmoothLineSubbundle Γ B}

/-- The region where the cutoff of `D` equals one. -/
def Datum.core (D : Datum L) : Set Γ.N :=
  (B.S.chart D.a).source ∩ (B.S.chart D.a) ⁻¹' Metric.ball D.y0 D.ρ.rIn

lemma Datum.isOpen_core (D : Datum L) (hB : HolomorphicCharts Γ B) : IsOpen D.core :=
  (continuousOn_chart hB D.a).isOpen_inter_preimage (hB D.a).1 Metric.isOpen_ball

lemma Datum.ball_sub (D : Datum L) :
    Metric.ball D.y0 D.ρ.rIn ⊆ Metric.closedBall D.y0 D.ρ.rOut :=
  Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall D.ρ.rIn_lt_rOut.le)

lemma exists_datum (hB : HolomorphicCharts Γ B) (L : SmoothLineSubbundle Γ B) (x : Γ.N) :
    ∃ D : Datum L, x ∈ D.core := by
  obtain ⟨a, ha⟩ := B.S.cover x
  obtain ⟨v, hv, hPv⟩ := exists_fixed_ne_zero (L.idem a x ha) (L.rank_two a x ha)
  set y0 := B.S.chart a x with hy0
  have hy0t : y0 ∈ (B.S.chart a).target := (B.S.chart a).map_source ha
  have hsy : (B.S.chart a).symm y0 = x := (B.S.chart a).left_inv ha
  have hcont : ContinuousOn (fun y => L.proj a ((B.S.chart a).symm y) *ᵥ v)
      (B.S.chart a).target :=
    (contDiffOn_mulVec (L.smooth a) contDiffOn_const).continuousOn
  have hopen : IsOpen ((B.S.chart a).target ∩
      (fun y => L.proj a ((B.S.chart a).symm y) *ᵥ v) ⁻¹' {0}ᶜ) :=
    hcont.isOpen_inter_preimage (B.S.isOpen_target a) isOpen_compl_singleton
  have hmem : y0 ∈ (B.S.chart a).target ∩
      (fun y => L.proj a ((B.S.chart a).symm y) *ᵥ v) ⁻¹' {0}ᶜ := by
    refine ⟨hy0t, ?_⟩
    show L.proj a ((B.S.chart a).symm y0) *ᵥ v ∈ ({0}ᶜ : Set (ι → ℝ))
    rw [hsy, hPv]
    exact hv
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hopen y0 hmem
  let ρ : ContDiffBump y0 := ⟨ε / 4, ε / 2, by positivity, by linarith⟩
  have hsub : Metric.closedBall y0 ρ.rOut ⊆ Metric.ball y0 ε :=
    Metric.closedBall_subset_ball (show ε / 2 < ε by linarith)
  refine ⟨⟨a, v, y0, ρ, fun y hy => (hball (hsub hy)).1, fun y hy => (hball (hsub hy)).2⟩,
    ha, ?_⟩
  exact Metric.mem_ball_self ρ.rIn_pos

open Classical in
/-- The cutoff function of `D` on the surface. -/
def Datum.chi (D : Datum L) (z : Γ.N) : ℝ :=
  if z ∈ (B.S.chart D.a).source then D.ρ (B.S.chart D.a z) else 0

open Classical in
/-- The global section of `L` obtained by cutting off the local frame vector of `D`. -/
def Datum.sec (D : Datum L) (b : A) (z : Γ.N) : ι → ℝ :=
  if z ∈ (B.S.chart D.a).source then
    D.chi z • (B.T.trans D.a b z *ᵥ (L.proj D.a z *ᵥ D.v))
  else 0

lemma Datum.sec_compat (D : Datum L) (b c : A) (z : Γ.N) (hb : z ∈ (B.S.chart b).source)
    (hc : z ∈ (B.S.chart c).source) : D.sec c z = B.T.trans b c z *ᵥ D.sec b z := by
  unfold Datum.sec
  split_ifs with ha
  · rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec (M := B.T.trans b c z),
      B.T.trans_comp D.a b c z ha hb hc]
  · rw [Matrix.mulVec_zero]

lemma Datum.sec_mem (D : Datum L) (b : A) (z : Γ.N) (hb : z ∈ (B.S.chart b).source) :
    L.proj b z *ᵥ D.sec b z = D.sec b z := by
  unfold Datum.sec
  split_ifs with ha
  · rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, L.compat D.a b z ha hb,
      ← Matrix.mulVec_mulVec, Matrix.mulVec_mulVec (M := L.proj D.a z), L.idem D.a z ha]
  · rw [Matrix.mulVec_zero]

lemma Datum.sec_smooth (D : Datum L) (hB : HolomorphicCharts Γ B) (b : A) :
    ContDiffOn ℝ ∞ (fun y => D.sec b ((B.S.chart b).symm y)) (B.S.chart b).target := by
  set a := D.a with ha
  refine contDiffOn_of_locally_contDiffOn fun y hy => ?_
  set z := (B.S.chart b).symm y with hz
  have hzb : z ∈ (B.S.chart b).source := (B.S.chart b).map_target hy
  by_cases hza : z ∈ (B.S.chart a).source
  · refine ⟨B.S.overlap b a, B.hasOpenOverlaps b a, ⟨hy, hza⟩, ?_⟩
    have hmaps : ∀ y' ∈ B.S.overlap b a, B.S.change b a y' ∈ B.S.overlap a b ∧
        (B.S.chart a).symm (B.S.change b a y') = (B.S.chart b).symm y' := by
      intro y' hy'
      have h1 : (B.S.chart b).symm y' ∈ (B.S.chart a).source := hy'.2
      have h2 : (B.S.chart a).symm (B.S.change b a y') = (B.S.chart b).symm y' :=
        (B.S.chart a).left_inv h1
      refine ⟨⟨(B.S.chart a).map_source h1, ?_⟩, h2⟩
      show (B.S.chart a).symm (B.S.change b a y') ∈ (B.S.chart b).source
      rw [h2]
      exact (B.S.chart b).map_target hy'.1
    have hch : ContDiffOn ℝ ∞ (B.S.change b a) (B.S.overlap b a) :=
      contDiffOn_infty.2 fun m => B.smoothAtlas m b a
    have hT : ContDiffOn ℝ ∞
        (fun y' => fun i j => B.T.trans a b ((B.S.chart b).symm y') i j) (B.S.overlap b a) := by
      have h0 : ContDiffOn ℝ ∞
          (fun y'' => fun i j => B.T.trans a b ((B.S.chart a).symm y'') i j) (B.S.overlap a b) :=
        contDiffOn_infty.2 fun m => B.smoothT m a b
      refine (h0.comp hch fun y' hy' => (hmaps y' hy').1).congr fun y' hy' => ?_
      simp only [Function.comp_apply, (hmaps y' hy').2]
    have hP : ContDiffOn ℝ ∞
        (fun y' => fun i j => L.proj a ((B.S.chart b).symm y') i j) (B.S.overlap b a) := by
      refine ((L.smooth a).comp hch fun y' hy' => (hmaps y' hy').1.1).congr fun y' hy' => ?_
      simp only [Function.comp_apply, (hmaps y' hy').2]
    have hρ : ContDiffOn ℝ ∞ (fun y' => D.ρ (B.S.change b a y')) (B.S.overlap b a) :=
      (D.ρ.contDiff (n := ⊤)).comp_contDiffOn hch
    refine ((hρ.smul (contDiffOn_mulVec hT (contDiffOn_mulVec hP
      (contDiffOn_const (c := D.v))))).mono inter_subset_right).congr fun y' hy' => ?_
    have h1 : (B.S.chart b).symm y' ∈ (B.S.chart a).source := hy'.2.2
    simp only [Datum.sec, Datum.chi, ← ha, if_pos h1]
    rfl
  · set K := (B.S.chart a).symm '' Metric.closedBall D.y0 D.ρ.rOut with hK
    have hKc : IsCompact K :=
      (isCompact_closedBall _ _).image_of_continuousOn
        ((continuousOn_symm hB a).mono D.sub)
    have hKs : K ⊆ (B.S.chart a).source := by
      rintro _ ⟨w, hw, rfl⟩
      exact (B.S.chart a).map_target (D.sub hw)
    have hzK : z ∉ K := fun h => hza (hKs h)
    refine ⟨(B.S.chart b).target ∩ (B.S.chart b).symm ⁻¹' Kᶜ,
      (continuousOn_symm hB b).isOpen_inter_preimage (B.S.isOpen_target b)
        hKc.isClosed.isOpen_compl, ⟨hy, hzK⟩, ?_⟩
    refine (contDiffOn_const (c := (0 : ι → ℝ))).congr fun y' hy' => ?_
    have hy'K : (B.S.chart b).symm y' ∉ K := hy'.2.2
    unfold Datum.sec
    split_ifs with h1
    · have h0 : D.chi ((B.S.chart b).symm y') = 0 := by
        unfold Datum.chi
        rw [if_pos h1]
        refine D.ρ.zero_of_le_dist (le_of_not_lt fun hlt => hy'K ?_)
        exact ⟨_, Metric.mem_closedBall.2 (le_of_lt hlt), (B.S.chart D.a).left_inv h1⟩
      rw [h0, zero_smul]
    · rfl

/-- On the core, in its own chart, the cut off section is the frame vector itself. -/
lemma Datum.sec_core (D : Datum L) {y : PlaneCoord} (hy : y ∈ Metric.ball D.y0 D.ρ.rIn) :
    D.sec D.a ((B.S.chart D.a).symm y) = L.proj D.a ((B.S.chart D.a).symm y) *ᵥ D.v := by
  have hyt : y ∈ (B.S.chart D.a).target := D.sub (D.ball_sub hy)
  have hs : (B.S.chart D.a).symm y ∈ (B.S.chart D.a).source := (B.S.chart D.a).map_target hyt
  have h1 : D.chi ((B.S.chart D.a).symm y) = 1 := by
    unfold Datum.chi
    rw [if_pos hs, (B.S.chart D.a).right_inv hyt]
    exact D.ρ.one_of_mem_closedBall (Metric.ball_subset_closedBall hy)
  unfold Datum.sec
  rw [if_pos hs, h1, one_smul, B.T.trans_self D.a _ hs, Matrix.one_mulVec]

/-- The member of the family of sections with parameter `c`. -/
def total {J : Type} [Fintype J] (D : J → Datum L) (c : J → ℂ) (b : A) (z : Γ.N) : ι → ℝ :=
  ∑ i, cSmul (B.J.J b (B.S.chart b z)) (c i) ((D i).sec b z)

lemma total_compat {J : Type} [Fintype J] (D : J → Datum L) (c : J → ℂ) (b b' : A) (z : Γ.N)
    (hb : z ∈ (B.S.chart b).source) (hb' : z ∈ (B.S.chart b').source) :
    total D c b' z = B.T.trans b b' z *ᵥ total D c b z := by
  have hy : B.S.chart b z ∈ B.S.overlap b b' := by
    refine ⟨(B.S.chart b).map_source hb, ?_⟩
    show (B.S.chart b).symm (B.S.chart b z) ∈ (B.S.chart b').source
    rwa [(B.S.chart b).left_inv hb]
  have hcomm := B.J.commute b b' _ hy
  have hchange : B.S.change b b' (B.S.chart b z) = B.S.chart b' z := by
    show B.S.chart b' ((B.S.chart b).symm (B.S.chart b z)) = _
    rw [(B.S.chart b).left_inv hb]
  rw [(B.S.chart b).left_inv hb, hchange] at hcomm
  unfold total
  rw [← Matrix.mulVecLin_apply (M := B.T.trans b b' z), map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.mulVecLin_apply, mulVec_cSmul hcomm, ← (D i).sec_compat b b' z hb hb']

lemma total_mem {J : Type} [Fintype J] (D : J → Datum L) (c : J → ℂ) (b : A) (z : Γ.N)
    (hb : z ∈ (B.S.chart b).source) : L.proj b z *ᵥ total D c b z = total D c b z := by
  unfold total
  rw [← Matrix.mulVecLin_apply (M := L.proj b z), map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.mulVecLin_apply, mulVec_cSmul (L.commJ b z hb), (D i).sec_mem b z hb]

lemma total_smooth {J : Type} [Fintype J] (D : J → Datum L) (hB : HolomorphicCharts Γ B)
    (c : J → ℂ) (b : A) :
    ContDiffOn ℝ ∞ (fun y => total D c b ((B.S.chart b).symm y)) (B.S.chart b).target := by
  have hJ : ContDiffOn ℝ ∞ (fun y => fun i j => B.J.J b y i j) (B.S.chart b).target :=
    contDiffOn_infty.2 fun m => B.J.smooth m b
  have h : ContDiffOn ℝ ∞ (fun y => ∑ i, cSmul (B.J.J b y) (c i)
      ((D i).sec b ((B.S.chart b).symm y))) (B.S.chart b).target := by
    refine ContDiffOn.sum fun i _ => ?_
    have hs := (D i).sec_smooth hB b
    exact (hs.const_smul (c i).re).add ((contDiffOn_mulVec hJ hs).const_smul (c i).im)
  refine h.congr fun y hy => ?_
  unfold total
  rw [(B.S.chart b).right_inv hy]

end Geometry

/-! ### 5. The transverse section -/

theorem proved : LineBundleTransverseSection := by
  intro Γ A ι _ _ _ B hB L
  classical
  choose Dx hDx using fun x : Γ.N => exists_datum hB L x
  obtain ⟨t, ht⟩ := CompactSpace.elim_nhds_subcover (fun x => (Dx x).core)
    (fun x => ((Dx x).isOpen_core hB).mem_nhds (hDx x))
  let J := ↥t
  let D : J → Datum L := fun j => Dx j.1
  have hcover : ∀ z : Γ.N, ∃ j : J, z ∈ (D j).core := by
    intro z
    have hz : z ∈ ⋃ x ∈ t, (Dx x).core := by
      rw [ht]
      trivial
    obtain ⟨x, hx, hzx⟩ := mem_iUnion₂.1 hz
    exact ⟨⟨x, hx⟩, hzx⟩
  choose jj hjj using hcover
  -- coordinate expressions on the cores
  let Ω : J → Set PlaneCoord := fun j => Metric.ball (D j).y0 (D j).ρ.rIn
  let ψ : J → PlaneCoord → Γ.N := fun j y => (B.S.chart (D j).a).symm y
  let M : J → PlaneCoord → Matrix ι ι ℝ := fun j y => B.J.J (D j).a y
  let e : J → PlaneCoord → ι → ℝ := fun j y => L.proj (D j).a (ψ j y) *ᵥ (D j).v
  let w : J → J → PlaneCoord → ι → ℝ := fun j i y => (D i).sec (D j).a (ψ j y)
  let h : J → J → PlaneCoord → ℂ := fun j i y => coef (M j y) (e j y) (w j i y)
  have hΩt : ∀ j, Ω j ⊆ (B.S.chart (D j).a).target := fun j y hy =>
    (D j).sub ((D j).ball_sub hy)
  have hψs : ∀ j, ∀ y ∈ Ω j, ψ j y ∈ (B.S.chart (D j).a).source := fun j y hy =>
    (B.S.chart (D j).a).map_target (hΩt j hy)
  have hsq : ∀ j, ∀ y ∈ Ω j, M j y * M j y = -1 := fun j y hy =>
    B.J.sq (D j).a y (hΩt j hy)
  have hene : ∀ j, ∀ y ∈ Ω j, e j y ≠ 0 := fun j y hy => (D j).ne y ((D j).ball_sub hy)
  have hh : ∀ j i, ContDiffOn ℝ ∞ (h j i) (Ω j) := by
    intro j i
    have hM : ContDiffOn ℝ ∞ (fun y => fun k l => M j y k l) (Ω j) :=
      (contDiffOn_infty.2 fun m => B.J.smooth m (D j).a).mono (hΩt j)
    have he : ContDiffOn ℝ ∞ (e j) (Ω j) :=
      (contDiffOn_mulVec (L.smooth (D j).a) contDiffOn_const).mono (hΩt j)
    have hw : ContDiffOn ℝ ∞ (w j i) (Ω j) := ((D i).sec_smooth hB (D j).a).mono (hΩt j)
    exact contDiffOn_coef hM he hw fun y hy => (gram_pos (hsq j y hy) (hene j y hy)).ne'
  have hdiag : ∀ j, ∀ y ∈ Ω j, h j j y = 1 := by
    intro j y hy
    have h1 : w j j y = cSmul (M j y) 1 (e j y) := by
      rw [cSmul_one]
      exact (D j).sec_core hy
    show coef (M j y) (e j y) (w j j y) = 1
    rw [h1, coef_cSmul (hsq j y hy) (hene j y hy)]
  obtain ⟨c, hc⟩ := exists_generic Ω (fun _ => Metric.isOpen_ball) h hh hdiag
  let F : J → PlaneCoord → ℂ := fun j y => ∑ i, c i * h j i y
  have hF : ∀ j, ContDiffOn ℝ ∞ (F j) (Ω j) := fun j =>
    ContDiffOn.sum fun i _ => contDiffOn_const.mul (hh j i)
  have hform : ∀ j, ∀ y ∈ Ω j, total D c (D j).a (ψ j y) = cSmul (M j y) (F j y) (e j y) := by
    intro j y hy
    have hyt := hΩt j hy
    have hs := hψs j y hy
    have hchart : B.S.chart (D j).a (ψ j y) = y := (B.S.chart (D j).a).right_inv hyt
    have hwe : ∀ i, w j i y = cSmul (M j y) (h j i y) (e j y) := by
      intro i
      have hcomm : L.proj (D j).a (ψ j y) * M j y = M j y * L.proj (D j).a (ψ j y) := by
        have := L.commJ (D j).a (ψ j y) hs
        rwa [hchart] at this
      refine eq_cSmul_coef (hsq j y hy) hcomm (L.rank_two _ _ hs) (hene j y hy) ?_
        ((D i).sec_mem _ _ hs)
      show L.proj (D j).a (ψ j y) *ᵥ (L.proj (D j).a (ψ j y) *ᵥ (D j).v) = _
      rw [Matrix.mulVec_mulVec, L.idem _ _ hs]
    unfold total
    rw [hchart]
    show ∑ i, cSmul (M j y) (c i) (w j i y) = _
    rw [show F j y = ∑ i, c i * h j i y from rfl, cSmul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hwe i, cSmul_mul (hsq j y hy)]
  -- the section and its zero set
  let σ : SmoothSection Γ B :=
    { val := total D c
      compat := fun a b z ha hb => total_compat D c a b z ha hb
      smooth := fun a => total_smooth D hB c a }
  let Z : Set Γ.N := {z | ∀ a, z ∈ (B.S.chart a).source → total D c a z = 0}
  have hZiff : ∀ a z, z ∈ (B.S.chart a).source → (total D c a z = 0 ↔ z ∈ Z) := by
    intro a z ha
    refine ⟨fun h0 a' ha' => ?_, fun hz => hz a ha⟩
    rw [total_compat D c a a' z ha ha', h0, Matrix.mulVec_zero]
  -- membership in a core, read in coordinates
  have hcore : ∀ j, ∀ z ∈ (D j).core,
      B.S.chart (D j).a z ∈ Ω j ∧ ψ j (B.S.chart (D j).a z) = z ∧
        (z ∈ Z ↔ F j (B.S.chart (D j).a z) = 0) := by
    intro j z hz
    have hy : B.S.chart (D j).a z ∈ Ω j := hz.2
    have hψ : ψ j (B.S.chart (D j).a z) = z := (B.S.chart (D j).a).left_inv hz.1
    refine ⟨hy, hψ, ?_⟩
    rw [← hZiff (D j).a z hz.1]
    have hf := hform j _ hy
    rw [hψ] at hf
    rw [hf]
    constructor
    · intro h0
      exact cSmul_eq_zero (hsq j _ hy) (hene j _ hy) h0
    · intro h0
      rw [h0, cSmul_zero_left]
  have hZclosed : IsClosed Z := by
    rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
    intro z hz
    set j := jj z with hj
    have hzj : z ∈ (D j).core := hjj z
    let O : Set PlaneCoord := Ω j ∩ F j ⁻¹' {0}ᶜ
    have hO : IsOpen O :=
      (hF j).continuousOn.isOpen_inter_preimage Metric.isOpen_ball isOpen_compl_singleton
    refine ⟨(B.S.chart (D j).a).source ∩ (B.S.chart (D j).a) ⁻¹' O, ?_,
      (continuousOn_chart hB _).isOpen_inter_preimage (hB _).1 hO, hzj.1, hzj.2, ?_⟩
    · intro z' hz' hz'Z
      have hz'j : z' ∈ (D j).core := ⟨hz'.1, hz'.2.1⟩
      exact hz'.2.2 ((hcore j z' hz'j).2.2.1 hz'Z)
    · exact fun h0 => hz ((hcore j z hzj).2.2.2 h0)
  have hinj : ∀ j, ∀ y ∈ Ω j, F j y = 0 → Function.Injective (fderiv ℝ (F j) y) := by
    intro j y hy h0
    have hsurj := hc j y hy h0
    have hfr : Module.finrank ℝ PlaneCoord = Module.finrank ℝ ℂ := by
      rw [Complex.finrank_real_complex]
      exact Module.finrank_fin_fun ℝ
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfr
      (f := (fderiv ℝ (F j) y).toLinearMap)).2 hsurj
  have hFd : ∀ j, ∀ y ∈ Ω j, HasFDerivAt (F j) (fderiv ℝ (F j) y) y := fun j y hy =>
    (((hF j).contDiffAt (Metric.isOpen_ball.mem_nhds hy)).differentiableAt
      (mod_cast le_top)).hasFDerivAt
  have hiso : ∀ z ∈ Z, ∃ U : Set Γ.N, IsOpen U ∧ z ∈ U ∧ ∀ z' ∈ U, z' ∈ Z → z' = z := by
    intro z hz
    set j := jj z with hj
    have hzj : z ∈ (D j).core := hjj z
    obtain ⟨hy, hψ, hmem⟩ := hcore j z hzj
    set y := B.S.chart (D j).a z with hydef
    have h0 : F j y = 0 := hmem.1 hz
    obtain ⟨K, _, hK⟩ := (fderiv ℝ (F j) y).toLinearMap.exists_antilipschitzWith
      (LinearMap.ker_eq_bot.2 (hinj j y hy h0))
    have hev : ∀ᶠ y' in 𝓝[≠] y, F j y' ≠ 0 := by
      rw [← h0]
      refine (hFd j y hy).eventually_ne ⟨K, fun v => ?_⟩
      have := hK.le_mul_dist v 0
      simpa using this
    rw [eventually_nhdsWithin_iff] at hev
    obtain ⟨O, hOsub, hOopen, hyO⟩ := _root_.mem_nhds_iff.1
      (Filter.inter_mem hev (Metric.isOpen_ball.mem_nhds hy))
    refine ⟨(B.S.chart (D j).a).source ∩ (B.S.chart (D j).a) ⁻¹' O,
      (continuousOn_chart hB _).isOpen_inter_preimage (hB _).1 hOopen, ⟨hzj.1, hyO⟩, ?_⟩
    intro z' hz' hz'Z
    have hz'O := hOsub hz'.2
    have hz'j : z' ∈ (D j).core := ⟨hz'.1, hz'O.2⟩
    have h0' : F j (B.S.chart (D j).a z') = 0 := (hcore j z' hz'j).2.2.1 hz'Z
    have heq : B.S.chart (D j).a z' = y := by
      by_contra hne
      exact hz'O.1 hne h0'
    exact (B.S.chart (D j).a).injOn hz'.1 hzj.1 heq
  have hZfin : Z.Finite := by
    choose U hUo hUm hUu using hiso
    obtain ⟨s, hs⟩ := hZclosed.isCompact.elim_nhds_subcover' (fun z hz => U z hz)
      (fun z hz => (hUo z hz).mem_nhds (hUm z hz))
    refine (s.finite_toSet.image Subtype.val).subset fun z hz => ?_
    obtain ⟨x, hx, hzx⟩ := mem_iUnion₂.1 (hs hz)
    exact ⟨x, hx, (hUu x.1 x.2 z hzx hz).symm⟩
  obtain ⟨U, hU, hUd⟩ := hZfin.t2_separation
  -- the discs
  have hR : ∀ (K : ConnectedComponents Γ.N) (p : Piece ℂ K), ∃ R : ℝ, 0 < R ∧
      Metric.ball (chartAt ℂ p p) R ⊆ (chartAt ℂ p).target ∩
        (chartAt ℂ p).symm ⁻¹' (Subtype.val ⁻¹' ((D (jj p.val)).core ∩ U p.val)) := by
    intro K p
    have hopen : IsOpen ((chartAt ℂ p).target ∩
        (chartAt ℂ p).symm ⁻¹' (Subtype.val ⁻¹' ((D (jj p.val)).core ∩ U p.val))) :=
      (chartAt ℂ p).isOpen_inter_preimage_symm
        ((((D (jj p.val)).isOpen_core hB).inter (hU p.val).2).preimage continuous_subtype_val)
    refine Metric.isOpen_iff.1 hopen _ ⟨mem_chart_target ℂ p, ?_⟩
    show ((chartAt ℂ p).symm (chartAt ℂ p p)).val ∈ (D (jj p.val)).core ∩ U p.val
    rw [(chartAt ℂ p).left_inv (mem_chart_source ℂ p)]
    exact ⟨hjj p.val, (hU p.val).1⟩
  choose R hR0 hRsub using hR
  let Φ : ∀ {K : ConnectedComponents Γ.N} (p : Piece ℂ K), ℂ → PlaneCoord := fun p z =>
    B.S.chart (D (jj p.val)).a ((chartAt ℂ p).symm z).val
  have hVsub : ∀ (K : ConnectedComponents Γ.N) (p : Piece ℂ K),
      ∀ q ∈ (chartAt ℂ p).source ∩ (chartAt ℂ p) ⁻¹' Metric.ball (chartAt ℂ p p) (R K p),
        q.val ∈ (D (jj p.val)).core ∩ U p.val := by
    intro K p q hq
    have h1 := (hRsub K p hq.2).2
    have h2 : ((chartAt ℂ p).symm (chartAt ℂ p q)).val ∈ (D (jj p.val)).core ∩ U p.val := h1
    rwa [(chartAt ℂ p).left_inv hq.1] at h2
  refine ⟨σ, Z, hZfin, fun a z ha => total_mem D c a z ha, hZiff,
    fun p _ => (D (jj p.val)).a, fun {K} p _ => R K p,
    fun p _ q => L.proj (D (jj p.val)).a q.val *ᵥ (D (jj p.val)).v,
    fun p _ t => F (jj p.val) (Φ p (chartAt ℂ p p + t)), ?_, ?_⟩
  · intro K p hp
    set j := jj p.val with hj
    set χ := chartAt ℂ p with hχ
    set t0 := χ p with ht0
    have hpj : p.val ∈ (D j).core := hjj p.val
    have hRt : Metric.ball t0 (R K p) ⊆ χ.target := fun z hz => (hRsub K p hz).1
    refine ⟨hR0 K p, hRt, ?_⟩
    intro V
    have hVm : ∀ q ∈ V, q.val ∈ (D j).core ∩ U p.val := hVsub K p
    -- smoothness of the frame
    have hu : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ι → ℝ) ∞
        (fun q : Piece ℂ K => L.proj (D j).a q.val *ᵥ (D j).v) V := by
      have h1 : ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω
          (fun q : Piece ℂ K => toC (B.S.chart (D j).a q.val)) V :=
        (hB (D j).a).2.1.comp contMDiff_subtype_val.contMDiffOn
          (fun q hq => (hVm q hq).1.1)
      have h2 : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞
          (fun q : Piece ℂ K => toC (B.S.chart (D j).a q.val)) V := by
        intro q hq
        have h' := h1 q hq
        rw [contMDiffWithinAt_iff] at h' ⊢
        exact ⟨h'.1, (h'.2.restrict_scalars ℝ).of_le le_top⟩
      have hE : ContDiffOn ℝ ∞
          (fun y => L.proj (D j).a ((B.S.chart (D j).a).symm y) *ᵥ (D j).v)
          (B.S.chart (D j).a).target :=
        contDiffOn_mulVec (L.smooth (D j).a) contDiffOn_const
      have h3 : ContDiffOn ℝ ∞
          (fun z => L.proj (D j).a ((B.S.chart (D j).a).symm (toPlane z)) *ᵥ (D j).v)
          (toPlane ⁻¹' (B.S.chart (D j).a).target) :=
        hE.comp contDiff_toPlane.contDiffOn fun z hz => hz
      refine ((contMDiffOn_iff_contDiffOn.2 h3).comp h2 fun q hq => ?_).congr fun q hq => ?_
      · show toPlane (toC (B.S.chart (D j).a q.val)) ∈ (B.S.chart (D j).a).target
        rw [toPlane_toC]
        exact (B.S.chart (D j).a).map_source (hVm q hq).1.1
      · show _ = L.proj (D j).a ((B.S.chart (D j).a).symm
          (toPlane (toC (B.S.chart (D j).a q.val)))) *ᵥ (D j).v
        rw [toPlane_toC, (B.S.chart (D j).a).left_inv (hVm q hq).1.1]
    refine ⟨fun q hq => (hVm q hq).1.1, ?_, hu, ?_, ?_⟩
    · intro q hq hqZ
      apply Subtype.ext
      by_contra hne
      exact Set.disjoint_left.1 (hUd hqZ hp hne) (hU q.val).1 (hVm q hq).2
    · intro q hq
      have hs := (hVm q hq).1.1
      refine ⟨?_, ?_⟩
      · show L.proj (D j).a q.val *ᵥ (L.proj (D j).a q.val *ᵥ (D j).v) = _
        rw [Matrix.mulVec_mulVec, L.idem _ _ hs]
      · have := hene j _ (hVm q hq).1.2
        rwa [show e j (B.S.chart (D j).a q.val) = L.proj (D j).a q.val *ᵥ (D j).v by
          show L.proj (D j).a (ψ j _) *ᵥ (D j).v = _
          rw [(hcore j q.val (hVm q hq).1).2.1]] at this
    -- the coordinate change from the disc to the bundle chart
    have hmaps : ∀ z ∈ Metric.ball t0 (R K p), (χ.symm z).val ∈ (D j).core ∩ U p.val :=
      fun z hz => (hRsub K p hz).2
    have hΦΩ : ∀ z ∈ Metric.ball t0 (R K p), Φ p z ∈ Ω j := fun z hz => (hmaps z hz).1.2
    have hΦ : ContDiffOn ℝ ∞ (Φ p) (Metric.ball t0 (R K p)) := by
      have h1 : ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω
          (fun z => toC (B.S.chart (D j).a (χ.symm z).val)) (Metric.ball t0 (R K p)) := by
        have h0 : ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (fun z => (χ.symm z).val)
            (Metric.ball t0 (R K p)) :=
          contMDiff_subtype_val.comp_contMDiffOn (contMDiffOn_chart_symm.mono hRt)
        exact (hB (D j).a).2.1.comp h0 fun z hz => (hmaps z hz).1.1
      have h2 : ContDiffOn ℝ ∞ (fun z => toC (B.S.chart (D j).a (χ.symm z).val))
          (Metric.ball t0 (R K p)) :=
        ((contMDiffOn_iff_contDiffOn.1 h1).restrict_scalars ℝ).of_le le_top
      refine (contDiff_toPlane.comp_contDiffOn h2).congr fun z _ => ?_
      exact (toPlane_toC _).symm
    have ht0ball : t0 ∈ Metric.ball t0 (R K p) := Metric.mem_ball_self (hR0 K p)
    have hsymm0 : χ.symm t0 = p := χ.left_inv (mem_chart_source ℂ p)
    have hΦ0 : Φ p t0 = B.S.chart (D j).a p.val := by
      show B.S.chart (D j).a (χ.symm t0).val = _
      rw [hsymm0]
    have hadd : ∀ t ∈ Metric.ball (0 : ℂ) (R K p), t0 + t ∈ Metric.ball t0 (R K p) := by
      intro t ht
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
      rwa [Metric.mem_ball, dist_zero_right] at ht
    have hf0 : F j (Φ p (t0 + 0)) = 0 := by
      rw [add_zero, hΦ0]
      exact (hcore j p.val hpj).2.2.1 hp
    refine ⟨?_, hf0, ?_, ?_, ?_⟩
    · exact (hF j).comp (hΦ.comp (contDiff_const.add contDiff_id).contDiffOn hadd)
        (fun t ht => hΦΩ _ (hadd t ht))
    · intro t ht htne h0
      have hw := hadd t ht
      set q := χ.symm (t0 + t) with hq
      have hqm := hmaps _ hw
      have hqZ : q.val ∈ Z := (hcore j q.val hqm.1).2.2.2 h0
      have hqp : q = p := by
        apply Subtype.ext
        by_contra hne
        exact Set.disjoint_left.1 (hUd hqZ hp hne) (hU q.val).1 hqm.2
      apply htne
      have h1 : χ q = t0 + t := χ.right_inv (hRt hw)
      rw [hqp] at h1
      linear_combination -h1
    · -- transversality at the centre
      have hΦd : DifferentiableAt ℝ (Φ p) t0 :=
        (hΦ.contDiffAt (Metric.isOpen_ball.mem_nhds ht0ball)).differentiableAt (mod_cast le_top)
      let κ : PlaneCoord → ℂ := fun y => chartAt ℂ p.val ((B.S.chart (D j).a).symm y)
      have hκd : DifferentiableAt ℝ κ (Φ p t0) := by
        let W : Set ℂ := {z | toPlane z ∈ (B.S.chart (D j).a).target} ∩
          (fun z => (B.S.chart (D j).a).symm (toPlane z)) ⁻¹' (chartAt ℂ p.val).source
        have hWo : IsOpen W :=
          (hB (D j).a).2.2.continuousOn.isOpen_inter_preimage
            ((B.S.isOpen_target _).preimage contDiff_toPlane.continuous)
            (chartAt ℂ p.val).open_source
        have h1 : ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω
            (fun z => chartAt ℂ p.val ((B.S.chart (D j).a).symm (toPlane z))) W :=
          contMDiffOn_chart.comp ((hB (D j).a).2.2.mono inter_subset_left) fun z hz => hz.2
        have h2 : ContDiffOn ℝ ∞
            (fun z => chartAt ℂ p.val ((B.S.chart (D j).a).symm (toPlane z))) W :=
          ((contMDiffOn_iff_contDiffOn.1 h1).restrict_scalars ℝ).of_le le_top
        have hmemW : toC (Φ p t0) ∈ W := by
          have hsrc : p.val ∈ (B.S.chart (D j).a).source := hpj.1
          constructor
          · show toPlane (toC (Φ p t0)) ∈ (B.S.chart (D j).a).target
            rw [toPlane_toC, hΦ0]
            exact (B.S.chart (D j).a).map_source hsrc
          · show (B.S.chart (D j).a).symm (toPlane (toC (Φ p t0))) ∈ (chartAt ℂ p.val).source
            rw [toPlane_toC, hΦ0, (B.S.chart (D j).a).left_inv hsrc]
            exact mem_chart_source ℂ p.val
        have h3 : DifferentiableAt ℝ
            (fun z => chartAt ℂ p.val ((B.S.chart (D j).a).symm (toPlane z))) (toC (Φ p t0)) :=
          (h2.contDiffAt (hWo.mem_nhds hmemW)).differentiableAt (mod_cast le_top)
        have h4 := h3.comp (Φ p t0) ((contDiff_toC.differentiable (mod_cast le_top)) (Φ p t0))
        refine h4.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => ?_)
        show chartAt ℂ p.val ((B.S.chart (D j).a).symm y) =
          chartAt ℂ p.val ((B.S.chart (D j).a).symm (toPlane (toC y)))
        rw [toPlane_toC]
      have hid : (fun z => κ (Φ p z)) =ᶠ[𝓝 t0] id := by
        refine Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds ht0ball) fun z hz => ?_
        show chartAt ℂ p.val ((B.S.chart (D j).a).symm
          (B.S.chart (D j).a (χ.symm z).val)) = z
        rw [(B.S.chart (D j).a).left_inv (hmaps z hz).1.1]
        show χ (χ.symm z) = z
        exact χ.right_inv (hRt hz)
      have hcompd : (fderiv ℝ κ (Φ p t0)).comp (fderiv ℝ (Φ p) t0) =
          ContinuousLinearMap.id ℝ ℂ := by
        rw [← fderiv_comp t0 hκd hΦd]
        exact (hid.fderiv_eq).trans fderiv_id
      have hΦinj : Function.Injective (fderiv ℝ (Φ p) t0) := by
        refine Function.LeftInverse.injective (g := fderiv ℝ κ (Φ p t0)) fun v => ?_
        exact congrArg (fun L : ℂ →L[ℝ] ℂ => L v) hcompd
      have hΦ0Ω : Φ p t0 ∈ Ω j := hΦΩ t0 ht0ball
      have hF0 : F j (Φ p t0) = 0 := by rwa [add_zero] at hf0
      have hshift : HasFDerivAt (fun t : ℂ => t0 + t) (ContinuousLinearMap.id ℝ ℂ) 0 :=
        (hasFDerivAt_id (0 : ℂ)).const_add t0
      have hΦd' : HasFDerivAt (Φ p) (fderiv ℝ (Φ p) t0) (t0 + 0) := by
        rw [add_zero]
        exact hΦd.hasFDerivAt
      have hFd' : HasFDerivAt (F j) (fderiv ℝ (F j) (Φ p t0)) (Φ p (t0 + 0)) := by
        rw [add_zero]
        exact hFd j _ hΦ0Ω
      have hall := HasFDerivAt.comp (0 : ℂ) hFd' (HasFDerivAt.comp (0 : ℂ) hΦd' hshift)
      have hfd : fderiv ℝ (fun t => F j (Φ p (t0 + t))) 0 =
          (fderiv ℝ (F j) (Φ p t0)).comp
            ((fderiv ℝ (Φ p) t0).comp (ContinuousLinearMap.id ℝ ℂ)) := hall.fderiv
      rw [hfd]
      have hinjf : Function.Injective ((fderiv ℝ (F j) (Φ p t0)).comp
          ((fderiv ℝ (Φ p) t0).comp (ContinuousLinearMap.id ℝ ℂ))) :=
        (hinj j _ hΦ0Ω hF0).comp hΦinj
      exact ⟨hinjf, (LinearMap.injective_iff_surjective
        (f := ((fderiv ℝ (F j) (Φ p t0)).comp
          ((fderiv ℝ (Φ p) t0).comp (ContinuousLinearMap.id ℝ ℂ))).toLinearMap)).1 hinjf⟩
    · intro q hq
      have hqm := hVm q hq
      have hy : B.S.chart (D j).a q.val ∈ Ω j := hqm.1.2
      have hψ := (hcore j q.val hqm.1).2.1
      have hf := hform j _ hy
      rw [hψ] at hf
      have hΦq : Φ p (t0 + (χ q - t0)) = B.S.chart (D j).a q.val := by
        rw [add_sub_cancel]
        show B.S.chart (D j).a (χ.symm (χ q)).val = _
        rw [χ.left_inv hq.1]
      show total D c (D j).a q.val = cSmul (B.J.J (D j).a (B.S.chart (D j).a q.val))
        (F j (Φ p (t0 + (χ q - t0)))) (L.proj (D j).a q.val *ᵥ (D j).v)
      rw [hΦq, hf]
      show cSmul _ _ (L.proj (D j).a (ψ j (B.S.chart (D j).a q.val)) *ᵥ (D j).v) = _
      rw [hψ]
  · intro K p₁ p₂ hp₁ hp₂ hne
    have hne' : p₁.val ≠ p₂.val := fun h => hne (Subtype.ext h)
    refine Set.disjoint_left.2 fun q h1 h2 => ?_
    exact Set.disjoint_left.1 (hUd hp₁ hp₂ hne') (hVsub K p₁ q h1).2 (hVsub K p₂ q h2).2

end ImplicitAtlas.Impl.Full.GW.NormalizationIndexParts.FrameExistence.LineTransverse.Basic

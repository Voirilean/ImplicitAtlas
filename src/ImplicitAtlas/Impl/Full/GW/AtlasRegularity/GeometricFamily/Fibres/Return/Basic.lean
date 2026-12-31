import ImplicitAtlas.Specs.Full.GW.AtlasFamilyFibres
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Return.CoreEstimate
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Return.NeckEstimate

/-!
# Proof of `ImplicitAtlas.Full.GW.AtlasFamilyFibres.ReturnExist`

Combines `Pointwise.returnForm`, `CoreEstimate.coreForm_return_compactSq`, and
`NeckEstimate.neckForm_return_cylSq` to construct a bounded `ℝ`-linear pullback
`back : ∀ p, S.H p →L[ℝ] S.H 0` satisfying `S.Return p h (back p h)` on a neighborhood of `0`.
-/

noncomputable section
open scoped Manifold ContDiff BigOperators
open MeasureTheory Set Topology Filter
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.AtlasFamily
open ImplicitAtlas.Full.GW.AtlasFamilyFibres
open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL ImplicitAtlas.Full.DM

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Return.Basic

/-! ### Uniqueness and nonnegativity of `TargetSq` norms -/

private lemma hasCovJet_ae_unique {ι : Type} [Fintype ι] {U : Set PlaneCoord} (hU : IsOpen U)
    {k : ℕ} {f : PlaneCoord → ι → ℝ} {J₁ J₂ : List (Fin 2) → PlaneCoord → ι → ℝ}
    (hJ₁ : HasCovJet U 0 k f J₁) (hJ₂ : HasCovJet U 0 k f J₂) :
    ∀ w : List (Fin 2), w.length ≤ k → J₁ w =ᵐ[volume.restrict U] J₂ w := by
  intro w hw
  induction w with
  | nil => exact (hJ₁ [] hw).symm.trans (hJ₂ [] hw)
  | cons d w' ih =>
    have hlen : w'.length < k := by simp at hw; omega
    have hprev := ih (le_of_lt hlen)
    have hcomp : ∀ a : ι, (fun x => J₁ (d :: w') x a) =ᵐ[volume.restrict U]
        (fun x => J₂ (d :: w') x a) := fun a => by
      have h1 := hasCovJet_step hU hJ₁ (d := d) hlen a
      have h2 := hasCovJet_step hU hJ₂ (d := d) hlen a
      have h2' := chartWeakDeriv_congr (hprev.mono fun x hx => (congrFun hx a).symm)
        EventuallyEq.rfl h2
      exact chartWeakDeriv.ae_unique hU h1 h2'
    have hall : ∀ᵐ x ∂(volume.restrict U), ∀ a : ι, J₁ (d :: w') x a = J₂ (d :: w') x a := by
      rw [ae_all_iff]; exact hcomp
    filter_upwards [hall] with x hx
    ext a; exact hx a

private lemma hasWeightedNormSq_nonneg {μ : Measure PlaneCoord} {k : ℕ} {δ cSq r : ℝ}
    {dist : PlaneCoord → ℝ} {J : PlaneCoord → ℕ → ℝ}
    (hcSq : 0 ≤ cSq) (h : HasWeightedNormSq μ k δ dist cSq J r) : 0 ≤ r := by
  rw [h.2]
  refine add_nonneg hcSq ?_
  unfold weightedIntegral
  exact integral_nonneg fun x =>
    mul_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Real.exp_pos _).le

private lemma hasWeightedNormSq_ae_eq {ι : Type} [Fintype ι] {U S : Set PlaneCoord}
    (hU : IsOpen U) {k : ℕ} {δ cSq r₁ r₂ : ℝ} {dist : PlaneCoord → ℝ}
    {f : PlaneCoord → ι → ℝ} {J₁ J₂ : List (Fin 2) → PlaneCoord → ι → ℝ}
    (hJ₁ : HasCovJet U 0 k f J₁) (hJ₂ : HasCovJet U 0 k f J₂)
    (hSU_ae : ∀ᵐ x ∂(volume.restrict S), x ∈ U)
    (h₁ : HasWeightedNormSq (volume.restrict S) k δ dist cSq (pieceJets 0 f J₁) r₁)
    (h₂ : HasWeightedNormSq (volume.restrict S) k δ dist cSq (pieceJets 0 f J₂) r₂) :
    r₁ = r₂ := by
  have hJeq : ∀ᵐ x ∂(volume.restrict U),
      ∀ (m : Fin (k + 1)) (w : Fin m.1 → Fin 2), J₁ (List.ofFn w) x = J₂ (List.ofFn w) x := by
    rw [ae_all_iff]; intro m
    rw [ae_all_iff]; intro w
    exact hasCovJet_ae_unique hU hJ₁ hJ₂ (List.ofFn w) (by simp; omega)
  have hJeq_S : ∀ᵐ x ∂(volume.restrict S),
      ∀ (m : Fin (k + 1)) (w : Fin m.1 → Fin 2), J₁ (List.ofFn w) x = J₂ (List.ofFn w) x := by
    have h1 := ae_restrict_of_ae_restrict_of_subset (inter_subset_right (s := S) (t := U)) hJeq
    have hres : volume.restrict (S ∩ U) = volume.restrict S :=
      Measure.restrict_congr_set (by
        rw [ae_eq_set]
        refine ⟨by rw [diff_eq_empty.mpr inter_subset_left]; simp, ?_⟩
        have hmeas : volume.restrict S Uᶜ = 0 := by
          rw [ae_iff] at hSU_ae; exact hSU_ae
        rw [Measure.restrict_apply hU.isClosed_compl.measurableSet] at hmeas
        have hsub : S \ (S ∩ U) ⊆ Uᶜ ∩ S :=
          fun x ⟨hxS, hxSU⟩ => ⟨fun hxU => hxSU ⟨hxS, hxU⟩, hxS⟩
        exact measure_mono_null hsub hmeas)
    simpa only [hres] using h1
  rw [h₁.2, h₂.2]
  congr 1
  unfold weightedIntegral
  refine integral_congr_ae ?_
  filter_upwards [hJeq_S] with x hx
  congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjk : j < k + 1 := Finset.mem_range.mp hj
  cases j with
  | zero => rfl
  | succ m =>
    simp only [pieceJets, covTensorNormSq]
    congr 2
    exact Finset.sum_congr rfl fun w _ => by rw [hx ⟨m + 1, hjk⟩ w]

private lemma compactSq_nonneg {ι : Type} [Fintype ι] {k : ℕ} {f : PlaneCoord → ι → ℝ} {r : ℝ}
    (h : CompactSq k f r) : 0 ≤ r := by
  obtain ⟨_, _, _, hwn⟩ := h
  exact hasWeightedNormSq_nonneg le_rfl hwn

private lemma compactSq_unique {ι : Type} [Fintype ι] {k : ℕ} {f : PlaneCoord → ι → ℝ}
    {r₁ r₂ : ℝ} (h₁ : CompactSq k f r₁) (h₂ : CompactSq k f r₂) : r₁ = r₂ := by
  obtain ⟨_, J₁, hJ₁, hwn₁⟩ := h₁
  obtain ⟨_, J₂, hJ₂, hwn₂⟩ := h₂
  have hsub : disk 1 ⊆ disk 2 := fun z hz => by
    simp only [disk, Metric.mem_ball] at hz ⊢; linarith
  exact hasWeightedNormSq_ae_eq Metric.isOpen_ball hJ₁ hJ₂
    ((ae_restrict_mem Metric.isOpen_ball.measurableSet).mono fun _ hz => hsub hz) hwn₁ hwn₂

private lemma cylSq_nonneg {ι : Type} [Fintype ι] {k : ℕ} {δ r : ℝ} {a : ℂ}
    {f : Bool → PlaneCoord → ι → ℝ}
    (h : CylSq false k δ a f 0 r) : 0 ≤ r := by
  simp only [CylSq, Bool.false_eq_true, ite_false] at h
  split_ifs at h with ha
  · obtain ⟨x, y, ⟨_, _, _, _, _, hx⟩, ⟨_, _, _, _, _, hy⟩, rfl⟩ := h
    exact add_nonneg (hasWeightedNormSq_nonneg (frameNormSq_nonneg _) hx)
      (hasWeightedNormSq_nonneg (frameNormSq_nonneg _) hy)
  · obtain ⟨_, _, _, rfl, _, _, hwn⟩ := h
    exact hasWeightedNormSq_nonneg (frameNormSq_nonneg _) hwn

private lemma cylSq_zero_unique {ι : Type} [Fintype ι] {k : ℕ} {δ r₁ r₂ : ℝ}
    {f : Bool → PlaneCoord → ι → ℝ}
    (h₁ : CylSq false k δ 0 f 0 r₁) (h₂ : CylSq false k δ 0 f 0 r₂) : r₁ = r₂ := by
  simp only [CylSq, ite_true, Bool.false_eq_true, ite_false] at h₁ h₂
  obtain ⟨x₁, y₁, ⟨_, _, _, Jx₁, hJx₁, hwnx₁⟩, ⟨_, _, _, Jy₁, hJy₁, hwny₁⟩, rfl⟩ := h₁
  obtain ⟨x₂, y₂, ⟨_, _, _, Jx₂, hJx₂, hwnx₂⟩, ⟨_, _, _, Jy₂, hJy₂, hwny₂⟩, rfl⟩ := h₂
  have hSU : ∀ᵐ z ∂(volume.restrict (CylinderRegion.positive 0).period),
      z ∈ (CylinderRegion.positive 0).strip := by
    have h0 : Continuous (fun z : PlaneCoord => z 0) :=
      (continuous_apply (0 : Fin 2)).comp (EuclideanSpace.equiv (Fin 2) ℝ).continuous
    have h1 : Continuous (fun z : PlaneCoord => z 1) :=
      (continuous_apply (1 : Fin 2)).comp (EuclideanSpace.equiv (Fin 2) ℝ).continuous
    have hPm : MeasurableSet (CylinderRegion.positive 0).period :=
      (isClosed_le continuous_const h0).measurableSet.inter
        ((isOpen_lt h0 continuous_const).measurableSet.inter
          (isClosed_le continuous_const h1).measurableSet)
    have hnull_vol : volume {z : PlaneCoord | z 1 = 0} = 0 := by
      let f : PlaneCoord →ₗ[ℝ] ℝ := (LinearMap.proj (1 : Fin 2)).comp
        (EuclideanSpace.equiv (Fin 2) ℝ).toLinearEquiv.toLinearMap
      have hset : {z : PlaneCoord | z 1 = 0} = (LinearMap.ker f : Set PlaneCoord) := by
        ext z; simp [f]
      rw [hset]
      refine Measure.addHaar_submodule volume (LinearMap.ker f) ?_
      intro htop
      have hmem : EuclideanSpace.single (1 : Fin 2) (1 : ℝ) ∈ LinearMap.ker f := by
        rw [htop]; trivial
      simp [f, EuclideanSpace.single_apply] at hmem
    have hnull : volume.restrict (CylinderRegion.positive 0).period {z : PlaneCoord | z 1 = 0} = 0 :=
      le_antisymm ((Measure.restrict_le_self _).trans_eq hnull_vol) (zero_le _)
    have hne : ∀ᵐ z ∂(volume.restrict (CylinderRegion.positive 0).period), z 1 ≠ 0 := by
      rw [ae_iff]; simpa using hnull
    filter_upwards [ae_restrict_mem hPm, hne] with z hz hzne
    exact lt_of_le_of_ne hz.2.2 (Ne.symm hzne)
  have hx := hasWeightedNormSq_ae_eq (CylinderRegion.positive 0).isOpen_strip
    hJx₁ hJx₂ hSU hwnx₁ hwnx₂
  have hy := hasWeightedNormSq_ae_eq (CylinderRegion.positive 0).isOpen_strip
    hJy₁ hJy₂ hSU hwny₁ hwny₂
  rw [hx, hy]

private lemma targetSq_zero_unique {I : Context} {g : G I} {f : g.Form 0} {r₁ r₂ : ℝ}
    (h₁ : g.TargetSq 0 f r₁) (h₂ : g.TargetSq 0 f r₂) : r₁ = r₂ := by
  obtain ⟨_, a₁, b₁, hc₁, hn₁, rfl⟩ := h₁
  obtain ⟨_, a₂, b₂, hc₂, hn₂, rfl⟩ := h₂
  have ha : ∀ i, a₁ i = a₂ i := fun i => compactSq_unique (hc₁ i) (hc₂ i)
  have hb : ∀ j, b₁ j = b₂ j := fun j => cylSq_zero_unique (hn₁ j) (hn₂ j)
  simp only [ha, hb]

/-! ### Construction of `back` and proof of `ReturnExist` -/

/-- Bounded linear pullback at a single parameter `p ∈ g.D.Ω` where `S.SpacesAt p` holds. -/
private def backAt {I : Context} (g : G I) (S : FiberSpaces g) (hg : g.Good)
    (hS0 : S.SpacesAt 0) {p : g.D.P} (hp : p ∈ g.D.Ω) (hSp : S.SpacesAt p) :
    { L : S.H p →L[ℝ] S.H 0 // ∀ h : S.H p, S.form 0 (L h) = returnForm g hg p (S.form p h) } := by
  choose C_core hC_core_nn hC_core using fun i => coreForm_return_compactSq g hg hp i
  choose C_neck hC_neck_nn hC_neck using fun j => neckForm_return_cylSq g hg hp j
  set C : ℝ := 1 + (∑ i : Fin g.c.m, C_core i) + (∑ j : Fin g.D.N, C_neck j) with hC_def
  have hC_pos : 0 < C := by
    have h1 : 0 ≤ ∑ i : Fin g.c.m, C_core i := Finset.sum_nonneg fun i _ => hC_core_nn i
    have h2 : 0 ≤ ∑ j : Fin g.D.N, C_neck j := Finset.sum_nonneg fun j _ => hC_neck_nn j
    linarith [hC_def]
  have hC_core_le : ∀ i, C_core i ≤ C := fun i => by
    have h1 : C_core i ≤ ∑ i', C_core i' := Finset.single_le_sum (fun i' _ => hC_core_nn i') (Finset.mem_univ i)
    have h2 : 0 ≤ ∑ j, C_neck j := Finset.sum_nonneg fun j _ => hC_neck_nn j
    linarith [hC_def]
  have hC_neck_le : ∀ j, C_neck j ≤ C := fun j => by
    have h1 : 0 ≤ ∑ i, C_core i := Finset.sum_nonneg fun i _ => hC_core_nn i
    have h2 : C_neck j ≤ ∑ j', C_neck j' := Finset.single_le_sum (fun j' _ => hC_neck_nn j') (Finset.mem_univ j)
    linarith [hC_def]
  have htsq : ∀ h : S.H p, ∃ r₀, g.TargetSq 0 (returnForm g hg p (S.form p h)) r₀ ∧
      r₀ ≤ C * ‖h‖ ^ 2 := by
    intro h
    have htp : g.TargetSq p (S.form p h) (‖h‖ ^ 2) := hSp.2.2.2.1 h
    have hh : IsZeroOneForm g p (S.form p h) := htp.1
    obtain ⟨_, a, b, ha, hb, hsum⟩ := htp
    choose a₀ ha₀ ha₀_le using fun i => hC_core i hh (ha i)
    choose b₀ hb₀ hb₀_le using fun j => hC_neck j hh (hb j)
    refine ⟨(∑ i, a₀ i) + (∑ j, b₀ j),
      ⟨returnForm_isZeroOne g hg hp hh, a₀, b₀, ha₀, hb₀, rfl⟩, ?_⟩
    have hsum_a : ∑ i, a₀ i ≤ C * ∑ i, a i := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ =>
        (ha₀_le i).trans (mul_le_mul_of_nonneg_right (hC_core_le i) (compactSq_nonneg (ha i)))
    have hsum_b : ∑ j, b₀ j ≤ C * ∑ j, b j := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ =>
        (hb₀_le j).trans (mul_le_mul_of_nonneg_right (hC_neck_le j) (cylSq_nonneg (hb j)))
    rw [hsum]; linarith
  have hex : ∀ h : S.H p, ∃ h₀ : S.H 0, S.form 0 h₀ = returnForm g hg p (S.form p h) := fun h => by
    obtain ⟨r₀, hr₀, _⟩ := htsq h
    exact (hS0.2.1 _).mpr ⟨r₀, hr₀⟩
  choose back_fn hback_fn using hex
  let back_lin : S.H p →ₗ[ℝ] S.H 0 :=
    { toFun := back_fn
      map_add' := fun h₁ h₂ => hS0.2.2.2.2.2 (by
        rw [hback_fn, map_add, returnForm_add, map_add, hback_fn, hback_fn])
      map_smul' := fun c h => hS0.2.2.2.2.2 (by
        rw [hback_fn, _root_.map_smul, returnForm_smul, RingHom.id_apply, _root_.map_smul, hback_fn]) }
  have hbound : ∀ h : S.H p, ‖back_lin h‖ ≤ Real.sqrt C * ‖h‖ := fun h => by
    obtain ⟨r₀, hr₀, hle⟩ := htsq h
    have hsq : g.TargetSq 0 (returnForm g hg p (S.form p h)) (‖back_lin h‖ ^ 2) := by
      rw [← hback_fn h]; exact hS0.2.2.2.1 (back_lin h)
    have heq : ‖back_lin h‖ ^ 2 = r₀ := targetSq_zero_unique hsq hr₀
    have hsq_le : ‖back_lin h‖ ^ 2 ≤ (Real.sqrt C * ‖h‖) ^ 2 := by
      rw [heq, mul_pow, Real.sq_sqrt hC_pos.le]; exact hle
    have hnn1 : 0 ≤ ‖back_lin h‖ := norm_nonneg _
    have hnn2 : 0 ≤ Real.sqrt C * ‖h‖ := mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
    nlinarith
  exact ⟨back_lin.mkContinuous (Real.sqrt C) hbound, hback_fn⟩

/-- Main theorem proving `ImplicitAtlas.Full.GW.AtlasFamilyFibres.ReturnExist`. -/
theorem proved : ReturnExist := by
  classical
  intro I g S hg hS
  have hS0 : S.SpacesAt 0 := hS.2.self_of_nhds
  have hΩ_nhds : g.D.Ω ∈ 𝓝 (0 : g.D.P) :=
    hg.1.2.2.2.2.2.2.2.2.2.2.2.2.1.mem_nhds hg.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  let back : ∀ p, S.H p →L[ℝ] S.H 0 := fun p =>
    if h : p ∈ g.D.Ω ∧ S.SpacesAt p then (backAt g S hg hS0 h.1 h.2).1 else 0
  refine ⟨back, ?_⟩
  filter_upwards [hΩ_nhds, hS.2] with p hp hSp
  intro h
  have hform : S.form 0 (back p h) = returnForm g hg p (S.form p h) := by
    simp only [back, dif_pos (And.intro hp hSp)]
    exact (backAt g S hg hS0 hp hSp).2 h
  have hh : IsZeroOneForm g p (S.form p h) := (hSp.2.2.2.1 h).1
  refine ⟨?_, ?_⟩
  · intro i z hz v u du dup hdu
    simp only [hform]
    rw [returnForm_core g hg hp (S.form p h) i z hz]
    set e₀ := patchDerivEquiv g hg i z hz
    have hv_symm : e₀.symm (du v) = v := e₀.symm_apply_apply v
    have hu_symm : e₀.symm (Complex.I * du v) = u := by
      rw [← hdu]; exact e₀.symm_apply_apply u
    simp only [coreEval]
    rw [show (patchDerivEquiv g hg i z hz).symm (du v) = v from hv_symm,
      show (patchDerivEquiv g hg i z hz).symm (Complex.I * du v) = u from hu_symm]
  · intro j b y hy v
    simp only [hform]
    rw [returnForm_cyl g hg hp hh j b y hy, cylEval_deriv g hg p (S.form p h) j b y hy v]

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Return.Basic

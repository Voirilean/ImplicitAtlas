import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Pieces.Words

noncomputable section
open scoped Manifold ContDiff ENNReal
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.GW.AtlasRegularityStages ImplicitAtlas.Full.GW.AtlasFamily
open ImplicitAtlas.Full.GW.AtlasFamilyFibresSpaces ImplicitAtlas.Full.GW.AtlasFamilyFibresPieces
open Set Topology Filter MeasureTheory AN EL DM

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Pieces
set_option maxHeartbeats 1600000
set_option maxRecDepth 3000


/-- The `j`th block contains all ordered direction words, including multiplicity. -/
abbrev Fibre (ι : Type) (k : ℕ) :=
  PiLp 2 (fun j : Fin (k+1) => PiLp 2 (fun _ : Fin j.val → Fin 2 => EuclideanSpace ℝ ι))

abbrev Hilbert (ι : Type) [Fintype ι] (k : ℕ) (μ : Measure PlaneCoord) :=
  ↥(Lp (Fibre ι k) 2 μ)

variable {ι : Type} [Fintype ι] {U : Set PlaneCoord} {k : ℕ}
    {μ : Measure PlaneCoord} {δ : ℝ} {d : PlaneCoord → ℝ}
    {f g : Raw ι} {J K : Jets ι} {v w : Hilbert ι k μ}

def bundle (k : ℕ) (δ : ℝ) (d : PlaneCoord → ℝ) (J : Jets ι)
    (x : PlaneCoord) : Fibre ι k :=
  (WithLp.equiv 2 _).symm fun j => (WithLp.equiv 2 _).symm fun a =>
    (WithLp.equiv 2 _).symm fun i => Real.exp (δ * d x) * J (List.ofFn a) x i

lemma bundleMeas (ho : IsOpen U) (hf : ContinuousOn f U) (hd : Continuous d)
    (hm : μ ≤ volume.restrict U) (hJ : HasCovJet U 0 k f J) :
    AEStronglyMeasurable (bundle k δ d J) μ := by
  letI (j : Fin (k+1)) : MeasurableSpace (PiLp 2 (fun _ : Fin j.val → Fin 2 => EuclideanSpace ℝ ι)) :=
    borel _
  letI (j : Fin (k+1)) : BorelSpace (PiLp 2 (fun _ : Fin j.val → Fin 2 => EuclideanSpace ℝ ι)) :=
    ⟨rfl⟩
  refine measurablePiLp (fun j => measurablePiLp (fun a => measurablePiLp (fun i => ?_)))
  have ha : (List.ofFn a).length ≤ k := by rw [List.length_ofFn]; exact Nat.le_of_lt_succ j.isLt
  exact ((Real.continuous_exp.comp (continuous_const.mul hd)).aestronglyMeasurable).mul
    ((wordMeas hf ho _ (hJ _ ha) i).mono_measure hm)

lemma bundleSq (x : PlaneCoord) (h0 : J [] x = f x) :
    ‖bundle k δ d J x‖ ^ 2 = weightedIntegrand k δ d (pieceJets 0 f J) x := by
  rw [PiLp.norm_sq_eq_of_L2, weightedIntegrand, ← Fin.sum_univ_eq_sum_range, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hjet : pieceJets 0 f J x j.val ^ 2 = covTensorNormSq J j.val x := by
    cases j with
    | mk n hn =>
      cases n with
      | zero => simp [pieceJets_zero_sq, covTensorNormSq, h0]
      | succ n => exact pieceJets_succ_sq 0 f J x n
  rw [hjet, PiLp.norm_sq_eq_of_L2, covTensorNormSq, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [PiLp.norm_sq_eq_of_L2, frameNormSq, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  change ‖Real.exp (δ * d x) * J (List.ofFn a) x i‖ ^ 2 = _
  rw [Real.norm_eq_abs, sq_abs, mul_pow, sq, ← Real.exp_add,
    show δ * d x + δ * d x = 2 * δ * d x by ring, mul_comm]

/-- The graph of the actual ordered weak jet, restricted to the norm domain. -/
def Rep (U : Set PlaneCoord) (δ : ℝ) (d : PlaneCoord → ℝ)
    (f : Raw ι) (v : Hilbert ι k μ) : Prop :=
  ∃ J, HasCovJet U 0 k f J ∧ (⇑v) =ᵐ[μ] bundle k δ d J

lemma Rep.unique (ho : IsOpen U) (hm : μ ≤ volume.restrict U)
    (hv : Rep U δ d f v) (hw : Rep U δ d f w) : v = w := by
  obtain ⟨J, hJ, hJ'⟩ := hv
  obtain ⟨K, hK, hK'⟩ := hw
  have hall : ∀ᵐ x ∂μ, ∀ (j : Fin (k+1)) (a : Fin j.val → Fin 2),
      J (List.ofFn a) x = K (List.ofFn a) x := by
    refine ae_all_iff.mpr (fun j => ae_all_iff.mpr (fun a => ?_))
    have ha : (List.ofFn a).length ≤ k := by rw [List.length_ofFn]; exact Nat.le_of_lt_succ j.isLt
    exact (wordUnique ho _ (hJ _ ha) (hK _ ha)).filter_mono (ae_mono hm)
  apply Lp.ext
  filter_upwards [hJ', hK', hall] with x hx hy hn
  rw [hx, hy]
  exact PiLp.ext (fun j => PiLp.ext (fun a => PiLp.ext (fun i =>
    congrArg (fun u : ι → ℝ => Real.exp (δ * d x) * u i) (hn j a))))

lemma Rep.add (ho : IsOpen U) (hv : Rep U δ d f v) (hw : Rep U δ d g w) :
    Rep U δ d (f+g) (v+w) := by
  obtain ⟨J, hJ, hJ'⟩ := hv
  obtain ⟨K, hK, hK'⟩ := hw
  refine ⟨J+K, fun a ha => wordAdd ho a (hJ _ ha) (hK _ ha), ?_⟩
  filter_upwards [Lp.coeFn_add v w, hJ', hK'] with x hx hy hz
  rw [hx, Pi.add_apply, hy, hz]
  exact PiLp.ext (fun j => PiLp.ext (fun a => PiLp.ext (fun i =>
    (mul_add (Real.exp (δ * d x)) (J (List.ofFn a) x i) (K (List.ofFn a) x i)).symm)))

lemma Rep.smul (c : ℝ) (hv : Rep U δ d f v) : Rep U δ d (c • f) (c • v) := by
  obtain ⟨J, hJ, hJ'⟩ := hv
  refine ⟨c • J, fun a ha => wordScale c a (hJ _ ha), ?_⟩
  filter_upwards [Lp.coeFn_smul c v, hJ'] with x hx hy
  rw [hx, Pi.smul_apply, hy]
  exact PiLp.ext (fun j => PiLp.ext (fun a => PiLp.ext (fun i =>
    mul_left_comm c (Real.exp (δ * d x)) (J (List.ofFn a) x i))))

lemma Rep.zero : Rep U δ d (0 : Raw ι) (0 : Hilbert ι k μ) := by
  refine ⟨0, fun a _ => wordZero U a, ?_⟩
  filter_upwards [Lp.coeFn_zero (Fibre ι k) 2 μ] with x hx
  rw [hx]
  exact PiLp.ext (fun j => PiLp.ext (fun a => PiLp.ext (fun i =>
    (mul_zero (Real.exp (δ * d x))).symm)))

lemma bundleSqAE (hm : μ ≤ volume.restrict U) (hJ : HasCovJet U 0 k f J) :
    (fun x => ‖bundle k δ d J x‖ ^ 2) =ᵐ[μ] weightedIntegrand k δ d (pieceJets 0 f J) := by
  have h0 : f =ᵐ[volume.restrict U] J [] := hJ [] (Nat.zero_le _)
  filter_upwards [h0.filter_mono (ae_mono hm)] with x hx using bundleSq x hx.symm

lemma rep_iff (ho : IsOpen U) (hf : ContinuousOn f U) (hd : Continuous d)
    (hm : μ ≤ volume.restrict U) (r : ℝ) :
    (∃ J, HasCovJet U 0 k f J ∧ HasWeightedNormSq μ k δ d 0 (pieceJets 0 f J) r) ↔
    ∃ v : Hilbert ι k μ, Rep U δ d f v ∧ r = ‖v‖ ^ 2 := by
  have integral : ∀ (J : Jets ι), HasCovJet U 0 k f J →
      ∀ v : Hilbert ι k μ, (⇑v) =ᵐ[μ] bundle k δ d J →
      weightedIntegral μ k δ d (pieceJets 0 f J) = ‖v‖ ^ 2 := by
    intro J hJ v hv
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hv, bundleSqAE (δ := δ) (d := d) hm hJ] with x hx hy
    rw [real_inner_self_eq_norm_sq, hx]
    exact hy.symm
  constructor
  · rintro ⟨J, hJ, hi, hr⟩
    have hl : Memℒp (bundle k δ d J) 2 μ := by
      rw [memℒp_two_iff_integrable_sq_norm (bundleMeas ho hf hd hm hJ)]
      exact Integrable.congr hi (bundleSqAE hm hJ).symm
    exact ⟨hl.toLp _, ⟨J, hJ, hl.coeFn_toLp⟩,
      hr.trans ((zero_add _).trans (integral J hJ _ hl.coeFn_toLp))⟩
  · rintro ⟨v, ⟨J, hJ, hv⟩, rfl⟩
    refine ⟨J, hJ, ?_, by rw [zero_add, integral J hJ v hv]⟩
    have hl : Memℒp (bundle k δ d J) 2 μ := (Lp.memℒp v).ae_eq hv
    exact ((memℒp_two_iff_integrable_sq_norm hl.1).mp hl).congr (bundleSqAE hm hJ)

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Pieces

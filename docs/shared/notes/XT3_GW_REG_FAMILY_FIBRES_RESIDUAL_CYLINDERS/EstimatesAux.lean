import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Residual.Cylinders.Hadamard
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Residual.Cylinders.NodeModel
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Residual.Cylinders.SobolevComp
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Residual.Cylinders.BaseMap
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Residual.Cylinders.FieldData
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Residual.Cylinders.PointwiseFormula

/-!
# Auxiliary Combinators for Cylinder Residual Estimates

Provides:
- Smooth equivalence `pairToFin` / `finToPair` between `I.R × I.R` and `Fin (d + d) → ℝ`,
- Pointwise derivative and boundary-periodicity helpers on `{y | valid (p.1 j) (y 1)}`,
- `combine_dirs_to_hasPieceNormSq` converting directional `GoodDecay` bounds into
  `HasPieceNormSq r 0 (k - 1) δ 0 F s` with an explicit quadratic bound `s ≤ C * L ^ 2`.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Filter MeasureTheory Metric
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.AtlasFamily
open ImplicitAtlas.Full.GW.AtlasFamilyFibres ImplicitAtlas.Full.GW.AtlasFamilyFibresPieces
open ImplicitAtlas.Full.GW.AtlasFamilyFibresResidual
open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Return
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Spaces.Target.Assemble
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Small

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Residual.Cylinders

set_option maxHeartbeats 2500000

section PairFinEquiv

/-- Concatenate a pair in `(Fin d → ℝ) × (Fin d → ℝ)` into `Fin (d + d) → ℝ`. -/
def pairToFin {d : ℕ} (q : (Fin d → ℝ) × (Fin d → ℝ)) : Fin (d + d) → ℝ :=
  fun i => if h : i.1 < d then q.1 ⟨i.1, h⟩ else q.2 ⟨i.1 - d, by omega⟩

/-- Split `Fin (d + d) → ℝ` back into `(Fin d → ℝ) × (Fin d → ℝ)`. -/
def finToPair {d : ℕ} (v : Fin (d + d) → ℝ) : (Fin d → ℝ) × (Fin d → ℝ) :=
  (fun i => v (Fin.castAdd d i), fun i => v (Fin.natAdd d i))

lemma finToPair_pairToFin {d : ℕ} (q : (Fin d → ℝ) × (Fin d → ℝ)) :
    finToPair (pairToFin q) = q := by
  apply Prod.ext <;> ext i
  · simp [finToPair, pairToFin, i.2]
  · simp [finToPair, pairToFin, Nat.not_lt.mpr (Nat.le_add_right d i.1)]

lemma pairToFin_finToPair {d : ℕ} (v : Fin (d + d) → ℝ) :
    pairToFin (finToPair v) = v := by
  ext i
  by_cases h : i.1 < d
  · simp only [pairToFin, finToPair, dif_pos h]
    congr 1
  · simp only [pairToFin, finToPair, dif_neg h]
    congr 1
    exact Fin.ext (by simp [Fin.natAdd]; omega)

lemma pairToFin_contDiff (d : ℕ) : ContDiff ℝ ∞ (pairToFin (d := d)) := by
  refine contDiff_pi.mpr fun i => ?_
  by_cases h : i.1 < d
  · have heq : (fun q : (Fin d → ℝ) × (Fin d → ℝ) => pairToFin q i) =
        fun q => q.1 ⟨i.1, h⟩ := funext fun q => by simp [pairToFin, h]
    rw [heq]
    exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) ⟨i.1, h⟩).contDiff.comp
      contDiff_fst
  · have heq : (fun q : (Fin d → ℝ) × (Fin d → ℝ) => pairToFin q i) =
        fun q => q.2 ⟨i.1 - d, by omega⟩ := funext fun q => by simp [pairToFin, h]
    rw [heq]
    exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ)
      ⟨i.1 - d, by omega⟩).contDiff.comp contDiff_snd

lemma finToPair_contDiff (d : ℕ) : ContDiff ℝ ∞ (finToPair (d := d)) := by
  refine ContDiff.prod ?_ ?_
  · exact contDiff_pi.mpr fun i =>
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (d + d) => ℝ) (Fin.castAdd d i)).contDiff
  · exact contDiff_pi.mpr fun i =>
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (d + d) => ℝ) (Fin.natAdd d i)).contDiff

end PairFinEquiv

section PointwiseHelpers

lemma fderiv_proj_apply {d : ℕ} {F : PlaneCoord → (Fin d → ℝ)} {y : PlaneCoord}
    (hF : DifferentiableAt ℝ F y) (i : Fin d) (v : PlaneCoord) :
    fderiv ℝ (fun z => F z i) y v = fderiv ℝ F y v i := by
  have hc := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) i).hasFDerivAt.comp y
    hF.hasFDerivAt).fderiv
  exact congrArg (fun L : PlaneCoord →L[ℝ] ℝ => L v) hc

lemma fderiv_periodic_of_strip {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r : CylinderRegion} {F : PlaneCoord → E}
    (hper : ∀ y ∈ r.strip, F (y + planeDir 0) = F y) :
    ∀ y ∈ r.strip, fderiv ℝ F (y + planeDir 0) = fderiv ℝ F y := by
  intro y hy
  have hev : (fun z => F (z + planeDir 0)) =ᶠ[𝓝 y] F :=
    Filter.eventuallyEq_iff_exists_mem.mpr ⟨r.strip, r.isOpen_strip.mem_nhds hy, hper⟩
  rw [← fderiv_comp_add_right (planeDir 0) (f := F) (x := y), hev.fderiv_eq]

lemma continuousOn_fderiv_of_contDiffAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set PlaneCoord} {m : ℕ} (hm : 1 ≤ m) {F : PlaneCoord → E}
    (hF : ∀ y ∈ s, ContDiffAt ℝ (m : WithTop ℕ∞) F y) :
    ContinuousOn (fun y => fderiv ℝ F y) s := by
  intro y hy
  have h1 : ContDiffAt ℝ (1 : WithTop ℕ∞) F y :=
    (hF y hy).of_le (by exact_mod_cast hm)
  exact (h1.fderiv_right (m := 0) (by norm_num)).continuousAt.continuousWithinAt

lemma eq_on_valid_of_strip {E : Type*} [TopologicalSpace E] [T2Space E]
    {a : ℂ} (ha_len : a ≠ 0 → 4 < length a)
    {f g : PlaneCoord → E}
    (hf : ContinuousOn f {y | valid a (y 1)})
    (hg : ContinuousOn g {y | valid a (y 1)})
    (hstrip : ∀ y, (0 < y 1 ∧ (a = 0 ∨ y 1 < 6 * length a)) → f y = g y) :
    ∀ y : PlaneCoord, valid a (y 1) → f y = g y := by
  intro y hy
  by_cases hopen : 0 < y 1 ∧ (a = 0 ∨ y 1 < 6 * length a)
  · exact hstrip y hopen
  · let sgn : ℝ := if y 1 = 0 then 1 else -1
    let seq : ℕ → PlaneCoord := fun n => y + (sgn / ((n : ℝ) + 2)) • planeDir 1
    have hlim : Tendsto seq atTop (𝓝 y) := by
      have h0 : Tendsto (fun n : ℕ => sgn / ((n : ℝ) + 2)) atTop (𝓝 0) := by
        have ht := (tendsto_const_div_atTop_nhds_zero_nat sgn).comp (tendsto_add_atTop_nat 2)
        have hfun : ((fun n : ℕ => sgn / (n : ℝ)) ∘ fun n : ℕ => n + 2) =
            fun n : ℕ => sgn / ((n : ℝ) + 2) := by
          funext n; simp [Nat.cast_add]
        rwa [hfun] at ht
      have h1 := (tendsto_const_nhds (x := y)).add (h0.smul (tendsto_const_nhds (x := planeDir 1)))
      rw [zero_smul, add_zero] at h1
      exact h1
    have hmem_open : ∀ n : ℕ, 0 < seq n 1 ∧ (a = 0 ∨ seq n 1 < 6 * length a) := by
      intro n
      have h1 : seq n 1 = y 1 + sgn / ((n : ℝ) + 2) := by
        simp [seq, planeDir, EuclideanSpace.single_apply]
      have hden : (0 : ℝ) < (n : ℝ) + 2 := by positivity
      have hsmall : 1 / ((n : ℝ) + 2) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ hden (by norm_num : (0 : ℝ) < 2)]; linarith
      by_cases hy0 : y 1 = 0
      · have hsgn : sgn = 1 := if_pos hy0
        rw [h1, hsgn, hy0, zero_add]
        refine ⟨div_pos one_pos hden, ?_⟩
        by_cases ha : a = 0
        · exact Or.inl ha
        · exact Or.inr (by linarith [ha_len ha])
      · have hsgn : sgn = -1 := if_neg hy0
        have hypos : 0 < y 1 := lt_of_le_of_ne hy.1 (Ne.symm hy0)
        have hne : a ≠ 0 := fun ha => hopen ⟨hypos, Or.inl ha⟩
        have hy6 : y 1 = 6 * length a := by
          rcases hy.2 with ha | hle
          · exact absurd ha hne
          · by_contra hneq; exact hopen ⟨hypos, Or.inr (lt_of_le_of_ne hle hneq)⟩
        rw [h1, hsgn, hy6]
        have hneg : (-1 : ℝ) / ((n : ℝ) + 2) = -(1 / ((n : ℝ) + 2)) := by ring
        rw [hneg]
        refine ⟨by linarith [ha_len hne], Or.inr (by linarith [div_pos one_pos hden])⟩
    have hmem_val : ∀ n : ℕ, seq n ∈ {z : PlaneCoord | valid a (z 1)} := fun n =>
      ⟨(hmem_open n).1.le, (hmem_open n).2.imp_right le_of_lt⟩
    have hlim_sub : Tendsto seq atTop (𝓝[{z : PlaneCoord | valid a (z 1)}] y) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hlim (Eventually.of_forall hmem_val)
    have h1 := (hf y hy).tendsto.comp hlim_sub
    have h2 := (hg y hy).tendsto.comp hlim_sub
    have heq : f ∘ seq = g ∘ seq := funext fun n => hstrip _ (hmem_open n)
    rw [heq] at h1
    exact tendsto_nhds_unique h1 h2

lemma neckForm_sub {I : Context} (g : G I) (p : g.D.P) (f₁ f₂ : g.Form p)
    (j : Fin g.D.N) (b : Bool) (y : PlaneCoord) :
    g.neckForm p (f₁ - f₂) j b y = g.neckForm p f₁ j b y - g.neckForm p f₂ j b y := by
  ext ⟨d, r⟩
  simp [G.neckForm, G.anchored, map_sub]

lemma hasPieceNormSq_congr_strip {ι : Type*} [Fintype ι] {r : CylinderRegion} {k : ℕ} {δ s : ℝ}
    {F G : PlaneCoord → ι → ℝ} (heq : EqOn F G r.strip)
    (hF : HasPieceNormSq r 0 k δ 0 F s) :
    HasPieceNormSq r 0 k δ 0 G s := by
  obtain ⟨J, hJ, hfin, hval⟩ := hF
  have hae_strip : F =ᵐ[volume.restrict r.strip] G :=
    (ae_restrict_mem r.isOpen_strip.measurableSet).mono fun _ hy => heq hy
  have hcov : ∀ w : List (Fin 2), w.length ≤ k → chartWeakCovWord r.strip 0 w G (J w) := by
    intro w
    induction w with
    | nil => intro hw; exact hae_strip.symm.trans (hJ [] hw)
    | cons d w' ih =>
      intro hw
      obtain ⟨h, hh, hderiv⟩ := hJ (d :: w') hw
      have hh_ae : h =ᵐ[volume.restrict r.strip] J w' :=
        chartWeakCovWord_zero_unique r.isOpen_strip w' hh (hJ w' (Nat.le_of_succ_le hw))
      refine ⟨J w', ih (Nat.le_of_succ_le hw), ?_⟩
      rw [chartWeakCovDeriv_zero_iff] at hderiv ⊢
      intro i
      exact chartWeakDeriv_congr (hh_ae.mono fun y hy => congrFun hy i) EventuallyEq.rfl (hderiv i)
  have hae_jets : (fun y => weightedIntegrand k δ r.distance (pieceJets 0 F J) y) =ᵐ[volume.restrict r.period]
      (fun y => weightedIntegrand k δ r.distance (pieceJets 0 G J) y) := by
    filter_upwards [period_ae_mem_strip r] with y hy
    have hpj : ∀ n : ℕ, pieceJets 0 F J y n = pieceJets 0 G J y n := fun n => by
      cases n <;> simp [pieceJets, heq hy]
    simp only [weightedIntegrand, hpj]
  refine ⟨J, hcov, hfin.congr hae_jets, ?_⟩
  rw [hval]
  congr 1
  exact integral_congr_ae hae_jets

end PointwiseHelpers

section VecCombine

/-- Convert directional `GoodDecay` estimates `(D 0, D 1)` into a `HasPieceNormSq` estimate for
the `Vec I`-valued antilinear combination `evalNeckExpr` / `linNeckExpr` / remainder, with an
explicit constant independent of `D`, `M`, and `L`. -/
lemma combine_dirs_to_hasPieceNormSq {I : Context} (g : G I) (j : Fin g.D.N)
    {r : CylinderRegion} {k : ℕ} (hk : 6 ≤ k) {δ : ℝ} :
    ∃ C_vec : ℝ, 0 ≤ C_vec ∧
      ∀ (D : Fin 2 → Component I → PlaneCoord → ℝ) (M L : ℝ),
        0 ≤ M → 0 ≤ L →
        (∀ d r_c, GoodDecay r k δ (k - 1) (D d r_c) M L) →
        let F : PlaneCoord → Vec I := fun y l =>
          match l.1 with
          | ⟨0, _⟩ =>
              (1 / 2 : ℝ) * (D 0 l.2 y -
                (2 * Real.pi) * ∑ c : Component I, J0Mat g j l.2 c * D 1 c y)
          | ⟨1, _⟩ =>
              (1 / 2 : ℝ) * (D 1 l.2 y +
                (2 * Real.pi)⁻¹ * ∑ c : Component I, J0Mat g j l.2 c * D 0 c y)
        ∃ s : ℝ, HasPieceNormSq r 0 (k - 1) δ 0 F s ∧ s ≤ C_vec * L ^ 2 := by
  let P_max : ℝ := max (2 * Real.pi) (2 * Real.pi)⁻¹
  have hP_nn : 0 ≤ P_max := le_trans (by positivity) (le_max_left _ _)
  let J_tot : ℝ := ∑ r' : Component I, ∑ c : Component I, |J0Mat g j r' c|
  have hJ_nn : 0 ≤ J_tot :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  let S2 : ℝ := (Real.sqrt 2) ^ Fintype.card (Component I)
  have hS2_ge1 : (1 : ℝ) ≤ S2 := one_le_pow₀ (by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num))
  let C_comb : ℝ := (1 / 2 : ℝ) * Real.sqrt 2 * (1 + P_max * S2 * J_tot)
  have hC_comb_nn : 0 ≤ C_comb := by positivity
  let C_vec : ℝ := (k : ℝ) * (2 : ℝ) ^ (k - 1) * (Fintype.card (Fin 2 × Component I) : ℝ) * C_comb ^ 2
  refine ⟨C_vec, by positivity, fun D M L hM hL hD => ?_⟩
  dsimp only
  let F : PlaneCoord → Vec I := fun y l =>
    match l.1 with
    | ⟨0, _⟩ =>
        (1 / 2 : ℝ) * (D 0 l.2 y -
          (2 * Real.pi) * ∑ c : Component I, J0Mat g j l.2 c * D 1 c y)
    | ⟨1, _⟩ =>
        (1 / 2 : ℝ) * (D 1 l.2 y +
          (2 * Real.pi)⁻¹ * ∑ c : Component I, J0Mat g j l.2 c * D 0 c y)
  have hsq2_ge1 : (1 : ℝ) ≤ Real.sqrt 2 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
  have hF_dec : ∀ l : Fin 2 × Component I,
      GoodDecay r k δ (k - 1) (fun y => F y l) (C_comb * M) (C_comb * L) := by
    rintro ⟨d, r_c⟩
    have hrow_le : (∑ c : Component I, |J0Mat g j r_c c|) ≤ J_tot :=
      Finset.single_le_sum
        (f := fun r' : Component I => ∑ c : Component I, |J0Mat g j r' c|)
        (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ r_c)
    have hrow_nn : 0 ≤ ∑ c : Component I, |J0Mat g j r_c c| :=
      Finset.sum_nonneg fun _ _ => abs_nonneg _
    fin_cases d
    · obtain ⟨M1, L1, rfl, rfl, hsum⟩ := GoodDecay.finset_sum
        (f := fun c y => J0Mat g j r_c c * D 1 c y)
        (M := fun c => |J0Mat g j r_c c| * M) (L := fun c => |J0Mat g j r_c c| * L)
        fun c => (hD 1 c).const_mul (J0Mat g j r_c c)
      have hhalf := ((hD 0 r_c).add (hsum.const_mul (-(2 * Real.pi)))).const_mul (1 / 2 : ℝ)
      have h1 : (2 * Real.pi) * (∑ c : Component I, |J0Mat g j r_c c|) ≤ P_max * J_tot :=
        mul_le_mul (le_max_left _ _) hrow_le hrow_nn hP_nn
      have h1' : (2 * Real.pi) * (∑ c : Component I, |J0Mat g j r_c c|) ≤ P_max * S2 * J_tot :=
        h1.trans (by
          have : P_max * J_tot ≤ P_max * J_tot * S2 :=
            le_mul_of_one_le_right (mul_nonneg hP_nn hJ_nn) hS2_ge1
          linarith)
      have hM_le : |(1 / 2 : ℝ)| *
          (M + |-(2 * Real.pi)| * ∑ c : Component I, |J0Mat g j r_c c| * M) ≤ C_comb * M := by
        rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_neg,
          abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi), ← Finset.sum_mul]
        have hc_le : 1 + (2 * Real.pi) * ∑ c : Component I, |J0Mat g j r_c c| ≤
            Real.sqrt 2 * (1 + P_max * S2 * J_tot) := by
          have hnn : 0 ≤ 1 + P_max * S2 * J_tot := by positivity
          have : 1 + P_max * S2 * J_tot ≤ Real.sqrt 2 * (1 + P_max * S2 * J_tot) :=
            le_mul_of_one_le_left hnn hsq2_ge1
          linarith
        calc (1 / 2 : ℝ) * (M + 2 * Real.pi * ((∑ c : Component I, |J0Mat g j r_c c|) * M))
            = (1 / 2 : ℝ) * (1 + 2 * Real.pi * ∑ c : Component I, |J0Mat g j r_c c|) * M := by ring
          _ ≤ (1 / 2 : ℝ) * (Real.sqrt 2 * (1 + P_max * S2 * J_tot)) * M :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc_le (by norm_num)) hM
          _ = C_comb * M := by dsimp only [C_comb]; ring
      have hL_le : |(1 / 2 : ℝ)| *
          (Real.sqrt 2 * (L + |-(2 * Real.pi)| *
            (S2 * ∑ c : Component I, |J0Mat g j r_c c| * L))) ≤ C_comb * L := by
        rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_neg,
          abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi), ← Finset.sum_mul]
        have hc_le : 1 + 2 * Real.pi * (S2 * ∑ c : Component I, |J0Mat g j r_c c|) ≤
            1 + P_max * S2 * J_tot := by
          have hS2_nn : 0 ≤ S2 := le_trans zero_le_one hS2_ge1
          have := mul_le_mul_of_nonneg_left h1 hS2_nn
          linarith
        calc (1 / 2 : ℝ) * (Real.sqrt 2 * (L + 2 * Real.pi * (S2 * ((∑ c : Component I, |J0Mat g j r_c c|) * L))))
            = (1 / 2 : ℝ) * Real.sqrt 2 * (1 + 2 * Real.pi * (S2 * ∑ c : Component I, |J0Mat g j r_c c|)) * L := by ring
          _ ≤ (1 / 2 : ℝ) * Real.sqrt 2 * (1 + P_max * S2 * J_tot) * L :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc_le (by positivity)) hL
          _ = C_comb * L := by dsimp only [C_comb]
      exact (hhalf.mono_bound hM_le hL_le).congr fun y _ => by
        change (1 / 2 : ℝ) * (D 0 r_c y + -(2 * Real.pi) * ∑ c, J0Mat g j r_c c * D 1 c y) =
          (1 / 2 : ℝ) * (D 0 r_c y - (2 * Real.pi) * ∑ c, J0Mat g j r_c c * D 1 c y)
        ring
    · obtain ⟨M1, L1, rfl, rfl, hsum⟩ := GoodDecay.finset_sum
        (f := fun c y => J0Mat g j r_c c * D 0 c y)
        (M := fun c => |J0Mat g j r_c c| * M) (L := fun c => |J0Mat g j r_c c| * L)
        fun c => (hD 0 c).const_mul (J0Mat g j r_c c)
      have hhalf := ((hD 1 r_c).add (hsum.const_mul (2 * Real.pi)⁻¹)).const_mul (1 / 2 : ℝ)
      have h1 : (2 * Real.pi)⁻¹ * (∑ c : Component I, |J0Mat g j r_c c|) ≤ P_max * J_tot :=
        mul_le_mul (le_max_right _ _) hrow_le hrow_nn hP_nn
      have h1' : (2 * Real.pi)⁻¹ * (∑ c : Component I, |J0Mat g j r_c c|) ≤ P_max * S2 * J_tot :=
        h1.trans (by
          have : P_max * J_tot ≤ P_max * J_tot * S2 :=
            le_mul_of_one_le_right (mul_nonneg hP_nn hJ_nn) hS2_ge1
          linarith)
      have hM_le : |(1 / 2 : ℝ)| *
          (M + |(2 * Real.pi)⁻¹| * ∑ c : Component I, |J0Mat g j r_c c| * M) ≤ C_comb * M := by
        rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
          abs_of_pos (by positivity : (0 : ℝ) < (2 * Real.pi)⁻¹), ← Finset.sum_mul]
        have hc_le : 1 + (2 * Real.pi)⁻¹ * ∑ c : Component I, |J0Mat g j r_c c| ≤
            Real.sqrt 2 * (1 + P_max * S2 * J_tot) := by
          have hnn : 0 ≤ 1 + P_max * S2 * J_tot := by positivity
          have : 1 + P_max * S2 * J_tot ≤ Real.sqrt 2 * (1 + P_max * S2 * J_tot) :=
            le_mul_of_one_le_left hnn hsq2_ge1
          linarith
        calc (1 / 2 : ℝ) * (M + (2 * Real.pi)⁻¹ * ((∑ c : Component I, |J0Mat g j r_c c|) * M))
            = (1 / 2 : ℝ) * (1 + (2 * Real.pi)⁻¹ * ∑ c : Component I, |J0Mat g j r_c c|) * M := by ring
          _ ≤ (1 / 2 : ℝ) * (Real.sqrt 2 * (1 + P_max * S2 * J_tot)) * M :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc_le (by norm_num)) hM
          _ = C_comb * M := by dsimp only [C_comb]; ring
      have hL_le : |(1 / 2 : ℝ)| *
          (Real.sqrt 2 * (L + |(2 * Real.pi)⁻¹| *
            (S2 * ∑ c : Component I, |J0Mat g j r_c c| * L))) ≤ C_comb * L := by
        rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
          abs_of_pos (by positivity : (0 : ℝ) < (2 * Real.pi)⁻¹), ← Finset.sum_mul]
        have hc_le : 1 + (2 * Real.pi)⁻¹ * (S2 * ∑ c : Component I, |J0Mat g j r_c c|) ≤
            1 + P_max * S2 * J_tot := by
          have hS2_nn : 0 ≤ S2 := le_trans zero_le_one hS2_ge1
          have := mul_le_mul_of_nonneg_left h1 hS2_nn
          linarith
        calc (1 / 2 : ℝ) * (Real.sqrt 2 * (L + (2 * Real.pi)⁻¹ * (S2 * ((∑ c : Component I, |J0Mat g j r_c c|) * L))))
            = (1 / 2 : ℝ) * Real.sqrt 2 * (1 + (2 * Real.pi)⁻¹ * (S2 * ∑ c : Component I, |J0Mat g j r_c c|)) * L := by ring
          _ ≤ (1 / 2 : ℝ) * Real.sqrt 2 * (1 + P_max * S2 * J_tot) * L :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc_le (by positivity)) hL
          _ = C_comb * L := by dsimp only [C_comb]
      exact (hhalf.mono_bound hM_le hL_le).congr fun y _ => rfl
  obtain ⟨s, hs, hs_le⟩ := goodDecay_to_hasPieceNormSq hk hF_dec
  refine ⟨s, hs, ?_⟩
  calc s ≤ (k : ℝ) * (2 : ℝ) ^ (k - 1) * ∑ _l : Fin 2 × Component I, (C_comb * L) ^ 2 := hs_le
    _ = C_vec * L ^ 2 := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, C_vec]; ring

end VecCombine

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Residual.Cylinders

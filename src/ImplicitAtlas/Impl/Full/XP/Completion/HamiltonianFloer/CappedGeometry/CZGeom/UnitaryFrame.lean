import ImplicitAtlas.Specs.Full.HF.CappedGeometrySplit
import ImplicitAtlas.Impl.Full.GW.FirstChernPairing.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.CappedGeometry.CZGeom.Symplectomorphism

/-!
# Compatible almost complex structures and `J`-unitary frames over capping disks

Pardon, arXiv:1309.2370v6, Definitions 10.1.3 & 10.2.3(ii) (pp. 101–103).
Given `ContinuationAll`, we extract a smooth `ω`-compatible almost complex structure `J : GW.TameJ M`.
Using radial fiber transport from `GW.FirstChernPairing.Basic` followed by complex Gram–Schmidt
with respect to the `J`-Hermitian metric `H_x(u, v) = ω_x(u, J v) + i ω_x(u, v)`, we construct
continuous `J`-unitary (hence symplectic) frames along any capping disk `u : C(CappingDisk, X)`.
-/

noncomputable section

open scoped Classical Manifold Topology ContDiff
open Set Filter

namespace ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.CappedGeometry.CZGeom

open ImplicitAtlas.Full ImplicitAtlas.Full.HF ImplicitAtlas.Full.HF.HamiltonianFloerSplit
open ImplicitAtlas.Full.GW
open ImplicitAtlas.Impl.Full.GW.FirstChernPairing.Basic

section UnitaryFrame

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X]

/-- Extract a smooth `ω`-compatible almost complex structure from `ContinuationAll`. -/
theorem exists_compatible_tameJ (hCont : ContinuationAll) (M : GW.ClosedSymplectic E X) :
    ∃ J : GW.TameJ M, M.symp.IsCompatibleWith J.ac := by
  obtain ⟨S, ⟨hcell, _⟩, ⟨⟨c₀⟩, _⟩⟩ := (hCont E X M).2.2.1.2.1
  let jc : JCell M 0 := cast (hcell 0) c₀
  exact ⟨jc.val (vertexPt (0 : Fin 1)), jc.property.2.2 (0 : Fin 1)⟩

omit [FiniteDimensional ℝ E] in
/-- On the domain of the tangent trivialization at `c`, `chartTo c q` agrees with
`mfderiv (extChartAt 𝓘(ℝ, E) c) q`. -/
private theorem chartTo_eq_mfderiv_extChartAt [IsManifold 𝓘(ℝ, E) ∞ X] (c q : X)
    (hq : q ∈ Dom E c) (v : E) :
    chartTo c q v = mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) c) q v := by
  have hqs : q ∈ (extChartAt 𝓘(ℝ, E) c).source := by
    simpa [Dom, extChartAt_source] using hq
  have h1 : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) c) q =
      tangentCoordChange 𝓘(ℝ, E) q c q := by
    refine HasMFDerivAt.mfderiv ⟨continuousAt_extChartAt' hqs, ?_⟩
    have h := hasFDerivWithinAt_tangentCoordChange (I := 𝓘(ℝ, E)) (x := q) (y := c) (z := q)
      ⟨mem_extChartAt_source q, hqs⟩
    simpa only [Function.comp_def, extChartAt_model_space_eq_id, PartialEquiv.refl_coe, id_eq] using h
  rw [h1]
  unfold chartTo
  change (trivializationAt E (TangentSpace 𝓘(ℝ, E) : X → Type _) c).linearMapAt ℝ q v = _
  rw [(trivializationAt E (TangentSpace 𝓘(ℝ, E) : X → Type _) c).coe_linearMapAt_of_mem hq]
  rfl

omit [FiniteDimensional ℝ E] in
private theorem continuousAt_bilin_eval {P : Type} [TopologicalSpace P]
    {α : P → E →L[ℝ] E →L[ℝ] ℝ} {u v : P → E} {p₀ : P}
    (hα : ContinuousAt α p₀) (hu : ContinuousAt u p₀) (hv : ContinuousAt v p₀) :
    ContinuousAt (fun p => α p (u p) (v p)) p₀ := by
  have h1 : ContinuousAt (fun p => α p (u p)) p₀ :=
    (isBoundedBilinearMap_apply (𝕜 := ℝ) (E := E) (F := E →L[ℝ] ℝ)).continuous.continuousAt.comp
      (hα.prod hu)
  exact (isBoundedBilinearMap_apply (𝕜 := ℝ) (E := E) (F := ℝ)).continuous.continuousAt.comp
    (h1.prod hv)

/-- Continuity of `M.symp.omega` evaluated on two continuous vector fields along a map. -/
theorem omega_continuousAt (M : GW.ClosedSymplectic E X) {P : Type} [TopologicalSpace P]
    {g : P → X} {u v : P → E} {p₀ : P}
    (hu : letI := M.symp.manifold; VAt g u p₀)
    (hv : letI := M.symp.manifold; VAt g v p₀) :
    ContinuousAt (fun p => M.symp.omega (g p) (u p) (v p)) p₀ := by
  letI := M.symp.manifold
  set c := g p₀
  have hgc : ContinuousAt g p₀ := hu.continuousAt
  have hdom : g p₀ ∈ Dom E c := mem_dom c
  have huc : ContinuousAt (fun p => chartTo c (g p) (u p)) p₀ := hu.chart hdom
  have hvc : ContinuousAt (fun p => chartTo c (g p) (v p)) p₀ := hv.chart hdom
  have hcg : ContinuousAt (fun p => extChartAt 𝓘(ℝ, E) c (g p)) p₀ :=
    (continuousAt_extChartAt c).comp hgc
  have ha0 : ContinuousAt (chartOmegaCLM M c) (extChartAt 𝓘(ℝ, E) c (g p₀)) :=
    (contDiffOn_chartOmegaCLM M c).continuousOn.continuousAt
      ((isOpen_extChartAt_target c).mem_nhds (mem_extChartAt_target c))
  have ha : ContinuousAt (fun p => chartOmegaCLM M c (extChartAt 𝓘(ℝ, E) c (g p))) p₀ :=
    ContinuousAt.comp (f := fun p => extChartAt 𝓘(ℝ, E) c (g p)) ha0 hcg
  have hrhs : ContinuousAt
      (fun p => chartOmegaCLM M c (extChartAt 𝓘(ℝ, E) c (g p))
        (chartTo c (g p) (u p)) (chartTo c (g p) (v p))) p₀ :=
    continuousAt_bilin_eval ha huc hvc
  refine hrhs.congr ?_
  filter_upwards [hgc.eventually ((dom_open c).mem_nhds hdom)] with p hp
  have hps : g p ∈ (extChartAt 𝓘(ℝ, E) c).source := by
    simpa [Dom, extChartAt_source] using hp
  rw [omega_eq_chartOmegaCLM M c (g p) hps, ← chartTo_eq_mfderiv_extChartAt c (g p) hp,
    ← chartTo_eq_mfderiv_extChartAt c (g p) hp]

/-- Hermitian inner product `H_x(u, v) = ω_x(u, J v) + i ω_x(u, v)` associated to an
`ω`-compatible almost complex structure `J`. -/
def hermForm (M : GW.ClosedSymplectic E X) (J : GW.TameJ M) (x : X) (u v : E) : ℂ :=
  ⟨M.symp.omega x u (jm J x v), M.symp.omega x u v⟩

omit [FiniteDimensional ℝ E] in
theorem hermForm_re (M : GW.ClosedSymplectic E X) (J : GW.TameJ M) (x : X) (u v : E) :
    (hermForm M J x u v).re = M.symp.omega x u (jm J x v) := rfl

omit [FiniteDimensional ℝ E] in
theorem hermForm_im (M : GW.ClosedSymplectic E X) (J : GW.TameJ M) (x : X) (u v : E) :
    (hermForm M J x u v).im = M.symp.omega x u v := rfl

omit [FiniteDimensional ℝ E] in
theorem hermForm_zero_left (M : GW.ClosedSymplectic E X) (J : GW.TameJ M) (x : X) (v : E) :
    hermForm M J x 0 v = 0 := by
  apply Complex.ext <;> simp [hermForm]

omit [FiniteDimensional ℝ E] in
theorem hermForm_zero_right (M : GW.ClosedSymplectic E X) (J : GW.TameJ M) (x : X) (u : E) :
    hermForm M J x u 0 = 0 := by
  apply Complex.ext <;> simp [hermForm]

omit [FiniteDimensional ℝ E] in
theorem hermForm_add_left (M : GW.ClosedSymplectic E X) (J : GW.TameJ M) (x : X) (u₁ u₂ v : E) :
    hermForm M J x (u₁ + u₂) v = hermForm M J x u₁ v + hermForm M J x u₂ v := by
  apply Complex.ext <;> simp [hermForm, map_add]

omit [FiniteDimensional ℝ E] in
theorem hermForm_add_right (M : GW.ClosedSymplectic E X) (J : GW.TameJ M) (x : X) (u v₁ v₂ : E) :
    hermForm M J x u (v₁ + v₂) = hermForm M J x u v₁ + hermForm M J x u v₂ := by
  apply Complex.ext <;> simp [hermForm, map_add]

omit [FiniteDimensional ℝ E] in
theorem hermForm_sub_right (M : GW.ClosedSymplectic E X) (J : GW.TameJ M) (x : X) (u v₁ v₂ : E) :
    hermForm M J x u (v₁ - v₂) = hermForm M J x u v₁ - hermForm M J x u v₂ := by
  apply Complex.ext <;> simp [hermForm, map_sub]

omit [FiniteDimensional ℝ E] in
theorem hermForm_smul_right (M : GW.ClosedSymplectic E X) (J : GW.TameJ M) (x : X)
    (c : ℂ) (u v : E) :
    hermForm M J x u (c.re • v + c.im • jm J x v) = c * hermForm M J x u v := by
  apply Complex.ext
  · simp only [hermForm, jm, Complex.mul_re, map_add, map_smul, smul_eq_mul]
    have hsq : jm J x (jm J x v) = -v := J.ac.sq x v
    change c.re * M.symp.omega x u (jm J x v) + c.im * M.symp.omega x u (jm J x (jm J x v)) =
      c.re * M.symp.omega x u (jm J x v) - c.im * M.symp.omega x u v
    rw [hsq, map_neg]
    ring
  · simp only [hermForm, jm, Complex.mul_im, map_add, map_smul, smul_eq_mul]

omit [FiniteDimensional ℝ E] in
theorem hermForm_conj_symm (M : GW.ClosedSymplectic E X) {J : GW.TameJ M}
    (hcompat : M.symp.IsCompatibleWith J.ac) (x : X) (u v : E) :
    hermForm M J x v u = star (hermForm M J x u v) := by
  apply Complex.ext
  · simp only [hermForm, Complex.star_def, Complex.conj_re]
    have h1 := hcompat.2 x v (J.ac.endo x u)
    rw [J.ac.sq] at h1
    have h2 : M.symp.omega x (J.ac.endo x v) (-u) = M.symp.omega x u (J.ac.endo x v) := by
      rw [map_neg, M.symp.skew x (J.ac.endo x v) u, neg_neg]
    exact h1.symm.trans h2
  · simp only [hermForm, Complex.star_def, Complex.conj_im]
    exact M.symp.skew x v u

omit [FiniteDimensional ℝ E] in
theorem hermForm_smul_left (M : GW.ClosedSymplectic E X) {J : GW.TameJ M}
    (hcompat : M.symp.IsCompatibleWith J.ac) (x : X) (c : ℂ) (u v : E) :
    hermForm M J x (c.re • u + c.im • jm J x u) v = star c * hermForm M J x u v := by
  rw [hermForm_conj_symm M hcompat, hermForm_smul_right, star_mul',
    ← hermForm_conj_symm M hcompat, mul_comm]

omit [FiniteDimensional ℝ E] in
theorem hermForm_self_re_pos (M : GW.ClosedSymplectic E X) (J : GW.TameJ M) (x : X) {v : E}
    (hv : v ≠ 0) : 0 < (hermForm M J x v v).re :=
  J.tame x v hv

omit [FiniteDimensional ℝ E] in
theorem hermForm_self_im (M : GW.ClosedSymplectic E X) (J : GW.TameJ M) (x : X) (v : E) :
    (hermForm M J x v v).im = 0 := by
  have h := M.symp.skew x v v
  change M.symp.omega x v v = 0
  linarith

theorem hermForm_continuousAt (M : GW.ClosedSymplectic E X) (J : GW.TameJ M)
    {P : Type} [TopologicalSpace P] {g : P → X} {u v : P → E} {p₀ : P}
    (hu : letI := M.symp.manifold; VAt g u p₀)
    (hv : letI := M.symp.manifold; VAt g v p₀) :
    ContinuousAt (fun p => hermForm M J (g p) (u p) (v p)) p₀ := by
  letI := M.symp.manifold
  have hre : ContinuousAt (fun p => M.symp.omega (g p) (u p) (jm J (g p) (v p))) p₀ :=
    omega_continuousAt M hu (VAt.J_apply J hv)
  have him : ContinuousAt (fun p => M.symp.omega (g p) (u p) (v p)) p₀ :=
    omega_continuousAt M hu hv
  have hpair := hre.prod him
  exact (Complex.equivRealProdCLM.symm.continuous.continuousAt).comp hpair

omit [FiniteDimensional ℝ E] in
/-- Complex scalar multiplication by `c : ℂ` on a `VAt`-continuous vector field is `VAt`-continuous. -/
theorem vat_csmul (M : GW.ClosedSymplectic E X) (J : GW.TameJ M)
    {P : Type} [TopologicalSpace P] {g : P → X} {c : P → ℂ} {v : P → E} {p₀ : P}
    (hc : ContinuousAt c p₀) (hv : letI := M.symp.manifold; VAt g v p₀) :
    letI := M.symp.manifold
    VAt g (fun p => (c p).re • v p + (c p).im • jm J (g p) (v p)) p₀ := by
  letI := M.symp.manifold
  exact (VAt.smul (Complex.continuous_re.continuousAt.comp hc) hv).add
    (VAt.smul (Complex.continuous_im.continuousAt.comp hc) (VAt.J_apply J hv))

/-- Radial contraction point `(min i K / K) • z` inside `CappingDisk`. -/
private def ptDisk (K i : ℕ) (z : CappingDisk) : CappingDisk :=
  ⟨Complex.ofReal (((min i K : ℕ) : ℝ) / (K : ℝ)) * z.val, by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hle : ((min i K : ℕ) : ℝ) / (K : ℝ) ≤ 1 := by
      by_cases hK : K = 0
      · simp [hK]
      · rw [div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hK))]
        exact Nat.cast_le.mpr (Nat.min_le_right i K)
    calc (((min i K : ℕ) : ℝ) / (K : ℝ)) * ‖z.val‖
        ≤ 1 * 1 := mul_le_mul hle z.property (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1⟩

private theorem continuous_ptDisk (K i : ℕ) : Continuous (ptDisk K i) :=
  Continuous.subtype_mk (continuous_const.mul continuous_subtype_val) _

private theorem ptDisk_zero (K : ℕ) (z : CappingDisk) :
    ptDisk K 0 z = ⟨0, by simp⟩ := by
  apply Subtype.ext
  simp [ptDisk]

private theorem ptDisk_last {K : ℕ} (hK : 0 < K) (z : CappingDisk) :
    ptDisk K K z = z := by
  apply Subtype.ext
  have hKne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
  simp [ptDisk, div_self hKne]

private theorem dist_ptDisk {K : ℕ} (hK : 0 < K) (i : ℕ) (z : CappingDisk) :
    dist (ptDisk K i z) (ptDisk K (i + 1) z) ≤ 1 / (K : ℝ) := by
  change ‖Complex.ofReal (((min i K : ℕ) : ℝ) / (K : ℝ)) * z.val -
    Complex.ofReal (((min (i + 1) K : ℕ) : ℝ) / (K : ℝ)) * z.val‖ ≤ 1 / (K : ℝ)
  rw [← sub_mul, norm_mul]
  have hdiff : ‖Complex.ofReal (((min i K : ℕ) : ℝ) / (K : ℝ)) -
      Complex.ofReal (((min (i + 1) K : ℕ) : ℝ) / (K : ℝ))‖ ≤ 1 / (K : ℝ) := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, ← sub_div, abs_div,
      abs_of_pos (a := (K : ℝ)) (Nat.cast_pos.mpr hK)]
    have hle : |((min i K : ℕ) : ℝ) - ((min (i + 1) K : ℕ) : ℝ)| ≤ 1 := by
      have h1 : ((min i K : ℕ) : ℝ) ≤ ((min (i + 1) K : ℕ) : ℝ) := by
        exact_mod_cast (min_le_min (Nat.le_succ i) le_rfl : min i K ≤ min (i + 1) K)
      have h2 : ((min (i + 1) K : ℕ) : ℝ) ≤ ((min i K : ℕ) : ℝ) + 1 := by
        exact_mod_cast (by omega : min (i + 1) K ≤ min i K + 1)
      rw [abs_le]
      constructor <;> linarith
    exact div_le_div_of_nonneg_right hle (Nat.cast_nonneg K)
  calc ‖Complex.ofReal (((min i K : ℕ) : ℝ) / (K : ℝ)) -
          Complex.ofReal (((min (i + 1) K : ℕ) : ℝ) / (K : ℝ))‖ * ‖z.val‖
      ≤ (1 / (K : ℝ)) * 1 := mul_le_mul hdiff z.property (norm_nonneg _) (by positivity)
    _ = 1 / (K : ℝ) := mul_one _

/-- Existence of a continuous `J`-complex frame along any continuous map `u : C(CappingDisk, X)`. -/
theorem exists_complex_frame_disk (M : GW.ClosedSymplectic E X) (J : GW.TameJ M)
    (u : C(CappingDisk, X)) :
    letI := M.symp.manifold
    ∃ W : ∀ z : CappingDisk, J.Frame (Module.finrank ℝ E / 2) (u z),
      ∀ a z₀, VAt u (fun z => fev J (W z) a) z₀ := by
  letI := M.symp.manifold
  letI := M.compact
  letI := M.hausdorff
  haveI : CompactSpace CappingDisk := by
    change CompactSpace {z : ℂ // ‖z‖ ≤ 1}
    have hclosed : {z : ℂ | ‖z‖ ≤ 1} = Metric.closedBall (0 : ℂ) 1 := by
      ext z; simp [Metric.mem_closedBall, dist_zero_right]
    exact isCompact_iff_compactSpace.mp (by
      change IsCompact {z : ℂ | ‖z‖ ≤ 1}
      rw [hclosed]
      exact isCompact_closedBall (0 : ℂ) 1)
  have hbase := fun x : X => exists_rframe J x
  choose b hb using hbase
  obtain ⟨a⟩ := exists_cover (E := E) (X := X)
  obtain ⟨δ, hδ, hstep⟩ := exists_step J a u
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
  set K := N + 1 with hK
  have hKpos : 0 < K := Nat.succ_pos N
  have hN' : (1 : ℝ) / (K : ℝ) < δ := by
    rw [hK]; push_cast; exact hN
  have hs : ∀ (i : ℕ) (z : CappingDisk),
      Good a (u (ptDisk K i z)) (u (ptDisk K (i + 1) z)) ∧
      Function.Bijective (Ψ J a (u (ptDisk K i z)) (u (ptDisk K (i + 1) z))) := fun i z =>
    hstep _ _ (lt_of_le_of_lt (dist_ptDisk hKpos i z) hN')
  let step : ℕ → CappingDisk → E ≃ₗ[ℝ] E := fun i z =>
    LinearEquiv.ofBijective (Ψ J a (u (ptDisk K i z)) (u (ptDisk K (i + 1) z))).toLinearMap
      (hs i z).2
  let G := chain (fun z : CappingDisk => b (u (ptDisk K 0 z))) step
  have hcompat : ∀ i z w, G i z (Complex.I • w) = jm J (u (ptDisk K i z)) (G i z w) := by
    intro i
    induction i with
    | zero => exact fun z w => hb _ w
    | succ i ih =>
      intro z w
      change Ψ J a (u (ptDisk K i z)) (u (ptDisk K (i + 1) z)) (G i z (Complex.I • w)) =
        jm J (u (ptDisk K (i + 1) z))
          (Ψ J a (u (ptDisk K i z)) (u (ptDisk K (i + 1) z)) (G i z w))
      rw [ih, Ψ_comm]
  have hcont : ∀ i w z₀, VAt (fun z => u (ptDisk K i z)) (fun z => G i z w) z₀ := by
    intro i
    induction i with
    | zero =>
      intro w z₀
      have e : (fun z : CappingDisk =>
          (⟨u (ptDisk K 0 z), G 0 z w⟩ : TangentBundle 𝓘(ℝ, E) X)) =
          fun _ => ⟨u ⟨0, by simp⟩, b (u ⟨0, by simp⟩) w⟩ := by
        funext z
        change (⟨u (ptDisk K 0 z), b (u (ptDisk K 0 z)) w⟩ : TangentBundle 𝓘(ℝ, E) X) = _
        rw [ptDisk_zero]
      unfold VAt
      rw [e]
      exact continuousAt_const
    | succ i ih =>
      intro w z₀
      exact vat_Ψ J a (g := fun z => u (ptDisk K i z)) (h := fun z => u (ptDisk K (i + 1) z))
        (u.continuous.comp (continuous_ptDisk K (i + 1))).continuousAt (ih w z₀) (hs i z₀).1
  have hGK : ∀ z w, G K z (Complex.I • w) = jm J (u z) (G K z w) := fun z w => by
    have := hcompat K z w
    rwa [ptDisk_last hKpos] at this
  refine ⟨fun z => mkFrame J (u z) (G K z) (hGK z), fun w z₀ => ?_⟩
  have e : (fun z => u (ptDisk K K z)) = u := funext fun z => by rw [ptDisk_last hKpos]
  have := hcont K w z₀
  rwa [e] at this

omit [FiniteDimensional ℝ E] in
private theorem hermForm_sum_csmul_right (M : GW.ClosedSymplectic E X) (J : GW.TameJ M)
    {ι : Type} (s : Finset ι) (x : X) (u : E) (c : ι → ℂ) (f : ι → E) :
    hermForm M J x u (∑ k ∈ s, ((c k).re • f k + (c k).im • jm J x (f k))) =
      ∑ k ∈ s, c k * hermForm M J x u (f k) := by
  induction s using Finset.cons_induction with
  | empty => simp [hermForm_zero_right]
  | cons k s hks ihs =>
    rw [Finset.sum_cons, Finset.sum_cons, hermForm_add_right, hermForm_smul_right, ihs]

omit [FiniteDimensional ℝ E] in
private theorem hermForm_sum_csmul_left (M : GW.ClosedSymplectic E X) {J : GW.TameJ M}
    (hcompat : M.symp.IsCompatibleWith J.ac) {ι : Type} (s : Finset ι) (x : X)
    (c : ι → ℂ) (f : ι → E) (v : E) :
    hermForm M J x (∑ k ∈ s, ((c k).re • f k + (c k).im • jm J x (f k))) v =
      ∑ k ∈ s, star (c k) * hermForm M J x (f k) v := by
  induction s using Finset.cons_induction with
  | empty => simp [hermForm_zero_left]
  | cons k s hks ihs =>
    rw [Finset.sum_cons, Finset.sum_cons, hermForm_add_left, hermForm_smul_left M hcompat, ihs]

/-- Recursive Gram–Schmidt orthonormalization of a continuous `J`-frame over `CappingDisk`. -/
private theorem gramSchmidt_aux (M : GW.ClosedSymplectic E X) {J : GW.TameJ M}
    (hcompat : M.symp.IsCompatibleWith J.ac) {n : ℕ}
    (u : C(CappingDisk, X)) (W : ∀ z : CappingDisk, J.Frame n (u z))
    (hW : letI := M.symp.manifold; ∀ a z₀, VAt u (fun z => fev J (W z) a) z₀) :
    ∀ m (hm : m ≤ n),
      ∃ e : Fin m → CappingDisk → E,
        (letI := M.symp.manifold; ∀ j z₀, VAt u (e j) z₀) ∧
        (∀ z j k, hermForm M J (u z) (e j z) (e k z) = if j = k then 1 else 0) ∧
        (∀ z j, ∃ c : Fin m → ℂ,
          letI : Module ℂ E := J.fiberModule (u z)
          e j z = ∑ i : Fin m,
            c i • fev J (W z) (Pi.single ⟨i.1, Nat.lt_of_lt_of_le i.2 hm⟩ 1)) := by
  letI := M.symp.manifold
  intro m
  induction m with
  | zero =>
    intro _
    exact ⟨Fin.elim0, fun j => j.elim0, fun _ j => j.elim0, fun _ j => j.elim0⟩
  | succ m ih =>
    intro hm
    obtain ⟨e, he_cont, he_orth, he_span⟩ := ih (Nat.le_of_succ_le hm)
    let v : CappingDisk → E := fun z => fev J (W z) (Pi.single ⟨m, hm⟩ 1)
    let coeff : Fin m → CappingDisk → ℂ := fun j z => hermForm M J (u z) (e j z) (v z)
    let w : CappingDisk → E := fun z =>
      v z - ∑ j : Fin m, ((coeff j z).re • e j z + (coeff j z).im • jm J (u z) (e j z))
    have hv_cont : ∀ z₀, VAt u v z₀ := fun z₀ => hW (Pi.single ⟨m, hm⟩ 1) z₀
    have hcoeff_cont : ∀ j z₀, ContinuousAt (coeff j) z₀ := fun j z₀ =>
      hermForm_continuousAt M J (he_cont j z₀) (hv_cont z₀)
    have hw_cont : ∀ z₀, VAt u w z₀ := fun z₀ => by
      have hsum : VAt u (fun z => ∑ j : Fin m,
          ((coeff j z).re • e j z + (coeff j z).im • jm J (u z) (e j z))) z₀ := by
        refine vat_sum Finset.univ _ (u.continuous.continuousAt) fun j _ => ?_
        exact vat_csmul M J (hcoeff_cont j z₀) (he_cont j z₀)
      exact (hv_cont z₀).sub hsum
    have hw_ne : ∀ z, w z ≠ 0 := by
      intro z hwz
      letI : Module ℂ E := J.fiberModule (u z)
      have hv_eq : v z = ∑ j : Fin m, coeff j z • e j z := sub_eq_zero.mp hwz
      choose c hc using he_span z
      let F : (Fin n → ℂ) ≃ₗ[ℂ] E := W z
      let basisVec : Fin m → (Fin n → ℂ) := fun i =>
        Pi.single ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_of_succ_le hm)⟩ (1 : ℂ)
      have hv_comb : F (Pi.single ⟨m, hm⟩ 1) =
          F (∑ j : Fin m, coeff j z • ∑ i : Fin m, c j i • basisVec i) := by
        rw [map_sum]
        refine hv_eq.trans (Finset.sum_congr rfl fun j _ => ?_)
        rw [map_smul, map_sum]
        congr 1
        refine (hc j).trans (Finset.sum_congr rfl fun i _ => ?_)
        rw [map_smul]
        rfl
      have hinj := F.injective hv_comb
      have hcoord := congrFun hinj ⟨m, hm⟩
      simp only [Pi.single_eq_same, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hcoord
      have hzero : ∀ j : Fin m, (∑ i : Fin m, c j i * basisVec i ⟨m, hm⟩) = 0 := by
        intro j
        refine Finset.sum_eq_zero fun i _ => ?_
        have hne : (⟨m, hm⟩ : Fin n) ≠ ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_of_succ_le hm)⟩ := by
          intro h
          have hval : m = i.1 := congrArg Fin.val h
          exact absurd hval (Nat.ne_of_gt i.2)
        simp [basisVec, Pi.single_eq_of_ne hne]
      simp only [hzero, mul_zero, Finset.sum_const_zero] at hcoord
      exact one_ne_zero hcoord
    have hw_orth : ∀ z (j : Fin m), hermForm M J (u z) (e j z) (w z) = 0 := by
      intro z j
      change hermForm M J (u z) (e j z)
        (v z - ∑ k : Fin m, ((coeff k z).re • e k z + (coeff k z).im • jm J (u z) (e k z))) = 0
      rw [hermForm_sub_right, hermForm_sum_csmul_right]
      have hcollapse : ∑ k : Fin m, coeff k z * hermForm M J (u z) (e j z) (e k z) = coeff j z := by
        rw [Finset.sum_eq_single j]
        · rw [he_orth z j j, if_pos rfl, mul_one]
        · intro k _ hkj
          rw [he_orth z j k, if_neg (Ne.symm hkj), mul_zero]
        · intro hj; exact (hj (Finset.mem_univ j)).elim
      rw [hcollapse, sub_self]
    let normW : CappingDisk → ℝ := fun z => Real.sqrt (hermForm M J (u z) (w z) (w z)).re
    have hnorm_pos : ∀ z, 0 < normW z := fun z =>
      Real.sqrt_pos.mpr (hermForm_self_re_pos M J (u z) (hw_ne z))
    let enew : CappingDisk → E := fun z => (normW z)⁻¹ • w z
    have henew_cont : ∀ z₀, VAt u enew z₀ := fun z₀ => by
      have h1 : ContinuousAt (fun z => (hermForm M J (u z) (w z) (w z)).re) z₀ :=
        Complex.continuous_re.continuousAt.comp (hermForm_continuousAt M J (hw_cont z₀) (hw_cont z₀))
      have h2 : ContinuousAt normW z₀ := Real.continuous_sqrt.continuousAt.comp h1
      have h3 : ContinuousAt (fun z => (normW z)⁻¹) z₀ := h2.inv₀ (ne_of_gt (hnorm_pos z₀))
      exact VAt.smul h3 (hw_cont z₀)
    have henew_self : ∀ z, hermForm M J (u z) (enew z) (enew z) = 1 := by
      intro z
      have hpos : 0 < (hermForm M J (u z) (w z) (w z)).re :=
        hermForm_self_re_pos M J (u z) (hw_ne z)
      have hreal : hermForm M J (u z) (w z) (w z) = ((hermForm M J (u z) (w z) (w z)).re : ℂ) :=
        Complex.ext rfl (hermForm_self_im M J (u z) (w z))
      have hsm : enew z = ((((normW z)⁻¹ : ℝ) : ℂ).re • w z +
          (((normW z)⁻¹ : ℝ) : ℂ).im • jm J (u z) (w z)) := by
        simp [enew]
      rw [hsm, hermForm_smul_left M hcompat, hermForm_smul_right]
      simp only [Complex.star_def, Complex.conj_ofReal]
      rw [hreal]
      have hsq : (normW z)⁻¹ * ((normW z)⁻¹ * (hermForm M J (u z) (w z) (w z)).re) = 1 := by
        have h1 : normW z * normW z = (hermForm M J (u z) (w z) (w z)).re :=
          Real.mul_self_sqrt (le_of_lt hpos)
        have hne : normW z ≠ 0 := ne_of_gt (hnorm_pos z)
        rw [← h1]
        field_simp [hne]
      exact_mod_cast hsq
    let e' : Fin (m + 1) → CappingDisk → E :=
      Fin.snoc e enew
    refine ⟨e', fun j z₀ => ?_, fun z j k => ?_, fun z j => ?_⟩
    · refine Fin.lastCases ?_ (fun i => ?_) j
      · simpa only [e', Fin.snoc_last] using henew_cont z₀
      · simpa only [e', Fin.snoc_castSucc] using he_cont i z₀
    · refine Fin.lastCases ?_ (fun i => ?_) j
      · refine Fin.lastCases ?_ (fun l => ?_) k
        · simp only [e', Fin.snoc_last, ↓reduceIte, henew_self z]
        · simp only [e', Fin.snoc_last, Fin.snoc_castSucc, if_neg (Fin.castSucc_lt_last l).ne']
          rw [hermForm_conj_symm M hcompat]
          have hsm : enew z = ((((normW z)⁻¹ : ℝ) : ℂ).re • w z +
              (((normW z)⁻¹ : ℝ) : ℂ).im • jm J (u z) (w z)) := by
            simp [enew]
          rw [hsm, hermForm_smul_right, hw_orth z l, mul_zero, star_zero]
      · refine Fin.lastCases ?_ (fun l => ?_) k
        · simp only [e', Fin.snoc_last, Fin.snoc_castSucc, if_neg (Fin.castSucc_lt_last i).ne]
          have hsm : enew z = ((((normW z)⁻¹ : ℝ) : ℂ).re • w z +
              (((normW z)⁻¹ : ℝ) : ℂ).im • jm J (u z) (w z)) := by
            simp [enew]
          rw [hsm, hermForm_smul_right, hw_orth z i, mul_zero]
        · simp only [e', Fin.snoc_castSucc, Fin.castSucc_inj]
          exact he_orth z i l
    · letI : Module ℂ E := J.fiberModule (u z)
      refine Fin.lastCases ?_ (fun i => ?_) j
      · choose c hc using he_span z
        let c' : Fin (m + 1) → ℂ :=
          Fin.snoc (fun i : Fin m => -(((normW z)⁻¹ : ℝ) : ℂ) * ∑ l : Fin m, coeff l z * c l i)
            (((normW z)⁻¹ : ℝ) : ℂ)
        refine ⟨c', ?_⟩
        simp only [e', Fin.snoc_last]
        rw [Fin.sum_univ_castSucc]
        simp only [c', Fin.snoc_last, Fin.snoc_castSucc]
        have hstep1 : enew z = (((normW z)⁻¹ : ℝ) : ℂ) • v z -
            (((normW z)⁻¹ : ℝ) : ℂ) • ∑ l : Fin m, coeff l z • e l z := by
          have hsm_real : ∀ x : E, (normW z)⁻¹ • x = (((normW z)⁻¹ : ℝ) : ℂ) • x := fun x => by
            change (normW z)⁻¹ • x =
              (((normW z)⁻¹ : ℝ) : ℂ).re • x + (((normW z)⁻¹ : ℝ) : ℂ).im • jm J (u z) x
            simp
          change (normW z)⁻¹ • w z = _
          rw [hsm_real, show w z = v z - ∑ l : Fin m, coeff l z • e l z from rfl, smul_sub]
        rw [hstep1]
        have hsum_e : ∑ l : Fin m, coeff l z • e l z =
            ∑ i : Fin m, (∑ l : Fin m, coeff l z * c l i) •
              fev J (W z) (Pi.single ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_of_succ_le hm)⟩ 1) := by
          calc ∑ l : Fin m, coeff l z • e l z
              = ∑ l : Fin m, coeff l z • ∑ i : Fin m, c l i •
                  fev J (W z) (Pi.single ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_of_succ_le hm)⟩ 1) :=
                Finset.sum_congr rfl fun l _ => by rw [hc l]
            _ = ∑ l : Fin m, ∑ i : Fin m, (coeff l z * c l i) •
                  fev J (W z) (Pi.single ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_of_succ_le hm)⟩ 1) :=
                Finset.sum_congr rfl fun l _ => by
                  rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun i _ => smul_smul _ _ _
            _ = ∑ i : Fin m, ∑ l : Fin m, (coeff l z * c l i) •
                  fev J (W z) (Pi.single ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_of_succ_le hm)⟩ 1) :=
                Finset.sum_comm
            _ = _ := Finset.sum_congr rfl fun i _ => (Finset.sum_smul).symm
        rw [hsum_e, Finset.smul_sum]
        have hneg : -∑ x : Fin m, (((normW z)⁻¹ : ℝ) : ℂ) • (∑ l : Fin m, coeff l z * c l x) •
              fev J (W z) (Pi.single ⟨x.1, Nat.lt_of_lt_of_le x.2 (Nat.le_of_succ_le hm)⟩ 1) =
            ∑ x : Fin m, (-(((normW z)⁻¹ : ℝ) : ℂ) * ∑ l : Fin m, coeff l z * c l x) •
              fev J (W z) (Pi.single ⟨x.1, Nat.lt_of_lt_of_le x.2 (Nat.le_of_succ_le hm)⟩ 1) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [smul_smul, neg_mul, neg_smul]
        rw [sub_eq_add_neg, add_comm, hneg]
        rfl
      · obtain ⟨c, hc⟩ := he_span z i
        refine ⟨Fin.snoc c 0, ?_⟩
        simp only [e', Fin.snoc_castSucc]
        rw [Fin.sum_univ_castSucc]
        simp only [Fin.snoc_castSucc, Fin.snoc_last, zero_smul, add_zero]
        exact hc

/-- Existence of a continuous `J`-unitary (hence both `J`-linear and symplectic) frame along any
capping disk `u : C(CappingDisk, X)`. -/
theorem exists_unitary_frame_disk (M : GW.ClosedSymplectic E X) {J : GW.TameJ M}
    (hcompat : M.symp.IsCompatibleWith J.ac) (u : C(CappingDisk, X)) :
    letI := M.symp.manifold
    ∃ F : ∀ z : CappingDisk, J.Frame (Module.finrank ℝ E / 2) (u z),
      (∀ z v w, M.symp.omega (u z) (J.frameEval (F z) v) (J.frameEval (F z) w) = CZ.std v w) ∧
      (∀ v, Continuous (fun z => (⟨u z, J.frameEval (F z) v⟩ : TangentBundle 𝓘(ℝ, E) X))) := by
  letI := M.symp.manifold
  set n := Module.finrank ℝ E / 2
  obtain ⟨W, hW⟩ := exists_complex_frame_disk M J u
  obtain ⟨e, he_cont, he_orth, _⟩ := gramSchmidt_aux M hcompat u W hW n le_rfl
  let mkF : ∀ z : CappingDisk, J.Frame n (u z) := fun z =>
    letI : Module ℂ E := J.fiberModule (u z)
    let L : (Fin n → ℂ) →ₗ[ℂ] E :=
      { toFun := fun a => ∑ j : Fin n, a j • e j z
        map_add' := fun a b => by
          simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
        map_smul' := fun c a => by
          simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum]
          exact Finset.sum_congr rfl fun j _ => (smul_smul c (a j) (e j z)).symm }
    have hL_herm : ∀ a b : Fin n → ℂ, hermForm M J (u z) (L a) (L b) = ∑ j : Fin n, star (a j) * b j := by
      intro a b
      have hleft : ∀ x : E, hermForm M J (u z) (L a) x =
          ∑ j : Fin n, star (a j) * hermForm M J (u z) (e j z) x := fun x =>
        hermForm_sum_csmul_left M hcompat Finset.univ (u z) a (fun j => e j z) x
      have hright : ∀ j : Fin n, hermForm M J (u z) (e j z) (L b) = b j := by
        intro j
        change hermForm M J (u z) (e j z)
            (∑ k : Fin n, ((b k).re • e k z + (b k).im • jm J (u z) (e k z))) = b j
        rw [hermForm_sum_csmul_right M J Finset.univ (u z) (e j z) b (fun k => e k z),
          Finset.sum_eq_single j]
        · rw [he_orth z j j, if_pos rfl, mul_one]
        · intro k _ hkj; rw [he_orth z j k, if_neg (Ne.symm hkj), mul_zero]
        · intro hj; exact (hj (Finset.mem_univ j)).elim
      rw [hleft]
      exact Finset.sum_congr rfl fun j _ => by rw [hright j]
    have hinj : Function.Injective L := by
      rw [injective_iff_map_eq_zero]
      intro a ha
      have h0 : (hermForm M J (u z) (L a) (L a)).re = 0 := by
        rw [ha, hermForm_zero_left]; rfl
      rw [hL_herm a a] at h0
      simp only [Complex.re_sum, Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im,
        neg_mul, sub_neg_eq_add] at h0
      have hterm : ∀ j : Fin n, (a j).re * (a j).re + (a j).im * (a j).im = 0 := by
        intro j
        have hge : ∀ k ∈ Finset.univ, (0 : ℝ) ≤ (a k).re * (a k).re + (a k).im * (a k).im :=
          fun k _ => add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
        exact (Finset.sum_eq_zero_iff_of_nonneg hge).mp h0 j (Finset.mem_univ j)
      funext j
      have hj := hterm j
      have hre : (a j).re = 0 := by nlinarith
      have him : (a j).im = 0 := by nlinarith
      exact Complex.ext hre him
    let Wz : (Fin n → ℂ) ≃ₗ[ℂ] E := W z
    have hcomp_inj : Function.Injective (Wz.symm.toLinearMap.comp L) :=
      Wz.symm.injective.comp hinj
    have hcomp_bij : Function.Bijective (Wz.symm.toLinearMap.comp L) :=
      ⟨hcomp_inj, LinearMap.injective_iff_surjective.mp hcomp_inj⟩
    have hL_bij : Function.Bijective L := by
      have heq : (L : (Fin n → ℂ) → E) = Wz ∘ (Wz.symm.toLinearMap.comp L) := by
        funext a; simp
      rw [heq]
      exact Wz.bijective.comp hcomp_bij
    LinearEquiv.ofBijective L hL_bij
  have hmkF_eval : ∀ (z : CappingDisk) (a : Fin n → ℂ),
      fev J (mkF z) a = ∑ j : Fin n, ((a j).re • e j z + (a j).im • jm J (u z) (e j z)) := fun _ _ => rfl
  refine ⟨mkF, fun z a b => ?_, fun a => ?_⟩
  · have h_herm : hermForm M J (u z) (fev J (mkF z) a) (fev J (mkF z) b) =
        ∑ j : Fin n, star (a j) * b j := by
      rw [hmkF_eval z a, hmkF_eval z b, hermForm_sum_csmul_left M hcompat]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hermForm_sum_csmul_right, Finset.sum_eq_single j]
      · rw [he_orth z j j, if_pos rfl, mul_one]
      · intro k _ hkj; rw [he_orth z j k, if_neg (Ne.symm hkj), mul_zero]
      · intro hj; exact (hj (Finset.mem_univ j)).elim
    have him := congrArg Complex.im h_herm
    rw [hermForm_im] at him
    exact him.trans (by
      rw [Complex.im_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [Complex.star_def, Complex.mul_im, Complex.conj_re, Complex.conj_im]
      ring)
  · refine continuous_iff_continuousAt.mpr fun z₀ => ?_
    change VAt u (fun z => fev J (mkF z) a) z₀
    simp only [hmkF_eval]
    refine vat_sum Finset.univ _ u.continuous.continuousAt fun j _ => ?_
    exact vat_csmul M J continuousAt_const (he_cont j z₀)

omit [FiniteDimensional ℝ E] in
/-- Continuity of the tangent-bundle path `t ↦ ⟨F.evolution t x₀, d(F.evolution t)_{x₀} v₀⟩`
on `[0, 1]`. -/
theorem flow_mfderiv_continuousOn (M : GW.ClosedSymplectic E X) {H : Hamiltonian M}
    (F : Flow H) (x₀ : X) (v₀ : E) :
    letI := M.symp.manifold
    ContinuousOn
      (fun t : ℝ => (⟨F.evolution t x₀,
        mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (F.evolution t) x₀ v₀⟩ : TangentBundle 𝓘(ℝ, E) X))
      (Set.Icc (0 : ℝ) 1) := by
  letI := M.symp.manifold
  rw [continuousOn_iff_continuous_restrict]
  refine continuous_iff_continuousAt.mpr fun s₀ => ?_
  set c := F.evolution s₀.val x₀
  have hg : ContinuousAt (fun s : Set.Icc (0 : ℝ) 1 => F.evolution s.val x₀) s₀ := by
    have h1 : ContinuousWithinAt (fun p : ℝ × X => F.evolution p.1 p.2)
        (Set.Icc (0 : ℝ) 1 ×ˢ Set.univ) (s₀.val, x₀) :=
      F.smooth.continuousOn (s₀.val, x₀) ⟨s₀.property, trivial⟩
    have h2 : ContinuousWithinAt (fun t : ℝ => F.evolution t x₀) (Set.Icc (0 : ℝ) 1) s₀.val :=
      h1.comp (f := fun t : ℝ => (t, x₀))
        (continuous_id.prod_mk continuous_const).continuousWithinAt (fun t ht => ⟨ht, trivial⟩)
    exact (continuousWithinAt_iff_continuousAt_restrict _ s₀.property).mp h2
  refine vat_of_chart hg c (mem_dom c) ?_
  have h1 : ContinuousAt
      (fun s : Set.Icc (0 : ℝ) 1 =>
        mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) c) (F.evolution s.val x₀)
          (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (F.evolution s.val) x₀ v₀)) s₀ :=
    (continuousWithinAt_iff_continuousAt_restrict _ s₀.property).mp
      (continuousWithinAt_flow_chartDeriv M F x₀ v₀ s₀.val s₀.property)
  refine h1.congr ?_
  filter_upwards [hg.eventually ((dom_open (E := E) c).mem_nhds (mem_dom (E := E) c))] with s hs
  exact (chartTo_eq_mfderiv_extChartAt (E := E) (X := X) c (F.evolution s.val x₀) hs _).symm

end UnitaryFrame

end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.CappedGeometry.CZGeom
end

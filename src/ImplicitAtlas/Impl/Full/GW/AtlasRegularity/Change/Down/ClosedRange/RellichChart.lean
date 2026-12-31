import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.ClosedRange.PeetreRange
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Cylindrical.Rellich.CompactLp
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Cylindrical.Rellich.JetShift
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.CompactFredholm.SemiFredholm.Proof
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.CompactFredholm.Regularity.Glue
import ImplicitAtlas.Impl.Full.EL.SobolevChartBanach.JetAlgebra

/-!
Chart-level Rellich compactness for general `1 < p < ∞` and manifold chart-transition helpers.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.ClosedRange

open MeasureTheory Set Filter Topology
open scoped ENNReal Manifold ContDiff
open ImplicitAtlas.Full
open ImplicitAtlas.Full.GW
open ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.EL
open ImplicitAtlas.Full.EL.Impl.SobolevChartBanach
open ImplicitAtlas.Full.EL.Impl.SobolevChartCalculus
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Cylindrical.Rellich
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.CompactFredholm.SemiFredholm
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.CompactFredholm.Regularity

/-- Existence of a smooth compactly supported test function on `U` equal to `1` on `closure V`
whenever `V ⋐ U`. -/
theorem exists_test_eq_one_on_closure {U V : Set PlaneCoord} (hU : IsOpen U)
    (hVU : IsChartRelCompact V U) :
    ∃ ψ : PlaneCoord → ℝ, IsChartTestFunction U ψ ∧ ∀ x ∈ closure V, ψ x = 1 := by
  obtain ⟨W, hWo, hVW, hWU, hWc⟩ := exists_open_between_and_isCompact_closure hVU.1 hU hVU.2
  have hcov : (Set.univ : Set PlaneCoord) ⊆ ⋃ b : Bool, cond b W (closure V)ᶜ := by
    intro x _
    by_cases hx : x ∈ closure V
    · exact mem_iUnion.2 ⟨true, hVW hx⟩
    · exact mem_iUnion.2 ⟨false, hx⟩
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, PlaneCoord) isClosed_univ
    (fun b : Bool => cond b W (closure V)ᶜ)
    (fun b => by cases b; exact isClosed_closure.isOpen_compl; exact hWo) hcov
  refine ⟨ρ true, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro m
    exact (contDiff_infty.1 (contMDiff_iff_contDiff.1 (ρ true).contMDiff)) m
  · have hsubW : tsupport (ρ true) ⊆ closure W := (hρ true).trans subset_closure
    exact hWc.of_isClosed_subset (isClosed_tsupport _) hsubW
  · exact (hρ true).trans (subset_closure.trans hWU)
  · intro x hx
    have hsum := ρ.sum_eq_one (mem_univ x)
    rw [finsum_eq_sum_of_fintype, Fintype.sum_bool] at hsum
    have hfalse : ρ false x = 0 := by
      refine image_eq_zero_of_nmem_tsupport fun hm => ?_
      have := hρ false hm
      exact this hx
    linarith

/-- Rellich compactness on a relatively compact open subset `V ⋐ U`: a sequence bounded in
`W^{k, p}(U)` (`k ≥ 1`) has a subsequence that is Cauchy in `W^{k - 1, p}(V)`. -/
theorem chart_rellich_relCompact
    {U V : Set PlaneCoord} (hU : IsOpen U) (hV : IsOpen V) (hVU : IsChartRelCompact V U)
    {k : ℕ} (hk : 1 ≤ k) {p : ℝ≥0∞} (hp : IsSobolevExponent p)
    (w : ℕ → PlaneCoord → ℝ)
    (hw : ∀ n, IsChartSobolev U k p (w n))
    (hb : ∃ B : ℝ, ∀ n, chartSobolevNorm U k p (w n) ≤ B) :
    ∃ v : ℕ → ℕ, StrictMono v ∧
      ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, ∀ r s : ℕ, N ≤ r → N ≤ s →
        chartSobolevNorm V (k - 1) p (fun x => w (v r) x - w (v s) x) < δ := by
  obtain ⟨B, hB⟩ := hb
  set B' : ℝ := max B 0
  have hB' : ∀ n, chartSobolevNorm U k p (w n) ≤ B' := fun n => (hB n).trans (le_max_left _ _)
  obtain ⟨ψ, hψ, hψ1⟩ := exists_test_eq_one_on_closure hU hVU
  obtain ⟨Cψ, hCψ⟩ := chartSobolevNorm_cutoff_le_core U hU ψ hψ.1 hψ.2.1 hψ.2.2 (le_refl 1) hp
  choose G hG using hw
  have hG1 : ∀ ab ∈ chartMultiIndices (k - 1), ∀ n,
      IsChartSobolev U 1 p (G n ab) ∧ chartSobolevNorm U 1 p (G n ab) ≤ B' := by
    intro ab hab n
    have hsum : ab.1 + ab.2 ≤ k - 1 := by
      simp only [chartMultiIndices, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hab
      exact hab.2
    have hsh := jet_shift_iter hU hp (hG n) ab (by omega)
    have hmo := chartSobolevNorm_mono_order hU (show 1 ≤ k - (ab.1 + ab.2) by omega) hp ⟨_, hsh.1⟩
    exact ⟨hmo.1, hmo.2.trans (hsh.2.trans (hB' n))⟩
  let P : ℕ × ℕ → (ℕ → ℕ) → Prop := fun ab φ =>
    ∀ η : ℝ, 0 < η → ∃ N : ℕ, ∀ r s : ℕ, N ≤ r → N ≤ s →
      eLpNorm (fun x => ψ x * (G (φ r) ab x - G (φ s) ab x)) p (volume.restrict U) <
        ENNReal.ofReal η
  have hP : ∀ ab ∈ chartMultiIndices (k - 1), ∀ φ : ℕ → ℕ, StrictMono φ →
      ∃ v : ℕ → ℕ, StrictMono v ∧ P ab (φ ∘ v) := by
    intro ab hab φ _
    refine lp_compact_cutoff hU ψ hψ hp (fun n => G (φ n) ab)
      (fun n => (hG1 ab hab (φ n)).1) ⟨max Cψ 0 * B', fun n => ?_⟩
    have hc := (hCψ (G (φ n) ab) (hG1 ab hab (φ n)).1).2
    have hnn : 0 ≤ chartSobolevNorm U 1 p (G (φ n) ab) := ENNReal.toReal_nonneg
    exact hc.trans ((mul_le_mul_of_nonneg_right (le_max_left _ _) hnn).trans
      (mul_le_mul_of_nonneg_left (hG1 ab hab (φ n)).2 (le_max_right _ _)))
  have hmono : ∀ ab φ v, P ab φ → StrictMono v → P ab (φ ∘ v) := by
    intro ab φ v hφ hv η hη
    obtain ⟨N, hN⟩ := hφ η hη
    exact ⟨N, fun r s hr hs => hN (v r) (v s) (hr.trans (hv.id_le r)) (hs.trans (hv.id_le s))⟩
  let P' : ℕ × ℕ → (ℕ → ℕ) → Prop := fun ab φ => ab ∈ chartMultiIndices (k - 1) → P ab φ
  obtain ⟨v, hv, hPv⟩ := exists_common_subseq P'
    (fun ab φ hφ => by
      by_cases hab : ab ∈ chartMultiIndices (k - 1)
      · obtain ⟨u, hu, hPu⟩ := hP ab hab φ hφ
        exact ⟨u, hu, fun _ => hPu⟩
      · exact ⟨id, strictMono_id, fun h => absurd h hab⟩)
    (fun ab φ u hφ hu hab => hmono ab φ u (hφ hab) hu)
    (chartMultiIndices (k - 1))
  refine ⟨v, hv, fun δ hδ => ?_⟩
  set m : ℕ := (chartMultiIndices (k - 1)).card
  set η : ℝ := δ / (m + 1)
  have hη : 0 < η := by positivity
  have hNall : ∀ ab ∈ chartMultiIndices (k - 1), ∃ N : ℕ, ∀ r s : ℕ, N ≤ r → N ≤ s →
      eLpNorm (fun x => ψ x * (G (v r) ab x - G (v s) ab x)) p (volume.restrict U) <
        ENNReal.ofReal η := fun ab hab => hPv ab hab hab η hη
  choose N hN using fun ab : {x // x ∈ chartMultiIndices (k - 1)} => hNall ab.1 ab.2
  let N₀ : ℕ := (chartMultiIndices (k - 1)).attach.sup N
  refine ⟨N₀, fun r s hr hs => ?_⟩
  have hVsub : V ⊆ U := subset_closure.trans hVU.2
  have hsubJet : HasChartWeakJet V (k - 1) p
      (fun x => w (v r) x - w (v s) x) (fun ab x => G (v r) ab x - G (v s) ab x) := by
    have h1 := hasChartWeakJet_mono_order (Nat.sub_le k 1) (hG (v r))
    have h2 := hasChartWeakJet_mono_order (Nat.sub_le k 1) (hG (v s))
    have hneg := smulJet U (k - 1) p (-1) (w (v s)) (G (v s)) h2
    have hadd := addJet U hU (k - 1) p hp _ _ _ _ h1 hneg
    have hsubU : HasChartWeakJet U (k - 1) p
        (fun x => w (v r) x - w (v s) x) (fun ab x => G (v r) ab x - G (v s) ab x) := by
      convert hadd using 1
      · funext x; ring
      · funext ab x; ring
    exact jet_restrict hV hU hVsub hsubU
  rw [norm_eq_jet hV hsubJet]
  have hle := (jetNormBounds V hV (k - 1) p hp (fun ab x => G (v r) ab x - G (v s) ab x)
    (fun ab hab => (hsubJet ab hab).2)).2
  refine hle.trans_lt ?_
  have hterm : ∀ ab ∈ chartMultiIndices (k - 1),
      (eLpNorm (fun x => G (v r) ab x - G (v s) ab x) p (volume.restrict V)).toReal < η := by
    intro ab hab
    have hNr : N ⟨ab, hab⟩ ≤ r := (Finset.le_sup (f := N) (Finset.mem_attach _ ⟨ab, hab⟩)).trans hr
    have hNs : N ⟨ab, hab⟩ ≤ s := (Finset.le_sup (f := N) (Finset.mem_attach _ ⟨ab, hab⟩)).trans hs
    have hlt := hN ⟨ab, hab⟩ r s hNr hNs
    have hae : (fun x => G (v r) ab x - G (v s) ab x) =ᵐ[volume.restrict V]
        (fun x => ψ x * (G (v r) ab x - G (v s) ab x)) := by
      filter_upwards [ae_restrict_mem hV.measurableSet] with x hx
      rw [hψ1 x (subset_closure hx), one_mul]
    have hleV : eLpNorm (fun x => G (v r) ab x - G (v s) ab x) p (volume.restrict V) <
        ENNReal.ofReal η := by
      rw [eLpNorm_congr_ae hae]
      exact (eLpNorm_mono_measure _ (Measure.restrict_mono hVsub le_rfl)).trans_lt hlt
    exact (ENNReal.toReal_lt_toReal (ne_top_of_lt hleV) ENNReal.ofReal_ne_top).2 hleV |>.trans_eq
      (ENNReal.toReal_ofReal hη.le)
  have hsum_le : ∑ ab ∈ chartMultiIndices (k - 1),
      (eLpNorm (fun x => G (v r) ab x - G (v s) ab x) p (volume.restrict V)).toReal ≤ m * η := by
    calc ∑ ab ∈ chartMultiIndices (k - 1),
            (eLpNorm (fun x => G (v r) ab x - G (v s) ab x) p (volume.restrict V)).toReal
        ≤ ∑ _ab ∈ chartMultiIndices (k - 1), η := Finset.sum_le_sum fun ab hab => (hterm ab hab).le
      _ = m * η := by rw [Finset.sum_const, nsmul_eq_mul]
  refine hsum_le.trans_lt ?_
  have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  show (m : ℝ) * (δ / ((m : ℝ) + 1)) < δ
  rw [mul_div_assoc', div_lt_iff₀ hm1]
  nlinarith

/-- Chain rule for `mfderiv` of two charts on a smooth manifold `X`. -/
theorem mfderiv_chartAt_comp {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
    (c₁ c₂ q : X)
    (hq₁ : q ∈ (chartAt E c₁).source) (hq₂ : q ∈ (chartAt E c₂).source)
    (v : TangentSpace 𝓘(ℝ, E) q) :
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (chartAt E c₁) q v =
      fderiv ℝ ((chartAt E c₁) ∘ (chartAt E c₂).symm) ((chartAt E c₂) q)
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (chartAt E c₂) q v) := by
  let τ : E → E := (chartAt E c₁) ∘ (chartAt E c₂).symm
  have hτ_mem : (chartAt E c₂) q ∈ ((chartAt E c₂).symm.trans (chartAt E c₁)).source :=
    ⟨(chartAt E c₂).map_source hq₂, by simpa [(chartAt E c₂).left_inv hq₂] using hq₁⟩
  have hτ_smooth : ContDiffAt ℝ ∞ τ ((chartAt E c₂) q) := by
    have hsm := (contDiffGroupoid ∞ 𝓘(ℝ, E)).compatible
      (chart_mem_atlas E c₂) (chart_mem_atlas E c₁)
    have h2 : ContDiffOn ℝ ∞ τ ((chartAt E c₂).symm.trans (chartAt E c₁)).source := by
      simpa [contDiffPregroupoid, τ, Function.comp_def] using hsm.1
    exact h2.contDiffAt (((chartAt E c₂).symm.trans (chartAt E c₁)).open_source.mem_nhds hτ_mem)
  have hτ_mdiff : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) τ ((chartAt E c₂) q) :=
    (hτ_smooth.differentiableAt (by simp)).mdifferentiableAt
  have hc₂_mdiff : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (chartAt E c₂) q :=
    (contMDiffOn_chart (I := 𝓘(ℝ, E)) (n := 1) (x := c₂) q hq₂).mdifferentiableWithinAt le_rfl
      |>.mdifferentiableAt ((chartAt E c₂).open_source.mem_nhds hq₂)
  have hcomp_eq : (τ ∘ chartAt E c₂) =ᶠ[𝓝 q] chartAt E c₁ := by
    filter_upwards [(chartAt E c₂).open_source.mem_nhds hq₂] with x hx
    simp only [Function.comp_apply, τ, (chartAt E c₂).left_inv hx]
  have hmf : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (τ ∘ chartAt E c₂) q =
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (chartAt E c₁) q :=
    hcomp_eq.mfderiv_eq
  rw [← hmf, mfderiv_comp q hτ_mdiff hc₂_mdiff]
  simp only [mfderiv_eq_fderiv, τ]
  rfl

/-- Smoothness of a chart transition `e := (coord₁).symm.trans (coord₂)` and its inverse on
any open subset `Ω ⊆ e.source`. -/
theorem coord_change_smooth {N : Type} [TopologicalSpace N] [ChartedSpace ℂ N]
    (coord₁ coord₂ : PartialHomeomorph N PlaneCoord)
    (hinv₁ : ContMDiffOn 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) ∞ coord₁.symm coord₁.target)
    (hsm₂ : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, PlaneCoord) ∞ coord₂ coord₂.source)
    (hinv₂ : ContMDiffOn 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) ∞ coord₂.symm coord₂.target)
    (hsm₁ : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, PlaneCoord) ∞ coord₁ coord₁.source)
    {Ω : Set PlaneCoord} (hΩ : IsOpen Ω)
    (hsub : Ω ⊆ (coord₁.symm.trans coord₂).source) :
    (∀ r : ℕ, ContDiffOn ℝ r (coord₁.symm.trans coord₂) Ω) ∧
      HasSmoothChartInverse Ω (coord₁.symm.trans coord₂) := by
  let e := coord₁.symm.trans coord₂
  have he_sm : ContMDiffOn 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, PlaneCoord) ∞ e e.source := by
    have h1 : ContMDiffOn 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) ∞ coord₁.symm e.source :=
      hinv₁.mono (fun x hx => hx.1)
    have h2 : Set.MapsTo coord₁.symm e.source coord₂.source := fun x hx => hx.2
    exact hsm₂.comp h1 h2
  have he_symm_sm : ContMDiffOn 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, PlaneCoord) ∞ e.symm e.target := by
    have h1 : ContMDiffOn 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) ∞ coord₂.symm e.target :=
      hinv₂.mono (fun x hx => hx.1)
    have h2 : Set.MapsTo coord₂.symm e.target coord₁.source := fun x hx => hx.2
    exact hsm₁.comp h1 h2
  have hfwd : ∀ r : ℕ, ContDiffOn ℝ r e Ω := fun r =>
    ((contMDiffOn_iff_contDiffOn.1 he_sm).mono hsub).of_le (WithTop.coe_le_coe.mpr le_top)
  refine ⟨hfwd, ?_, e.symm, ?_, fun x hx => e.left_inv (hsub hx)⟩
  · exact e.isOpen_image_of_subset_source hΩ hsub
  · intro r
    have himg : e '' Ω ⊆ e.target := by
      rintro y ⟨x, hx, rfl⟩
      exact e.map_source (hsub hx)
    exact ((contMDiffOn_iff_contDiffOn.1 he_symm_sm).mono himg).of_le
      (WithTop.coe_le_coe.mpr le_top)

/-- Linearity of `H.source (M.ξ ·)` on subtraction. -/
theorem cover_source_sub {g n : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X : Type} [TopologicalSpace X] [ChartedSpace E X] {W : ClosedSymplectic E X}
    {atlas : ThickeningAtlas} {J : TameJ W} {β : H₂ X}
    {ι : Type} [Fintype ι] {α : ι → ThickeningDatum g n atlas J}
    {a : ThickenedMap J β α} {k : ℕ} {p : ℝ} (M : Model a k p)
    (u v : M.U) (i : Fin M.H.count) (j : Fin M.H.dim) (x : PlaneCoord) :
    M.H.source (M.ξ (u - v)) i j x =
      M.H.source (M.ξ u) i j x - M.H.source (M.ξ v) i j x := by
  simp only [Cover.source, Cover.components, map_sub, Pi.sub_apply]

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.ClosedRange

end

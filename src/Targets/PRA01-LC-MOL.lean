import ImplicitAtlas.Impl.Full.EL.SobolevChartEmbedding.Mollifier

open MeasureTheory
open scoped ENNReal Topology
open ImplicitAtlas.Full.EL
open ImplicitAtlas.Full.EL.Impl.SobolevChartEmbedding.RieszKernel (chartWordDeriv)
open ImplicitAtlas.Full.EL.Impl.SobolevChartEmbedding.Mollifier

theorem verify_PRA01_LC_MOL_exists : ∃ ρ : PlaneCoord → ℝ, (∀ m : ℕ, ContDiff ℝ m ρ) ∧
    HasCompactSupport ρ ∧ (∀ x, 0 ≤ ρ x) ∧ ∫ x, ρ x ∂volume = 1 :=
  exists_planeMollifier

theorem verify_PRA01_LC_MOL_smooth (U : Set PlaneCoord) (hU : IsOpen U) (ε : ℝ) (hε : 0 < ε)
    (g : PlaneCoord → ℝ) (hg : LocallyIntegrableOn g U volume) (m : ℕ) :
    ContDiff ℝ m (mollify U ε g) :=
  mollify_contDiff U hU ε hε g hg m

theorem verify_PRA01_LC_MOL_lp (U : Set PlaneCoord) (hU : IsOpen U) (ε : ℝ) (hε : 0 < ε)
    (p : ℝ≥0∞) (hp : 1 ≤ p) (g : PlaneCoord → ℝ) (hg : Memℒp g p (volume.restrict U)) :
    eLpNorm (mollify U ε g) p volume ≤ eLpNorm g p (volume.restrict U) :=
  mollify_eLpNorm_le U hU ε hε p hp g hg

theorem verify_PRA01_LC_MOL_lpTendsto (U : Set PlaneCoord) (hU : IsOpen U) (p : ℝ≥0∞)
    (hp : IsSobolevExponent p) (g : PlaneCoord → ℝ) (hg : Memℒp g p (volume.restrict U)) :
    Filter.Tendsto (fun ε => eLpNorm (fun x => mollify U ε g x - g x) p (volume.restrict U))
      (𝓝[>] 0) (𝓝 0) :=
  mollify_tendsto_eLpNorm U hU p hp g hg

theorem verify_PRA01_LC_MOL_jet (U : Set PlaneCoord) (hU : IsOpen U) (k : ℕ) (p : ℝ≥0∞)
    (hp : IsSobolevExponent p) (f : PlaneCoord → ℝ) (G : ℕ × ℕ → PlaneCoord → ℝ)
    (hG : HasChartWeakJet U k p f G) (V : Set PlaneCoord) (hV : IsOpen V)
    (hVU : IsChartRelCompact V U) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε ∈ Set.Ioo 0 ε₀, ∀ ab ∈ chartMultiIndices k,
      ∀ x ∈ V, chartWordDeriv (chartDirectionWord ab) (mollify U ε f) x = mollify U ε (G ab) x :=
  mollify_chartWeakJet U hU k p hp f G hG V hV hVU

theorem verify_PRA01_LC_MOL_cl (U : Set PlaneCoord) (hU : IsOpen U) (ℓ : ℕ) (h : PlaneCoord → ℝ)
    (hh : ContDiffOn ℝ ℓ h U) (V : Set PlaneCoord) (hV : IsOpen V) (hVU : IsChartRelCompact V U) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧
      (∀ ε ∈ Set.Ioo 0 ε₀, ∀ w : List PlaneCoord, w.length ≤ ℓ →
        ∀ x ∈ V, chartWordDeriv w (mollify U ε h) x = mollify U ε (chartWordDeriv w h) x) ∧
      (∀ w : List PlaneCoord, w.length ≤ ℓ → ∀ δ : ℝ, 0 < δ → ∀ᶠ ε in 𝓝[>] 0,
        ∀ x ∈ closure V, |chartWordDeriv w (mollify U ε h) x - chartWordDeriv w h x| < δ) :=
  mollify_chartWordDeriv U hU ℓ h hh V hV hVU

import Mathlib
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Norms.TgtPatch.Core
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Tube.Comp.Mollify
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Local.Regularity.Bootstrap.Basic

/-! Coordinates for the coefficient argument, and two facts on chart Sobolev spaces. -/

noncomputable section

set_option autoImplicit false

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Norms.TgtPatch

open MeasureTheory Set Filter Metric ImplicitAtlas.Full.EL
open ImplicitAtlas.Full.EL.Impl.SobolevChartEmbedding.RieszKernel (chartWordDeriv)
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Tube.Comp
open scoped ENNReal ContDiff Topology

theorem multi_mono {a b : ℕ} (h : a ≤ b) : chartMultiIndices a ⊆ chartMultiIndices b := by
  intro ab hab
  simp only [chartMultiIndices, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hab ⊢
  omega

theorem sob_mono {U : Set PlaneCoord} {a b : ℕ} (h : a ≤ b) {f : PlaneCoord → ℝ}
    (hf : IsChartSobolev U b 2 f) : IsChartSobolev U a 2 f := by
  obtain ⟨G, hG⟩ := hf
  exact ⟨G, fun ab hab => hG ab (multi_mono h hab)⟩

theorem enorm_mono {U : Set PlaneCoord} {a b : ℕ} (h : a ≤ b) (f : PlaneCoord → ℝ) :
    chartSobolevENorm U a 2 f ≤ chartSobolevENorm U b 2 f := by
  unfold chartSobolevENorm chartSobolevNormPow
  refine ENNReal.rpow_le_rpow (le_iInf₂ fun G hG => ?_) (by norm_num)
  exact iInf₂_le_of_le G (fun ab hab => hG ab (multi_mono h hab))
    (Finset.sum_le_sum_of_subset (multi_mono h))

theorem supp_word {F : PlaneCoord → ℝ} (h : HasCompactSupport F) :
    ∀ w : List PlaneCoord, HasCompactSupport (chartWordDeriv w F)
  | [] => h
  | v :: w => (supp_word h w).fderiv_apply (𝕜 := ℝ) v

theorem word_of_ae {U : Set PlaneCoord} {f f' : PlaneCoord → ℝ}
    (h : f =ᵐ[volume.restrict U] f') : ∀ (w : List PlaneCoord) (g : PlaneCoord → ℝ),
    chartWeakDerivWord U w f' g → chartWeakDerivWord U w f g
  | [], _, hg => h.trans hg
  | _ :: w, _, ⟨k, hk, hd⟩ => ⟨k, word_of_ae h w k hk, hd⟩

theorem smooth_sob {U : Set PlaneCoord} (hU : IsOpen U) (hUc : IsCompact (closure U))
    {f : PlaneCoord → ℝ} (hf : ContDiff ℝ ∞ f) (k : ℕ) : IsChartSobolev U k 2 f := by
  obtain ⟨χ, hχ, V, -, hKV, h1⟩ :=
    Elliptic.Local.Regularity.Bootstrap.exists_cutoff hUc isOpen_univ (subset_univ _)
  set F : PlaneCoord → ℝ := fun y => χ y * f y with hFdef
  have hχs : ContDiff ℝ ∞ χ := contDiff_infty.2 hχ.1
  have hF : ContDiff ℝ ∞ F := hχs.mul hf
  have hFc : HasCompactSupport F := hχ.2.1.mul_right
  have hae : f =ᵐ[volume.restrict U] F := by
    refine ae_restrict_of_forall_mem hU.measurableSet fun y hy => ?_
    have : χ y = 1 := h1 (hKV (subset_closure hy))
    simp [hFdef, this]
  refine ⟨fun ab => chartWordDeriv (chartDirectionWord ab) F, fun ab _ => ?_⟩
  obtain ⟨hs, hw⟩ := smoothWordWeak hU hF (chartDirectionWord ab)
  exact ⟨word_of_ae hae _ _ hw,
    (hs.continuous.memℒp_of_hasCompactSupport (supp_word hFc _)).restrict U⟩

/-- The coefficient argument: two points in frame coordinates and the axial variable. -/
def enc {n : ℕ} (w w0 : Fin n → ℝ) (s : ℝ) : Fin (n + n + 1) → ℝ :=
  Fin.append (Fin.append w w0) (fun _ : Fin 1 => s)

def pr1 (n : ℕ) : (Fin (n + n + 1) → ℝ) →L[ℝ] (Fin n → ℝ) :=
  ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (Fin.castAdd 1 (Fin.castAdd n i))

def pr2 (n : ℕ) : (Fin (n + n + 1) → ℝ) →L[ℝ] (Fin n → ℝ) :=
  ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (Fin.castAdd 1 (Fin.natAdd n i))

def pr3 (n : ℕ) : (Fin (n + n + 1) → ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.proj (Fin.natAdd (n + n) (0 : Fin 1))

theorem enc_first {n : ℕ} (w w0 : Fin n → ℝ) (s : ℝ) (i : Fin n) :
    enc w w0 s (Fin.castAdd 1 (Fin.castAdd n i)) = w i := by
  unfold enc
  rw [Fin.append_left, Fin.append_left]

theorem enc_second {n : ℕ} (w w0 : Fin n → ℝ) (s : ℝ) (i : Fin n) :
    enc w w0 s (Fin.castAdd 1 (Fin.natAdd n i)) = w0 i := by
  unfold enc
  rw [Fin.append_left, Fin.append_right]

theorem enc_third {n : ℕ} (w w0 : Fin n → ℝ) (s : ℝ) (i : Fin 1) :
    enc w w0 s (Fin.natAdd (n + n) i) = s := by
  unfold enc
  rw [Fin.append_right]

theorem pr1_enc {n : ℕ} (w w0 : Fin n → ℝ) (s : ℝ) : pr1 n (enc w w0 s) = w := by
  funext i
  exact enc_first w w0 s i

theorem pr2_enc {n : ℕ} (w w0 : Fin n → ℝ) (s : ℝ) : pr2 n (enc w w0 s) = w0 := by
  funext i
  exact enc_second w w0 s i

theorem pr3_enc {n : ℕ} (w w0 : Fin n → ℝ) (s : ℝ) : pr3 n (enc w w0 s) = s :=
  enc_third w w0 s 0

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Norms.TgtPatch

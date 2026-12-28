import Mathlib
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Operator.Tail.Identity
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Operator.Tail.CoeffUnif
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Operator.CoreEst.Basic

/-! The estimate on one window: the variation of the composite coefficient, with constants
depending only on the compact set of values of the reference data and on their norm. -/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 400000

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Operator.Tail

open MeasureTheory Set Filter Metric ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Operator.CoreEst
  (jetIx theta inpt jetDim JetSpace gDim packG sob_packG sum_packG deriv_le jdom isOpen_jdom
    theta_smooth jets_close)
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Norms.TgtTail
  (ex eS isOpen_eS ex_smooth)
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Norms.TgtPatch
  (sob_mono enorm_mono)
open scoped Manifold ContDiff Topology ENNReal Nat

/-! ### Closeness after composition with a fixed smooth map -/

theorem comp_close {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] (h : X → Y) (s : Set X) (t : Set Y) (hs : IsOpen s) (ht : IsOpen t)
    (hh : ContDiffOn ℝ ∞ h s) (hst : MapsTo h s t) (K : Set X) (hK : IsCompact K) (hKs : K ⊆ s)
    (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ g : Y → ℝ, ContDiffOn ℝ ∞ g t → ∀ δ : ℝ,
      (∀ n ≤ m, ∀ y ∈ h '' K, ‖iteratedFDeriv ℝ n g y‖ ≤ δ) →
      ∀ n ≤ m, ∀ x ∈ K, ‖iteratedFDeriv ℝ n (g ∘ h) x‖ ≤ C * δ := by
  have hB : ∀ i : Fin (m + 1), ∃ B : ℝ, ∀ x ∈ K, ‖iteratedFDerivWithin ℝ (i : ℕ) h s x‖ ≤ B := by
    intro i
    have hc : ContinuousOn (iteratedFDerivWithin ℝ (i : ℕ) h s) s :=
      hh.continuousOn_iteratedFDerivWithin (by exact_mod_cast le_top) hs.uniqueDiffOn
    exact hK.exists_bound_of_continuousOn (hc.mono hKs)
  choose B hB using hB
  set D : ℝ := 1 + ∑ i, |B i| with hD
  have hD1 : 1 ≤ D := by
    have : 0 ≤ ∑ i, |B i| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    linarith
  refine ⟨(m ! : ℝ) * D ^ m, by positivity, fun g hg δ hδ n hn x hx => ?_⟩
  have hδ0 : 0 ≤ δ := (norm_nonneg _).trans (hδ 0 (Nat.zero_le _) _ (mem_image_of_mem h hx))
  have hx' : x ∈ s := hKs hx
  have key := norm_iteratedFDerivWithin_comp_le (𝕜 := ℝ) (g := g) (f := h) (s := s) (t := t)
    (x := x) (n := n) (N := ∞) (C := δ) (D := D) hg hh (by exact_mod_cast le_top) ht.uniqueDiffOn
    hs.uniqueDiffOn hst hx' (fun i hi => by
      rw [iteratedFDerivWithin_of_isOpen i ht (hst hx')]
      exact hδ i (hi.trans hn) _ (mem_image_of_mem h hx))
    (fun i h1 hi => by
      have him : i < m + 1 := by omega
      refine (hB ⟨i, him⟩ x hx).trans ?_
      have h2 : B ⟨i, him⟩ ≤ D := by
        refine (le_abs_self _).trans ?_
        have := Finset.single_le_sum (f := fun j => |B j|) (fun _ _ => abs_nonneg _)
          (Finset.mem_univ (⟨i, him⟩ : Fin (m + 1)))
        linarith
      exact h2.trans (le_self_pow₀ hD1 (by omega)))
  rw [iteratedFDerivWithin_of_isOpen n hs hx'] at key
  refine key.trans ?_
  have e1 : (n ! : ℝ) ≤ (m ! : ℝ) := by exact_mod_cast Nat.factorial_le hn
  have e2 : D ^ n ≤ D ^ m := pow_le_pow_right₀ hD1 hn
  calc (n ! : ℝ) * δ * D ^ n ≤ (m ! : ℝ) * δ * D ^ m := by
        apply mul_le_mul (mul_le_mul_of_nonneg_right e1 hδ0) e2 (by positivity)
        exact mul_nonneg (by positivity) hδ0
    _ = (m ! : ℝ) * D ^ m * δ := by ring

/-! ### The data of one window -/

section Local

variable {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ : ℝ}
  (R : FloerRealTransport T) (P₀ P₁ : FloerCylinderPath T p q) (u₁ : FloerCylinderMap T p q)
  (h₁ : P₁.admissible k δ) (a b : T.M) {d : ℕ} (e : T.E ≃L[ℝ] (Fin d → ℝ)) {o : FloerEnd T}
  (A : FloerTube o) {m' : ℕ} (M0 : ℝ × (Fin A.n → ℝ) → (Fin m' → ℝ) →L[ℝ] T.E)
  (ΩM : Set (ℝ × (Fin A.n → ℝ)))

/-- The domain of the jets in tube coordinates. -/
def OmJ : Set ((ℝ × ℝ) × (Fin A.n → ℝ)) := {z | (z.1.1, z.2) ∈ eS A a}

/-- The chart point of tube coordinates. -/
def hJm (z : (ℝ × ℝ) × (Fin A.n → ℝ)) : (ℝ × ℝ) × T.E := (z.1, ex A a (z.1.1, z.2))

theorem isOpen_OmJ : IsOpen (OmJ a A) :=
  (isOpen_eS A a).preimage ((continuous_fst.comp continuous_fst).prod_mk continuous_snd)

theorem hJm_smooth : ContDiffOn ℝ ∞ (hJm a A) (OmJ a A) :=
  contDiff_fst.contDiffOn.prod ((ex_smooth A a).comp
    ((contDiff_fst.comp contDiff_fst).prod contDiff_snd).contDiffOn fun _ hz => hz)

theorem hJm_maps :
    MapsTo (hJm a A) (OmJ a A) (jdom (inpt P₁ u₁ h₁) a) := fun _ hz =>
  ⟨mem_univ _, (extChartAt T.I a).map_source hz.2⟩

/-- The jets of the path of `(P, u)` as functions of tube coordinates. -/
def ThetaT (P : FloerCylinderPath T p q) (hP : P.admissible k δ) (u : FloerCylinderMap T p q)
    (z : (ℝ × ℝ) × (Fin A.n → ℝ)) : Fin (jetDim (inpt P₁ u₁ h₁)) → ℝ :=
  jetIx (inpt P₁ u₁ h₁) (theta (inpt P u hP) a (hJm a A z))

theorem theta_hJm_smooth (P : FloerCylinderPath T p q) (hP : P.admissible k δ)
    (u : FloerCylinderMap T p q) :
    ContDiffOn ℝ ∞ (theta (inpt P u hP) a) (jdom (inpt P₁ u₁ h₁) a) :=
  theta_smooth (inpt P u hP) a

theorem ThetaT_smooth (P : FloerCylinderPath T p q) (hP : P.admissible k δ)
    (u : FloerCylinderMap T p q) : ContDiffOn ℝ ∞ (ThetaT P₁ u₁ h₁ a A P hP u) (OmJ a A) :=
  (jetIx (inpt P₁ u₁ h₁) : JetSpace (inpt P₁ u₁ h₁) →L[ℝ]
      (Fin (jetDim (inpt P₁ u₁ h₁)) → ℝ)).contDiff.comp_contDiffOn
    ((theta_hJm_smooth P₁ u₁ h₁ a P hP u).comp (hJm_smooth a A)
      (hJm_maps P₁ u₁ h₁ a A))

/-- The point of the jets read from the data. -/
def LamT : (Fin (bDim A.n) → ℝ) →L[ℝ] (ℝ × ℝ) × (Fin A.n → ℝ) :=
  ((bT 0).prod (bT 1)).prod (bV 2)

/-- The data at which the coefficient is defined. -/
def WT : Set (Fin (bDim A.n) → ℝ) :=
  {F | F ∈ W0 (inpt P₁ u₁ h₁) R a b A ΩM ∧
    (F, ThetaT P₁ u₁ h₁ a A P₁ h₁ u₁ (LamT A F)) ∈ ZPhi (inpt P₁ u₁ h₁) R P₀ a b e A ΩM}

theorem LamT_mem (F : Fin (bDim A.n) → ℝ) (hF : F ∈ W0 (inpt P₁ u₁ h₁) R a b A ΩM) :
    LamT A F ∈ OmJ a A := hF.2.2.1

theorem isOpen_WT (hΩ : IsOpen ΩM) : IsOpen (WT R P₀ P₁ u₁ h₁ a b e A ΩM) := by
  have h0 : IsOpen (W0 (inpt P₁ u₁ h₁) R a b A ΩM) := isOpen_W0 (inpt P₁ u₁ h₁) R a b A ΩM hΩ
  have hc : ContinuousOn (fun F => (F, ThetaT P₁ u₁ h₁ a A P₁ h₁ u₁ (LamT A F)))
      (W0 (inpt P₁ u₁ h₁) R a b A ΩM) :=
    continuousOn_id.prod ((ThetaT_smooth P₁ u₁ h₁ a A P₁ h₁ u₁).continuousOn.comp
      (LamT A).continuous.continuousOn fun F hF => LamT_mem R P₁ u₁ h₁ a b A ΩM F hF)
  exact hc.isOpen_inter_preimage h0 (isOpen_ZPhi (inpt P₁ u₁ h₁) R P₀ a b e A hΩ)

/-- The composite coefficient applied to a section and its derivatives. -/
def phiD (dd : Fin 2) (P : FloerCylinderPath T p q) (hP : P.admissible k δ)
    (u : FloerCylinderMap T p q) (f : PlaneCoord → Fin (bDim A.n) → ℝ)
    (g0 : PlaneCoord → Fin m' → ℝ) (gd : Fin 2 → PlaneCoord → Fin m' → ℝ) (y : PlaneCoord) :
    Fin A.n → ℝ :=
  Phi (inpt P₁ u₁ h₁) R P₀ a b e A M0 (floerTS (planeDir dd))
    (f y, ThetaT P₁ u₁ h₁ a A P hP u (LamT A (f y))) (packG ![g0 y, gd 0 y, gd 1 y])

set_option maxRecDepth 8000 in
/-- **The estimate on one window.** -/
theorem local_est (hΩ : IsOpen ΩM) (hM : ContDiffOn ℝ ∞ M0 ΩM) (dd : Fin 2) {m : ℕ} (hm : 4 ≤ m)
    (V U1 U2 U3 : Set PlaneCoord) (hV : IsOpen V) (h1o : IsOpen U1) (h2o : IsOpen U2)
    (h3o : IsOpen U3) (h1 : IsChartRelCompact V U1) (h2 : IsChartRelCompact U1 U2)
    (h3 : IsChartRelCompact U2 U3) (KF0 : Set (Fin (bDim A.n) → ℝ)) (hKF0 : IsCompact KF0)
    (hKW : KF0 ⊆ WT R P₀ P₁ u₁ h₁ a b e A ΩM) (R0 : ℝ≥0∞) (hR0 : R0 ≠ ⊤) (ε : ℝ) (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∃ S : Finset (Set (FloerPair T p q)),
      (∀ s ∈ S, FloerBasic k δ (fun _ => Set.univ) 0 s ∧ (P₁, u₁) ∈ s) ∧
      ∀ (P : FloerCylinderPath T p q) (hP : P.admissible k δ) (u : FloerCylinderMap T p q),
        (∀ s ∈ S, (P, u) ∈ s) →
      ∀ (fa f : PlaneCoord → Fin (bDim A.n) → ℝ), ContinuousOn fa U3 →
        (∀ i, IsChartSobolev U3 m 2 (fun y => fa y i)) →
        (∑ i, chartSobolevENorm U3 m 2 (fun y => fa y i)) ≤ R0 →
        (∀ y ∈ closure U2, fa y ∈ KF0) → ContinuousOn f U3 →
        (∀ i, IsChartSobolev U3 m 2 (fun y => f y i - fa y i)) →
        (∑ i, chartSobolevENorm U3 m 2 (fun y => f y i - fa y i)) ≤ ENNReal.ofReal η →
      ∀ (g0 : PlaneCoord → Fin m' → ℝ) (gd : Fin 2 → PlaneCoord → Fin m' → ℝ),
        (∀ q, IsChartSobolev U1 (m + 1) 2 (fun y => g0 y q)) →
        (∀ i q, chartWeakDeriv U1 (planeDir i) (fun y => g0 y q) (fun y => gd i y q)) →
        (∀ j, IsChartSobolev V m 2 (fun y =>
          (phiD R P₀ P₁ u₁ h₁ a b e A M0 dd P hP u f g0 gd y -
            phiD R P₀ P₁ u₁ h₁ a b e A M0 dd P₁ h₁ u₁ fa g0 gd y) j)) ∧
        (∑ j, chartSobolevENorm V m 2 (fun y =>
          (phiD R P₀ P₁ u₁ h₁ a b e A M0 dd P hP u f g0 gd y -
            phiD R P₀ P₁ u₁ h₁ a b e A M0 dd P₁ h₁ u₁ fa g0 gd y) j)) ≤
          ENNReal.ofReal ε * ∑ q, chartSobolevENorm U1 (m + 1) 2 (fun y => g0 y q) := by
  have hε3 : 0 < ε / 3 := by linarith
  obtain ⟨η, δc, K, hη, hδc, hK, hKΩ, hest⟩ := coeff_close_unif
    ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Norms.Mult.local_continuity
    ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Norms.Comp.proved
    (m := m) hm V U1 U2 U3 hV h1o h2o h3o h1 h2 h3 KF0 hKF0
    (WT R P₀ P₁ u₁ h₁ a b e A ΩM) (isOpen_WT R P₀ P₁ u₁ h₁ a b e A ΩM hΩ) hKW R0 hR0 (LamT A)
    (OmJ a A) (isOpen_OmJ a A) (fun F hF => LamT_mem R P₁ u₁ h₁ a b A ΩM F hF.1)
    (ThetaT P₁ u₁ h₁ a A P₁ h₁ u₁) (ThetaT_smooth P₁ u₁ h₁ a A P₁ h₁ u₁)
    (ZPhi (inpt P₁ u₁ h₁) R P₀ a b e A ΩM)
    (isOpen_ZPhi (inpt P₁ u₁ h₁) R P₀ a b e A hΩ) (fun F hF => hF.2)
    (Phi (inpt P₁ u₁ h₁) R P₀ a b e A M0 (floerTS (planeDir dd)))
    (Phi_smooth (inpt P₁ u₁ h₁) R P₀ a b e A M0 hΩ hM _) (ε / 3) hε3
  obtain ⟨C, hC, hcomp⟩ := comp_close (hJm a A) (OmJ a A) (jdom (inpt P₁ u₁ h₁) a)
    (isOpen_OmJ a A) (isOpen_jdom (inpt P₁ u₁ h₁) a) (hJm_smooth a A)
    (hJm_maps P₁ u₁ h₁ a A) K hK hKΩ m
  have hK' : IsCompact (hJm a A '' K) :=
    hK.image_of_continuousOn ((hJm_smooth a A).continuousOn.mono hKΩ)
  have hKt : ∀ z ∈ hJm a A '' K, z.2 ∈ (extChartAt T.I a).target := by
    rintro _ ⟨z, hz, rfl⟩
    exact (hJm_maps P₁ u₁ h₁ a A (hKΩ hz)).2
  obtain ⟨S, hS, hjets⟩ := jets_close P₁ u₁ h₁ a m _ hK' hKt (δc / C) (div_pos hδc hC)
  refine ⟨η, hη, S, hS, fun P hP u hu fa f hfac hfas hfaR hfaK hfc hfd hfn g0 gd hg0 hgd => ?_⟩
  have hΘclose : ∀ j : Fin (jetDim (inpt P₁ u₁ h₁)), ∀ n ≤ m, ∀ z ∈ K,
      ‖iteratedFDeriv ℝ n (fun z => ThetaT P₁ u₁ h₁ a A P hP u z j -
        ThetaT P₁ u₁ h₁ a A P₁ h₁ u₁ z j) z‖ ≤ δc := by
    intro j n hn z hz
    set g : (ℝ × ℝ) × T.E → ℝ := fun w =>
      jetIx (inpt P₁ u₁ h₁) (theta (inpt P u hP) a w) j -
        jetIx (inpt P₁ u₁ h₁) (theta (inpt P₁ u₁ h₁) a w) j with hgdef
    have hsm : ∀ (P' : FloerCylinderPath T p q) (hP' : P'.admissible k δ)
        (u' : FloerCylinderMap T p q), ContDiffOn ℝ ∞
          (fun w => jetIx (inpt P₁ u₁ h₁) (theta (inpt P' u' hP') a w) j)
          (jdom (inpt P₁ u₁ h₁) a) := fun P' hP' u' =>
      contDiffOn_pi.1 ((jetIx (inpt P₁ u₁ h₁) : JetSpace (inpt P₁ u₁ h₁) →L[ℝ]
        (Fin (jetDim (inpt P₁ u₁ h₁)) → ℝ)).contDiff.comp_contDiffOn
        (theta_hJm_smooth P₁ u₁ h₁ a P' hP' u')) j
    have hg : ContDiffOn ℝ ∞ g (jdom (inpt P₁ u₁ h₁) a) := (hsm P hP u).sub (hsm P₁ h₁ u₁)
    have h := hcomp g hg (δc / C) (fun n hn y hy => hjets P hP u hu j n hn y hy) n hn z hz
    rw [mul_div_cancel₀ _ hC.ne'] at h
    have e : (fun z => ThetaT P₁ u₁ h₁ a A P hP u z j - ThetaT P₁ u₁ h₁ a A P₁ h₁ u₁ z j) =
        g ∘ hJm a A := funext fun z => by
      simp only [hgdef, ThetaT, Function.comp_apply]
    rw [e]
    exact h
  have hblk : ∀ (j : Fin 3) (q : Fin m'),
      IsChartSobolev U1 m 2 (fun y => (![g0 y, gd 0 y, gd 1 y] : Fin 3 → Fin m' → ℝ) j q) ∧
      chartSobolevENorm U1 m 2 (fun y => (![g0 y, gd 0 y, gd 1 y] : Fin 3 → Fin m' → ℝ) j q) ≤
        chartSobolevENorm U1 (m + 1) 2 (fun y => g0 y q) := by
    intro j q
    fin_cases j
    · exact ⟨sob_mono (Nat.le_succ m) (hg0 q), enorm_mono (Nat.le_succ m) _⟩
    · exact deriv_le h1o (hg0 q) 0 (hgd 0 q)
    · exact deriv_le h1o (hg0 q) 1 (hgd 1 q)
  have hres := hest fa hfac hfas hfaR hfaK f (ThetaT P₁ u₁ h₁ a A P hP u) hfc hfd hfn
    (ThetaT_smooth P₁ u₁ h₁ a A P hP u) hΘclose
    (fun y => packG ![g0 y, gd 0 y, gd 1 y])
    (sob_packG (fun y => ![g0 y, gd 0 y, gd 1 y]) (fun j q => (hblk j q).1))
  have eP : ∀ (P' : FloerCylinderPath T p q) (hP' : P'.admissible k δ)
      (u' : FloerCylinderMap T p q) (f' : PlaneCoord → Fin (bDim A.n) → ℝ),
      phiD R P₀ P₁ u₁ h₁ a b e A M0 dd P' hP' u' f' g0 gd = fun y =>
        Phi (inpt P₁ u₁ h₁) R P₀ a b e A M0 (floerTS (planeDir dd))
          (f' y, ThetaT P₁ u₁ h₁ a A P' hP' u' (LamT A (f' y)))
          (packG ![g0 y, gd 0 y, gd 1 y]) := fun _ _ _ _ => rfl
  rw [eP P hP u f, eP P₁ h₁ u₁ fa]
  refine ⟨hres.1, hres.2.trans ?_⟩
  have hsum : (∑ i, chartSobolevENorm U1 m 2
        (fun y => packG ![g0 y, gd 0 y, gd 1 y] i)) ≤
      3 * ∑ q, chartSobolevENorm U1 (m + 1) 2 (fun y => g0 y q) := by
    rw [sum_packG U1 (fun y => ![g0 y, gd 0 y, gd 1 y])]
    refine (Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun q _ => (hblk j q).2).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num
  refine (mul_le_mul_left' hsum _).trans (le_of_eq ?_)
  rw [← mul_assoc]
  congr 1
  rw [show (3 : ℝ≥0∞) = ENNReal.ofReal 3 by norm_num, ← ENNReal.ofReal_mul hε3.le]
  congr 1
  ring

end Local

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Operator.Tail
end

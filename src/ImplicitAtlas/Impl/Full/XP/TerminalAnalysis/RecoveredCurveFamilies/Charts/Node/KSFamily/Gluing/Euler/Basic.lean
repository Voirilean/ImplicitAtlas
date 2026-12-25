import Mathlib
import ImplicitAtlas.Specs.Full.DM.CurveFamilyData
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily.Gluing.Euler.Setup
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily.Gluing.Euler.MVRank
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily.Gluing.Euler.CFD
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily.Gluing.Euler.Disj
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily.Gluing.Euler.H2Open
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily.Gluing.Euler.Homeo

/-!
# Plumbing and the first Betti number

Assembly of the rank formula
`b₁(Y) + 2 c(X) = b₁(X) + 2 c(Y) + 2 |E|`
for the plumbing of `|E|` handles: apply Mayer–Vietoris to the decompositions
`X = W ∪ D` and `Y = f(W) ∪ ⋃ₑ hₑ(plumbAnn)`, where the annuli/discs rank computations
(`Disj`), the compact-surface ranks (`CFD`), the injectivity of `H₂(-) → H₂` for open
subsets (`H2Open`) and the homeomorphism invariance of homology (`Homeo`) supply all
terms.
-/

noncomputable section
open scoped Manifold ContDiff Topology
open Set Metric

namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily

open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily.Gluing.Euler

/-- A finite-dimensional vector space with vanishing rank is a subsingleton. -/
private theorem subsingleton_of_finrank_zero {V : Type} [AddCommGroup V] [Module ℚ V]
    [FiniteDimensional ℚ V] (h : Module.finrank ℚ V = 0) : Subsingleton V :=
  (Module.finrank_zero_iff).mp h

set_option maxHeartbeats 4000000 in
theorem plumbing_finrank_H1 :
    ∀ (X Y : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ, ℂ) ω X] [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
    [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ, ℂ) ω Y] (E : Type) [Fintype E]
    (u : E × Bool → PartialHomeomorph X ℂ) (ρ : ℝ) (s : E → ℂ) (f : X → Y) (h : E → ℂ → Y),
    0 < ρ →
    (∀ k, ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (u k) (u k).source) →
    (∀ k, ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (u k).symm (u k).target) →
    (∀ k, Metric.closedBall 0 ρ ⊆ (u k).target) →
    Pairwise (fun k k' => Disjoint ((u k).symm '' Metric.closedBall 0 ρ)
      ((u k').symm '' Metric.closedBall 0 ρ)) →
    (∀ e, s e ≠ 0) → (∀ e, ‖s e‖ < ρ ^ 2 / 4) →
    ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω f (⋃ k, (u k).symm '' Metric.closedBall 0 (ρ / 2))ᶜ →
    Set.InjOn f (⋃ k, (u k).symm '' Metric.closedBall 0 (ρ / 2))ᶜ →
    (∀ U ⊆ (⋃ k, (u k).symm '' Metric.closedBall 0 (ρ / 2))ᶜ, IsOpen U → IsOpen (f '' U)) →
    (∀ e, ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (h e) {x : ℂ | ‖s e‖ / ρ < ‖x‖ ∧ ‖x‖ < ρ}) →
    (∀ e, Set.InjOn (h e) {x : ℂ | ‖s e‖ / ρ < ‖x‖ ∧ ‖x‖ < ρ}) →
    (∀ e, ∀ U ⊆ {x : ℂ | ‖s e‖ / ρ < ‖x‖ ∧ ‖x‖ < ρ}, IsOpen U → IsOpen (h e '' U)) →
    (∀ e x, ρ / 2 < ‖x‖ → ‖x‖ < ρ → h e x = f ((u (e, true)).symm x)) →
    (∀ e x, ρ / 2 < ‖x‖ → ‖x‖ < ρ → h e (s e / x) = f ((u (e, false)).symm x)) →
    f '' (⋃ k, (u k).symm '' Metric.closedBall 0 (ρ / 2))ᶜ ∪
      (⋃ e, h e '' {x : ℂ | ‖s e‖ / ρ < ‖x‖ ∧ ‖x‖ < ρ}) = Set.univ →
    (∀ e x, ‖s e‖ / ρ < ‖x‖ → ‖x‖ ≤ ρ / 2 → ‖s e / x‖ ≤ ρ / 2 →
      h e x ∉ f '' (⋃ k, (u k).symm '' Metric.closedBall 0 (ρ / 2))ᶜ) →
    Pairwise (fun e e' => Disjoint (h e '' {x : ℂ | ‖s e‖ / ρ < ‖x‖ ∧ ‖x‖ < ρ})
      (h e' '' {x : ℂ | ‖s e'‖ / ρ < ‖x‖ ∧ ‖x‖ < ρ})) →
    Module.finrank ℚ (VFC.HQ 1 Y) + 2 * Nat.card (ConnectedComponents X) =
      Module.finrank ℚ (VFC.HQ 1 X) + 2 * Nat.card (ConnectedComponents Y) + 2 * Fintype.card E := by
  intro X Y _ _ _ _ _ _ _ _ _ _ E _ u ρ s f h hρ hu huinv hcap hpair hs hsρ hf hfi hfopen
    hh hhi hhopen houter hinner hcover hmiddle hpairAnn
  classical
  obtain ⟨hWo, hDo, hDp, hcovX0, hOuterD, hOuterHomeo, hDHomeo, hW'o, hWW'o,
    hAnnO, hInter, hBandO, hBandHomeo, hOutDisj, hInDisj, hCross⟩ :=
    Setup.plumbing_decomposition X Y E u ρ s f h hρ hu huinv hcap hpair hs hsρ hf hfi hfopen
      hh hhi hhopen houter hinner hcover hmiddle hpairAnn
  -- the open sets of the two decompositions
  let W : Set X := Setup.cutSet u ρ
  let W' : Set Y := f '' W
  let D : Set X := ⋃ k, Setup.diskSet u ρ k
  let A : Set Y := ⋃ e, h e '' Setup.plumbAnn (s e) ρ
  have hDopen : IsOpen D := isOpen_iUnion hDo
  have hAopen : IsOpen A := isOpen_iUnion fun e => (hAnnO e).1
  have hcovX : W ∪ D = Set.univ := hcovX0
  have hcovY : W' ∪ A = Set.univ := hcover
  -- ======================= X side =======================
  -- `D` is the disjoint union of `|E × Bool|` open discs
  have hAnnD := Disj.disks_ranks X (E × Bool) (fun _ => ρ) (fun k => Setup.diskSet u ρ k)
    (fun _ => hρ) hDo hDp (fun k => (hDHomeo k).some)
  have hDfd0 : FiniteDimensional ℚ (VFC.HQ 0 D) := hAnnD.1
  have hDfd1 : FiniteDimensional ℚ (VFC.HQ 1 D) := hAnnD.2.1
  have hDfd2 : FiniteDimensional ℚ (VFC.HQ 2 D) := hAnnD.2.2.1
  have hDrk0 : Module.finrank ℚ (VFC.HQ 0 D) = Fintype.card (E × Bool) := hAnnD.2.2.2.1
  have hDrk1 : Module.finrank ℚ (VFC.HQ 1 D) = 0 := hAnnD.2.2.2.2.1
  have hDrk2 : Module.finrank ℚ (VFC.HQ 2 D) = 0 := hAnnD.2.2.2.2.2
  -- `W ∩ D` is the disjoint union of `|E × Bool|` open annuli
  let V1 : E × Bool → Set X := fun k => W ∩ Setup.diskSet u ρ k
  have hV1open : ∀ k, IsOpen (V1 k) := fun k => hWo.inter (hDo k)
  have hV1disj : Pairwise (fun k k' => Disjoint (V1 k) (V1 k')) := by
    intro k k' hne
    exact (hDp hne).mono inter_subset_right inter_subset_right
  have hV1homeo : ∀ k, Homeomorph ↥{x : ℂ | (ρ / 2) < ‖x‖ ∧ ‖x‖ < ρ} ↥(V1 k) :=
    fun k => (hOuterHomeo k).some
  have hV1union : (⋃ k, V1 k) = W ∩ D :=
    (Set.inter_iUnion W (fun k => Setup.diskSet u ρ k)).symm
  have hAnnWD := Disj.annuli_ranks X (E × Bool) (fun _ => ρ / 2) (fun _ => ρ) V1
    (fun _ => ⟨by linarith, by linarith⟩) hV1open hV1disj hV1homeo
  rw [hV1union] at hAnnWD
  have hWDfd0 : FiniteDimensional ℚ (VFC.HQ 0 ↥(W ∩ D)) := hAnnWD.1
  have hWDfd1 : FiniteDimensional ℚ (VFC.HQ 1 ↥(W ∩ D)) := hAnnWD.2.1
  have hWDfd2 : FiniteDimensional ℚ (VFC.HQ 2 ↥(W ∩ D)) := hAnnWD.2.2.1
  have hWDrk0 : Module.finrank ℚ (VFC.HQ 0 ↥(W ∩ D)) = Fintype.card (E × Bool) :=
    hAnnWD.2.2.2.1
  have hWDrk1 : Module.finrank ℚ (VFC.HQ 1 ↥(W ∩ D)) = Fintype.card (E × Bool) :=
    hAnnWD.2.2.2.2.1
  have hWDrk2 : Module.finrank ℚ (VFC.HQ 2 ↥(W ∩ D)) = 0 := hAnnWD.2.2.2.2.2
  -- compact surface ranks
  obtain ⟨h2cX, hfinX, hXfd0, hXfd1, hXfd2, hXrk0, hXrk2⟩ := CFD.compact_surface_ranks X
  obtain ⟨h2cY, hfinY, hYfd0, hYfd1, hYfd2, hYrk0, hYrk2⟩ := CFD.compact_surface_ranks Y
  have hFDX : ∀ n : ℕ, n ≤ 2 → FiniteDimensional ℚ (VFC.HQ n X) := by
    intro n hn
    interval_cases n
    · exact hXfd0
    · exact hXfd1
    · exact hXfd2
  have hFDWD : ∀ n : ℕ, n ≤ 2 → FiniteDimensional ℚ (VFC.HQ n ↥(W ∩ D)) := by
    intro n hn
    interval_cases n
    · exact hWDfd0
    · exact hWDfd1
    · exact hWDfd2
  have hFDD : ∀ n : ℕ, n ≤ 2 → FiniteDimensional ℚ (VFC.HQ n D) := by
    intro n hn
    interval_cases n
    · exact hDfd0
    · exact hDfd1
    · exact hDfd2
  have hsmallX : ∀ n : ℕ, n ≤ 2 → FiniteDimensional ℚ (VFC.HQ n ↥(W ∩ D)) ∧
      FiniteDimensional ℚ (VFC.HQ n W) ∧ FiniteDimensional ℚ (VFC.HQ n D) := by
    intro n hn
    have hI := hFDWD n hn
    have hX := hFDX n hn
    have hD := hFDD n hn
    exact ⟨hI, MVRank.finiteDimensional_of_cover X W D hWo hDopen hcovX n hI hX hD, hD⟩
  have hsubD : Subsingleton (VFC.HQ 2 D) := subsingleton_of_finrank_zero hDrk2
  -- the restriction of `H₂(-)` to `W` is injective
  haveI : SecondCountableTopology X := h2cX
  haveI : Finite (ConnectedComponents X) := hfinX
  have hH2W := H2Open.h2_open_injective X W hWo
  have hrangeW : Set.range (VFC.push 2
      (⟨Subtype.val, continuous_subtype_val⟩ : ContinuousMap ↥W X)) =
      ↑(LinearMap.range (MVRank.pushL 2 (MVRank.incl W))) := by
    ext y
    change (∃ a, VFC.push 2 (⟨Subtype.val, continuous_subtype_val⟩ : ContinuousMap ↥W X) a = y)
      ↔ y ∈ LinearMap.range (MVRank.pushL 2 (MVRank.incl W))
    constructor
    · rintro ⟨a, ha⟩
      exact LinearMap.mem_range.mpr ⟨a, (MVRank.pushL_apply 2 (MVRank.incl W) a).trans ha⟩
    · intro hy
      obtain ⟨a, ha⟩ := LinearMap.mem_range.mp hy
      exact ⟨a, (MVRank.pushL_apply 2 (MVRank.incl W) a).symm.trans ha⟩
  have hrW : Module.finrank ℚ (Submodule.span ℚ (Set.range (VFC.push 2
      (⟨Subtype.val, continuous_subtype_val⟩ : ContinuousMap ↥W X)))) =
      Module.finrank ℚ (VFC.HQ 2 W) := by
    rw [hrangeW, Submodule.span_eq]
    exact LinearMap.finrank_range_of_inj hH2W.1
  -- Mayer–Vietoris on `X = W ∪ D`
  have hmvX := MVRank.mv_finrank X W D hWo hDopen hcovX hsubD hsmallX hFDX
  rw [hrW, hWDrk1, hWDrk0, hDrk0, hDrk1, hXrk0, hXrk2] at hmvX
  -- ======================= Y side =======================
  -- `A` is the disjoint union of `|E|` open annuli
  have hAnnA := Disj.annuli_ranks Y E (fun e => ‖s e‖ / ρ) (fun _ => ρ)
    (fun e => h e '' Setup.plumbAnn (s e) ρ)
    (fun e => ⟨div_pos (norm_pos_iff.mpr (hs e)) hρ, by
      rw [div_lt_iff₀ hρ]
      nlinarith [hsρ e, pow_pos hρ 2]⟩)
    (fun e => (hAnnO e).1) hpairAnn (fun e => (hAnnO e).2.some)
  have hAfd0 : FiniteDimensional ℚ (VFC.HQ 0 A) := hAnnA.1
  have hAfd1 : FiniteDimensional ℚ (VFC.HQ 1 A) := hAnnA.2.1
  have hAfd2 : FiniteDimensional ℚ (VFC.HQ 2 A) := hAnnA.2.2.1
  have hArk0 : Module.finrank ℚ (VFC.HQ 0 A) = Fintype.card E := hAnnA.2.2.2.1
  have hArk1 : Module.finrank ℚ (VFC.HQ 1 A) = Fintype.card E := hAnnA.2.2.2.2.1
  have hArk2 : Module.finrank ℚ (VFC.HQ 2 A) = 0 := hAnnA.2.2.2.2.2
  -- `W' ∩ A` is the disjoint union of the `2 |E|` open annuli `hₑ '' outerBand` and
  -- `hₑ '' innerBand`
  let V2 : E ⊕ E → Set Y := Sum.elim (fun e => h e '' Setup.outerBand ρ)
    (fun e => h e '' Setup.innerBand (s e) ρ)
  let a2 : E ⊕ E → ℝ := Sum.elim (fun _ => ρ / 2) (fun e => ‖s e‖ / ρ)
  let b2 : E ⊕ E → ℝ := Sum.elim (fun _ => ρ) (fun e => 2 * ‖s e‖ / ρ)
  have hV2open : ∀ i, IsOpen (V2 i) := by
    intro i
    cases i with
    | inl e => exact (hBandO e).1
    | inr e => exact (hBandO e).2
  have hV2pos : ∀ i, 0 < a2 i ∧ a2 i < b2 i := by
    intro i
    cases i with
    | inl e => exact ⟨by change 0 < ρ / 2; linarith, by change ρ / 2 < ρ; linarith⟩
    | inr e =>
      have h1 : 0 < ‖s e‖ / ρ := div_pos (norm_pos_iff.mpr (hs e)) hρ
      refine ⟨by change 0 < ‖s e‖ / ρ; exact h1, ?_⟩
      change ‖s e‖ / ρ < 2 * ‖s e‖ / ρ
      have h2 : 2 * ‖s e‖ / ρ = 2 * (‖s e‖ / ρ) := by ring
      rw [h2]
      linarith
  have hV2homeo : ∀ i, Homeomorph ↥{x : ℂ | a2 i < ‖x‖ ∧ ‖x‖ < b2 i} ↥(V2 i) := by
    intro i
    cases i with
    | inl e => exact (hBandHomeo e).1.some
    | inr e => exact (hBandHomeo e).2.some
  have hV2disj : Pairwise (fun i j : E ⊕ E => Disjoint (V2 i) (V2 j)) := by
    intro i j hij
    cases i with
    | inl e =>
      cases j with
      | inl e' => exact hOutDisj fun he => hij (by rw [he])
      | inr e' => exact hCross e e'
    | inr e =>
      cases j with
      | inl e' => exact (hCross e' e).symm
      | inr e' => exact hInDisj fun he => hij (by rw [he])
  have hInter' : ∀ e : E, W' ∩ h e '' Setup.plumbAnn (s e) ρ =
      (h e '' Setup.outerBand ρ) ∪ (h e '' Setup.innerBand (s e) ρ) := fun e => hInter e
  have hV2union : (⋃ i : E ⊕ E, V2 i) = W' ∩ A := by
    have h1 : W' ∩ A = ⋃ e : E, (W' ∩ h e '' Setup.plumbAnn (s e) ρ) := by
      rw [show A = ⋃ e, h e '' Setup.plumbAnn (s e) ρ from rfl, Set.inter_iUnion]
    rw [h1]
    apply Set.Subset.antisymm
    · intro y hy
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hy
      cases i with
      | inl e =>
        refine Set.mem_iUnion.mpr ⟨e, ?_⟩
        rw [hInter' e]
        exact Or.inl hi
      | inr e =>
        refine Set.mem_iUnion.mpr ⟨e, ?_⟩
        rw [hInter' e]
        exact Or.inr hi
    · intro y hy
      obtain ⟨e, he⟩ := Set.mem_iUnion.mp hy
      rw [hInter' e] at he
      rcases he with he | he
      · exact Set.mem_iUnion.mpr ⟨Sum.inl e, he⟩
      · exact Set.mem_iUnion.mpr ⟨Sum.inr e, he⟩
  have hAnnW'A := Disj.annuli_ranks Y (E ⊕ E) a2 b2 V2 hV2pos hV2open hV2disj hV2homeo
  rw [hV2union] at hAnnW'A
  have hW'Afd0 : FiniteDimensional ℚ (VFC.HQ 0 ↥(W' ∩ A)) := hAnnW'A.1
  have hW'Afd1 : FiniteDimensional ℚ (VFC.HQ 1 ↥(W' ∩ A)) := hAnnW'A.2.1
  have hW'Afd2 : FiniteDimensional ℚ (VFC.HQ 2 ↥(W' ∩ A)) := hAnnW'A.2.2.1
  have hW'Ark0 : Module.finrank ℚ (VFC.HQ 0 ↥(W' ∩ A)) = Fintype.card (E ⊕ E) :=
    hAnnW'A.2.2.2.1
  have hW'Ark1 : Module.finrank ℚ (VFC.HQ 1 ↥(W' ∩ A)) = Fintype.card (E ⊕ E) :=
    hAnnW'A.2.2.2.2.1
  have hW'Ark2 : Module.finrank ℚ (VFC.HQ 2 ↥(W' ∩ A)) = 0 := hAnnW'A.2.2.2.2.2
  have hsubA : Subsingleton (VFC.HQ 2 A) := subsingleton_of_finrank_zero hArk2
  have hFDY : ∀ n : ℕ, n ≤ 2 → FiniteDimensional ℚ (VFC.HQ n Y) := by
    intro n hn
    interval_cases n
    · exact hYfd0
    · exact hYfd1
    · exact hYfd2
  have hFDW'A : ∀ n : ℕ, n ≤ 2 → FiniteDimensional ℚ (VFC.HQ n ↥(W' ∩ A)) := by
    intro n hn
    interval_cases n
    · exact hW'Afd0
    · exact hW'Afd1
    · exact hW'Afd2
  have hFDA : ∀ n : ℕ, n ≤ 2 → FiniteDimensional ℚ (VFC.HQ n A) := by
    intro n hn
    interval_cases n
    · exact hAfd0
    · exact hAfd1
    · exact hAfd2
  have hsmallY : ∀ n : ℕ, n ≤ 2 → FiniteDimensional ℚ (VFC.HQ n ↥(W' ∩ A)) ∧
      FiniteDimensional ℚ (VFC.HQ n W') ∧ FiniteDimensional ℚ (VFC.HQ n A) := by
    intro n hn
    have hI := hFDW'A n hn
    have hY := hFDY n hn
    have hA := hFDA n hn
    exact ⟨hI, MVRank.finiteDimensional_of_cover Y W' A hW'o hAopen hcovY n hI hY hA, hA⟩
  -- the restriction of `H₂(-)` to `W'` is injective
  haveI : SecondCountableTopology Y := h2cY
  haveI : Finite (ConnectedComponents Y) := hfinY
  have hH2W' := H2Open.h2_open_injective Y W' hW'o
  have hrangeW' : Set.range (VFC.push 2
      (⟨Subtype.val, continuous_subtype_val⟩ : ContinuousMap ↥W' Y)) =
      ↑(LinearMap.range (MVRank.pushL 2 (MVRank.incl W'))) := by
    ext y
    change (∃ a, VFC.push 2 (⟨Subtype.val, continuous_subtype_val⟩ : ContinuousMap ↥W' Y) a = y)
      ↔ y ∈ LinearMap.range (MVRank.pushL 2 (MVRank.incl W'))
    constructor
    · rintro ⟨a, ha⟩
      exact LinearMap.mem_range.mpr ⟨a, (MVRank.pushL_apply 2 (MVRank.incl W') a).trans ha⟩
    · intro hy
      obtain ⟨a, ha⟩ := LinearMap.mem_range.mp hy
      exact ⟨a, (MVRank.pushL_apply 2 (MVRank.incl W') a).symm.trans ha⟩
  have hrW' : Module.finrank ℚ (Submodule.span ℚ (Set.range (VFC.push 2
      (⟨Subtype.val, continuous_subtype_val⟩ : ContinuousMap ↥W' Y)))) =
      Module.finrank ℚ (VFC.HQ 2 W') := by
    rw [hrangeW', Submodule.span_eq]
    exact LinearMap.finrank_range_of_inj hH2W'.1
  -- Mayer–Vietoris on `Y = W' ∪ A`
  have hmvY := MVRank.mv_finrank Y W' A hW'o hAopen hcovY hsubA hsmallY hFDY
  rw [hrW', hW'Ark1, hW'Ark0, hArk0, hArk1, hYrk0, hYrk2] at hmvY
  -- ======================= comparison `W ≃ₜ W'` =======================
  obtain ⟨eW⟩ := hWW'o
  have h0WW' : Module.finrank ℚ (VFC.HQ 0 W) = Module.finrank ℚ (VFC.HQ 0 W') :=
    (Homeo.homeo_HQ W W' eW 0).2
  have h1WW' : Module.finrank ℚ (VFC.HQ 1 W) = Module.finrank ℚ (VFC.HQ 1 W') :=
    (Homeo.homeo_HQ W W' eW 1).2
  have h2WW' : Module.finrank ℚ (VFC.HQ 2 W) = Module.finrank ℚ (VFC.HQ 2 W') :=
    (Homeo.homeo_HQ W W' eW 2).2
  rw [← h0WW', ← h1WW', ← h2WW'] at hmvY
  -- ======================= cardinality bookkeeping =======================
  have hcard1 : Fintype.card (E × Bool) = 2 * Fintype.card E := by
    rw [Fintype.card_prod, Fintype.card_bool, Nat.mul_comm]
  have hcard2 : Fintype.card (E ⊕ E) = 2 * Fintype.card E := by
    rw [Fintype.card_sum]
    omega
  rw [hcard1] at hmvX
  rw [hcard2] at hmvY
  omega

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily

end

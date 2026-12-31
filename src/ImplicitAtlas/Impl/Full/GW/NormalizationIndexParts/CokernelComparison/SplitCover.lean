import Mathlib
import ImplicitAtlas.Specs.Full.GW.NormalizationIndexSplit
import ImplicitAtlas.Impl.Full.GW.NormalizationIndexParts.CokernelComparison.PlaneDbar

/-!
# Core-refined split-frame patches and finite open cover on `Γ.N`
-/

noncomputable section
open Set Filter TopologicalSpace ImplicitAtlas.Full.EL ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.NodalIndex
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.Components
open scoped Topology Manifold ContDiff

namespace ImplicitAtlas.Impl.Full.GW.NormalizationIndexParts.CokernelComparison

section Charts

variable {Γ : NodalCurve} {A ι : Type} [Fintype A] [Fintype ι] [DecidableEq ι]
  {B : CompactNormalizedBundle Γ.N A ι}

lemma chartToC_eq_planeToC (a : A) (z : Γ.N) :
    ((B.S.chart a z 0 : ℝ) : ℂ) + ((B.S.chart a z 1 : ℝ) : ℂ) * Complex.I =
      planeToC (B.S.chart a z) := by
  apply Complex.ext <;> simp [planeToC_apply]

lemma chart_continuousOn (hHol : HolomorphicCharts Γ B) (a : A) :
    ContinuousOn (B.S.chart a) (B.S.chart a).source := by
  have hc : ContinuousOn (fun z : Γ.N => planeToC (B.S.chart a z)) (B.S.chart a).source := by
    have h := (hHol a).2.1.continuousOn
    refine h.congr fun z _ => (chartToC_eq_planeToC a z).symm
  have hcomp := planeToC.symm.continuous.comp_continuousOn hc
  refine hcomp.congr fun z _ => ?_
  simp only [Function.comp_apply, planeToC.symm_apply_apply]

lemma chart_symm_continuousOn (hHol : HolomorphicCharts Γ B) (a : A) :
    ContinuousOn (B.S.chart a).symm (B.S.chart a).target := by
  have hc : ContinuousOn (fun w : ℂ => (B.S.chart a).symm (planeToC.symm w))
      {w : ℂ | planeToC.symm w ∈ (B.S.chart a).target} := (hHol a).2.2.continuousOn
  have hmaps : MapsTo planeToC (B.S.chart a).target
      {w : ℂ | planeToC.symm w ∈ (B.S.chart a).target} := by
    intro y hy
    simpa only [mem_setOf_eq, planeToC.symm_apply_apply] using hy
  have hcomp := hc.comp planeToC.continuous.continuousOn hmaps
  refine hcomp.congr fun y _ => ?_
  simp only [Function.comp_apply, planeToC.symm_apply_apply]

lemma chart_image_isOpen (hHol : HolomorphicCharts Γ B) (a : A) {V : Set Γ.N}
    (hV : IsOpen V) (hsub : V ⊆ (B.S.chart a).source) :
    IsOpen (B.S.chart a '' V) := by
  have heq : B.S.chart a '' V = (B.S.chart a).target ∩ (B.S.chart a).symm ⁻¹' V := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨(B.S.chart a).map_source (hsub hz), by
        simpa only [mem_preimage, (B.S.chart a).left_inv (hsub hz)] using hz⟩
    · rintro ⟨hy, hmem⟩
      exact ⟨(B.S.chart a).symm y, hmem, (B.S.chart a).right_inv hy⟩
  rw [heq]
  exact (chart_symm_continuousOn hHol a).isOpen_inter_preimage (B.S.isOpen_target a) hV

lemma chart_symm_image_isOpen (hHol : HolomorphicCharts Γ B) (a : A) {Ω : Set PlaneCoord}
    (hΩ : IsOpen Ω) (hsub : Ω ⊆ (B.S.chart a).target) :
    IsOpen ((B.S.chart a).symm '' Ω) := by
  have heq : (B.S.chart a).symm '' Ω = (B.S.chart a).source ∩ (B.S.chart a) ⁻¹' Ω := by
    ext z
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨(B.S.chart a).map_target (hsub hy), by
        simpa only [mem_preimage, (B.S.chart a).right_inv (hsub hy)] using hy⟩
    · rintro ⟨hz, hmem⟩
      exact ⟨B.S.chart a z, hmem, (B.S.chart a).left_inv hz⟩
  rw [heq]
  exact (chart_continuousOn hHol a).isOpen_inter_preimage (hHol a).1 hΩ

/-- A matrix `M` with two-sided inverse `M⁻¹` induces a real-linear equivalence `ℝ^ι ≃ₗ[ℝ] ℝ^ι`. -/
def mulVecEquiv {M N : Matrix ι ι ℝ} (hMN : M * N = 1) (hNM : N * M = 1) :
    (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ) :=
  LinearEquiv.ofLinear (Matrix.mulVecLin M) (Matrix.mulVecLin N)
    (LinearMap.ext fun v => by simp [Matrix.mulVec_mulVec, hMN])
    (LinearMap.ext fun v => by simp [Matrix.mulVec_mulVec, hNM])

lemma contMDiffOn_complex_to_real {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
    {f : M → ℂ} {s : Set M} (hf : ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω f s) :
    ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f s := by
  intro x hx
  have h := hf x hx
  rw [contMDiffWithinAt_iff] at h ⊢
  exact ⟨h.1, (h.2.restrict_scalars ℝ).of_le le_top⟩

end Charts

/-- A split-frame patch centered at `p : Piece ℂ K` whose bundle chart `chartIdx` maps the entire
patch into `B.S.core chartIdx`. -/
structure SplitPatch {Γ : NodalCurve} {A ι : Type} [Fintype A] [Fintype ι] [DecidableEq ι]
    (B : CompactNormalizedBundle Γ.N A ι) {n : ℕ}
    (d : Divisors Γ n) (τ : FrameFamily Γ A ι n) where
  K : ConnectedComponents Γ.N
  p : Piece ℂ K
  chartIdx : A
  U : Set (Piece ℂ K)
  isOpen_U : IsOpen U
  mem_U : p ∈ U
  U_sub_chartAt : U ⊆ (chartAt ℂ p).source
  U_sub_source : ∀ q ∈ U, q.val ∈ (B.S.chart chartIdx).source
  U_sub_core : ∀ q ∈ U, B.S.chart chartIdx q.val ∈ B.S.core chartIdx
  e : Piece ℂ K → ((Fin n → ℂ) ≃ₗ[ℝ] (ι → ℝ))
  e_smooth : ∀ v, ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ι → ℝ) ∞ (fun q => e q v) U
  e_complex : ∀ q ∈ U, ∀ v,
    e q (Complex.I • v) = Matrix.mulVec (B.J.J chartIdx (B.S.chart chartIdx q.val)) (e q v)
  div_zero_off : ∀ q ∈ U, q ≠ p → ∀ j, d K j q = 0
  frame_eq : ∀ q ∈ U, (q ≠ p ∨ ∀ j, d K j p = 0) → ∀ b, q.val ∈ (B.S.chart b).source → ∀ v,
    τ b q.val v = Matrix.mulVec (B.T.trans chartIdx b q.val)
      (e q (fun j => (chartAt ℂ p q - chartAt ℂ p p) ^ (d K j p) * v j))

namespace SplitPatch

variable {Γ : NodalCurve} {A ι : Type} [Fintype A] [Fintype ι] [DecidableEq ι]
  {B : CompactNormalizedBundle Γ.N A ι} {n : ℕ} {d : Divisors Γ n} {τ : FrameFamily Γ A ι n}

/-- Ambient open set in `Γ.N` covered by a `SplitPatch`. -/
def ambientOpen (P : SplitPatch B d τ) : Set Γ.N := Subtype.val '' P.U

lemma isOpen_ambientOpen (P : SplitPatch B d τ) : IsOpen P.ambientOpen :=
  (compSet_isOpen ℂ P.K).isOpenMap_subtype_val P.U P.isOpen_U

lemma mem_ambientOpen (P : SplitPatch B d τ) : P.p.val ∈ P.ambientOpen :=
  ⟨P.p, P.mem_U, rfl⟩

/-- Coordinate open set in `B.S.core P.chartIdx`. -/
def coordOpen (P : SplitPatch B d τ) : Set PlaneCoord :=
  B.S.chart P.chartIdx '' P.ambientOpen

lemma coordOpen_sub_core (P : SplitPatch B d τ) : P.coordOpen ⊆ B.S.core P.chartIdx := by
  rintro y ⟨_, ⟨q, hq, rfl⟩, rfl⟩
  exact P.U_sub_core q hq

lemma isOpen_coordOpen (hHol : HolomorphicCharts Γ B) (P : SplitPatch B d τ) :
    IsOpen P.coordOpen :=
  chart_image_isOpen hHol P.chartIdx P.isOpen_ambientOpen (by
    rintro _ ⟨q, hq, rfl⟩; exact P.U_sub_source q hq)

end SplitPatch

/-- At every point `z : Γ.N`, there exists a core-refined `SplitPatch` centered at `z`. -/
lemma exists_splitPatch_at {Γ : NodalCurve} {A ι : Type} [Fintype A] [Fintype ι] [DecidableEq ι]
    {B : CompactNormalizedBundle Γ.N A ι} (hHol : HolomorphicCharts Γ B)
    {n : ℕ} {d : Divisors Γ n} {τ : FrameFamily Γ A ι n} (hSplit : SplitFrames Γ B d τ)
    (z : Γ.N) :
    ∃ P : SplitPatch B d τ, P.p.val = z := by
  let K : ConnectedComponents Γ.N := (z : ConnectedComponents Γ.N)
  let p : Piece ℂ K := ⟨z, rfl⟩
  obtain ⟨a, U₀, e₀, hU₀_open, hpU₀, hU₀_chart, hU₀_src, he₀_smooth, he₀_J, hdiv₀, hτ₀⟩ :=
    hSplit K p
  obtain ⟨b, hzb_src, hzb_core⟩ := B.S.core_cover z
  let Vb : Set Γ.N := (B.S.chart b).symm '' B.S.core b
  have hcore_sub : B.S.core b ⊆ (B.S.chart b).target :=
    subset_closure.trans (B.S.relCompact_core b).2
  have hVb_open : IsOpen Vb :=
    chart_symm_image_isOpen hHol b (B.S.isOpen_core b) hcore_sub
  have hzVb : z ∈ Vb := ⟨B.S.chart b z, hzb_core, (B.S.chart b).left_inv hzb_src⟩
  let U : Set (Piece ℂ K) := U₀ ∩ (Subtype.val ⁻¹' Vb)
  have hU_open : IsOpen U := hU₀_open.inter (hVb_open.preimage continuous_subtype_val)
  have hpU : p ∈ U := ⟨hpU₀, hzVb⟩
  have hU_src_a : ∀ q ∈ U, q.val ∈ (B.S.chart a).source := fun q hq => hU₀_src q hq.1
  have hU_src_b : ∀ q ∈ U, q.val ∈ (B.S.chart b).source := by
    intro q hq
    rcases hq.2 with ⟨y, hy, hyq⟩
    rw [← hyq]
    exact (B.S.chart b).map_target (hcore_sub hy)
  have hU_core_b : ∀ q ∈ U, B.S.chart b q.val ∈ B.S.core b := by
    intro q hq
    rcases hq.2 with ⟨y, hy, hyq⟩
    rw [← hyq, (B.S.chart b).right_inv (hcore_sub hy)]
    exact hy
  classical
  let e : Piece ℂ K → ((Fin n → ℂ) ≃ₗ[ℝ] (ι → ℝ)) := fun q =>
    if hq : q ∈ U then
      (e₀ q).trans (mulVecEquiv
        (by
          rw [B.T.trans_comp b a b q.val (hU_src_b q hq) (hU_src_a q hq) (hU_src_b q hq),
            B.T.trans_self b q.val (hU_src_b q hq)])
        (by
          rw [B.T.trans_comp a b a q.val (hU_src_a q hq) (hU_src_b q hq) (hU_src_a q hq),
            B.T.trans_self a q.val (hU_src_a q hq)]))
    else e₀ q
  have he_eq : ∀ q ∈ U, ∀ v, e q v = Matrix.mulVec (B.T.trans a b q.val) (e₀ q v) := by
    intro q hq v
    simp only [e, dif_pos hq, LinearEquiv.trans_apply, mulVecEquiv, LinearEquiv.ofLinear_apply,
      Matrix.mulVecLin_apply]
  have he_smooth : ∀ v, ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ι → ℝ) ∞ (fun q => e q v) U := by
    intro v
    have he₀v : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ι → ℝ) ∞ (fun q => e₀ q v) U :=
      (he₀_smooth v).mono inter_subset_left
    have hT_entry : ∀ i j : ι,
        ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ (fun q : Piece ℂ K => B.T.trans a b q.val i j) U := by
      intro i j
      have hT_cd : ContDiffOn ℝ ∞
          (fun y : PlaneCoord => B.T.trans a b ((B.S.chart a).symm y) i j) (B.S.overlap a b) := by
        rw [contDiffOn_infty]
        intro m
        have h := B.smoothT m a b
        have hcomp := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) j).contDiff.comp_contDiffOn
          ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ι → ℝ) i).contDiff.comp_contDiffOn h)
        exact hcomp
      have hchart_c : ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω
          (fun q : Piece ℂ K => planeToC (B.S.chart a q.val)) U := by
        have h1 : ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω
            (fun z : Γ.N => planeToC (B.S.chart a z)) (B.S.chart a).source :=
          (hHol a).2.1.congr fun z _ => (chartToC_eq_planeToC a z).symm
        exact h1.comp contMDiff_subtype_val.contMDiffOn (fun q hq => hU_src_a q hq)
      have hchart_r : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, PlaneCoord) ∞
          (fun q : Piece ℂ K => B.S.chart a q.val) U := by
        have hcr : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞
            (fun q : Piece ℂ K => planeToC (B.S.chart a q.val)) U :=
          contMDiffOn_complex_to_real hchart_c
        have hcomp := planeToC.symm.contDiff.contMDiff.comp_contMDiffOn hcr
        exact hcomp.congr fun q _ => by simp only [Function.comp_apply, planeToC.symm_apply_apply]
      have hmaps : MapsTo (fun q : Piece ℂ K => B.S.chart a q.val) U (B.S.overlap a b) := by
        intro q hq
        refine ⟨(B.S.chart a).map_source (hU_src_a q hq), ?_⟩
        simp only [mem_preimage, PartialEquiv.symm_symm, (B.S.chart a).left_inv (hU_src_a q hq)]
        exact hU_src_b q hq
      have hcomp := hT_cd.contMDiffOn.comp hchart_r hmaps
      refine hcomp.congr fun q hq => ?_
      simp only [Function.comp_apply, (B.S.chart a).left_inv (hU_src_a q hq)]
    refine (ContMDiffOn.congr (f := fun q => fun i => ∑ j : ι, B.T.trans a b q.val i j * e₀ q v j)
      ?_ (fun q hq => by ext i; rw [he_eq q hq v]; rfl))
    rw [contMDiffOn_pi_space]
    intro i
    have hterm : ∀ j : ι,
        ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ (fun q : Piece ℂ K => B.T.trans a b q.val i j * e₀ q v j) U :=
      fun j => (hT_entry i j).mul
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) j).contDiff.contMDiff.comp_contMDiffOn he₀v)
    clear hT_entry
    exact Finset.induction_on
      (p := fun s : Finset ι =>
        ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ (fun q : Piece ℂ K => ∑ k ∈ s, B.T.trans a b q.val i k * e₀ q v k) U)
      Finset.univ
      (by simpa using contMDiffOn_const (c := (0 : ℝ)))
      (fun j s hj ih => by
        dsimp only
        have heq : (fun q : Piece ℂ K => ∑ k ∈ insert j s, B.T.trans a b q.val i k * e₀ q v k) =
            fun q => B.T.trans a b q.val i j * e₀ q v j + ∑ k ∈ s, B.T.trans a b q.val i k * e₀ q v k := by
          funext q; exact Finset.sum_insert hj
        rw [heq]
        exact (hterm j).add ih)
  have he_complex : ∀ q ∈ U, ∀ v,
      e q (Complex.I • v) = Matrix.mulVec (B.J.J b (B.S.chart b q.val)) (e q v) := by
    intro q hq v
    rw [he_eq q hq, he_eq q hq, he₀_J q hq.1 v, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    have hov : B.S.chart a q.val ∈ B.S.overlap a b :=
      ⟨(B.S.chart a).map_source (hU_src_a q hq), by
        simp only [mem_preimage, PartialEquiv.symm_symm, (B.S.chart a).left_inv (hU_src_a q hq)]
        exact hU_src_b q hq⟩
    have hcomm := B.J.commute a b (B.S.chart a q.val) hov
    simp only [ChartSystem.change, (B.S.chart a).left_inv (hU_src_a q hq)] at hcomm
    rw [hcomm]
  have hframe_eq : ∀ q ∈ U, (q ≠ p ∨ ∀ j, d K j p = 0) → ∀ c, q.val ∈ (B.S.chart c).source → ∀ v,
      τ c q.val v = Matrix.mulVec (B.T.trans b c q.val)
        (e q (fun j => (chartAt ℂ p q - chartAt ℂ p p) ^ (d K j p) * v j)) := by
    intro q hq hne c hqc v
    rw [he_eq q hq, Matrix.mulVec_mulVec,
      B.T.trans_comp a b c q.val (hU_src_a q hq) (hU_src_b q hq) hqc]
    exact hτ₀ q hq.1 hne c hqc v
  exact ⟨⟨K, p, b, U, hU_open, hpU, inter_subset_left.trans hU₀_chart, hU_src_b, hU_core_b,
    e, he_smooth, he_complex, fun q hq => hdiv₀ q hq.1, hframe_eq⟩, rfl⟩

/-- Finite open cover of `Γ.N` by core-refined `SplitPatch`es. -/
lemma exists_finite_splitCover {Γ : NodalCurve} {A ι : Type} [Fintype A] [Fintype ι] [DecidableEq ι]
    {B : CompactNormalizedBundle Γ.N A ι} (hHol : HolomorphicCharts Γ B)
    {n : ℕ} {d : Divisors Γ n} {τ : FrameFamily Γ A ι n} (hSplit : SplitFrames Γ B d τ) :
    ∃ (N : ℕ) (P : Fin N → SplitPatch B d τ),
      (⋃ i : Fin N, (P i).ambientOpen) = Set.univ := by
  classical
  let patchOf : Γ.N → SplitPatch B d τ := fun z => (exists_splitPatch_at hHol hSplit z).choose
  have hmem : ∀ z : Γ.N, z ∈ (patchOf z).ambientOpen := fun z => by
    have hspec : (patchOf z).p.val = z := (exists_splitPatch_at hHol hSplit z).choose_spec
    have hm := (patchOf z).mem_ambientOpen
    rwa [hspec] at hm
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover
    (fun z : Γ.N => (patchOf z).ambientOpen)
    (fun z => (patchOf z).isOpen_ambientOpen)
    (fun z _ => mem_iUnion.mpr ⟨z, hmem z⟩)
  let eFin := s.equivFin
  refine ⟨s.card, fun i => patchOf (eFin.symm i).val, eq_univ_of_forall fun z => ?_⟩
  have hz := hs (mem_univ z)
  rcases mem_iUnion₂.mp hz with ⟨w, hws, hzw⟩
  exact mem_iUnion.mpr ⟨eFin ⟨w, hws⟩, by simpa using hzw⟩

end ImplicitAtlas.Impl.Full.GW.NormalizationIndexParts.CokernelComparison
end

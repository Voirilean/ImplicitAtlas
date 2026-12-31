import ImplicitAtlas.Specs.Full.GW.NormalizationIndexSplit
import ImplicitAtlas.Specs.Full.GW.NormalizationFrameParts
import ImplicitAtlas.Impl.Full.GW.NormalizationIndexParts.FrameExistence.HermitianSplit.Basic
import ImplicitAtlas.Impl.Full.GW.NormalizationIndexParts.FrameExistence.LineTransverse.Basic
import ImplicitAtlas.Impl.Full.GW.NormalizationIndexParts.FrameExistence.LocalNormal.Basic

/-!
# Existence of smooth divisor frames on a compact normalization (`XT3_GW_REG_NORM_FRAMES`)

Assembles `ImplicitAtlas.Full.GW.NodalIndex.FrameExistence` (Pardon arXiv:1309.2370v6,
Appendix B.4–B.5, Lemma B.5.2, (B.5.8), and the index calculation after (B.10.5)) from three
independent pillars:

1. `HermitianRankReduction`: smooth Hermitian metric and Sard rank reduction splitting a complex
   rank `m + 1` bundle into `m` globally smooth sections plus a complementary smooth complex line
   subbundle `L`.
2. `LineBundleTransverseSection`: a globally smooth section `σ` of `L` with finite nondegenerate
   zero set `Z` and pairwise disjoint centered holomorphic coordinate discs around `Z`.
3. `LocalDiscNormalForm`: local normal form and negative-index radial rescaling on each disc,
   deforming `σ` inside a concentric subdisc to `t^k` (`k ∈ {1, -1}`) while fixing the outer ring.
-/

noncomputable section
open scoped Manifold ContDiff Topology Classical
open ImplicitAtlas.Full.EL ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.NodalIndex
open ImplicitAtlas.Full.GW.NodalIndex.FrameParts
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.Components

namespace ImplicitAtlas.Impl.Full.GW.NormalizationIndexParts.FrameExistence.Basic

section Algebra

variable {ι : Type} [Fintype ι] [DecidableEq ι]

private lemma cSmul_zero (M : Matrix ι ι ℝ) (x : ι → ℝ) : cSmul M 0 x = 0 := by
  simp [cSmul]

private lemma cSmul_one (M : Matrix ι ι ℝ) (x : ι → ℝ) : cSmul M 1 x = x := by
  simp [cSmul]

private lemma cSmul_add (M : Matrix ι ι ℝ) (c₁ c₂ : ℂ) (x : ι → ℝ) :
    cSmul M (c₁ + c₂) x = cSmul M c₁ x + cSmul M c₂ x := by
  simp only [cSmul, Complex.add_re, Complex.add_im, add_smul]
  abel

private lemma cSmul_smul_real (M : Matrix ι ι ℝ) (r : ℝ) (c : ℂ) (x : ι → ℝ) :
    cSmul M (r • c) x = r • cSmul M c x := by
  simp only [cSmul, Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, Complex.mul_im, zero_add, add_zero, smul_add, smul_smul]

private lemma cSmul_mul (M : Matrix ι ι ℝ) (hM : M * M = -1) (c₁ c₂ : ℂ) (x : ι → ℝ) :
    cSmul M (c₁ * c₂) x = cSmul M c₁ (cSmul M c₂ x) := by
  simp only [cSmul, Complex.mul_re, Complex.mul_im, Matrix.mulVec_add, Matrix.mulVec_smul,
    Matrix.mulVec_mulVec, hM, Matrix.neg_mulVec, Matrix.one_mulVec, smul_add, smul_neg,
    smul_smul, sub_smul, add_smul]
  ext i
  simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
  ring

private lemma mulVec_cSmul (M : Matrix ι ι ℝ) (hM : M * M = -1) (c : ℂ) (x : ι → ℝ) :
    M.mulVec (cSmul M c x) = cSmul M (Complex.I * c) x := by
  rw [cSmul_mul M hM Complex.I c x]
  simp [cSmul]

private lemma trans_cSmul (T M₁ M₂ : Matrix ι ι ℝ) (hcomm : T * M₁ = M₂ * T) (c : ℂ) (x : ι → ℝ) :
    T.mulVec (cSmul M₁ c x) = cSmul M₂ c (T.mulVec x) := by
  simp only [cSmul, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_mulVec, hcomm]

omit [DecidableEq ι] in
private lemma mulVec_finset_sum {α : Type*} (M : Matrix ι ι ℝ) (s : Finset α) (f : α → ι → ℝ) :
    M.mulVec (∑ a ∈ s, f a) = ∑ a ∈ s, M.mulVec (f a) :=
  map_sum M.mulVecLin f s

private lemma cSmul_eq_zero_of_ne (M : Matrix ι ι ℝ) (hM : M * M = -1) {c : ℂ} {x : ι → ℝ}
    (hx : x ≠ 0) (h : cSmul M c x = 0) : c = 0 := by
  by_contra hc
  have h1 : cSmul M (c⁻¹ * c) x = 0 := by
    rw [cSmul_mul M hM c⁻¹ c x, h]
    simp [cSmul]
  rw [inv_mul_cancel₀ hc, cSmul_one] at h1
  exact hx h1

private def mkFrameEquiv {m : ℕ} (M P : Matrix ι ι ℝ) (hM : M * M = -1)
    (hP_comm : P * M = M * P)
    (hdim : Module.finrank ℝ (ι → ℝ) = 2 * (m + 1))
    (s : Fin m → (ι → ℝ)) (w : ι → ℝ) (hwP : P.mulVec w = w) (hw0 : w ≠ 0)
    (hindep : ∀ (c : Fin m → ℂ) (w' : ι → ℝ), P.mulVec w' = w' →
      (∑ j : Fin m, cSmul M (c j) (s j)) + w' = 0 → c = 0 ∧ w' = 0) :
    (Fin (m + 1) → ℂ) ≃ₗ[ℝ] (ι → ℝ) := by
  let f : (Fin (m + 1) → ℂ) →ₗ[ℝ] (ι → ℝ) :=
    { toFun := fun v =>
        (∑ j : Fin m, cSmul M (v j.castSucc) (s j)) + cSmul M (v (Fin.last m)) w
      map_add' := fun v₁ v₂ => by
        simp only [Pi.add_apply, cSmul_add, Finset.sum_add_distrib]
        abel
      map_smul' := fun r v => by
        simp only [Pi.smul_apply, cSmul_smul_real, RingHom.id_apply, smul_add, Finset.smul_sum] }
  have hfin : Module.finrank ℝ (Fin (m + 1) → ℂ) = Module.finrank ℝ (ι → ℝ) := by
    simp [Module.finrank_pi_fintype, Complex.finrank_real_complex, hdim, mul_comm]
  have hinj : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro v hv
    simp only [LinearMap.mem_ker, f, LinearMap.coe_mk, AddHom.coe_mk] at hv
    have hw'P : P.mulVec (cSmul M (v (Fin.last m)) w) = cSmul M (v (Fin.last m)) w := by
      rw [trans_cSmul P M M hP_comm, hwP]
    obtain ⟨hc, hw'⟩ := hindep (fun j => v j.castSucc) (cSmul M (v (Fin.last m)) w) hw'P hv
    have hlast : v (Fin.last m) = 0 := cSmul_eq_zero_of_ne M hM hw0 hw'
    ext i
    refine Fin.lastCases hlast (fun j => congrFun hc j) i
  exact LinearEquiv.ofBijective f
    ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mp hinj⟩

end Algebra

section Smoothness

variable {Γ : NodalCurve} {A ι : Type} [Fintype A] [Fintype ι] [DecidableEq ι]

private lemma contMDiffOn_finset_sum {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {α : Type*}
    (s : Finset α) {f : α → M → E} {U : Set M}
    (hf : ∀ a ∈ s, ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ (f a) U) :
    ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ (fun q => ∑ a ∈ s, f a q) U := by
  induction s using Finset.induction_on with
  | empty => simpa using (contMDiffOn_const (c := (0 : E)))
  | @insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih fun b hb => hf b (Finset.mem_insert_of_mem hb)
    simpa [Finset.sum_insert ha] using h1.add h2

private lemma contMDiffOn_real_of_complexOn {N N' : Type} [TopologicalSpace N] [ChartedSpace ℂ N]
    [TopologicalSpace N'] [ChartedSpace ℂ N'] {f : N → N'} {s : Set N}
    (hf : ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω f s) : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f s := by
  intro x hx
  have h := hf x hx
  rw [contMDiffWithinAt_iff] at h ⊢
  exact ⟨h.1, (h.2.restrict_scalars ℝ).of_le le_top⟩

private def complexToPlane : ℂ →L[ℝ] PlaneCoord :=
  ContinuousLinearMap.pi fun i =>
    Fin.cases Complex.reCLM (fun _ => Complex.imCLM) i

private lemma complexToPlane_apply_chart (B : CompactNormalizedBundle Γ.N A ι) (a : A) (z : Γ.N) :
    complexToPlane (((B.S.chart a z 0 : ℝ) : ℂ) + ((B.S.chart a z 1 : ℝ) : ℂ) * Complex.I) =
      B.S.chart a z := by
  ext i
  fin_cases i
  · show Complex.reCLM (((B.S.chart a z 0 : ℝ) : ℂ) + ((B.S.chart a z 1 : ℝ) : ℂ) * Complex.I) =
      B.S.chart a z 0
    simp
  · show Complex.imCLM (((B.S.chart a z 0 : ℝ) : ℂ) + ((B.S.chart a z 1 : ℝ) : ℂ) * Complex.I) =
      B.S.chart a z 1
    simp

private lemma contMDiffOn_chart_planeCoord (B : CompactNormalizedBundle Γ.N A ι)
    (hB : HolomorphicCharts Γ B) (K : ConnectedComponents Γ.N) (a : A)
    {U : Set (Piece ℂ K)} (hU : ∀ q ∈ U, q.val ∈ (B.S.chart a).source) :
    ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, PlaneCoord) ∞ (fun q : Piece ℂ K => B.S.chart a q.val) U := by
  have h1 : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞
      (fun z : Γ.N => ((B.S.chart a z 0 : ℝ) : ℂ) + ((B.S.chart a z 1 : ℝ) : ℂ) * Complex.I)
      (B.S.chart a).source :=
    contMDiffOn_real_of_complexOn (hB a).2.1
  have hval : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (Subtype.val : Piece ℂ K → Γ.N) U :=
    contMDiffOn_real_of_complexOn (contMDiff_subtype_val (I := 𝓘(ℂ, ℂ))).contMDiffOn
  have h2 : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞
      (fun q : Piece ℂ K => ((B.S.chart a q.val 0 : ℝ) : ℂ) +
        ((B.S.chart a q.val 1 : ℝ) : ℂ) * Complex.I) U :=
    h1.comp hval hU
  have h3 : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, PlaneCoord) ∞
      (fun q : Piece ℂ K => complexToPlane (((B.S.chart a q.val 0 : ℝ) : ℂ) +
        ((B.S.chart a q.val 1 : ℝ) : ℂ) * Complex.I)) U :=
    complexToPlane.contDiff.contMDiff.comp_contMDiffOn h2
  exact h3.congr fun q _ => (complexToPlane_apply_chart B a q.val).symm

private lemma contMDiffOn_of_chart_contDiffOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (B : CompactNormalizedBundle Γ.N A ι) (hB : HolomorphicCharts Γ B)
    (K : ConnectedComponents Γ.N) (a : A) {U : Set (Piece ℂ K)}
    (hU : ∀ q ∈ U, q.val ∈ (B.S.chart a).source)
    {F : PlaneCoord → E} (hF : ContDiffOn ℝ ∞ F (B.S.chart a).target) :
    ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ (fun q : Piece ℂ K => F (B.S.chart a q.val)) U :=
  hF.contMDiffOn.comp (contMDiffOn_chart_planeCoord B hB K a hU)
    fun q hq => (B.S.chart a).map_source (hU q hq)

private lemma contMDiffOn_J_mulVec (B : CompactNormalizedBundle Γ.N A ι)
    (hB : HolomorphicCharts Γ B) (K : ConnectedComponents Γ.N) (a : A) {U : Set (Piece ℂ K)}
    (hU : ∀ q ∈ U, q.val ∈ (B.S.chart a).source)
    {x : Piece ℂ K → (ι → ℝ)} (hx : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ι → ℝ) ∞ x U) :
    ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ι → ℝ) ∞
      (fun q : Piece ℂ K => (B.J.J a (B.S.chart a q.val)).mulVec (x q)) U := by
  rw [contMDiffOn_pi_space]
  intro i
  refine contMDiffOn_finset_sum Finset.univ fun j _ => ?_
  have hJij : ContDiffOn ℝ ∞ (fun y => B.J.J a y i j) (B.S.chart a).target := by
    rw [contDiffOn_infty]
    intro m
    exact contDiffOn_pi.mp (contDiffOn_pi.mp (B.J.smooth m a) i) j
  have hJ : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞
      (fun q : Piece ℂ K => B.J.J a (B.S.chart a q.val) i j) U :=
    contMDiffOn_of_chart_contDiffOn B hB K a hU hJij
  have hxj : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ (fun q : Piece ℂ K => x q j) U :=
    (contMDiffOn_pi_space.mp hx) j
  exact hJ.mul hxj

private lemma contMDiffOn_cSmul (B : CompactNormalizedBundle Γ.N A ι) (hB : HolomorphicCharts Γ B)
    (K : ConnectedComponents Γ.N) (a : A) {U : Set (Piece ℂ K)}
    (hU : ∀ q ∈ U, q.val ∈ (B.S.chart a).source)
    {f : Piece ℂ K → ℂ} (hf : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f U)
    {x : Piece ℂ K → (ι → ℝ)} (hx : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ι → ℝ) ∞ x U) :
    ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ι → ℝ) ∞
      (fun q : Piece ℂ K => cSmul (B.J.J a (B.S.chart a q.val)) (f q) (x q)) U := by
  have hre : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ (fun q => (f q).re) U :=
    Complex.reCLM.contDiff.contMDiff.comp_contMDiffOn hf
  have him : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ (fun q => (f q).im) U :=
    Complex.imCLM.contDiff.contMDiff.comp_contMDiffOn hf
  exact (hre.smul hx).add (him.smul (contMDiffOn_J_mulVec B hB K a hU hx))

private lemma contMDiffOn_section (B : CompactNormalizedBundle Γ.N A ι)
    (hB : HolomorphicCharts Γ B) (K : ConnectedComponents Γ.N) (a : A) {U : Set (Piece ℂ K)}
    (hU : ∀ q ∈ U, q.val ∈ (B.S.chart a).source) (s : SmoothSection Γ B) :
    ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ι → ℝ) ∞ (fun q : Piece ℂ K => s.val a q.val) U := by
  have h := contMDiffOn_of_chart_contDiffOn B hB K a hU (s.smooth a)
  exact h.congr fun q hq => by rw [(B.S.chart a).left_inv (hU q hq)]

private lemma contMDiffOn_trans_mulVec (B : CompactNormalizedBundle Γ.N A ι)
    (hB : HolomorphicCharts Γ B) (K : ConnectedComponents Γ.N) (a b : A) {U : Set (Piece ℂ K)}
    (hUa : ∀ q ∈ U, q.val ∈ (B.S.chart a).source)
    (hUb : ∀ q ∈ U, q.val ∈ (B.S.chart b).source)
    {x : Piece ℂ K → (ι → ℝ)} (hx : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ι → ℝ) ∞ x U) :
    ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ι → ℝ) ∞
      (fun q : Piece ℂ K => (B.T.trans a b q.val).mulVec (x q)) U := by
  rw [contMDiffOn_pi_space]
  intro i
  refine contMDiffOn_finset_sum Finset.univ fun j _ => ?_
  have hTij : ContDiffOn ℝ ∞
      (fun y => B.T.trans a b ((B.S.chart a).symm y) i j) (B.S.overlap a b) := by
    rw [contDiffOn_infty]
    intro m
    exact contDiffOn_pi.mp (contDiffOn_pi.mp (B.smoothT m a b) i) j
  have hmap : Set.MapsTo (fun q : Piece ℂ K => B.S.chart a q.val) U (B.S.overlap a b) := by
    intro q hq
    refine ⟨(B.S.chart a).map_source (hUa q hq), ?_⟩
    change (B.S.chart a).symm (B.S.chart a q.val) ∈ (B.S.chart b).source
    rw [(B.S.chart a).left_inv (hUa q hq)]
    exact hUb q hq
  have hT : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞
      (fun q : Piece ℂ K => B.T.trans a b q.val i j) U := by
    have hc := hTij.contMDiffOn.comp (contMDiffOn_chart_planeCoord B hB K a hUa) hmap
    exact hc.congr fun q hq => by simp only [Function.comp_apply, (B.S.chart a).left_inv (hUa q hq)]
  exact hT.mul ((contMDiffOn_pi_space.mp hx) j)

end Smoothness

private theorem proved_from_parts
    (h1 : HermitianRankReduction)
    (h2 : LineBundleTransverseSection)
    (h3 : LocalDiscNormalForm) :
    FrameExistence := by
  intro Γ A ι _ _ _ B hB n hdim
  cases n with
  | zero =>
    have hcard : Fintype.card ι = 0 := by
      simpa [Module.finrank_pi_fintype] using hdim
    haveI : IsEmpty ι := Fintype.card_eq_zero_iff.mp hcard
    refine ⟨fun _ _ => 0, fun _ _ _ => 0, ?_⟩
    intro K p
    obtain ⟨a, ha⟩ := B.S.cover p.val
    let U : Set (Piece ℂ K) :=
      (chartAt ℂ p).source ∩ (Subtype.val ⁻¹' (B.S.chart a).source)
    have hUopen : IsOpen U :=
      (chartAt ℂ p).open_source.inter ((hB a).1.preimage continuous_subtype_val)
    let e0 : (Fin 0 → ℂ) ≃ₗ[ℝ] (ι → ℝ) :=
      { toFun := fun _ => 0
        invFun := fun _ => 0
        map_add' := fun _ _ => by simp
        map_smul' := fun _ _ => by simp
        left_inv := fun v => funext fun j => Fin.elim0 j
        right_inv := fun v => funext fun i => isEmptyElim i }
    refine ⟨a, U, fun _ => e0, hUopen, ⟨mem_chart_source ℂ p, ha⟩, Set.inter_subset_left,
      fun q hq => hq.2, fun v => contMDiffOn_const, fun q _ v => funext fun i => isEmptyElim i,
      fun _ _ _ _ => rfl, fun _ _ _ _ _ _ => funext fun i => isEmptyElim i⟩
  | succ m =>
    obtain ⟨s, L, hsplit⟩ := h1 Γ B hB m hdim
    obtain ⟨σ, Z, hZfin, hσL, hσZ, a₀, R, u, f, hloc, hdisj⟩ := h2 Γ B hB L
    have hnorm : ∀ (K : ConnectedComponents Γ.N) (p : Piece ℂ K) (hp : p.val ∈ Z),
        ∃ (k : ℤ) (r₁ r₂ : ℝ) (g : ℂ → ℂ),
          (k = 1 ∨ k = -1) ∧
          0 < r₁ ∧ r₁ < r₂ ∧ r₂ < R p hp ∧
          ContDiffOn ℝ ∞ g (Metric.ball 0 (R p hp) \ {0}) ∧
          (∀ t ∈ Metric.ball 0 (R p hp), r₂ ≤ ‖t‖ → g t = f p hp t) ∧
          (∀ t ∈ Metric.ball 0 (R p hp), t ≠ 0 → g t ≠ 0) ∧
          (∀ t ∈ Metric.ball 0 r₁, t ≠ 0 → g t = t ^ k) := by
      intro K p hp
      have hlp := hloc K p hp
      exact h3 (R p hp) hlp.1 (f p hp) hlp.2.2.2.2.2.2.1 hlp.2.2.2.2.2.2.2.1
        hlp.2.2.2.2.2.2.2.2.1 hlp.2.2.2.2.2.2.2.2.2.1
    let kZ : ∀ {K : ConnectedComponents Γ.N} (p : Piece ℂ K), p.val ∈ Z → ℤ :=
      fun p hp => (hnorm _ p hp).choose
    let r₁Z : ∀ {K : ConnectedComponents Γ.N} (p : Piece ℂ K), p.val ∈ Z → ℝ :=
      fun p hp => (hnorm _ p hp).choose_spec.choose
    let r₂Z : ∀ {K : ConnectedComponents Γ.N} (p : Piece ℂ K), p.val ∈ Z → ℝ :=
      fun p hp => (hnorm _ p hp).choose_spec.choose_spec.choose
    let gZ : ∀ {K : ConnectedComponents Γ.N} (p : Piece ℂ K), p.val ∈ Z → ℂ → ℂ :=
      fun p hp => (hnorm _ p hp).choose_spec.choose_spec.choose_spec.choose
    have hgZ_spec : ∀ (K : ConnectedComponents Γ.N) (p : Piece ℂ K) (hp : p.val ∈ Z),
        (kZ p hp = 1 ∨ kZ p hp = -1) ∧
        0 < r₁Z p hp ∧ r₁Z p hp < r₂Z p hp ∧ r₂Z p hp < R p hp ∧
        ContDiffOn ℝ ∞ (gZ p hp) (Metric.ball 0 (R p hp) \ {0}) ∧
        (∀ t ∈ Metric.ball 0 (R p hp), r₂Z p hp ≤ ‖t‖ → gZ p hp t = f p hp t) ∧
        (∀ t ∈ Metric.ball 0 (R p hp), t ≠ 0 → gZ p hp t ≠ 0) ∧
        (∀ t ∈ Metric.ball 0 (r₁Z p hp), t ≠ 0 → gZ p hp t = t ^ kZ p hp) :=
      fun K p hp => (hnorm K p hp).choose_spec.choose_spec.choose_spec.choose_spec
    let V : ∀ {K : ConnectedComponents Γ.N} (p : Piece ℂ K), p.val ∈ Z → Set (Piece ℂ K) :=
      fun p hp => (chartAt ℂ p).source ∩ (chartAt ℂ p) ⁻¹' Metric.ball (chartAt ℂ p p) (R p hp)
    have hV_open : ∀ (K : ConnectedComponents Γ.N) (p : Piece ℂ K) (hp : p.val ∈ Z),
        IsOpen (V p hp) := fun K p hp =>
      (chartAt ℂ p).continuousOn_toFun.isOpen_inter_preimage
        (chartAt ℂ p).open_source Metric.isOpen_ball
    let dLast : ∀ K : ConnectedComponents Γ.N, Piece ℂ K →₀ ℤ := fun K =>
      Finsupp.onFinset (hZfin.preimage Subtype.val_injective.injOn).toFinset
        (fun p => if hp : p.val ∈ Z then kZ p hp else 0)
        (fun p hp => by
          rw [Set.Finite.mem_toFinset]
          by_contra hnot
          exact hp (dif_neg hnot))
    let d : Divisors Γ (m + 1) := fun K j =>
      if j = Fin.last m then dLast K else 0
    let inDisc (b : A) (z : Γ.N) : Prop :=
      let K : ConnectedComponents Γ.N := (z : ConnectedComponents Γ.N)
      let q : Piece ℂ K := ⟨z, rfl⟩
      ∃ (p : Piece ℂ K) (hp : p.val ∈ Z), q ∈ V p hp ∧ q ≠ p
    let σ' : A → Γ.N → (ι → ℝ) := fun b z =>
      if h : inDisc b z then
        let K : ConnectedComponents Γ.N := (z : ConnectedComponents Γ.N)
        let q : Piece ℂ K := ⟨z, rfl⟩
        let p := h.choose
        let hp := h.choose_spec.choose
        (B.T.trans (a₀ p hp) b z).mulVec
          (cSmul (B.J.J (a₀ p hp) (B.S.chart (a₀ p hp) z))
            (gZ p hp (chartAt ℂ p q - chartAt ℂ p p)) (u p hp q))
      else
        σ.val b z
    have hσ'_in_disc : ∀ (K : ConnectedComponents Γ.N) (p : Piece ℂ K) (hp : p.val ∈ Z)
        (q : Piece ℂ K), q ∈ V p hp → q ≠ p → ∀ b,
        σ' b q.val = (B.T.trans (a₀ p hp) b q.val).mulVec
          (cSmul (B.J.J (a₀ p hp) (B.S.chart (a₀ p hp) q.val))
            (gZ p hp (chartAt ℂ p q - chartAt ℂ p p)) (u p hp q)) := by
      intro K p hp q hqV hqp b
      rcases q with ⟨z, rfl⟩
      have hin : inDisc b z := ⟨p, hp, hqV, hqp⟩
      simp only [σ', dif_pos hin]
      set p' := hin.choose
      set hp' := hin.choose_spec.choose
      have hqV' : (⟨z, rfl⟩ : Piece ℂ _) ∈ V p' hp' := hin.choose_spec.choose_spec.1
      have heq : p' = p := by
        by_contra hne
        exact Set.disjoint_left.mp (hdisj _ p' p hp' hp hne) hqV' hqV
      subst heq
      rfl
    have hσ'_eq_σ : ∀ (K : ConnectedComponents Γ.N) (q : Piece ℂ K) (b : A),
        q.val ∈ (B.S.chart b).source →
        (∀ (p : Piece ℂ K) (hp : p.val ∈ Z), q ∈ V p hp →
          q ≠ p ∧ r₂Z p hp ≤ ‖chartAt ℂ p q - chartAt ℂ p p‖) →
        σ' b q.val = σ.val b q.val := by
      intro K q b hb hall
      rcases q with ⟨z, rfl⟩
      by_cases hin : inDisc b z
      · set p := hin.choose
        set hp := hin.choose_spec.choose
        have hqV : (⟨z, rfl⟩ : Piece ℂ _) ∈ V p hp := hin.choose_spec.choose_spec.1
        have hqp : (⟨z, rfl⟩ : Piece ℂ _) ≠ p := hin.choose_spec.choose_spec.2
        rw [hσ'_in_disc _ p hp ⟨z, rfl⟩ hqV hqp b]
        have hr2 := (hall p hp hqV).2
        have hball : chartAt ℂ p ⟨z, rfl⟩ - chartAt ℂ p p ∈ Metric.ball 0 (R p hp) := by
          simpa [Metric.mem_ball, dist_eq_norm] using hqV.2
        rw [(hgZ_spec _ p hp).2.2.2.2.2.1 _ hball hr2]
        have hlocp := hloc _ p hp
        rw [← hlocp.2.2.2.2.2.2.2.2.2.2 ⟨z, rfl⟩ hqV]
        exact (σ.compat (a₀ p hp) b z (hlocp.2.2.1 ⟨z, rfl⟩ hqV) hb).symm
      · simp only [σ', dif_neg hin]
    have hσ'_props : ∀ (K : ConnectedComponents Γ.N) (q : Piece ℂ K), q.val ∉ Z →
        (∀ a b, q.val ∈ (B.S.chart a).source → q.val ∈ (B.S.chart b).source →
          σ' b q.val = (B.T.trans a b q.val).mulVec (σ' a q.val)) ∧
        (∀ a, q.val ∈ (B.S.chart a).source →
          (L.proj a q.val).mulVec (σ' a q.val) = σ' a q.val ∧ σ' a q.val ≠ 0) := by
      intro K q hqZ
      by_cases hex : ∃ (p : Piece ℂ K) (hp : p.val ∈ Z), q ∈ V p hp
      · obtain ⟨p, hp, hqV⟩ := hex
        have hqp : q ≠ p := fun h => hqZ (h ▸ hp)
        have hlocp := hloc K p hp
        have ha₀ : q.val ∈ (B.S.chart (a₀ p hp)).source := hlocp.2.2.1 q hqV
        have ht0 : chartAt ℂ p q - chartAt ℂ p p ≠ 0 := by
          intro h0
          apply hqp
          exact (chartAt ℂ p).injOn hqV.1 (mem_chart_source ℂ p) (sub_eq_zero.mp h0)
        have hball : chartAt ℂ p q - chartAt ℂ p p ∈ Metric.ball 0 (R p hp) := by
          simpa [Metric.mem_ball, dist_eq_norm] using hqV.2
        have hgne : gZ p hp (chartAt ℂ p q - chartAt ℂ p p) ≠ 0 :=
          (hgZ_spec K p hp).2.2.2.2.2.2.1 _ hball ht0
        have hJsq : B.J.J (a₀ p hp) (B.S.chart (a₀ p hp) q.val) *
            B.J.J (a₀ p hp) (B.S.chart (a₀ p hp) q.val) = -1 :=
          B.J.sq (a₀ p hp) (B.S.chart (a₀ p hp) q.val) ((B.S.chart (a₀ p hp)).map_source ha₀)
        have hu_props := hlocp.2.2.2.2.2.1 q hqV
        have hcne : cSmul (B.J.J (a₀ p hp) (B.S.chart (a₀ p hp) q.val))
            (gZ p hp (chartAt ℂ p q - chartAt ℂ p p)) (u p hp q) ≠ 0 :=
          fun h0 => hgne (cSmul_eq_zero_of_ne _ hJsq hu_props.2 h0)
        refine ⟨fun a b ha hb => ?_, fun a ha => ?_⟩
        · rw [hσ'_in_disc K p hp q hqV hqp a, hσ'_in_disc K p hp q hqV hqp b,
            Matrix.mulVec_mulVec, B.T.trans_comp (a₀ p hp) a b q.val ha₀ ha hb]
        · rw [hσ'_in_disc K p hp q hqV hqp a]
          refine ⟨?_, ?_⟩
          · rw [Matrix.mulVec_mulVec, L.compat (a₀ p hp) a q.val ha₀ ha, ← Matrix.mulVec_mulVec]
            rw [trans_cSmul _ _ _ (L.commJ (a₀ p hp) q.val ha₀), hu_props.1]
          · intro h0
            have h1 := congrArg (B.T.trans a (a₀ p hp) q.val).mulVec h0
            rw [Matrix.mulVec_zero, Matrix.mulVec_mulVec,
              B.T.trans_comp (a₀ p hp) a (a₀ p hp) q.val ha₀ ha ha₀,
              B.T.trans_self (a₀ p hp) q.val ha₀, Matrix.one_mulVec] at h1
            exact hcne h1
      · rcases q with ⟨z, rfl⟩
        have hnot : ∀ b, ¬ inDisc b z := fun b hin =>
          hex ⟨hin.choose, hin.choose_spec.choose, hin.choose_spec.choose_spec.1⟩
        refine ⟨fun a b ha hb => ?_, fun a ha => ?_⟩
        · simp only [σ', dif_neg (hnot a), dif_neg (hnot b)]
          exact σ.compat a b z ha hb
        · simp only [σ', dif_neg (hnot a)]
          exact ⟨hσL a z ha, fun h0 => hqZ ((hσZ a z ha).mp h0)⟩
    let τ : FrameFamily Γ A ι (m + 1) := fun b z v =>
      (∑ j : Fin m, cSmul (B.J.J b (B.S.chart b z)) (v j.castSucc) ((s j).val b z)) +
        cSmul (B.J.J b (B.S.chart b z)) (v (Fin.last m)) (σ' b z)
    refine ⟨d, τ, ?_⟩
    intro K p
    by_cases hpZ : p.val ∈ Z
    · have hlocp := hloc K p hpZ
      have hgp := hgZ_spec K p hpZ
      let a := a₀ p hpZ
      let U : Set (Piece ℂ K) :=
        (chartAt ℂ p).source ∩ (chartAt ℂ p) ⁻¹' Metric.ball (chartAt ℂ p p) (r₁Z p hpZ)
      have hU_open : IsOpen U :=
        (chartAt ℂ p).continuousOn_toFun.isOpen_inter_preimage
          (chartAt ℂ p).open_source Metric.isOpen_ball
      have hU_sub_V : U ⊆ V p hpZ := by
        intro q hq
        exact ⟨hq.1, Metric.ball_subset_ball (hgp.2.2.1.trans hgp.2.2.2.1).le hq.2⟩
      have hUa : ∀ q ∈ U, q.val ∈ (B.S.chart a).source :=
        fun q hq => hlocp.2.2.1 q (hU_sub_V hq)
      have hpU : p ∈ U := ⟨mem_chart_source ℂ p, Metric.mem_ball_self hgp.2.1⟩
      let e : Piece ℂ K → ((Fin (m + 1) → ℂ) ≃ₗ[ℝ] (ι → ℝ)) := fun q =>
        if hq : q ∈ U then
          mkFrameEquiv (B.J.J a (B.S.chart a q.val)) (L.proj a q.val)
            (B.J.sq a _ ((B.S.chart a).map_source (hUa q hq)))
            (L.commJ a q.val (hUa q hq)) hdim
            (fun j => (s j).val a q.val) (u p hpZ q)
            (hlocp.2.2.2.2.2.1 q (hU_sub_V hq)).1
            (hlocp.2.2.2.2.2.1 q (hU_sub_V hq)).2
            (hsplit a q.val (hUa q hq)).2
        else
          mkFrameEquiv (B.J.J a (B.S.chart a p.val)) (L.proj a p.val)
            (B.J.sq a _ ((B.S.chart a).map_source (hUa p hpU)))
            (L.commJ a p.val (hUa p hpU)) hdim
            (fun j => (s j).val a p.val) (u p hpZ p)
            (hlocp.2.2.2.2.2.1 p (hU_sub_V hpU)).1
            (hlocp.2.2.2.2.2.1 p (hU_sub_V hpU)).2
            (hsplit a p.val (hUa p hpU)).2
      have he_apply : ∀ q ∈ U, ∀ v : Fin (m + 1) → ℂ,
          e q v = (∑ j : Fin m, cSmul (B.J.J a (B.S.chart a q.val)) (v j.castSucc)
            ((s j).val a q.val)) +
            cSmul (B.J.J a (B.S.chart a q.val)) (v (Fin.last m)) (u p hpZ q) := by
        intro q hq v
        simp only [e, dif_pos hq, mkFrameEquiv, LinearEquiv.ofBijective_apply,
          LinearMap.coe_mk, AddHom.coe_mk]
      refine ⟨a, U, e, hU_open, hpU, Set.inter_subset_left, hUa, ?_, ?_, ?_, ?_⟩
      · intro v
        have hsm : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ι → ℝ) ∞
            (fun q : Piece ℂ K =>
              (∑ j : Fin m, cSmul (B.J.J a (B.S.chart a q.val)) (v j.castSucc)
                ((s j).val a q.val)) +
              cSmul (B.J.J a (B.S.chart a q.val)) (v (Fin.last m)) (u p hpZ q)) U := by
          refine (contMDiffOn_finset_sum Finset.univ fun j _ => ?_).add ?_
          · exact contMDiffOn_cSmul B hB K a hUa contMDiffOn_const
              (contMDiffOn_section B hB K a hUa (s j))
          · exact contMDiffOn_cSmul B hB K a hUa contMDiffOn_const
              (hlocp.2.2.2.2.1.mono hU_sub_V)
        exact hsm.congr fun q hq => he_apply q hq v
      · intro q hq v
        rw [he_apply q hq (Complex.I • v), he_apply q hq v, Matrix.mulVec_add, mulVec_finset_sum]
        have hJsq := B.J.sq a _ ((B.S.chart a).map_source (hUa q hq))
        congr 1
        · refine Finset.sum_congr rfl fun j _ => ?_
          rw [mulVec_cSmul _ hJsq]; rfl
        · rw [mulVec_cSmul _ hJsq]; rfl
      · intro q hq hqp j
        by_cases hj : j = Fin.last m
        · simp only [d, if_pos hj, dLast, Finsupp.onFinset_apply]
          have hqnotZ : q.val ∉ Z := fun h => hqp (hlocp.2.2.2.1 q (hU_sub_V hq) h)
          exact dif_neg hqnotZ
        · simp [d, if_neg hj]
      · intro q hq hqp_or b hb v
        have hqp : q ≠ p := by
          rcases hqp_or with h | hall
          · exact h
          · exfalso
            have h0 : d K (Fin.last m) p = 0 := hall (Fin.last m)
            simp only [d, if_pos rfl, dLast, Finsupp.onFinset_apply, dif_pos hpZ] at h0
            rcases hgp.1 with h1 | h1 <;> omega
        have hqV := hU_sub_V hq
        rw [he_apply q hq]
        simp only [τ, Matrix.mulVec_add, mulVec_finset_sum]
        have hcomm : B.T.trans a b q.val * B.J.J a (B.S.chart a q.val) =
            B.J.J b (B.S.chart b q.val) * B.T.trans a b q.val := by
          have hov : B.S.chart a q.val ∈ B.S.overlap a b := by
            refine ⟨(B.S.chart a).map_source (hUa q hq), ?_⟩
            change (B.S.chart a).symm (B.S.chart a q.val) ∈ (B.S.chart b).source
            rw [(B.S.chart a).left_inv (hUa q hq)]
            exact hb
          have hc := B.J.commute a b (B.S.chart a q.val) hov
          simpa [ChartSystem.change, (B.S.chart a).left_inv (hUa q hq)] using hc
        congr 1
        · refine Finset.sum_congr rfl fun j _ => ?_
          have hdj : d K j.castSucc p = 0 := by simp [d, (Fin.castSucc_lt_last j).ne]
          rw [hdj, zpow_zero, one_mul, trans_cSmul _ _ _ hcomm,
            (s j).compat a b q.val (hUa q hq) hb]
        · have hdl : d K (Fin.last m) p = kZ p hpZ := by
            simp [d, dLast, Finsupp.onFinset_apply, dif_pos hpZ]
          rw [hdl, hσ'_in_disc K p hpZ q hqV hqp b]
          have htball : chartAt ℂ p q - chartAt ℂ p p ∈ Metric.ball 0 (r₁Z p hpZ) := by
            simpa [Metric.mem_ball, dist_eq_norm] using hq.2
          have htne : chartAt ℂ p q - chartAt ℂ p p ≠ 0 := by
            intro h0
            apply hqp
            exact (chartAt ℂ p).injOn hq.1 (mem_chart_source ℂ p) (sub_eq_zero.mp h0)
          rw [hgp.2.2.2.2.2.2.2 _ htball htne]
          rw [trans_cSmul _ _ _ hcomm, trans_cSmul _ _ _ hcomm,
            ← cSmul_mul _ (B.J.sq b _ ((B.S.chart b).map_source hb)), mul_comm]
    · obtain ⟨a, ha⟩ := B.S.cover p.val
      by_cases hex : ∃ (p₀ : Piece ℂ K) (hp₀ : p₀.val ∈ Z), p ∈ V p₀ hp₀
      · obtain ⟨p₀, hp₀, hpV⟩ := hex
        have hpp₀ : p ≠ p₀ := fun h => hpZ (h ▸ hp₀)
        have hloc0 := hloc K p₀ hp₀
        have hg0 := hgZ_spec K p₀ hp₀
        let U : Set (Piece ℂ K) :=
          (chartAt ℂ p).source ∩ (Subtype.val ⁻¹' (B.S.chart a).source) ∩
            (V p₀ hp₀ \ {p₀})
        have hU_open : IsOpen U :=
          ((chartAt ℂ p).open_source.inter ((hB a).1.preimage continuous_subtype_val)).inter
            ((hV_open K p₀ hp₀).sdiff isClosed_singleton)
        have hpU : p ∈ U := ⟨⟨mem_chart_source ℂ p, ha⟩, hpV, hpp₀⟩
        have hUa : ∀ q ∈ U, q.val ∈ (B.S.chart a).source := fun q hq => hq.1.2
        have hU_notZ : ∀ q ∈ U, q.val ∉ Z := fun q hq hqZ =>
          hq.2.2 (hloc0.2.2.2.1 q hq.2.1 hqZ)
        let e : Piece ℂ K → ((Fin (m + 1) → ℂ) ≃ₗ[ℝ] (ι → ℝ)) := fun q =>
          if hq : q ∈ U then
            mkFrameEquiv (B.J.J a (B.S.chart a q.val)) (L.proj a q.val)
              (B.J.sq a _ ((B.S.chart a).map_source (hUa q hq)))
              (L.commJ a q.val (hUa q hq)) hdim
              (fun j => (s j).val a q.val) (σ' a q.val)
              ((hσ'_props K q (hU_notZ q hq)).2 a (hUa q hq)).1
              ((hσ'_props K q (hU_notZ q hq)).2 a (hUa q hq)).2
              (hsplit a q.val (hUa q hq)).2
          else
            mkFrameEquiv (B.J.J a (B.S.chart a p.val)) (L.proj a p.val)
              (B.J.sq a _ ((B.S.chart a).map_source (hUa p hpU)))
              (L.commJ a p.val (hUa p hpU)) hdim
              (fun j => (s j).val a p.val) (σ' a p.val)
              ((hσ'_props K p hpZ).2 a ha).1
              ((hσ'_props K p hpZ).2 a ha).2
              (hsplit a p.val ha).2
        have he_apply : ∀ q ∈ U, ∀ v : Fin (m + 1) → ℂ,
            e q v = (∑ j : Fin m, cSmul (B.J.J a (B.S.chart a q.val)) (v j.castSucc)
              ((s j).val a q.val)) +
              cSmul (B.J.J a (B.S.chart a q.val)) (v (Fin.last m)) (σ' a q.val) := by
          intro q hq v
          simp only [e, dif_pos hq, mkFrameEquiv, LinearEquiv.ofBijective_apply,
            LinearMap.coe_mk, AddHom.coe_mk]
        have hσ'_sm : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ι → ℝ) ∞ (fun q : Piece ℂ K => σ' a q.val) U := by
          have hUa₀ : ∀ q ∈ U, q.val ∈ (B.S.chart (a₀ p₀ hp₀)).source :=
            fun q hq => hloc0.2.2.1 q hq.2.1
          have ht_sm : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞
              (fun q : Piece ℂ K => chartAt ℂ p₀ q - chartAt ℂ p₀ p₀) U := by
            have hch : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (chartAt ℂ p₀) (chartAt ℂ p₀).source :=
              contMDiffOn_real_of_complexOn (contMDiffOn_chart (I := 𝓘(ℂ, ℂ)) (x := p₀))
            exact (hch.mono (fun q hq => hq.2.1.1)).sub contMDiffOn_const
          have ht_map : Set.MapsTo (fun q : Piece ℂ K => chartAt ℂ p₀ q - chartAt ℂ p₀ p₀)
              U (Metric.ball 0 (R p₀ hp₀) \ {0}) := by
            intro q hq
            refine ⟨by simpa [Metric.mem_ball, dist_eq_norm] using hq.2.1.2, ?_⟩
            intro h0
            exact hq.2.2 ((chartAt ℂ p₀).injOn hq.2.1.1 (mem_chart_source ℂ p₀) (sub_eq_zero.mp h0))
          have hg_sm : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞
              (fun q : Piece ℂ K => gZ p₀ hp₀ (chartAt ℂ p₀ q - chartAt ℂ p₀ p₀)) U :=
            hg0.2.2.2.2.1.contMDiffOn.comp ht_sm ht_map
          have hu_sm : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ι → ℝ) ∞ (u p₀ hp₀) U :=
            hloc0.2.2.2.2.1.mono fun q hq => hq.2.1
          have hc_sm := contMDiffOn_cSmul B hB K (a₀ p₀ hp₀) hUa₀ hg_sm hu_sm
          have htr := contMDiffOn_trans_mulVec B hB K (a₀ p₀ hp₀) a hUa₀ hUa hc_sm
          exact htr.congr fun q hq => hσ'_in_disc K p₀ hp₀ q hq.2.1 hq.2.2 a
        refine ⟨a, U, e, hU_open, hpU, fun q hq => hq.1.1, hUa, ?_, ?_, ?_, ?_⟩
        · intro v
          have hsm := (contMDiffOn_finset_sum Finset.univ fun j _ =>
            contMDiffOn_cSmul B hB K a hUa (contMDiffOn_const (c := v j.castSucc))
              (contMDiffOn_section B hB K a hUa (s j))).add
            (contMDiffOn_cSmul B hB K a hUa (contMDiffOn_const (c := v (Fin.last m))) hσ'_sm)
          exact hsm.congr fun q hq => he_apply q hq v
        · intro q hq v
          rw [he_apply q hq (Complex.I • v), he_apply q hq v, Matrix.mulVec_add, mulVec_finset_sum]
          have hJsq := B.J.sq a _ ((B.S.chart a).map_source (hUa q hq))
          congr 1
          · refine Finset.sum_congr rfl fun j _ => ?_
            rw [mulVec_cSmul _ hJsq]; rfl
          · rw [mulVec_cSmul _ hJsq]; rfl
        · intro q hq _ j
          by_cases hj : j = Fin.last m
          · simp only [d, if_pos hj, dLast, Finsupp.onFinset_apply]
            exact dif_neg (hU_notZ q hq)
          · simp [d, if_neg hj]
        · intro q hq _ b hb v
          rw [he_apply q hq]
          simp only [τ, Matrix.mulVec_add, mulVec_finset_sum]
          have hcomm : B.T.trans a b q.val * B.J.J a (B.S.chart a q.val) =
              B.J.J b (B.S.chart b q.val) * B.T.trans a b q.val := by
            have hov : B.S.chart a q.val ∈ B.S.overlap a b := by
              refine ⟨(B.S.chart a).map_source (hUa q hq), ?_⟩
              change (B.S.chart a).symm (B.S.chart a q.val) ∈ (B.S.chart b).source
              rw [(B.S.chart a).left_inv (hUa q hq)]
              exact hb
            have hc := B.J.commute a b (B.S.chart a q.val) hov
            simpa [ChartSystem.change, (B.S.chart a).left_inv (hUa q hq)] using hc
          have hdp : ∀ j, d K j p = 0 := by
            intro j
            by_cases hj : j = Fin.last m
            · simp only [d, if_pos hj, dLast, Finsupp.onFinset_apply, dif_neg hpZ]
            · simp [d, if_neg hj]
          congr 1
          · refine Finset.sum_congr rfl fun j _ => ?_
            rw [hdp j.castSucc, zpow_zero, one_mul, trans_cSmul _ _ _ hcomm,
              (s j).compat a b q.val (hUa q hq) hb]
          · rw [hdp (Fin.last m), zpow_zero, one_mul, trans_cSmul _ _ _ hcomm,
              (hσ'_props K q (hU_notZ q hq)).1 a b (hUa q hq) hb]
      · let W : Set (Piece ℂ K) :=
          ⋃ p₀ ∈ (Subtype.val ⁻¹' Z : Set (Piece ℂ K)),
            if hp₀ : p₀.val ∈ Z then
              (chartAt ℂ p₀).symm '' Metric.closedBall (chartAt ℂ p₀ p₀) (r₂Z p₀ hp₀)
            else ∅
        have hW_closed : IsClosed W := by
          have hfin : (Subtype.val ⁻¹' Z : Set (Piece ℂ K)).Finite :=
            hZfin.preimage Subtype.val_injective.injOn
          refine hfin.isClosed_biUnion fun p₀ hp₀ => ?_
          have hp₀' : p₀.val ∈ Z := hp₀
          rw [dif_pos hp₀']
          have hloc0 := hloc K p₀ hp₀'
          have hg0 := hgZ_spec K p₀ hp₀'
          have hsub : Metric.closedBall (chartAt ℂ p₀ p₀) (r₂Z p₀ hp₀') ⊆ (chartAt ℂ p₀).target :=
            (Metric.closedBall_subset_ball hg0.2.2.2.1).trans hloc0.2.1
          exact ((isCompact_closedBall _ _).image_of_continuousOn
            ((chartAt ℂ p₀).continuousOn_symm.mono hsub)).isClosed
        have hp_notW : p ∉ W := by
          intro hpW
          simp only [W, Set.mem_iUnion, Set.mem_preimage] at hpW
          obtain ⟨p₀, hp₀, hmem⟩ := hpW
          rw [dif_pos hp₀] at hmem
          obtain ⟨w, hw, rfl⟩ := hmem
          have hloc0 := hloc K p₀ hp₀
          have hg0 := hgZ_spec K p₀ hp₀
          have hw_ball : w ∈ Metric.ball (chartAt ℂ p₀ p₀) (R p₀ hp₀) :=
            Metric.closedBall_subset_ball hg0.2.2.2.1 hw
          have hw_tgt : w ∈ (chartAt ℂ p₀).target := hloc0.2.1 hw_ball
          apply hex
          refine ⟨p₀, hp₀, (chartAt ℂ p₀).map_target hw_tgt, ?_⟩
          simpa [(chartAt ℂ p₀).right_inv hw_tgt] using hw_ball
        let U : Set (Piece ℂ K) :=
          (chartAt ℂ p).source ∩ (Subtype.val ⁻¹' (B.S.chart a).source) ∩ Wᶜ
        have hU_open : IsOpen U :=
          ((chartAt ℂ p).open_source.inter ((hB a).1.preimage continuous_subtype_val)).inter
            hW_closed.isOpen_compl
        have hpU : p ∈ U := ⟨⟨mem_chart_source ℂ p, ha⟩, hp_notW⟩
        have hUa : ∀ q ∈ U, q.val ∈ (B.S.chart a).source := fun q hq => hq.1.2
        have hU_notZ : ∀ q ∈ U, q.val ∉ Z := by
          intro q hq hqZ
          apply hq.2
          simp only [W, Set.mem_iUnion, Set.mem_preimage]
          refine ⟨q, hqZ, ?_⟩
          rw [dif_pos hqZ]
          refine ⟨chartAt ℂ q q, ?_, (chartAt ℂ q).left_inv (mem_chart_source ℂ q)⟩
          have hgq := hgZ_spec K q hqZ
          exact Metric.mem_closedBall_self (hgq.2.1.trans hgq.2.2.1).le
        have hσ'_eq_U : ∀ q ∈ U, σ' a q.val = σ.val a q.val := by
          intro q hq
          refine hσ'_eq_σ K q a (hUa q hq) fun p₀ hp₀ hqV => ?_
          have hqp₀ : q ≠ p₀ := fun h => hU_notZ q hq (h ▸ hp₀)
          refine ⟨hqp₀, ?_⟩
          by_contra hlt
          push_neg at hlt
          apply hq.2
          simp only [W, Set.mem_iUnion, Set.mem_preimage]
          refine ⟨p₀, hp₀, ?_⟩
          rw [dif_pos hp₀]
          refine ⟨chartAt ℂ p₀ q, ?_, (chartAt ℂ p₀).left_inv hqV.1⟩
          simpa [Metric.mem_closedBall, dist_eq_norm] using hlt.le
        let e : Piece ℂ K → ((Fin (m + 1) → ℂ) ≃ₗ[ℝ] (ι → ℝ)) := fun q =>
          if hq : q ∈ U then
            mkFrameEquiv (B.J.J a (B.S.chart a q.val)) (L.proj a q.val)
              (B.J.sq a _ ((B.S.chart a).map_source (hUa q hq)))
              (L.commJ a q.val (hUa q hq)) hdim
              (fun j => (s j).val a q.val) (σ' a q.val)
              ((hσ'_props K q (hU_notZ q hq)).2 a (hUa q hq)).1
              ((hσ'_props K q (hU_notZ q hq)).2 a (hUa q hq)).2
              (hsplit a q.val (hUa q hq)).2
          else
            mkFrameEquiv (B.J.J a (B.S.chart a p.val)) (L.proj a p.val)
              (B.J.sq a _ ((B.S.chart a).map_source (hUa p hpU)))
              (L.commJ a p.val (hUa p hpU)) hdim
              (fun j => (s j).val a p.val) (σ' a p.val)
              ((hσ'_props K p hpZ).2 a ha).1
              ((hσ'_props K p hpZ).2 a ha).2
              (hsplit a p.val ha).2
        have he_apply : ∀ q ∈ U, ∀ v : Fin (m + 1) → ℂ,
            e q v = (∑ j : Fin m, cSmul (B.J.J a (B.S.chart a q.val)) (v j.castSucc)
              ((s j).val a q.val)) +
              cSmul (B.J.J a (B.S.chart a q.val)) (v (Fin.last m)) (σ' a q.val) := by
          intro q hq v
          simp only [e, dif_pos hq, mkFrameEquiv, LinearEquiv.ofBijective_apply,
            LinearMap.coe_mk, AddHom.coe_mk]
        have hσ'_sm : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ι → ℝ) ∞ (fun q : Piece ℂ K => σ' a q.val) U :=
          (contMDiffOn_section B hB K a hUa σ).congr hσ'_eq_U
        refine ⟨a, U, e, hU_open, hpU, fun q hq => hq.1.1, hUa, ?_, ?_, ?_, ?_⟩
        · intro v
          have hsm := (contMDiffOn_finset_sum Finset.univ fun j _ =>
            contMDiffOn_cSmul B hB K a hUa (contMDiffOn_const (c := v j.castSucc))
              (contMDiffOn_section B hB K a hUa (s j))).add
            (contMDiffOn_cSmul B hB K a hUa (contMDiffOn_const (c := v (Fin.last m))) hσ'_sm)
          exact hsm.congr fun q hq => he_apply q hq v
        · intro q hq v
          rw [he_apply q hq (Complex.I • v), he_apply q hq v, Matrix.mulVec_add, mulVec_finset_sum]
          have hJsq := B.J.sq a _ ((B.S.chart a).map_source (hUa q hq))
          congr 1
          · refine Finset.sum_congr rfl fun j _ => ?_
            rw [mulVec_cSmul _ hJsq]; rfl
          · rw [mulVec_cSmul _ hJsq]; rfl
        · intro q hq _ j
          by_cases hj : j = Fin.last m
          · simp only [d, if_pos hj, dLast, Finsupp.onFinset_apply]
            exact dif_neg (hU_notZ q hq)
          · simp [d, if_neg hj]
        · intro q hq _ b hb v
          rw [he_apply q hq]
          simp only [τ, Matrix.mulVec_add, mulVec_finset_sum]
          have hcomm : B.T.trans a b q.val * B.J.J a (B.S.chart a q.val) =
              B.J.J b (B.S.chart b q.val) * B.T.trans a b q.val := by
            have hov : B.S.chart a q.val ∈ B.S.overlap a b := by
              refine ⟨(B.S.chart a).map_source (hUa q hq), ?_⟩
              change (B.S.chart a).symm (B.S.chart a q.val) ∈ (B.S.chart b).source
              rw [(B.S.chart a).left_inv (hUa q hq)]
              exact hb
            have hc := B.J.commute a b (B.S.chart a q.val) hov
            simpa [ChartSystem.change, (B.S.chart a).left_inv (hUa q hq)] using hc
          have hdp : ∀ j, d K j p = 0 := by
            intro j
            by_cases hj : j = Fin.last m
            · simp only [d, if_pos hj, dLast, Finsupp.onFinset_apply, dif_neg hpZ]
            · simp [d, if_neg hj]
          congr 1
          · refine Finset.sum_congr rfl fun j _ => ?_
            rw [hdp j.castSucc, zpow_zero, one_mul, trans_cSmul _ _ _ hcomm,
              (s j).compat a b q.val (hUa q hq) hb]
          · rw [hdp (Fin.last m), zpow_zero, one_mul, trans_cSmul _ _ _ hcomm,
              (hσ'_props K q (hU_notZ q hq)).1 a b (hUa q hq) hb]

theorem proved : FrameExistence :=
  proved_from_parts
    HermitianSplit.Basic.proved
    LineTransverse.Basic.proved
    LocalNormal.Basic.proved

end ImplicitAtlas.Impl.Full.GW.NormalizationIndexParts.FrameExistence.Basic
end

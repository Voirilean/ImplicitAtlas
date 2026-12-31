import ImplicitAtlas.Impl.Full.GW.NormalizationIndexParts.FrameExistence.HermitianSplit.SardSection

/-!
# Pardon B.5.2 — Hermitian metric and rank-reduction splitting (`HermitianRankReduction`)

Inductively extracts `m` smooth `g`-orthonormal complex-linearly-independent sections
`s : Fin m → SmoothSection Γ B` from a rank `2(m + 1)` complex vector bundle by repeatedly applying
`exists_nowhere_vanishing_section` to the orthogonal complement projection `P_k` of real rank
`2(m + 1 - k) ≥ 4` (for `k < m`), leaving a smooth complex line subbundle `L` with `L.proj = P_m`.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.GW.NormalizationIndexParts.FrameExistence.HermitianSplit.Basic

open scoped ContDiff BigOperators
open ImplicitAtlas.Full.EL ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.NodalIndex.FrameParts
open ImplicitAtlas.Impl.Full.GW.NormalizationIndexParts.FrameExistence.HermitianSplit

/-- Normalize a globally nowhere-vanishing smooth section `s` by `‖s‖_g⁻¹`. -/
def normalizeSection {Γ : NodalCurve} {A ι : Type} [Fintype A] [Fintype ι] [DecidableEq ι]
    {B : CompactNormalizedBundle Γ.N A ι} (g : HermitianMetric B)
    (s : SmoothSection Γ B) (hs_nz : ∀ a z, z ∈ (B.S.chart a).source → s.val a z ≠ 0) :
    SmoothSection Γ B where
  val a z := (Real.sqrt (g.inner a z (s.val a z) (s.val a z)))⁻¹ • s.val a z
  compat a b z ha hb := by
    dsimp only
    rw [Matrix.mulVec_smul, s.compat a b z ha hb, g.inner_trans ha hb]
  smooth a := by
    have hgs := contDiffOn_mulVec (g.smooth a) (s.smooth a)
    have hnormSq : ContDiffOn ℝ ∞ (fun y => g.inner a ((B.S.chart a).symm y)
        (s.val a ((B.S.chart a).symm y)) (s.val a ((B.S.chart a).symm y))) (B.S.chart a).target := by
      simp only [HermitianMetric.inner, dotProduct]
      refine ContDiffOn.sum fun k _ => ?_
      exact ((contDiffOn_pi.1 (s.smooth a)) k).mul ((contDiffOn_pi.1 hgs) k)
    have hpos : ∀ y ∈ (B.S.chart a).target,
        0 < g.inner a ((B.S.chart a).symm y) (s.val a ((B.S.chart a).symm y))
          (s.val a ((B.S.chart a).symm y)) := fun y hy =>
      g.inner_self_pos ((B.S.chart a).map_target hy)
        (hs_nz a _ ((B.S.chart a).map_target hy))
    have hsqrt : ContDiffOn ℝ ∞ (fun y => Real.sqrt (g.inner a ((B.S.chart a).symm y)
        (s.val a ((B.S.chart a).symm y)) (s.val a ((B.S.chart a).symm y)))) (B.S.chart a).target :=
      hnormSq.sqrt fun y hy => (hpos y hy).ne'
    have hinv := hsqrt.inv fun y hy => (Real.sqrt_pos.2 (hpos y hy)).ne'
    exact hinv.smul (s.smooth a)

lemma normalizeSection_val {Γ : NodalCurve} {A ι : Type} [Fintype A] [Fintype ι] [DecidableEq ι]
    {B : CompactNormalizedBundle Γ.N A ι} (g : HermitianMetric B)
    (s : SmoothSection Γ B) (hs_nz : ∀ a z, z ∈ (B.S.chart a).source → s.val a z ≠ 0)
    (a : A) (z : Γ.N) :
    (normalizeSection g s hs_nz).val a z =
      (Real.sqrt (g.inner a z (s.val a z) (s.val a z)))⁻¹ • s.val a z := rfl

private lemma normalizeSection_inner_self {Γ : NodalCurve} {A ι : Type} [Fintype A] [Fintype ι]
    [DecidableEq ι] {B : CompactNormalizedBundle Γ.N A ι} (g : HermitianMetric B)
    (s : SmoothSection Γ B) (hs_nz : ∀ a z, z ∈ (B.S.chart a).source → s.val a z ≠ 0)
    {a : A} {z : Γ.N} (hz : z ∈ (B.S.chart a).source) :
    g.inner a z ((normalizeSection g s hs_nz).val a z) ((normalizeSection g s hs_nz).val a z) = 1 := by
  have hpos : 0 < g.inner a z (s.val a z) (s.val a z) := g.inner_self_pos hz (hs_nz a z hz)
  have hne : Real.sqrt (g.inner a z (s.val a z) (s.val a z)) ≠ 0 := (Real.sqrt_pos.2 hpos).ne'
  rw [normalizeSection_val]
  unfold HermitianMetric.inner
  rw [Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]
  change (Real.sqrt (g.inner a z (s.val a z) (s.val a z)))⁻¹ *
      ((Real.sqrt (g.inner a z (s.val a z) (s.val a z)))⁻¹ *
        g.inner a z (s.val a z) (s.val a z)) = 1
  set r := g.inner a z (s.val a z) (s.val a z)
  calc (Real.sqrt r)⁻¹ * ((Real.sqrt r)⁻¹ * r)
      = ((Real.sqrt r)⁻¹ * (Real.sqrt r)⁻¹) * r := (mul_assoc _ _ _).symm
    _ = ((Real.sqrt r)⁻¹ * (Real.sqrt r)⁻¹) * (Real.sqrt r * Real.sqrt r) := by
        congr 1; exact (Real.mul_self_sqrt hpos.le).symm
    _ = (Real.sqrt r * Real.sqrt r)⁻¹ * (Real.sqrt r * Real.sqrt r) := by
        rw [← mul_inv_rev]
    _ = 1 := inv_mul_cancel₀ (mul_ne_zero hne hne)

private lemma normalizeSection_proj {Γ : NodalCurve} {A ι : Type} [Fintype A] [Fintype ι]
    [DecidableEq ι] {B : CompactNormalizedBundle Γ.N A ι} {g : HermitianMetric B} {k : ℕ}
    (os : OrthonormalSections Γ B g k) (s : SmoothSection Γ B)
    (hsP : ∀ a z, z ∈ (B.S.chart a).source → (orthoProjMat os a z).mulVec (s.val a z) = s.val a z)
    (hs_nz : ∀ a z, z ∈ (B.S.chart a).source → s.val a z ≠ 0)
    {a : A} {z : Γ.N} (hz : z ∈ (B.S.chart a).source) :
    (orthoProjMat os a z).mulVec ((normalizeSection g s hs_nz).val a z) =
      (normalizeSection g s hs_nz).val a z := by
  rw [normalizeSection_val, Matrix.mulVec_smul, hsP a z hz]

private lemma normalizeSection_orth {Γ : NodalCurve} {A ι : Type} [Fintype A] [Fintype ι]
    [DecidableEq ι] {B : CompactNormalizedBundle Γ.N A ι} {g : HermitianMetric B} {k : ℕ}
    (os : OrthonormalSections Γ B g k) (s : SmoothSection Γ B)
    (hsP : ∀ a z, z ∈ (B.S.chart a).source → (orthoProjMat os a z).mulVec (s.val a z) = s.val a z)
    (hs_nz : ∀ a z, z ∈ (B.S.chart a).source → s.val a z ≠ 0)
    {a : A} {z : Γ.N} (hz : z ∈ (B.S.chart a).source) (i : Fin k) :
    g.inner a z ((os.sec i).val a z) ((normalizeSection g s hs_nz).val a z) = 0 := by
  have hsymm : ∀ u v, g.inner a z u ((orthoProjMat os a z).mulVec v) =
      g.inner a z ((orthoProjMat os a z).mulVec u) v := (buildOrthoProj os).g_symm a z hz
  calc g.inner a z ((os.sec i).val a z) ((normalizeSection g s hs_nz).val a z)
      = g.inner a z ((os.sec i).val a z)
          ((orthoProjMat os a z).mulVec ((normalizeSection g s hs_nz).val a z)) := by
          rw [normalizeSection_proj os s hsP hs_nz hz]
    _ = g.inner a z ((orthoProjMat os a z).mulVec ((os.sec i).val a z))
          ((normalizeSection g s hs_nz).val a z) := hsymm _ _
    _ = 0 := by rw [orthoProjMat_mulVec_sec os hz i]; simp [HermitianMetric.inner]

private lemma normalizeSection_orthJ {Γ : NodalCurve} {A ι : Type} [Fintype A] [Fintype ι]
    [DecidableEq ι] {B : CompactNormalizedBundle Γ.N A ι} {g : HermitianMetric B} {k : ℕ}
    (os : OrthonormalSections Γ B g k) (s : SmoothSection Γ B)
    (hsP : ∀ a z, z ∈ (B.S.chart a).source → (orthoProjMat os a z).mulVec (s.val a z) = s.val a z)
    (hs_nz : ∀ a z, z ∈ (B.S.chart a).source → s.val a z ≠ 0)
    {a : A} {z : Γ.N} (hz : z ∈ (B.S.chart a).source) (i : Fin k) :
    g.inner a z ((os.sec i).val a z)
      ((B.J.J a (B.S.chart a z)).mulVec ((normalizeSection g s hs_nz).val a z)) = 0 := by
  have hsymm : ∀ u v, g.inner a z u ((orthoProjMat os a z).mulVec v) =
      g.inner a z ((orthoProjMat os a z).mulVec u) v := (buildOrthoProj os).g_symm a z hz
  have hcomm : orthoProjMat os a z * B.J.J a (B.S.chart a z) =
      B.J.J a (B.S.chart a z) * orthoProjMat os a z := (buildOrthoProj os).commJ a z hz
  have hJuP : (orthoProjMat os a z).mulVec
      ((B.J.J a (B.S.chart a z)).mulVec ((normalizeSection g s hs_nz).val a z)) =
      (B.J.J a (B.S.chart a z)).mulVec ((normalizeSection g s hs_nz).val a z) := by
    rw [Matrix.mulVec_mulVec, hcomm, ← Matrix.mulVec_mulVec,
      normalizeSection_proj os s hsP hs_nz hz]
  calc g.inner a z ((os.sec i).val a z)
        ((B.J.J a (B.S.chart a z)).mulVec ((normalizeSection g s hs_nz).val a z))
      = g.inner a z ((os.sec i).val a z)
          ((orthoProjMat os a z).mulVec
            ((B.J.J a (B.S.chart a z)).mulVec ((normalizeSection g s hs_nz).val a z))) := by
          rw [hJuP]
    _ = g.inner a z ((orthoProjMat os a z).mulVec ((os.sec i).val a z))
          ((B.J.J a (B.S.chart a z)).mulVec ((normalizeSection g s hs_nz).val a z)) :=
          hsymm _ _
    _ = 0 := by rw [orthoProjMat_mulVec_sec os hz i]; simp [HermitianMetric.inner]

/-- Append a normalized section in `range P_k` to `k` orthonormal sections. -/
def extendOrthonormal {Γ : NodalCurve} {A ι : Type} [Fintype A] [Fintype ι] [DecidableEq ι]
    {B : CompactNormalizedBundle Γ.N A ι} {g : HermitianMetric B} {k : ℕ}
    (os : OrthonormalSections Γ B g k) (s : SmoothSection Γ B)
    (hsP : ∀ a z, z ∈ (B.S.chart a).source → (orthoProjMat os a z).mulVec (s.val a z) = s.val a z)
    (hs_nz : ∀ a z, z ∈ (B.S.chart a).source → s.val a z ≠ 0) :
    OrthonormalSections Γ B g (k + 1) where
  sec := Fin.snoc os.sec (normalizeSection g s hs_nz)
  ortho a z hz i j := by
    refine Fin.lastCases ?_ (fun i' => ?_) i
    · refine Fin.lastCases ?_ (fun j' => ?_) j
      · simp [normalizeSection_inner_self g s hs_nz hz]
      · simp only [Fin.snoc_last, Fin.snoc_castSucc, (Fin.castSucc_lt_last j').ne', ↓reduceIte]
        rw [g.inner_comm, normalizeSection_orth os s hsP hs_nz hz j']
    · refine Fin.lastCases ?_ (fun j' => ?_) j
      · simp [(Fin.castSucc_lt_last i').ne, normalizeSection_orth os s hsP hs_nz hz i']
      · simpa [Fin.castSucc_inj] using os.ortho a z hz i' j'
  orthoJ a z hz i j := by
    refine Fin.lastCases ?_ (fun i' => ?_) i
    · refine Fin.lastCases ?_ (fun j' => ?_) j
      · simp [g.inner_J_self hz]
      · simp only [Fin.snoc_last, Fin.snoc_castSucc]
        rw [g.inner_comm, g.inner_J_left hz,
          normalizeSection_orthJ os s hsP hs_nz hz j', neg_zero]
    · refine Fin.lastCases ?_ (fun j' => ?_) j
      · simpa using normalizeSection_orthJ os s hsP hs_nz hz i'
      · simpa using os.orthoJ a z hz i' j'

/-- Inductively construct `k` smooth `g`-orthonormal complex-independent sections when `2(k + 1) ≤ rank`. -/
lemma exists_orthonormal_sections {Γ : NodalCurve} {A ι : Type} [Fintype A] [Fintype ι]
    [DecidableEq ι] (B : CompactNormalizedBundle Γ.N A ι) (g : HermitianMetric B)
    (k : ℕ) (hk : 2 * (k + 1) ≤ Module.finrank ℝ (ι → ℝ)) :
    Nonempty (OrthonormalSections Γ B g k) := by
  induction k with
  | zero =>
    exact ⟨⟨Fin.elim0, fun _ _ _ i => Fin.elim0 i, fun _ _ _ i => Fin.elim0 i⟩⟩
  | succ k ih =>
    obtain ⟨os⟩ := ih (by omega)
    let P := buildOrthoProj os
    have hr : 2 < Module.finrank ℝ (ι → ℝ) - 2 * k := by omega
    obtain ⟨s, hsP, hs_nz⟩ := exists_nowhere_vanishing_section P hr
    exact ⟨extendOrthonormal os s hsP hs_nz⟩

/-- Target proof of `HermitianRankReduction` (Pardon B.5.2). -/
theorem proved : HermitianRankReduction := by
  intro Γ A ι _ _ _ B _ m hdim
  obtain ⟨pu⟩ := exists_partitionOfUnity B
  let g := buildHermitianMetric B pu
  obtain ⟨os⟩ := exists_orthonormal_sections B g m (by omega)
  let P := buildOrthoProj os
  let L : SmoothLineSubbundle Γ B :=
    { proj := P.proj
      compat := P.compat
      idem := P.idem
      commJ := P.commJ
      smooth := P.smooth
      rank_two := fun a z hz => by
        have hr := P.rank_eq a z hz
        omega }
  refine ⟨os.sec, L, fun a z hz => ?_⟩
  refine ⟨fun j => orthoProjMat_mulVec_sec os hz j, ?_⟩
  intro c w hwP hsum
  have hw_orth : ∀ i : Fin m, g.inner a z ((os.sec i).val a z) w = 0 := by
    intro i
    calc g.inner a z ((os.sec i).val a z) w
        = g.inner a z ((os.sec i).val a z) ((P.proj a z).mulVec w) := by rw [hwP]
      _ = g.inner a z ((P.proj a z).mulVec ((os.sec i).val a z)) w := P.g_symm a z hz _ _
      _ = 0 := by
          change g.inner a z ((orthoProjMat os a z).mulVec ((os.sec i).val a z)) w = 0
          rw [orthoProjMat_mulVec_sec os hz i]; simp [HermitianMetric.inner]
  have hw_orthJ : ∀ i : Fin m,
      g.inner a z ((B.J.J a (B.S.chart a z)).mulVec ((os.sec i).val a z)) w = 0 := by
    intro i
    have hJw : (P.proj a z).mulVec ((B.J.J a (B.S.chart a z)).mulVec ((os.sec i).val a z)) = 0 := by
      rw [Matrix.mulVec_mulVec, P.commJ a z hz, ← Matrix.mulVec_mulVec]
      change (B.J.J a (B.S.chart a z)).mulVec ((orthoProjMat os a z).mulVec ((os.sec i).val a z)) = 0
      rw [orthoProjMat_mulVec_sec os hz i, Matrix.mulVec_zero]
    calc g.inner a z ((B.J.J a (B.S.chart a z)).mulVec ((os.sec i).val a z)) w
        = g.inner a z ((B.J.J a (B.S.chart a z)).mulVec ((os.sec i).val a z))
            ((P.proj a z).mulVec w) := by rw [hwP]
      _ = g.inner a z ((P.proj a z).mulVec
            ((B.J.J a (B.S.chart a z)).mulVec ((os.sec i).val a z))) w := P.g_symm a z hz _ _
      _ = 0 := by rw [hJw]; simp [HermitianMetric.inner]
  have hc0 : c = 0 := by
    funext i
    apply Complex.ext
    · have h0 : g.inner a z ((os.sec i).val a z)
          ((∑ j : Fin m, cSmul (B.J.J a (B.S.chart a z)) (c j) ((os.sec j).val a z)) + w) = 0 := by
        rw [hsum]; simp [HermitianMetric.inner]
      simp only [cSmul, HermitianMetric.inner, Matrix.mulVec_add, mulVec_finset_sum,
        Matrix.mulVec_smul, dotProduct_add, dotProduct_finset_sum, dotProduct_smul, smul_eq_mul] at h0
      have hw0 : dotProduct ((os.sec i).val a z) ((g.mat a z).mulVec w) = 0 := hw_orth i
      rw [hw0, add_zero] at h0
      have hterm : ∀ j : Fin m,
          (c j).re * g.inner a z ((os.sec i).val a z) ((os.sec j).val a z) +
          (c j).im * g.inner a z ((os.sec i).val a z)
            ((B.J.J a (B.S.chart a z)).mulVec ((os.sec j).val a z)) =
          if i = j then (c i).re else 0 := by
        intro j
        rw [os.ortho a z hz i j, os.orthoJ a z hz i j]
        split_ifs with hij
        · subst hij; ring
        · ring
      change ∑ j : Fin m, ((c j).re * g.inner a z ((os.sec i).val a z) ((os.sec j).val a z) +
        (c j).im * g.inner a z ((os.sec i).val a z)
          ((B.J.J a (B.S.chart a z)).mulVec ((os.sec j).val a z))) = 0 at h0
      simpa [hterm] using h0
    · have h1 : g.inner a z ((B.J.J a (B.S.chart a z)).mulVec ((os.sec i).val a z))
          ((∑ j : Fin m, cSmul (B.J.J a (B.S.chart a z)) (c j) ((os.sec j).val a z)) + w) = 0 := by
        rw [hsum]; simp [HermitianMetric.inner]
      simp only [cSmul, HermitianMetric.inner, Matrix.mulVec_add, mulVec_finset_sum,
        Matrix.mulVec_smul, dotProduct_add, dotProduct_finset_sum, dotProduct_smul, smul_eq_mul] at h1
      have hw1 : dotProduct ((B.J.J a (B.S.chart a z)).mulVec ((os.sec i).val a z))
          ((g.mat a z).mulVec w) = 0 := hw_orthJ i
      rw [hw1, add_zero] at h1
      have hterm : ∀ j : Fin m,
          (c j).re * g.inner a z ((B.J.J a (B.S.chart a z)).mulVec ((os.sec i).val a z))
            ((os.sec j).val a z) +
          (c j).im * g.inner a z ((B.J.J a (B.S.chart a z)).mulVec ((os.sec i).val a z))
            ((B.J.J a (B.S.chart a z)).mulVec ((os.sec j).val a z)) =
          if i = j then (c i).im else 0 := by
        intro j
        rw [g.inner_J_left hz, os.orthoJ a z hz i j, g.inner_J_J hz, os.ortho a z hz i j]
        split_ifs with hij
        · subst hij; ring
        · ring
      change ∑ j : Fin m, ((c j).re * g.inner a z
          ((B.J.J a (B.S.chart a z)).mulVec ((os.sec i).val a z)) ((os.sec j).val a z) +
        (c j).im * g.inner a z ((B.J.J a (B.S.chart a z)).mulVec ((os.sec i).val a z))
          ((B.J.J a (B.S.chart a z)).mulVec ((os.sec j).val a z))) = 0 at h1
      simpa [hterm] using h1
  refine ⟨hc0, ?_⟩
  subst hc0
  simpa [cSmul] using hsum

end ImplicitAtlas.Impl.Full.GW.NormalizationIndexParts.FrameExistence.HermitianSplit.Basic

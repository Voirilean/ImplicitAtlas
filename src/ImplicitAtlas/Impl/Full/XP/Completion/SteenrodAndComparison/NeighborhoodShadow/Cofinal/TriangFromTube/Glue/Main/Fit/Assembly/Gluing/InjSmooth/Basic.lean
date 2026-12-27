import ImplicitAtlas.Specs.Full.XP.TrfFittingGluing
import Mathlib.Geometry.Manifold.ContMDiff.Atlas

/-!
# Injectivity and facewise C¹ regularity of the glued map

Given the combinatorial pushout datum `P : PushoutData W F F₁ p r` produced by `PLPushout`
together with the chart-simplex gluing hypotheses `hi : GlueInput B n V F g`, we show that
`gluedMap P g hi.e` is injective on the realization of `gluedComplex P` and is `C¹` on
every face of that complex.  On the chart side the smoothness follows by composing the
smooth extension supplied by `Good.smooth` with the affine map `lin P.a`; on the simplex
side it follows from the smoothness of the inverse of an atlas chart.

References: Munkres, *Elementary Differential Topology*, §9–§10;
Rourke–Sanderson, *Introduction to PL Topology*, Ch. 2; Pardon, arXiv:1309.2370, §5.
-/

open scoped Classical Manifold ContDiff Topology BigOperators
open Finset Set

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.NeighborhoodShadow.Cofinal.TriangFromTube.Glue.Main.Fit.Assembly.Gluing.InjSmooth

open ImplicitAtlas.Specs.Full.XP.TrfFitting
open ImplicitAtlas.Specs.Full.XP.TrfFittingGluing

private lemma face_mono {V : Type} [Fintype V] {A B : Finset V} (h : A ⊆ B) :
    face A ⊆ face B := by
  intro w hw
  exact ⟨hw.1, hw.2.1, fun v hv => h (hw.2.2 v hv)⟩

private lemma face_subset_real {V : Type} [Fintype V] {F : Finset (Finset V)}
    {A : Finset V} (hA : A ∈ F) : face A ⊆ real F := by
  intro w hw
  exact Set.mem_iUnion.2 ⟨A, Set.mem_iUnion.2 ⟨hA, hw⟩⟩

private lemma mem_real_iff {V : Type} [Fintype V] {F : Finset (Finset V)} {w : V → ℝ} :
    w ∈ real F ↔ ∃ A ∈ F, w ∈ face A := by
  simp [real]

private lemma real_union {V : Type} [Fintype V] (F G : Finset (Finset V)) :
    real (F ∪ G) = real F ∪ real G := by
  ext w
  constructor
  · intro hw
    rcases mem_real_iff.1 hw with ⟨A, hAG, hwA⟩
    rcases Finset.mem_union.1 hAG with hAF | hAG'
    · exact Or.inl (face_subset_real hAF hwA)
    · exact Or.inr (face_subset_real hAG' hwA)
  · intro hw
    rcases hw with hw | hw
    · rcases mem_real_iff.1 hw with ⟨A, hAF, hwA⟩
      exact face_subset_real (Finset.mem_union_left G hAF) hwA
    · rcases mem_real_iff.1 hw with ⟨A, hAG, hwA⟩
      exact face_subset_real (Finset.mem_union_right F hAG) hwA

private lemma real_simplexComplex_eq (n : ℕ) :
    real (simplexComplex (Fin (n + 1))) = stdSimplex ℝ (Fin (n + 1)) := by
  ext w
  constructor
  · intro hw
    rcases mem_real_iff.1 hw with ⟨A, hA, hwA⟩
    have hwuniv : w ∈ face (Finset.univ : Finset (Fin (n + 1))) :=
      face_mono (Finset.subset_univ A) hwA
    simpa [face, stdSimplex] using hwuniv
  · intro hw
    exact face_subset_real (F := simplexComplex (Fin (n + 1)))
      (A := Finset.univ) (by simp [simplexComplex]) (by simpa [face, stdSimplex] using hw)

private lemma lin_injOn_stdSimplex {ι E : Type} [Fintype ι] [AddCommGroup E] [Module ℝ E]
    (r : ι → E) (hr : AffineIndependent ℝ r) :
    Set.InjOn (lin r) (stdSimplex ℝ ι) := by
  intro w₁ hw₁ w₂ hw₂ heq
  have hsum : ∑ i, (w₁ i - w₂ i) = 0 := by
    rw [Finset.sum_sub_distrib, hw₁.2, hw₂.2, sub_self]
  have hvec : ∑ i, (w₁ i - w₂ i) • r i = 0 := by
    simp only [sub_smul, Finset.sum_sub_distrib]
    change lin r w₁ - lin r w₂ = 0
    rw [heq, sub_self]
  have hzero := (affineIndependent_iff.1 hr) Finset.univ (fun i => w₁ i - w₂ i)
    (by simpa using hsum) (by simpa using hvec)
  funext i
  exact sub_eq_zero.1 (hzero i (Finset.mem_univ i))

private lemma lin_mem_face {V W : Type} [Fintype V] [Fintype W]
    {A : Finset V} {B : Finset W} {a : W → V → ℝ} {x : W → ℝ}
    (hface : ∀ w ∈ B, a w ∈ face A) (hx : x ∈ face B) : lin a x ∈ face A := by
  have hx_zero : ∀ w ∉ B, x w = 0 := by
    intro w hw
    by_contra hne
    exact hw (hx.2.2 w hne)
  refine ⟨?_, ?_, ?_⟩
  · intro v
    simp only [lin, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_nonneg fun w _ => ?_
    by_cases hw : w ∈ B
    · exact mul_nonneg (hx.1 w) ((hface w hw).1 v)
    · rw [hx_zero w hw, zero_mul]
  · have hcomm : (∑ v : V, (lin a x) v) = ∑ w : W, x w * (∑ v : V, a w v) := by
      simp only [lin, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [Finset.mul_sum]
    calc
      (∑ v : V, (lin a x) v) = ∑ w : W, x w * (∑ v : V, a w v) := hcomm
      _ = ∑ w : W, x w := by
        refine Finset.sum_congr rfl fun w _ => ?_
        by_cases hw : w ∈ B
        · rw [(hface w hw).2.1, mul_one]
        · rw [hx_zero w hw, zero_mul]
      _ = 1 := hx.2.1
  · intro v hv
    have hex : ∃ w, x w ≠ 0 ∧ a w v ≠ 0 := by
      by_contra hno
      have hzero : (lin a x) v = 0 := by
        simp only [lin, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        refine Finset.sum_eq_zero fun w _ => ?_
        by_cases hxw : x w = 0
        · rw [hxw, zero_mul]
        · have haw : a w v = 0 := by
            by_contra hawne
            exact hno ⟨w, hxw, hawne⟩
          rw [haw, mul_zero]
      exact hv hzero
    rcases hex with ⟨w, hxw, haw⟩
    exact (hface w (hx.2.2 w hxw)).2.2 v haw

private def linLM {V E : Type} [Fintype V] [AddCommGroup E] [Module ℝ E]
    (p : V → E) : (V → ℝ) →ₗ[ℝ] E where
  toFun := lin p
  map_add' x y := by
    simp [lin, add_smul, Finset.sum_add_distrib]
  map_smul' c x := by
    simp [lin, smul_smul, Finset.smul_sum]

private def linCLM {V E : Type} [Fintype V] [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [TopologicalAddGroup E] [ContinuousSMul ℝ E] [T2Space E]
    (p : V → E) : (V → ℝ) →L[ℝ] E :=
  LinearMap.toContinuousLinearMap (linLM p)

section GlueData

variable {B : Type} [TopologicalSpace B] [T2Space B] [SecondCountableTopology B] [CompactSpace B]
  {n : ℕ} [ChartedSpace (VFC.Rn n) B] [IsManifold 𝓘(ℝ, VFC.Rn n) ∞ B]
  {V W : Type} [Fintype V] [Fintype W]
  {F : Finset (Finset V)} {g : (V → ℝ) → B}
  (hi : GlueInput B n V F g)
  (P : PushoutData W F hi.F₁ hi.p hi.r)

private lemma gluedMap_eq_g_of_mem_Ga {z : W → ℝ} (hz : z ∈ real P.Ga) :
    gluedMap P g hi.e z = g (lin P.a z) := by
  simp [gluedMap, hz]

private lemma gluedMap_eq_symm_of_mem_Gb {z : W → ℝ} (hz : z ∈ real P.Gb) :
    gluedMap P g hi.e z = hi.e.symm (lin hi.r (lin P.b z)) := by
  unfold gluedMap
  split_ifs with hza
  · have hglue := (P.glue z hza z hz).1 rfl
    have haff := hi.F₁_affine (lin P.a z) hglue.1
    have hval : hi.e (g (lin P.a z)) = lin hi.r (lin P.b z) := haff.2.trans hglue.2
    rw [← hval]
    exact (hi.e.left_inv haff.1).symm
  · rfl

private theorem injOn_gluedMap :
    Set.InjOn (gluedMap P g hi.e) (real (gluedComplex P)) := by
  intro z hz z' hz' heq
  rw [gluedComplex, real_union] at hz hz'
  rcases hz with hza | hzb
  · rcases hz' with hza' | hzb'
    · have hlin : lin P.a z = lin P.a z' :=
        hi.good.injOn (P.bij_a.1 hza) (P.bij_a.1 hza')
          (by simpa [gluedMap_eq_g_of_mem_Ga hi P hza,
            gluedMap_eq_g_of_mem_Ga hi P hza'] using heq)
      exact P.bij_a.2.1 hza hza' hlin
    · have hz_eq : g (lin P.a z) = hi.e.symm (lin hi.r (lin P.b z')) := by
        simpa [gluedMap_eq_g_of_mem_Ga hi P hza,
          gluedMap_eq_symm_of_mem_Gb hi P hzb'] using heq
      have hy_std : lin P.b z' ∈ stdSimplex ℝ (Fin (n + 1)) := by
        have hy_real : lin P.b z' ∈ real (simplexComplex (Fin (n + 1))) := P.bij_b.1 hzb'
        simpa [real_simplexComplex_eq] using hy_real
      have htarget : lin hi.r (lin P.b z') ∈ hi.e.target :=
        hi.r_sub ⟨lin P.b z', hy_std, rfl⟩
      have hsrc : g (lin P.a z) ∈ hi.e.source := by
        rw [hz_eq]
        exact hi.e.map_target htarget
      have heqval : hi.e (g (lin P.a z)) = lin hi.r (lin P.b z') := by
        rw [hz_eq]
        exact hi.e.right_inv htarget
      have himage : hi.e (g (lin P.a z)) ∈ lin hi.r '' stdSimplex ℝ (Fin (n + 1)) :=
        ⟨lin P.b z', hy_std, heqval.symm⟩
      have hx_real : lin P.a z ∈ real F := P.bij_a.1 hza
      rcases mem_real_iff.1 hx_real with ⟨A, hAF, hxA⟩
      have hAF₁ : A ∈ hi.F₁ :=
        hi.F₁_capture A hAF ⟨lin P.a z, hxA, hsrc, himage⟩
      have hx_F₁ : lin P.a z ∈ real hi.F₁ := face_subset_real hAF₁ hxA
      have hpx : lin hi.p (lin P.a z) = lin hi.r (lin P.b z') :=
        (hi.F₁_affine (lin P.a z) hx_F₁).2.symm.trans heqval
      exact (P.glue z hza z' hzb').2 ⟨hx_F₁, hpx⟩
  · rcases hz' with hza' | hzb'
    · have hz_eq : hi.e.symm (lin hi.r (lin P.b z)) = g (lin P.a z') := by
        simpa [gluedMap_eq_symm_of_mem_Gb hi P hzb,
          gluedMap_eq_g_of_mem_Ga hi P hza'] using heq
      have hy_std : lin P.b z ∈ stdSimplex ℝ (Fin (n + 1)) := by
        have hy_real : lin P.b z ∈ real (simplexComplex (Fin (n + 1))) := P.bij_b.1 hzb
        simpa [real_simplexComplex_eq] using hy_real
      have htarget : lin hi.r (lin P.b z) ∈ hi.e.target :=
        hi.r_sub ⟨lin P.b z, hy_std, rfl⟩
      have hsrc : g (lin P.a z') ∈ hi.e.source := by
        rw [← hz_eq]
        exact hi.e.map_target htarget
      have heqval : hi.e (g (lin P.a z')) = lin hi.r (lin P.b z) := by
        rw [← hz_eq]
        exact hi.e.right_inv htarget
      have himage : hi.e (g (lin P.a z')) ∈ lin hi.r '' stdSimplex ℝ (Fin (n + 1)) :=
        ⟨lin P.b z, hy_std, heqval.symm⟩
      have hx_real : lin P.a z' ∈ real F := P.bij_a.1 hza'
      rcases mem_real_iff.1 hx_real with ⟨A, hAF, hxA⟩
      have hAF₁ : A ∈ hi.F₁ :=
        hi.F₁_capture A hAF ⟨lin P.a z', hxA, hsrc, himage⟩
      have hx_F₁ : lin P.a z' ∈ real hi.F₁ := face_subset_real hAF₁ hxA
      have hpx : lin hi.p (lin P.a z') = lin hi.r (lin P.b z) :=
        (hi.F₁_affine (lin P.a z') hx_F₁).2.symm.trans heqval
      exact ((P.glue z' hza' z hzb).2 ⟨hx_F₁, hpx⟩).symm
    · have hz_eq : hi.e.symm (lin hi.r (lin P.b z)) =
          hi.e.symm (lin hi.r (lin P.b z')) := by
        simpa [gluedMap_eq_symm_of_mem_Gb hi P hzb,
          gluedMap_eq_symm_of_mem_Gb hi P hzb'] using heq
      have hy_std : lin P.b z ∈ stdSimplex ℝ (Fin (n + 1)) := by
        have hy_real : lin P.b z ∈ real (simplexComplex (Fin (n + 1))) := P.bij_b.1 hzb
        simpa [real_simplexComplex_eq] using hy_real
      have hy'_std : lin P.b z' ∈ stdSimplex ℝ (Fin (n + 1)) := by
        have hy_real : lin P.b z' ∈ real (simplexComplex (Fin (n + 1))) := P.bij_b.1 hzb'
        simpa [real_simplexComplex_eq] using hy_real
      have htarget : lin hi.r (lin P.b z) ∈ hi.e.target :=
        hi.r_sub ⟨lin P.b z, hy_std, rfl⟩
      have htarget' : lin hi.r (lin P.b z') ∈ hi.e.target :=
        hi.r_sub ⟨lin P.b z', hy'_std, rfl⟩
      have hlinr : lin hi.r (lin P.b z) = lin hi.r (lin P.b z') := by
        have hcong := congrArg hi.e hz_eq
        simpa [hi.e.right_inv htarget, hi.e.right_inv htarget'] using hcong
      have hlinb : lin P.b z = lin P.b z' :=
        lin_injOn_stdSimplex hi.r hi.r_ind hy_std hy'_std hlinr
      exact P.bij_b.2.1 hzb hzb' hlinb

private theorem smoothOn_gluedMap :
    ∀ A ∈ gluedComplex P, ∃ Φ : (W → ℝ) → B, ∀ x ∈ face A,
      ContMDiffAt 𝓘(ℝ, W → ℝ) 𝓘(ℝ, VFC.Rn n) 1 Φ x ∧
        Φ x = gluedMap P g hi.e x := by
  intro A hA
  have hA_mem : A ∈ P.Ga ∪ P.Gb := by simpa [gluedComplex] using hA
  rcases Finset.mem_union.1 hA_mem with hAga | hAgb
  · rcases P.face_a A hAga with ⟨A', hA'F, hface⟩
    rcases hi.good.smooth A' hA'F with ⟨Φ₀, hΦ₀⟩
    refine ⟨Φ₀ ∘ lin P.a, fun x hx => ?_⟩
    have hxa : x ∈ real P.Ga := face_subset_real hAga hx
    have hlinx : lin P.a x ∈ face A' := lin_mem_face hface hx
    have hsm₀ := hΦ₀ (lin P.a x) hlinx
    refine ⟨?_, ?_⟩
    · exact hsm₀.1.comp x (linCLM (P.a)).contMDiffAt
    · change Φ₀ (lin P.a x) = gluedMap P g hi.e x
      rw [gluedMap_eq_g_of_mem_Ga hi P hxa]
      exact hsm₀.2
  · rcases P.face_b A hAgb with ⟨A', hA'H, hface⟩
    refine ⟨fun x => hi.e.symm (lin hi.r (lin P.b x)), fun x hx => ?_⟩
    have hxb : x ∈ real P.Gb := face_subset_real hAgb hx
    have hy_std : lin P.b x ∈ stdSimplex ℝ (Fin (n + 1)) := by
      have hy_real : lin P.b x ∈ real (simplexComplex (Fin (n + 1))) :=
        face_subset_real hA'H (lin_mem_face hface hx)
      simpa [real_simplexComplex_eq] using hy_real
    have htarget : lin hi.r (lin P.b x) ∈ hi.e.target :=
      hi.r_sub ⟨lin P.b x, hy_std, rfl⟩
    refine ⟨?_, ?_⟩
    · have hsymm : ContMDiffAt 𝓘(ℝ, VFC.Rn n) 𝓘(ℝ, VFC.Rn n) 1
          hi.e.symm (lin hi.r (lin P.b x)) :=
        (contMDiffAt_symm_of_mem_maximalAtlas
          (I := 𝓘(ℝ, VFC.Rn n)) (n := ∞)
          (IsManifold.subset_maximalAtlas hi.e_mem) htarget).of_le (by simp)
      have hinner : ContMDiffAt 𝓘(ℝ, W → ℝ) 𝓘(ℝ, VFC.Rn n) 1
          ((linCLM hi.r).comp (linCLM P.b)) x :=
        ((linCLM hi.r).comp (linCLM P.b)).contMDiffAt
      simpa [Function.comp_def, linCLM, linLM] using hsymm.comp x hinner
    · rw [gluedMap_eq_symm_of_mem_Gb hi P hxb]

theorem inj_smooth_step :
    ∀ (B : Type) [TopologicalSpace B] [T2Space B] [SecondCountableTopology B] [CompactSpace B]
      (n : ℕ) [ChartedSpace (VFC.Rn n) B] [IsManifold 𝓘(ℝ, VFC.Rn n) ∞ B]
      (V : Type) [Fintype V] (F : Finset (Finset V)) (g : (V → ℝ) → B)
      (hi : GlueInput B n V F g)
      (W : Type) [Fintype W]
      (P : PushoutData W F hi.F₁ hi.p hi.r),
      Set.InjOn (gluedMap P g hi.e) (real (gluedComplex P)) ∧
      ∀ A ∈ gluedComplex P, ∃ Φ : (W → ℝ) → B, ∀ x ∈ face A,
        ContMDiffAt 𝓘(ℝ, W → ℝ) 𝓘(ℝ, VFC.Rn n) 1 Φ x ∧
          Φ x = gluedMap P g hi.e x := by
  intro B _ _ _ _ n _ _ V _ F g hi W _ P
  exact ⟨injOn_gluedMap hi P, smoothOn_gluedMap hi P⟩

end GlueData

end ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.NeighborhoodShadow.Cofinal.TriangFromTube.Glue.Main.Fit.Assembly.Gluing.InjSmooth

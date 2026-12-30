import ImplicitAtlas.Impl.Full.EQ.MFWellPosed.Face.Basic
import ImplicitAtlas.Impl.Full.MC.SameDimensionOpen.Invariance
import ImplicitAtlas.Specs.Full.EQ.MFSquareIncidence

/-!
# Strata of a PL manifold with cells, seen by invariance of domain

Facts used to find the other facet through a codimension-two face (Pardon §8.7.1,
Definitions 8.7.2–8.7.3): a ball chart of a closed face sends a point into the open cube exactly
when the point lies in the corresponding open stratum, dimensions of strata are strictly monotone,
and the boundary of the cube has radial coordinates.
-/

noncomputable section

open Set Filter Topology Metric Classical

namespace ImplicitAtlas.Full.EQ.MFSquare.OtherFacetProof

open MFWellPosed.Product MFWellPosed.Face
open ImplicitAtlas.Impl.Full.MC.SameDimensionOpen (isOpen_image_of_injOn)

/-! ### Charts and interior points -/

/-- A PL interior point is sent into the open cube by every chart around it. -/
theorem chart_open_of_interior {N m : ℕ} {P : Set (Euc N)} {y : Euc N}
    (h : IsPLInteriorPoint m P y) (c : BallChart P) (hc : c.k = m) (hnhd : c.dom ∈ 𝓝[P] y) :
    cc c hc y ∈ openCube m := by
  obtain ⟨B, hBP, hBn, hball, hyB, E, hE⟩ := h
  have hyP : y ∈ P := hBP hyB
  let c' : BallChart P := ⟨m, B, hBP, hball, ⟨y, hyP, hBn⟩, E⟩
  have hc' : c'.k = m := rfl
  have hE' : cc c' hc' y ∈ openCube m := by
    have e : cc c' hc' y = (E.toEquiv ⟨y, hyB⟩).1 := cmap_of_mem c' hyB
    rw [e]
    exact fun i _ => hE i
  obtain ⟨Ω, hΩ, hyΩ, hsub⟩ := mem_nhdsWithin.1 hnhd
  have hW : IsOpen (openCube m ∩ ci c' hc' ⁻¹' Ω) :=
    ((continuousOn_ci c' hc').mono (openCube_subset_cube _)).isOpen_inter_preimage
      (isOpen_openCube _) hΩ
  have h0 : cc c' hc' y ∈ openCube m ∩ ci c' hc' ⁻¹' Ω :=
    ⟨hE', by rw [mem_preimage, ci_cc c' hc' hyB]; exact hyΩ⟩
  have hdom : ∀ w ∈ openCube m ∩ ci c' hc' ⁻¹' Ω, ci c' hc' w ∈ c.dom := fun w hw =>
    hsub ⟨hw.2, hBP (ci_mem_dom c' hc' (openCube_subset_cube _ hw.1))⟩
  have hg : ContinuousOn (fun w => cc c hc (ci c' hc' w)) (openCube m ∩ ci c' hc' ⁻¹' Ω) :=
    (continuousOn_cc c hc).comp ((continuousOn_ci c' hc').mono
      (inter_subset_left.trans (openCube_subset_cube _))) hdom
  have hinj : InjOn (fun w => cc c hc (ci c' hc' w)) (openCube m ∩ ci c' hc' ⁻¹' Ω) := by
    intro w hw w' hw' he
    have h1 := congrArg (ci c hc) he
    simp only [ci_cc c hc (hdom w hw), ci_cc c hc (hdom w' hw')] at h1
    have h2 := congrArg (cc c' hc') h1
    rwa [cc_ci c' hc' (openCube_subset_cube _ hw.1),
      cc_ci c' hc' (openCube_subset_cube _ hw'.1)] at h2
  refine open_subset_openCube (isOpen_image_of_injOn hW _ hg hinj) ?_ ⟨_, h0, ?_⟩
  · rintro _ ⟨w, hw, rfl⟩
    exact cc_mem_cube c hc (hdom w hw)
  · simp only [ci_cc c' hc' hyB]

/-! ### Closed faces -/

variable {M : PLCellsData}

theorem isPLManifold_face (hM : M.IsPLCells) (t : M.S) :
    IsPLManifold (M.dim t) (M.emb '' M.closedFace t) :=
  (hM.2.2.2.2 t).2.2.1

theorem exists_faceChart (hM : M.IsPLCells) (t : M.S) {x : M.space} (hx : x ∈ M.closedFace t) :
    ∃ (c : BallChart (M.emb '' M.closedFace t)) (Ω : Set (Euc M.amb)), IsOpen Ω ∧ M.emb x ∈ Ω ∧
      Ω ∩ M.emb '' M.closedFace t ⊆ c.dom := by
  have h := isPLManifold_face hM t
  obtain ⟨Ω, hΩ, hxΩ, hsub⟩ := mem_nhdsWithin.1
    (manifoldChart_nhd h (M.emb x) (mem_image_of_mem _ hx))
  exact ⟨_, Ω, hΩ, hxΩ, hsub⟩

theorem face_chart_k (hM : M.IsPLCells) {t : M.S} (c : BallChart (M.emb '' M.closedFace t)) :
    c.k = M.dim t :=
  chart_dim (isPLManifold_face hM t) c

/-- A chart of a closed face detects the open stratum. -/
theorem openCube_iff (hM : M.IsPLCells) {t : M.S} (c : BallChart (M.emb '' M.closedFace t))
    {m : ℕ} (hc : c.k = m) {y : M.space} (hy : y ∈ M.closedFace t)
    (hnhd : c.dom ∈ 𝓝[M.emb '' M.closedFace t] M.emb y) :
    cc c hc (M.emb y) ∈ openCube m ↔ M.strat y = t := by
  have hm : m = M.dim t := hc.symm.trans (face_chart_k hM c)
  subst hm
  constructor
  · intro h
    exact ((hM.2.2.2.2 t).2.2.2 y).1
      ⟨hy, interior_of_chart c hc hnhd (mem_of_mem_nhdsWithin (mem_image_of_mem _ hy) hnhd) h⟩
  · intro h
    exact chart_open_of_interior (((hM.2.2.2.2 t).2.2.2 y).2 h).2 c hc hnhd

/-- Every neighbourhood of a point of a closed face meets the open stratum of that face. -/
theorem exists_strat_near (hM : M.IsPLCells) (t : M.S) {x : M.space} (hx : x ∈ M.closedFace t)
    {U : Set M.space} (hU : IsOpen U) (hxU : x ∈ U) : ∃ y ∈ U, M.strat y = t := by
  obtain ⟨Ω₁, hΩ₁, hpre⟩ := (emb_isEmbedding hM).isInducing.isOpen_iff.1 hU
  obtain ⟨c, Ω, hΩ, hxΩ, hsub⟩ := exists_faceChart hM t hx
  have hxΩ₁ : M.emb x ∈ Ω₁ := by
    change x ∈ M.emb ⁻¹' Ω₁
    rw [hpre]
    exact hxU
  have hdom : M.emb x ∈ c.dom := hsub ⟨hxΩ, mem_image_of_mem _ hx⟩
  obtain ⟨W, -, ⟨w, hw⟩, hWc, hWΩ⟩ :=
    exists_open_ci c rfl hdom (hΩ.inter hΩ₁) ⟨hxΩ, hxΩ₁⟩
  have hwc := openCube_subset_cube _ (hWc hw)
  obtain ⟨y, hy, hyw⟩ := c.dom_subset (ci_mem_dom c rfl hwc)
  refine ⟨y, ?_, (openCube_iff hM c rfl hy ?_).1 ?_⟩
  · rw [← hpre, mem_preimage, hyw]
    exact (hWΩ w hw).2
  · exact mem_nhdsWithin.2 ⟨Ω, hΩ, by rw [hyw]; exact (hWΩ w hw).1, hsub⟩
  · rw [hyw, cc_ci c rfl hwc]
    exact hWc hw

theorem exists_strat (hM : M.IsPLCells) (t : M.S) : ∃ x : M.space, M.strat x = t := by
  obtain ⟨_, x, hx, rfl⟩ := (hM.2.2.2.2 t).1.nonempty
  obtain ⟨y, -, hy⟩ := exists_strat_near hM t hx isOpen_univ (mem_univ _)
  exact ⟨y, hy⟩

/-- Continuity into the point space may be checked in the ambient Euclidean space. -/
theorem continuousOn_of_emb (hM : M.IsPLCells) {α : Type*} [TopologicalSpace α] {f : α → M.space}
    {g : α → Euc M.amb} {s : Set α} (hg : ContinuousOn g s) (h : ∀ a ∈ s, M.emb (f a) = g a) :
    ContinuousOn f s :=
  (emb_isEmbedding hM).isInducing.continuousOn_iff.2 (hg.congr h)

/-- A continuous injection of an open subset of `ℝ^m` into a closed face of dimension at most `m`
forces the dimension to be `m` and sends every point into the open stratum. -/
theorem face_domain (hM : M.IsPLCells) {t : M.S} {m : ℕ} {W : Set (Euc m)} (hW : IsOpen W)
    {w₀ : Euc m} (hw₀ : w₀ ∈ W) (f : Euc m → M.space) (hf : ContinuousOn f W) (hinj : InjOn f W)
    (hmem : ∀ w ∈ W, f w ∈ M.closedFace t) (hle : M.dim t ≤ m) :
    M.dim t = m ∧ M.strat (f w₀) = t := by
  obtain ⟨c, Ω, hΩ, hxΩ, hsub⟩ := exists_faceChart hM t (hmem w₀ hw₀)
  have hc : c.k = M.dim t := face_chart_k hM c
  have hemb : Continuous M.emb := (emb_isEmbedding hM).continuous
  have hW' : IsOpen (W ∩ (fun w => M.emb (f w)) ⁻¹' Ω) :=
    (hemb.comp_continuousOn hf).isOpen_inter_preimage hW hΩ
  have h0 : w₀ ∈ W ∩ (fun w => M.emb (f w)) ⁻¹' Ω := ⟨hw₀, hxΩ⟩
  have hdom : ∀ w ∈ W ∩ (fun w => M.emb (f w)) ⁻¹' Ω, M.emb (f w) ∈ c.dom := fun w hw =>
    hsub ⟨hw.2, mem_image_of_mem _ (hmem w hw.1)⟩
  have hgc : ContinuousOn (fun w => cc c hc (M.emb (f w))) (W ∩ (fun w => M.emb (f w)) ⁻¹' Ω) :=
    (continuousOn_cc c hc).comp (hemb.comp_continuousOn (hf.mono inter_subset_left)) hdom
  have hgi : InjOn (fun w => cc c hc (M.emb (f w))) (W ∩ (fun w => M.emb (f w)) ⁻¹' Ω) := by
    intro w hw w' hw' he
    have h1 := congrArg (ci c hc) he
    simp only [ci_cc c hc (hdom w hw), ci_cc c hc (hdom w' hw')] at h1
    exact hinj hw.1 hw'.1 (hM.1 h1)
  have hdim : M.dim t = m := by
    by_contra hne
    have hlt : M.dim t < m := lt_of_le_of_ne hle hne
    let pad : Euc (M.dim t) → Euc m := fun v i => if h : i.val < M.dim t then v ⟨i.val, h⟩ else 0
    have hpc : Continuous pad := by
      refine continuous_pi fun i => ?_
      by_cases h : i.val < M.dim t
      · simp only [pad, dif_pos h]
        exact continuous_apply _
      · simp only [pad, dif_neg h]
        exact continuous_const
    have hpi : Function.Injective pad := by
      intro v v' he
      funext k
      have h := congrFun he ⟨k.val, k.isLt.trans hlt⟩
      simpa [pad] using h
    have hopen := isOpen_image_of_injOn hW' _ (hpc.comp_continuousOn hgc) (hpi.comp_injOn hgi)
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hopen _ (mem_image_of_mem _ h0)
    let i₀ : Fin m := ⟨M.dim t, hlt⟩
    have hmemb : pad (cc c hc (M.emb (f w₀))) + Pi.single i₀ (ε / 2) ∈
        ball (pad (cc c hc (M.emb (f w₀)))) ε := by
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, pi_norm_lt_iff hε]
      intro i
      by_cases hi : i = i₀
      · subst hi
        rw [Pi.single_eq_same, Real.norm_eq_abs, abs_of_pos (half_pos hε)]
        exact half_lt_self hε
      · rw [Pi.single_eq_of_ne hi, norm_zero]
        exact hε
    obtain ⟨w, -, hw⟩ := hball hmemb
    have h1 := congrFun hw i₀
    have hz : ∀ v : Euc (M.dim t), pad v i₀ = 0 := fun v => dif_neg (lt_irrefl _)
    rw [Function.comp_apply, hz, Pi.add_apply, hz, Pi.single_eq_same, zero_add] at h1
    linarith
  subst hdim
  refine ⟨rfl, ?_⟩
  have h1 : cc c hc (M.emb (f w₀)) ∈ openCube (M.dim t) := by
    refine open_subset_openCube (isOpen_image_of_injOn hW' _ hgc hgi) ?_ (mem_image_of_mem _ h0)
    rintro _ ⟨w, hw, rfl⟩
    exact cc_mem_cube c hc (hdom w hw)
  exact (openCube_iff hM c hc (hmem w₀ hw₀) (mem_nhdsWithin.2 ⟨Ω, hΩ, hxΩ, hsub⟩)).1 h1

/-- Strata dimensions are strictly monotone. -/
theorem dim_lt (hM : M.IsPLCells) {a b : M.S} (h : a < b) : M.dim a < M.dim b := by
  by_contra hle
  obtain ⟨x, hx⟩ := exists_strat hM a
  have hxa : x ∈ M.closedFace a := hx.le
  have : Nonempty M.space := ⟨x⟩
  obtain ⟨c, Ω, hΩ, hxΩ, hsub⟩ := exists_faceChart hM a hxa
  have hc : c.k = M.dim a := face_chart_k hM c
  have hnhd : c.dom ∈ 𝓝[M.emb '' M.closedFace a] M.emb x := mem_nhdsWithin.2 ⟨Ω, hΩ, hxΩ, hsub⟩
  have hdom := mem_of_mem_nhdsWithin (mem_image_of_mem M.emb hxa) hnhd
  have hf : ∀ w ∈ openCube (M.dim a),
      M.emb (Function.invFun M.emb (ci c hc w)) = ci c hc w ∧
        Function.invFun M.emb (ci c hc w) ∈ M.closedFace a := by
    intro w hw
    obtain ⟨y, hy, e⟩ := c.dom_subset (ci_mem_dom c hc (openCube_subset_cube _ hw))
    have h1 : M.emb (Function.invFun M.emb (ci c hc w)) = ci c hc w := Function.invFun_eq ⟨y, e⟩
    refine ⟨h1, ?_⟩
    rwa [hM.1 (h1.trans e.symm)]
  have hw₀ := (openCube_iff hM c hc hxa hnhd).2 hx
  have key := face_domain hM (t := b) (isOpen_openCube _) hw₀
    (fun w => Function.invFun M.emb (ci c hc w))
    (continuousOn_of_emb hM ((continuousOn_ci c hc).mono (openCube_subset_cube _))
      (fun w hw => (hf w hw).1))
    (fun w hw w' hw' he => by
      have h1 := congrArg M.emb he
      rw [(hf w hw).1, (hf w' hw').1] at h1
      have h2 := congrArg (cc c hc) h1
      rwa [cc_ci c hc (openCube_subset_cube _ hw), cc_ci c hc (openCube_subset_cube _ hw')] at h2)
    (fun w hw => le_trans (hf w hw).2 h.le) (not_lt.1 hle)
  have e : Function.invFun M.emb (ci c hc (cc c hc (M.emb x))) = x :=
    hM.1 ((hf _ hw₀).1.trans (ci_cc c hc hdom))
  have h2 : M.strat (Function.invFun M.emb (ci c hc (cc c hc (M.emb x)))) = b := key.2
  rw [e, hx] at h2
  exact h.ne h2

/-- Above a codimension-two face there are only the face itself, facets and the top stratum. -/
theorem strat_cases (hM : M.IsPLCells) {u a : M.S} (hu : M.dim u + 2 = M.topDim) (hua : u ≤ a)
    (ha : a ≠ M.top) : a = u ∨ M.dim a + 1 = M.topDim := by
  rcases hua.eq_or_lt with h | h
  · exact Or.inl h.symm
  · right
    have h1 := dim_lt hM h
    have h2 := dim_lt hM (lt_of_le_of_ne (hM.2.2.2.1 a) ha)
    unfold PLCellsData.topDim at hu ⊢
    omega

/-! ### The boundary of the cube -/

/-- The centre of the cube. -/
def mid (n : ℕ) : Euc n := fun _ => 1 / 2

theorem mem_cube_iff_norm {n : ℕ} (v : Euc n) : v ∈ cube n ↔ ‖v - mid n‖ ≤ 1 / 2 := by
  rw [pi_norm_le_iff_of_nonneg (by norm_num), cube_eq_pi, Set.mem_univ_pi]
  refine forall_congr' fun i => ?_
  rw [Pi.sub_apply, Real.norm_eq_abs, abs_le, Set.mem_Icc]
  simp only [mid]
  constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]

theorem mem_openCube_iff_norm {n : ℕ} (v : Euc n) : v ∈ openCube n ↔ ‖v - mid n‖ < 1 / 2 := by
  rw [pi_norm_lt_iff (by norm_num), openCube, Set.mem_univ_pi]
  refine forall_congr' fun i => ?_
  rw [Pi.sub_apply, Real.norm_eq_abs, abs_lt, Set.mem_Ioo]
  simp only [mid]
  constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]

variable {n : ℕ}

/-- The direction with prescribed `j`-th coordinate. -/
def dir (j : Fin (n + 1)) (σ : ℝ) (w : Euc n) : Euc (n + 1) := Pi.single j σ + insL j w

theorem dir_same (j : Fin (n + 1)) (σ : ℝ) (w : Euc n) : dir j σ w j = σ := by
  simp [dir, insL_same]

theorem dir_succAbove (j : Fin (n + 1)) (σ : ℝ) (w : Euc n) (k : Fin n) :
    dir j σ w (j.succAbove k) = w k := by
  simp [dir, insL_succAbove, Fin.succAbove_ne]

theorem norm_dir_pos {j : Fin (n + 1)} {σ : ℝ} (hσ : σ ≠ 0) (w : Euc n) : 0 < ‖dir j σ w‖ := by
  refine norm_pos_iff.2 fun h => hσ ?_
  have := congrFun h j
  rwa [dir_same] at this

/-- Radial coordinates on the boundary of the cube. -/
def radial (j : Fin (n + 1)) (σ : ℝ) (w : Euc n) : Euc (n + 1) :=
  mid (n + 1) + (2 * ‖dir j σ w‖)⁻¹ • dir j σ w

/-- The inverse of the radial coordinates. -/
def flat (j : Fin (n + 1)) (σ : ℝ) (v : Euc (n + 1)) : Euc n :=
  (σ / (v j - 1 / 2)) • dropL j (v - mid (n + 1))

theorem norm_radial {j : Fin (n + 1)} {σ : ℝ} (hσ : σ ≠ 0) (w : Euc n) :
    ‖radial j σ w - mid (n + 1)‖ = 1 / 2 := by
  have h := norm_dir_pos (j := j) hσ w
  rw [radial, add_sub_cancel_left, norm_smul, norm_inv, norm_mul, norm_norm, Real.norm_two]
  field_simp
  ring

theorem continuous_radial {j : Fin (n + 1)} {σ : ℝ} (hσ : σ ≠ 0) :
    Continuous (radial (n := n) j σ) := by
  have hd : Continuous (dir (n := n) j σ) :=
    continuous_const.add (insL j).continuous_of_finiteDimensional
  refine continuous_const.add (Continuous.smul ?_ hd)
  refine Continuous.inv₀ (continuous_const.mul hd.norm) fun w => ?_
  exact mul_ne_zero two_ne_zero (norm_dir_pos hσ w).ne'

theorem radial_injective {j : Fin (n + 1)} {σ : ℝ} (hσ : σ ≠ 0) :
    Function.Injective (radial (n := n) j σ) := by
  intro w w' h
  have h1 := add_left_cancel h
  have hj := congrFun h1 j
  simp only [Pi.smul_apply, smul_eq_mul, dir_same] at hj
  have h2 := mul_right_cancel₀ hσ hj
  rw [h2] at h1
  have h3 : dir j σ w = dir j σ w' :=
    smul_right_injective (Euc (n + 1))
      (inv_ne_zero (mul_ne_zero two_ne_zero (norm_dir_pos (j := j) hσ w').ne')) h1
  funext k
  have h4 := congrFun h3 (j.succAbove k)
  rwa [dir_succAbove, dir_succAbove] at h4

theorem radial_flat {j : Fin (n + 1)} {σ : ℝ} {v : Euc (n + 1)}
    (hv : ‖v - mid (n + 1)‖ = 1 / 2) (h : 0 < σ * (v j - 1 / 2)) :
    radial j σ (flat j σ v) = v := by
  have hne : v j - 1 / 2 ≠ 0 := fun e => by
    rw [e, mul_zero] at h
    exact lt_irrefl _ h
  have hpos : 0 < σ / (v j - 1 / 2) := by
    have h2 : σ / (v j - 1 / 2) = σ * (v j - 1 / 2) / (v j - 1 / 2) ^ 2 := by
      rw [sq, mul_div_mul_right _ _ hne]
    rw [h2]
    exact div_pos h (by positivity)
  have hd : dir j σ (flat j σ v) = (σ / (v j - 1 / 2)) • (v - mid (n + 1)) := by
    funext i
    rcases Fin.eq_self_or_eq_succAbove j i with rfl | ⟨k, rfl⟩
    · rw [dir_same, Pi.smul_apply, smul_eq_mul, Pi.sub_apply, mid, div_mul_cancel₀ _ hne]
    · rw [dir_succAbove, flat, Pi.smul_apply, Pi.smul_apply, dropL_apply]
  have hn : ‖dir j σ (flat j σ v)‖ = σ / (v j - 1 / 2) / 2 := by
    rw [hd, norm_smul, Real.norm_of_nonneg hpos.le, hv]
    ring
  have h1 : (2 * (σ / (v j - 1 / 2) / 2))⁻¹ * (σ / (v j - 1 / 2)) = 1 := by
    rw [mul_div_cancel₀ _ two_ne_zero, inv_mul_cancel₀ hpos.ne']
  rw [radial, hn, hd, smul_smul, h1, one_smul, add_sub_cancel]

/-- Move a boundary point of the cube towards the centre. -/
def push (τ : ℝ) (q : Euc n) : Euc n := mid n + (1 - τ) • (q - mid n)

theorem push_zero (q : Euc n) : push 0 q = q := by
  rw [push, sub_zero, one_smul, add_sub_cancel]

theorem norm_push {q : Euc n} (hq : ‖q - mid n‖ = 1 / 2) {τ : ℝ} (h : τ ≤ 1) :
    ‖push τ q - mid n‖ = (1 - τ) / 2 := by
  rw [push, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (sub_nonneg.2 h), hq]
  ring

theorem push_inj {q q' : Euc n} (hq : ‖q - mid n‖ = 1 / 2) (hq' : ‖q' - mid n‖ = 1 / 2)
    {τ τ' : ℝ} (h : τ < 1) (h' : τ' < 1) (e : push τ q = push τ' q') : τ = τ' ∧ q = q' := by
  have h1 := congrArg (fun z => ‖z - mid n‖) e
  simp only [norm_push hq h.le, norm_push hq' h'.le] at h1
  have ht : τ = τ' := by linarith
  refine ⟨ht, ?_⟩
  subst ht
  have h2 := smul_right_injective (Euc n) (sub_pos.2 h).ne' (add_left_cancel e)
  exact sub_left_injective h2

end ImplicitAtlas.Full.EQ.MFSquare.OtherFacetProof

end

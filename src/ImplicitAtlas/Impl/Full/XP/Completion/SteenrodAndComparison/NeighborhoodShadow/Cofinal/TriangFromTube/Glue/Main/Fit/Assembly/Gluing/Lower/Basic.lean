import ImplicitAtlas.Specs.Full.XP.TrfFittingGluing

open scoped Classical Manifold ContDiff Topology BigOperators
open Metric Finset
noncomputable section
namespace ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.NeighborhoodShadow.Cofinal.TriangFromTube.Glue.Main.Fit.Assembly.Gluing.Lower
open ImplicitAtlas.Specs.Full.XP.TrfFitting
open ImplicitAtlas.Specs.Full.XP.TrfFittingGluing

open ImplicitAtlas.Specs.Full.XP.TrfFitting

lemma face_eq_inter_stdSimplex {V : Type} [Fintype V] (A : Finset V) :
    face A = stdSimplex ℝ V ∩ {w : V → ℝ | ∀ v, v ∉ A → w v = 0} := by
  ext w
  constructor
  · intro hw
    refine ⟨⟨hw.1, hw.2.1⟩, ?_⟩
    intro v hv
    by_contra hne
    exact hv (hw.2.2 v hne)
  · rintro ⟨hstd, hzero⟩
    refine ⟨hstd.1, hstd.2, ?_⟩
    intro v hv
    by_contra hvA
    exact hv (hzero v hvA)

lemma isClosed_zeroOutside {V : Type} [Fintype V] (A : Finset V) :
    IsClosed {w : V → ℝ | ∀ v, v ∉ A → w v = 0} := by
  have hset : {w : V → ℝ | ∀ v, v ∉ A → w v = 0} =
      ⋂ v ∈ ((Finset.univ.filter fun v => v ∉ A : Finset V) : Set V),
        {w : V → ℝ | w v = 0} := by
    ext w
    simp only [Set.mem_setOf_eq, Set.mem_iInter, Finset.mem_coe, Finset.mem_filter,
      Finset.mem_univ, true_and]
  rw [hset]
  exact isClosed_biInter fun v _ => isClosed_eq (continuous_apply v) continuous_const

lemma isCompact_face {V : Type} [Fintype V] (A : Finset V) : IsCompact (face A) := by
  rw [face_eq_inter_stdSimplex]
  have hstd : IsClosed (stdSimplex ℝ V) := (isCompact_stdSimplex V).isClosed
  have hz : IsClosed {w : V → ℝ | ∀ v, v ∉ A → w v = 0} := isClosed_zeroOutside A
  exact (isCompact_stdSimplex V).of_isClosed_subset (hstd.inter hz) Set.inter_subset_left

lemma mem_real_iff {V : Type} [Fintype V] {F : Finset (Finset V)} {w : V → ℝ} :
    w ∈ real F ↔ ∃ A ∈ F, w ∈ face A := by
  simp [real]

lemma real_union {V : Type} [Fintype V] (F G : Finset (Finset V)) :
    real (F ∪ G) = real F ∪ real G := by
  ext w
  rw [mem_real_iff, Set.mem_union, mem_real_iff, mem_real_iff]
  constructor
  · rintro ⟨A, hA, hw⟩
    rcases Finset.mem_union.1 hA with h | h
    · exact Or.inl ⟨A, h, hw⟩
    · exact Or.inr ⟨A, h, hw⟩
  · rintro (⟨A, hA, hw⟩ | ⟨A, hA, hw⟩)
    · exact ⟨A, Finset.mem_union.2 (Or.inl hA), hw⟩
    · exact ⟨A, Finset.mem_union.2 (Or.inr hA), hw⟩

lemma face_subset_stdSimplex {V : Type} [Fintype V] (A : Finset V) :
    face A ⊆ stdSimplex ℝ V := fun w hw => ⟨hw.1, hw.2.1⟩

lemma real_mono {V : Type} [Fintype V] {F G : Finset (Finset V)} (h : F ⊆ G) :
    real F ⊆ real G := by
  intro w hw
  rw [mem_real_iff] at hw ⊢
  obtain ⟨A, hA, hwA⟩ := hw
  exact ⟨A, h hA, hwA⟩

lemma isCompact_real {V : Type} [Fintype V] (F : Finset (Finset V)) :
    IsCompact (real F) := by
  classical
  induction F using Finset.induction_on with
  | empty =>
      have hempty : real (∅ : Finset (Finset V)) = ∅ := by
        ext w
        simp [real]
      rw [hempty]
      exact isCompact_empty
  | @insert A F hA ih =>
      have h : real (insert A F) = face A ∪ real F := by
        ext w
        constructor
        · intro hw
          rw [mem_real_iff] at hw
          obtain ⟨B, hB, hwB⟩ := hw
          rcases Finset.mem_insert.1 hB with rfl | hBF
          · exact Or.inl hwB
          · exact Or.inr ((mem_real_iff).2 ⟨B, hBF, hwB⟩)
        · intro hw
          rcases hw with hA' | hF
          · exact (mem_real_iff).2 ⟨A, Finset.mem_insert_self A F, hA'⟩
          · rw [mem_real_iff] at hF
            obtain ⟨B, hBF, hwB⟩ := hF
            exact (mem_real_iff).2 ⟨B, Finset.mem_insert_of_mem hBF, hwB⟩
      rw [h]
      exact (isCompact_face A).union ih

lemma isClosed_real {V : Type} [Fintype V] (F : Finset (Finset V)) :
    IsClosed (real F) := (isCompact_real F).isClosed

def supportOf {V : Type} [Fintype V] (x : V → ℝ) : Finset V := by
  classical
  exact Finset.univ.filter fun v => x v ≠ 0

lemma mem_supportOf {V : Type} [Fintype V] (x : V → ℝ) (v : V) :
    v ∈ supportOf x ↔ x v ≠ 0 := by
  classical
  simp [supportOf]

lemma supportOf_subset_of_mem_face {V : Type} [Fintype V] {A : Finset V} {w : V → ℝ}
    (hw : w ∈ face A) : supportOf w ⊆ A := by
  intro v hv
  exact hw.2.2 v ((mem_supportOf w v).1 hv)

lemma nonneg_of_mem_real {V : Type} [Fintype V] {F : Finset (Finset V)} {w : V → ℝ}
    (hw : w ∈ real F) : ∀ v, 0 ≤ w v := by
  rw [mem_real_iff] at hw
  obtain ⟨A, -, hwA⟩ := hw
  exact hwA.1

lemma sum_of_mem_real {V : Type} [Fintype V] {F : Finset (Finset V)} {w : V → ℝ}
    (hw : w ∈ real F) : ∑ v, w v = 1 := by
  rw [mem_real_iff] at hw
  obtain ⟨A, -, hwA⟩ := hw
  exact hwA.2.1

lemma supportOf_mem_of_mem_real {V : Type} [Fintype V] {F : Finset (Finset V)}
    (hF : IsComplex F) {w : V → ℝ} (hw : w ∈ real F) : supportOf w ∈ F := by
  rw [mem_real_iff] at hw
  obtain ⟨A, hA, hwA⟩ := hw
  exact hF A hA (supportOf w) (supportOf_subset_of_mem_face hwA)

lemma mem_face_of_support_subset {V : Type} [Fintype V] {A : Finset V} {w : V → ℝ}
    (h0 : ∀ v, 0 ≤ w v) (hsum : ∑ v, w v = 1) (hsub : supportOf w ⊆ A) :
    w ∈ face A :=
  ⟨h0, hsum, fun v hv => hsub ((mem_supportOf w v).2 hv)⟩

lemma linLM_apply {V E : Type} [Fintype V] [AddCommGroup E] [Module ℝ E]
    (p : V → E) (t : V → ℝ) : (∑ v, t v • p v) = ∑ v, t v • p v := rfl

def linLM {V E : Type} [Fintype V] [AddCommGroup E] [Module ℝ E] (p : V → E) :
    (V → ℝ) →ₗ[ℝ] E where
  toFun t := ∑ v, t v • p v
  map_add' t u := by
    simp [Finset.sum_add_distrib, add_smul]
  map_smul' c t := by
    simp only [Pi.smul_apply, smul_eq_mul, Finset.smul_sum, smul_smul]
    refine Finset.sum_congr rfl fun v _ => ?_
    congr 1

noncomputable def linCLM {V E : Type} [Fintype V] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : V → E) : (V → ℝ) →L[ℝ] E :=
  LinearMap.toContinuousLinearMap (linLM p)

lemma linCLM_apply {V E : Type} [Fintype V] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : V → E) (t : V → ℝ) : linCLM p t = lin p t := by
  simp [linCLM, linLM, lin]

lemma eq_of_sum_eq_and_le {ι : Type} [Fintype ι] {a b : ι → ℝ}
    (hle : ∀ i, b i ≤ a i) (hsum : ∑ i, a i = ∑ i, b i) : a = b := by
  funext i
  have hnonneg : ∀ j ∈ (Finset.univ : Finset ι), 0 ≤ a j - b j :=
    fun j _ => sub_nonneg.2 (hle j)
  have hzero : ∑ j, (a j - b j) = 0 := by
    rw [Finset.sum_sub_distrib, hsum, sub_self]
  have hall := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).1 hzero
  have hi := hall i (Finset.mem_univ i)
  linarith

lemma linear_lower_of_injOn_real
    {W E : Type} [Fintype W] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : Finset (Finset W)) (T : (W → ℝ) →L[ℝ] E)
    (hinj : Set.InjOn T (real F)) :
    ∃ c : ℝ, 0 < c ∧ ∀ x ∈ real F, ∀ y ∈ real F,
      c * dist x y ≤ dist (T x) (T y) := by
  classical
  let P : Set ((W → ℝ) × (W → ℝ)) :=
    {p | p.1 ∈ real F ∧ p.2 ∈ real F ∧ ∀ w, p.1 w * p.2 w = 0}
  have hclosed_real : IsClosed {p : (W → ℝ) × (W → ℝ) | p.1 ∈ real F ∧ p.2 ∈ real F} :=
    (isClosed_real F).preimage continuous_fst |>.inter
      ((isClosed_real F).preimage continuous_snd)
  have hclosed_zero : IsClosed {p : (W → ℝ) × (W → ℝ) | ∀ w, p.1 w * p.2 w = 0} := by
    have hset : {p : (W → ℝ) × (W → ℝ) | ∀ w, p.1 w * p.2 w = 0} =
        ⋂ w, {p : (W → ℝ) × (W → ℝ) | p.1 w * p.2 w = 0} := by
      ext p
      simp
    rw [hset]
    exact isClosed_iInter fun w => isClosed_eq (by
      fun_prop) continuous_const
  have hclosedP : IsClosed P := by
    have : P = {p : (W → ℝ) × (W → ℝ) | p.1 ∈ real F ∧ p.2 ∈ real F} ∩
        {p : (W → ℝ) × (W → ℝ) | ∀ w, p.1 w * p.2 w = 0} := by
      ext p; simp [P, and_assoc]
    rw [this]
    exact hclosed_real.inter hclosed_zero
  have hP_compact : IsCompact P := by
    refine ((isCompact_real F).prod (isCompact_real F)).of_isClosed_subset hclosedP ?_
    intro p hp
    exact ⟨hp.1, hp.2.1⟩
  have hne_of_prod_zero : ∀ p ∈ P, p.1 ≠ p.2 := by
    rintro p ⟨h1, -, hprod⟩ heq
    have hsum := sum_of_mem_real h1
    have hzero : ∑ w, p.1 w = 0 := by
      refine Finset.sum_eq_zero fun w _ => ?_
      have h := hprod w
      rw [heq] at h
      have h2 : p.2 w = 0 := by
        rcases mul_eq_zero.1 h with h' | h' <;> exact h'
      rw [heq]
      exact h2
    rw [hzero] at hsum
    norm_num at hsum
  have hratio_pos : ∀ p ∈ P, 0 < dist (T p.1) (T p.2) / dist p.1 p.2 := by
    intro p hp
    have hnum_ne : dist (T p.1) (T p.2) ≠ 0 := by
      intro hd
      have hT : T p.1 = T p.2 := dist_eq_zero.1 hd
      have heq : p.1 = p.2 := hinj hp.1 hp.2.1 hT
      exact hne_of_prod_zero p hp heq
    have hden_ne : dist p.1 p.2 ≠ 0 := by
      intro hd
      exact hne_of_prod_zero p hp (dist_eq_zero.1 hd)
    exact div_pos (lt_of_le_of_ne dist_nonneg (Ne.symm hnum_ne))
      (lt_of_le_of_ne dist_nonneg (Ne.symm hden_ne))
  have hcont : ContinuousOn (fun p : (W → ℝ) × (W → ℝ) =>
      dist (T p.1) (T p.2) / dist p.1 p.2) P := by
    have hnum : Continuous fun p : (W → ℝ) × (W → ℝ) => dist (T p.1) (T p.2) :=
      ((T.continuous.comp continuous_fst).dist (T.continuous.comp continuous_snd))
    have hden : Continuous fun p : (W → ℝ) × (W → ℝ) => dist p.1 p.2 :=
      continuous_fst.dist continuous_snd
    refine hnum.continuousOn.div hden.continuousOn ?_
    intro p hp
    intro hd
    exact hne_of_prod_zero p hp (dist_eq_zero.1 hd)
  obtain ⟨c, hcpos, hcP⟩ : ∃ c : ℝ, 0 < c ∧ ∀ p ∈ P,
      c * dist p.1 p.2 ≤ dist (T p.1) (T p.2) := by
    by_cases hne : P.Nonempty
    · obtain ⟨p0, hp0, hmin⟩ := hP_compact.exists_isMinOn hne hcont
      have hc0 : 0 < dist (T p0.1) (T p0.2) / dist p0.1 p0.2 := hratio_pos p0 hp0
      refine ⟨dist (T p0.1) (T p0.2) / dist p0.1 p0.2, hc0, fun p hp => ?_⟩
      have hden_pos : 0 < dist p.1 p.2 := by
        have hne' : p.1 ≠ p.2 := hne_of_prod_zero p hp
        exact dist_pos.2 hne'
      have hle : dist (T p0.1) (T p0.2) / dist p0.1 p0.2 ≤
          dist (T p.1) (T p.2) / dist p.1 p.2 := isMinOn_iff.1 hmin p hp
      exact (le_div_iff₀ hden_pos).1 hle
    · exact ⟨1, one_pos, fun p hp => (hne ⟨p, hp⟩).elim⟩
  refine ⟨c, hcpos, ?_⟩
  intro x hx y hy
  by_cases hxy : x = y
  · subst hxy
    simp
  · have hx0 : ∀ w, 0 ≤ x w := nonneg_of_mem_real hx
    have hy0 : ∀ w, 0 ≤ y w := nonneg_of_mem_real hy
    have hsumx := sum_of_mem_real hx
    have hsumy := sum_of_mem_real hy
    let m : W → ℝ := fun w => min (x w) (y w)
    have hm_le_x : ∀ w, m w ≤ x w := fun w => min_le_left _ _
    have hm_le_y : ∀ w, m w ≤ y w := fun w => min_le_right _ _
    have hm0 : ∀ w, 0 ≤ m w := fun w => le_min (hx0 w) (hy0 w)
    let s : ℝ := ∑ w, m w
    have hs_le_one : s ≤ 1 := by
      calc s = ∑ w, m w := rfl
        _ ≤ ∑ w, x w := Finset.sum_le_sum fun w _ => hm_le_x w
        _ = 1 := hsumx
    have hαpos : 0 < 1 - s := by
      refine sub_pos.2 (lt_of_le_of_ne hs_le_one ?_)
      intro hs1
      have hx_eq : x = m := by
        refine eq_of_sum_eq_and_le (a := x) (b := m) hm_le_x ?_
        rw [hsumx, ← hs1]
      have hy_eq : y = m := by
        refine eq_of_sum_eq_and_le (a := y) (b := m) hm_le_y ?_
        rw [hsumy, ← hs1]
      exact hxy (hx_eq.trans hy_eq.symm)
    let α : ℝ := 1 - s
    let x' : W → ℝ := fun w => (x w - m w) / α
    let y' : W → ℝ := fun w => (y w - m w) / α
    have hx'_nonneg : ∀ w, 0 ≤ x' w := fun w =>
      div_nonneg (sub_nonneg.2 (hm_le_x w)) hαpos.le
    have hy'_nonneg : ∀ w, 0 ≤ y' w := fun w =>
      div_nonneg (sub_nonneg.2 (hm_le_y w)) hαpos.le
    have hx'_sum : ∑ w, x' w = 1 := by
      have hsum_sub : ∑ w, (x w - m w) = 1 - s := by
        rw [Finset.sum_sub_distrib, hsumx]
      simp only [x', ← Finset.sum_div]
      rw [hsum_sub]
      exact div_self hαpos.ne'
    have hy'_sum : ∑ w, y' w = 1 := by
      have hsum_sub : ∑ w, (y w - m w) = 1 - s := by
        rw [Finset.sum_sub_distrib, hsumy]
      simp only [y', ← Finset.sum_div]
      rw [hsum_sub]
      exact div_self hαpos.ne'
    have hx'_mem : x' ∈ real F := by
      rw [mem_real_iff] at hx ⊢
      obtain ⟨A, hA, hxA⟩ := hx
      refine ⟨A, hA, ?_⟩
      refine mem_face_of_support_subset hx'_nonneg hx'_sum ?_
      intro w hw
      have hxw_ne : x w ≠ 0 := by
        intro hxw0
        have hmw0 : m w = 0 :=
          le_antisymm (by simpa [hxw0] using hm_le_x w) (hm0 w)
        have hx'w0 : x' w = 0 := by simp [x', hxw0, hmw0]
        exact ((mem_supportOf x' w).1 hw) hx'w0
      exact supportOf_subset_of_mem_face hxA ((mem_supportOf x w).2 hxw_ne)
    have hy'_mem : y' ∈ real F := by
      rw [mem_real_iff] at hy ⊢
      obtain ⟨A, hA, hyA⟩ := hy
      refine ⟨A, hA, ?_⟩
      refine mem_face_of_support_subset hy'_nonneg hy'_sum ?_
      intro w hw
      have hyw_ne : y w ≠ 0 := by
        intro hyw0
        have hmw0 : m w = 0 :=
          le_antisymm (by simpa [hyw0] using hm_le_y w) (hm0 w)
        have hy'w0 : y' w = 0 := by simp [y', hyw0, hmw0]
        exact ((mem_supportOf y' w).1 hw) hy'w0
      exact supportOf_subset_of_mem_face hyA ((mem_supportOf y w).2 hyw_ne)
    have hprod' : ∀ w, x' w * y' w = 0 := by
      intro w
      rcases le_total (x w) (y w) with h | h
      · have hx'w0 : x' w = 0 := by
          simp [x', m, min_eq_left h]
        simp [hx'w0]
      · have hy'w0 : y' w = 0 := by
          simp [y', m, min_eq_right h]
        simp [hy'w0]
    have hxy_diff : x - y = α • (x' - y') := by
      funext w
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, x', y']
      field_simp [hαpos.ne']
    have hdist : dist x y = α * dist x' y' := by
      rw [dist_eq_norm, dist_eq_norm, hxy_diff, norm_smul, Real.norm_eq_abs,
        abs_of_pos hαpos]
    have hT_diff : T x - T y = α • (T x' - T y') := by
      rw [← map_sub, hxy_diff, map_smul, map_sub]
    have hdistT : dist (T x) (T y) = α * dist (T x') (T y') := by
      rw [dist_eq_norm, dist_eq_norm, hT_diff, norm_smul, Real.norm_eq_abs,
        abs_of_pos hαpos]
    have hpP : (x', y') ∈ P := ⟨hx'_mem, hy'_mem, hprod'⟩
    calc c * dist x y = c * (α * dist x' y') := by rw [hdist]
      _ = α * (c * dist x' y') := by ring
      _ ≤ α * dist (T x') (T y') := by
            exact mul_le_mul_of_nonneg_left (hcP (x', y') hpP) hαpos.le
      _ = dist (T x) (T y) := by rw [hdistT]


lemma linear_cross_lower
    {W E : Type} [Fintype W] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F G : Finset (Finset W)) (A B : (W → ℝ) →L[ℝ] E)
    (hAB : ∀ x ∈ real F, ∀ y ∈ real G, A x = B y → x = y)
    (hmix : ∀ w ∈ real F, w ∈ real G → A w = B w) :
    ∃ c : ℝ, 0 < c ∧ ∀ x ∈ real F, ∀ y ∈ real G,
      c * dist x y ≤ dist (A x) (B y) := by
  classical
  let P : Set ((W → ℝ) × (W → ℝ)) :=
    {p | p.1 ∈ real F ∧ p.2 ∈ real G ∧ ∀ w, p.1 w * p.2 w = 0}
  have hclosed_real : IsClosed {p : (W → ℝ) × (W → ℝ) | p.1 ∈ real F ∧ p.2 ∈ real G} :=
    (isClosed_real F).preimage continuous_fst |>.inter
      ((isClosed_real G).preimage continuous_snd)
  have hclosed_zero : IsClosed {p : (W → ℝ) × (W → ℝ) | ∀ w, p.1 w * p.2 w = 0} := by
    have hset : {p : (W → ℝ) × (W → ℝ) | ∀ w, p.1 w * p.2 w = 0} =
        ⋂ w, {p : (W → ℝ) × (W → ℝ) | p.1 w * p.2 w = 0} := by
      ext p
      simp
    rw [hset]
    exact isClosed_iInter fun w => isClosed_eq (by fun_prop) continuous_const
  have hclosedP : IsClosed P := by
    have : P = {p : (W → ℝ) × (W → ℝ) | p.1 ∈ real F ∧ p.2 ∈ real G} ∩
        {p : (W → ℝ) × (W → ℝ) | ∀ w, p.1 w * p.2 w = 0} := by
      ext p; simp [P, and_assoc]
    rw [this]
    exact hclosed_real.inter hclosed_zero
  have hP_compact : IsCompact P := by
    refine ((isCompact_real F).prod (isCompact_real G)).of_isClosed_subset hclosedP ?_
    intro p hp
    exact ⟨hp.1, hp.2.1⟩
  have hne_of_prod_zero : ∀ p ∈ P, p.1 ≠ p.2 := by
    rintro p ⟨h1, -, hprod⟩ heq
    have hsum := sum_of_mem_real h1
    have hzero : ∑ w, p.1 w = 0 := by
      refine Finset.sum_eq_zero fun w _ => ?_
      have h := hprod w
      rw [heq] at h
      have h2 : p.2 w = 0 := by
        rcases mul_eq_zero.1 h with h' | h' <;> exact h'
      rw [heq]
      exact h2
    rw [hzero] at hsum
    norm_num at hsum
  have hratio_pos : ∀ p ∈ P, 0 < dist (A p.1) (B p.2) / dist p.1 p.2 := by
    intro p hp
    have hnum_ne : dist (A p.1) (B p.2) ≠ 0 := by
      intro hd
      have hT : A p.1 = B p.2 := dist_eq_zero.1 hd
      have heq : p.1 = p.2 := hAB p.1 hp.1 p.2 hp.2.1 hT
      exact hne_of_prod_zero p hp heq
    have hden_ne : dist p.1 p.2 ≠ 0 := by
      intro hd
      exact hne_of_prod_zero p hp (dist_eq_zero.1 hd)
    exact div_pos (lt_of_le_of_ne dist_nonneg (Ne.symm hnum_ne))
      (lt_of_le_of_ne dist_nonneg (Ne.symm hden_ne))
  have hcont : ContinuousOn (fun p : (W → ℝ) × (W → ℝ) =>
      dist (A p.1) (B p.2) / dist p.1 p.2) P := by
    have hnum : Continuous fun p : (W → ℝ) × (W → ℝ) => dist (A p.1) (B p.2) :=
      ((A.continuous.comp continuous_fst).dist (B.continuous.comp continuous_snd))
    have hden : Continuous fun p : (W → ℝ) × (W → ℝ) => dist p.1 p.2 :=
      continuous_fst.dist continuous_snd
    refine hnum.continuousOn.div hden.continuousOn ?_
    intro p hp
    intro hd
    exact hne_of_prod_zero p hp (dist_eq_zero.1 hd)
  obtain ⟨c, hcpos, hcP⟩ : ∃ c : ℝ, 0 < c ∧ ∀ p ∈ P,
      c * dist p.1 p.2 ≤ dist (A p.1) (B p.2) := by
    by_cases hne : P.Nonempty
    · obtain ⟨p0, hp0, hmin⟩ := hP_compact.exists_isMinOn hne hcont
      have hc0 : 0 < dist (A p0.1) (B p0.2) / dist p0.1 p0.2 := hratio_pos p0 hp0
      refine ⟨dist (A p0.1) (B p0.2) / dist p0.1 p0.2, hc0, fun p hp => ?_⟩
      have hden_pos : 0 < dist p.1 p.2 :=
        dist_pos.2 (hne_of_prod_zero p hp)
      have hle : dist (A p0.1) (B p0.2) / dist p0.1 p0.2 ≤
          dist (A p.1) (B p.2) / dist p.1 p.2 := isMinOn_iff.1 hmin p hp
      exact (le_div_iff₀ hden_pos).1 hle
    · exact ⟨1, one_pos, fun p hp => (hne ⟨p, hp⟩).elim⟩
  refine ⟨c, hcpos, ?_⟩
  intro x hx y hy
  by_cases hxy : x = y
  · subst hxy
    have hEq : A x = B x := hmix x hx hy
    simp [hEq]
  · have hx0 : ∀ w, 0 ≤ x w := nonneg_of_mem_real hx
    have hy0 : ∀ w, 0 ≤ y w := nonneg_of_mem_real hy
    have hsumx := sum_of_mem_real hx
    have hsumy := sum_of_mem_real hy
    let m : W → ℝ := fun w => min (x w) (y w)
    have hm_le_x : ∀ w, m w ≤ x w := fun w => min_le_left _ _
    have hm_le_y : ∀ w, m w ≤ y w := fun w => min_le_right _ _
    have hm0 : ∀ w, 0 ≤ m w := fun w => le_min (hx0 w) (hy0 w)
    let s : ℝ := ∑ w, m w
    have hs_le_one : s ≤ 1 := by
      calc s = ∑ w, m w := rfl
        _ ≤ ∑ w, x w := Finset.sum_le_sum fun w _ => hm_le_x w
        _ = 1 := hsumx
    have hαpos : 0 < 1 - s := by
      refine sub_pos.2 (lt_of_le_of_ne hs_le_one ?_)
      intro hs1
      have hx_eq : x = m := by
        refine eq_of_sum_eq_and_le (a := x) (b := m) hm_le_x ?_
        rw [hsumx, ← hs1]
      have hy_eq : y = m := by
        refine eq_of_sum_eq_and_le (a := y) (b := m) hm_le_y ?_
        rw [hsumy, ← hs1]
      exact hxy (hx_eq.trans hy_eq.symm)
    let α : ℝ := 1 - s
    let x' : W → ℝ := fun w => (x w - m w) / α
    let y' : W → ℝ := fun w => (y w - m w) / α
    have hx'_nonneg : ∀ w, 0 ≤ x' w := fun w =>
      div_nonneg (sub_nonneg.2 (hm_le_x w)) hαpos.le
    have hy'_nonneg : ∀ w, 0 ≤ y' w := fun w =>
      div_nonneg (sub_nonneg.2 (hm_le_y w)) hαpos.le
    have hx'_sum : ∑ w, x' w = 1 := by
      have hsum_sub : ∑ w, (x w - m w) = 1 - s := by
        rw [Finset.sum_sub_distrib, hsumx]
      simp only [x', ← Finset.sum_div]
      rw [hsum_sub]
      exact div_self hαpos.ne'
    have hy'_sum : ∑ w, y' w = 1 := by
      have hsum_sub : ∑ w, (y w - m w) = 1 - s := by
        rw [Finset.sum_sub_distrib, hsumy]
      simp only [y', ← Finset.sum_div]
      rw [hsum_sub]
      exact div_self hαpos.ne'
    have hx'_mem : x' ∈ real F := by
      rw [mem_real_iff] at hx ⊢
      obtain ⟨A0, hA0, hxA0⟩ := hx
      refine ⟨A0, hA0, ?_⟩
      refine mem_face_of_support_subset hx'_nonneg hx'_sum ?_
      intro w hw
      have hxw_ne : x w ≠ 0 := by
        intro hxw0
        have hmw0 : m w = 0 :=
          le_antisymm (by simpa [hxw0] using hm_le_x w) (hm0 w)
        have hx'w0 : x' w = 0 := by simp [x', hxw0, hmw0]
        exact ((mem_supportOf x' w).1 hw) hx'w0
      exact supportOf_subset_of_mem_face hxA0 ((mem_supportOf x w).2 hxw_ne)
    have hy'_mem : y' ∈ real G := by
      rw [mem_real_iff] at hy ⊢
      obtain ⟨A0, hA0, hyA0⟩ := hy
      refine ⟨A0, hA0, ?_⟩
      refine mem_face_of_support_subset hy'_nonneg hy'_sum ?_
      intro w hw
      have hyw_ne : y w ≠ 0 := by
        intro hyw0
        have hmw0 : m w = 0 :=
          le_antisymm (by simpa [hyw0] using hm_le_y w) (hm0 w)
        have hy'w0 : y' w = 0 := by simp [y', hyw0, hmw0]
        exact ((mem_supportOf y' w).1 hw) hy'w0
      exact supportOf_subset_of_mem_face hyA0 ((mem_supportOf y w).2 hyw_ne)
    have hprod' : ∀ w, x' w * y' w = 0 := by
      intro w
      rcases le_total (x w) (y w) with h | h
      · have hx'w0 : x' w = 0 := by simp [x', m, min_eq_left h]
        simp [hx'w0]
      · have hy'w0 : y' w = 0 := by simp [y', m, min_eq_right h]
        simp [hy'w0]
    have hxy_diff : x - y = α • (x' - y') := by
      funext w
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, x', y']
      field_simp [hαpos.ne']
    have hm_eq : A m = B m := by
      by_cases hs0 : s = 0
      · have hm_zero : m = 0 := by
          funext w
          have hle := hm0 w
          have hsum0 : ∀ w, m w = 0 := by
            have := (Finset.sum_eq_zero_iff_of_nonneg fun w _ => hm0 w).1 hs0
            exact fun w => this w (Finset.mem_univ w)
          exact hsum0 w
        simp [hm_zero]
      · have hspos : 0 < s := lt_of_le_of_ne (Finset.sum_nonneg fun w _ => hm0 w) (Ne.symm hs0)
        let w0 : W → ℝ := fun w => m w / s
        have hw0_nonneg : ∀ w, 0 ≤ w0 w := fun w => div_nonneg (hm0 w) hspos.le
        have hw0_sum : ∑ w, w0 w = 1 := by
          simp only [w0, ← Finset.sum_div]
          exact div_self hspos.ne'
        have hw0_memF : w0 ∈ real F := by
          rw [mem_real_iff] at hx ⊢
          obtain ⟨A0, hA0, hxA0⟩ := hx
          refine ⟨A0, hA0, mem_face_of_support_subset hw0_nonneg hw0_sum ?_⟩
          intro w hw
          have hmw_ne : m w ≠ 0 := by
            intro hmw0
            have hw0w0 : w0 w = 0 := by simp [w0, hmw0]
            exact ((mem_supportOf w0 w).1 hw) hw0w0
          have hxw_ne : x w ≠ 0 := by
            intro hxw0
            have hmw0 : m w = 0 := le_antisymm (by simpa [hxw0] using hm_le_x w) (hm0 w)
            exact hmw_ne hmw0
          exact supportOf_subset_of_mem_face hxA0 ((mem_supportOf x w).2 hxw_ne)
        have hw0_memG : w0 ∈ real G := by
          rw [mem_real_iff] at hy ⊢
          obtain ⟨A0, hA0, hyA0⟩ := hy
          refine ⟨A0, hA0, mem_face_of_support_subset hw0_nonneg hw0_sum ?_⟩
          intro w hw
          have hmw_ne : m w ≠ 0 := by
            intro hmw0
            have hw0w0 : w0 w = 0 := by simp [w0, hmw0]
            exact ((mem_supportOf w0 w).1 hw) hw0w0
          have hyw_ne : y w ≠ 0 := by
            intro hyw0
            have hmw0 : m w = 0 := le_antisymm (by simpa [hyw0] using hm_le_y w) (hm0 w)
            exact hmw_ne hmw0
          exact supportOf_subset_of_mem_face hyA0 ((mem_supportOf y w).2 hyw_ne)
        have hw0_eq : A w0 = B w0 := hmix w0 hw0_memF hw0_memG
        have hm_smul : m = s • w0 := by
          funext w
          simp only [w0, Pi.smul_apply, smul_eq_mul]
          field_simp [hspos.ne']
        rw [hm_smul, map_smul, map_smul, hw0_eq]
    have hdist : dist x y = α * dist x' y' := by
      rw [dist_eq_norm, dist_eq_norm, hxy_diff, norm_smul, Real.norm_eq_abs,
        abs_of_pos hαpos]
    have hT_diff : A x - B y = α • (A x' - B y') := by
      have hxsplit : x = m + (x - m) := by abel
      have hysplit : y = m + (y - m) := by abel
      have hxm : x - m = α • x' := by
        funext w
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, x', α]
        field_simp [hαpos.ne']
      have hym : y - m = α • y' := by
        funext w
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, y', α]
        field_simp [hαpos.ne']
      calc A x - B y = A (m + (x - m)) - B (m + (y - m)) := by rw [← hxsplit, ← hysplit]
        _ = (A m + A (x - m)) - (B m + B (y - m)) := by rw [map_add, map_add]
        _ = A (x - m) - B (y - m) := by rw [hm_eq]; abel
        _ = A (α • x') - B (α • y') := by rw [hxm, hym]
        _ = α • A x' - α • B y' := by rw [map_smul, map_smul]
        _ = α • (A x' - B y') := by rw [smul_sub]
    have hdistT : dist (A x) (B y) = α * dist (A x') (B y') := by
      rw [dist_eq_norm, dist_eq_norm, hT_diff, norm_smul, Real.norm_eq_abs,
        abs_of_pos hαpos]
    have hpP : (x', y') ∈ P := ⟨hx'_mem, hy'_mem, hprod'⟩
    calc c * dist x y = c * (α * dist x' y') := by rw [hdist]
      _ = α * (c * dist x' y') := by ring
      _ ≤ α * dist (A x') (B y') := by
            exact mul_le_mul_of_nonneg_left (hcP (x', y') hpP) hαpos.le
      _ = dist (A x) (B y) := by rw [hdistT]




example {B : Type} [TopologicalSpace B] {n : ℕ} [ChartedSpace (VFC.Rn n) B]
    [IsManifold 𝓘(ℝ, VFC.Rn n) ∞ B]
    {e e' : PartialHomeomorph B (VFC.Rn n)} :
    (e.symm.trans e').symm = e'.symm.trans e := by
  rfl

lemma local_lower_of_contDiffOn_partialHomeo
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : PartialHomeomorph E E)
    (hf : ContDiffOn ℝ ∞ (f : E → E) f.source)
    (hfi : ContDiffOn ℝ ∞ (f.symm : E → E) f.target)
    {u : E} (hu : u ∈ f.source) :
    ∃ c : ℝ, 0 < c ∧ ∃ s : ℝ, 0 < s ∧ Metric.ball u s ⊆ f.source ∧
      ∀ v ∈ Metric.ball u s, ∀ w ∈ Metric.ball u s,
        c * dist v w ≤ dist (f v) (f w) := by
  have hfu : ContDiffAt ℝ ∞ (f : E → E) u :=
    hf.contDiffAt (f.open_source.mem_nhds hu)
  have hf1 : ContDiffAt ℝ 1 (f : E → E) u := hfu.of_le (by simp)
  have hfu_target : f u ∈ f.target := f.map_source hu
  have htf : ContDiffAt ℝ ∞ (f.symm : E → E) (f u) :=
    hfi.contDiffAt (f.open_target.mem_nhds hfu_target)
  have htf1 : ContDiffAt ℝ 1 (f.symm : E → E) (f u) := htf.of_le (by simp)
  obtain ⟨K, t, ht, hK⟩ := htf1.exists_lipschitzOnWith
  have hpre : (f : E → E) ⁻¹' t ∈ nhds u :=
    hf1.continuousAt.tendsto ht
  have hsrc : f.source ∈ nhds u := f.open_source.mem_nhds hu
  have hinter : f.source ∩ (f : E → E) ⁻¹' t ∈ nhds u := Filter.inter_mem hsrc hpre
  obtain ⟨s, hs, hball⟩ := Metric.mem_nhds_iff.1 hinter
  have hball_src : Metric.ball u s ⊆ f.source := fun x hx => (hball hx).1
  have hball_t : ∀ v ∈ Metric.ball u s, f v ∈ t := fun v hv => (hball hv).2
  have hlip : ∀ v ∈ Metric.ball u s, ∀ w ∈ Metric.ball u s,
      dist v w ≤ (K : ℝ) * dist (f v) (f w) := by
    intro v hv w hw
    have h := hK.dist_le_mul (f v) (hball_t v hv) (f w) (hball_t w hw)
    rwa [f.left_inv (hball_src hv), f.left_inv (hball_src hw)] at h
  by_cases hK0 : (K : ℝ) = 0
  · refine ⟨1, one_pos, s, hs, hball_src, fun v hv w hw => ?_⟩
    have hzero : dist v w = 0 := by
      have := hlip v hv w hw
      rw [hK0, zero_mul] at this
      exact le_antisymm (by simpa using this) dist_nonneg
    simp [hzero, dist_nonneg]
  · have hKpos : (0 : ℝ) < (K : ℝ) :=
      lt_of_le_of_ne K.coe_nonneg (Ne.symm hK0)
    refine ⟨(K : ℝ)⁻¹, inv_pos.2 hKpos, s, hs, hball_src, fun v hv w hw => ?_⟩
    have h := hlip v hv w hw
    calc (K : ℝ)⁻¹ * dist v w ≤ (K : ℝ)⁻¹ * ((K : ℝ) * dist (f v) (f w)) :=
          mul_le_mul_of_nonneg_left h (inv_nonneg.2 hKpos.le)
      _ = dist (f v) (f w) := by field_simp [hK0]

example {B : Type} [TopologicalSpace B] {n : ℕ} [ChartedSpace (VFC.Rn n) B]
    [IsManifold 𝓘(ℝ, VFC.Rn n) ∞ B]
    {e e' : PartialHomeomorph B (VFC.Rn n)}
    (he : e ∈ atlas (VFC.Rn n) B) (he' : e' ∈ atlas (VFC.Rn n) B) :
    ContDiffOn ℝ ∞ ((e.symm.trans e' : PartialHomeomorph (VFC.Rn n) (VFC.Rn n)) :
      VFC.Rn n → VFC.Rn n) (e.symm.trans e').source := by
  have hmax_e : e ∈ IsManifold.maximalAtlas (𝓘(ℝ, VFC.Rn n)) ∞ B :=
    IsManifold.subset_maximalAtlas he
  have hmax_e' : e' ∈ IsManifold.maximalAtlas (𝓘(ℝ, VFC.Rn n)) ∞ B :=
    IsManifold.subset_maximalAtlas he'
  have hgrp : e.symm.trans e' ∈ contDiffGroupoid ∞ (𝓘(ℝ, VFC.Rn n)) :=
    IsManifold.compatible_of_mem_maximalAtlas hmax_e hmax_e'
  have hcm := contMDiffOn_of_mem_contDiffGroupoid hgrp
  exact hcm.contDiffOn

example {B : Type} [TopologicalSpace B] {n : ℕ} [ChartedSpace (VFC.Rn n) B]
    [IsManifold 𝓘(ℝ, VFC.Rn n) ∞ B]
    {e e' : PartialHomeomorph B (VFC.Rn n)}
    (he : e ∈ atlas (VFC.Rn n) B) (he' : e' ∈ atlas (VFC.Rn n) B) :
    ContDiffOn ℝ ∞ ((e.symm.trans e').symm : VFC.Rn n → VFC.Rn n)
      (e.symm.trans e').target := by
  have hmax_e : e ∈ IsManifold.maximalAtlas (𝓘(ℝ, VFC.Rn n)) ∞ B :=
    IsManifold.subset_maximalAtlas he
  have hmax_e' : e' ∈ IsManifold.maximalAtlas (𝓘(ℝ, VFC.Rn n)) ∞ B :=
    IsManifold.subset_maximalAtlas he'
  have hgrp : e'.symm.trans e ∈ contDiffGroupoid ∞ (𝓘(ℝ, VFC.Rn n)) :=
    IsManifold.compatible_of_mem_maximalAtlas hmax_e' hmax_e
  have hcm := contMDiffOn_of_mem_contDiffGroupoid hgrp
  have hsym : e'.symm.trans e = (e.symm.trans e').symm := rfl
  rw [← hsym]
  exact hcm.contDiffOn


lemma chart_transition_local_lower
    {B : Type} [TopologicalSpace B] {n : ℕ} [ChartedSpace (VFC.Rn n) B]
    [IsManifold 𝓘(ℝ, VFC.Rn n) ∞ B]
    {e e' : PartialHomeomorph B (VFC.Rn n)}
    (he : e ∈ atlas (VFC.Rn n) B) (he' : e' ∈ atlas (VFC.Rn n) B)
    {u : VFC.Rn n} (hu : u ∈ e.target) (hus : e.symm u ∈ e'.source) :
    ∃ c : ℝ, 0 < c ∧ ∃ s : ℝ, 0 < s ∧
      ∀ v w : VFC.Rn n, dist v u < s → dist w u < s →
        v ∈ e.target ∧ w ∈ e.target ∧ e.symm v ∈ e'.source ∧ e.symm w ∈ e'.source ∧
        c * dist v w ≤ dist (e' (e.symm v)) (e' (e.symm w)) := by
  let f : PartialHomeomorph (VFC.Rn n) (VFC.Rn n) := e.symm.trans e'
  have hf_src : u ∈ f.source := by
    have : u ∈ e.target ∩ (e.symm : VFC.Rn n → B) ⁻¹' e'.source := ⟨hu, hus⟩
    simpa [f, PartialHomeomorph.trans_source, PartialHomeomorph.symm_source] using this
  have hf_sm : ContDiffOn ℝ ∞ (f : VFC.Rn n → VFC.Rn n) f.source := by
    have hmax_e : e ∈ IsManifold.maximalAtlas (𝓘(ℝ, VFC.Rn n)) ∞ B :=
      IsManifold.subset_maximalAtlas he
    have hmax_e' : e' ∈ IsManifold.maximalAtlas (𝓘(ℝ, VFC.Rn n)) ∞ B :=
      IsManifold.subset_maximalAtlas he'
    have hgrp : e.symm.trans e' ∈ contDiffGroupoid ∞ (𝓘(ℝ, VFC.Rn n)) :=
      IsManifold.compatible_of_mem_maximalAtlas hmax_e hmax_e'
    exact (contMDiffOn_of_mem_contDiffGroupoid hgrp).contDiffOn
  have hfi_sm : ContDiffOn ℝ ∞ (f.symm : VFC.Rn n → VFC.Rn n) f.target := by
    have hmax_e : e ∈ IsManifold.maximalAtlas (𝓘(ℝ, VFC.Rn n)) ∞ B :=
      IsManifold.subset_maximalAtlas he
    have hmax_e' : e' ∈ IsManifold.maximalAtlas (𝓘(ℝ, VFC.Rn n)) ∞ B :=
      IsManifold.subset_maximalAtlas he'
    have hgrp : e'.symm.trans e ∈ contDiffGroupoid ∞ (𝓘(ℝ, VFC.Rn n)) :=
      IsManifold.compatible_of_mem_maximalAtlas hmax_e' hmax_e
    have hcm := contMDiffOn_of_mem_contDiffGroupoid hgrp
    have hsym : e'.symm.trans e = (e.symm.trans e').symm := rfl
    rw [← hsym]
    exact hcm.contDiffOn
  obtain ⟨c, hc, s, hs, hball, hlow⟩ :=
    local_lower_of_contDiffOn_partialHomeo f hf_sm hfi_sm hf_src
  refine ⟨c, hc, s, hs, fun v w hv hw => ?_⟩
  have hvball : v ∈ Metric.ball u s := hv
  have hwball : w ∈ Metric.ball u s := hw
  have hvsrc : v ∈ f.source := hball hvball
  have hwsrc : w ∈ f.source := hball hwball
  have hvprops : v ∈ e.target ∧ e.symm v ∈ e'.source := by
    simpa [f, PartialHomeomorph.trans_source, PartialHomeomorph.symm_source] using hvsrc
  have hwprops : w ∈ e.target ∧ e.symm w ∈ e'.source := by
    simpa [f, PartialHomeomorph.trans_source, PartialHomeomorph.symm_source] using hwsrc
  refine ⟨hvprops.1, hwprops.1, hvprops.2, hwprops.2, ?_⟩
  have h := hlow v hvball w hwball
  simpa [f, PartialHomeomorph.trans_apply] using h



lemma real_simplexComplex {U : Type} [Fintype U] :
    real (simplexComplex U) = stdSimplex ℝ U := by
  ext w
  constructor
  · intro hw
    rw [mem_real_iff] at hw
    obtain ⟨A, -, hwA⟩ := hw
    exact face_subset_stdSimplex A hwA
  · intro hw
    rw [mem_real_iff]
    refine ⟨Finset.univ, ?_, ?_⟩
    · simp [simplexComplex]
    · exact ⟨hw.1, hw.2, fun v _ => Finset.mem_univ v⟩


variable {B : Type} [TopologicalSpace B] [T2Space B] [SecondCountableTopology B] [CompactSpace B]
    {n : ℕ} [ChartedSpace (VFC.Rn n) B] [IsManifold 𝓘(ℝ, VFC.Rn n) ∞ B]
    {V W : Type} [Fintype V] [Fintype W]
    {F : Finset (Finset V)} {g : (V → ℝ) → B}
    (hi : GlueInput B n V F g)
    (P : PushoutData W F hi.F₁ hi.p hi.r)

/-- On the simplex side the glued map is the chart inverse of the affine map. -/
lemma gluedMap_eq_symm_of_mem_Gb
    {y : W → ℝ} (hy : y ∈ real P.Gb) :
    gluedMap P g hi.e y = hi.e.symm (lin hi.r (lin P.b y)) := by
  by_cases hyG : y ∈ real P.Ga
  · have hglue := (P.glue y hyG y hy).mp rfl
    have hlin : lin P.a y ∈ real hi.F₁ := hglue.1
    have hp : lin hi.p (lin P.a y) = lin hi.r (lin P.b y) := hglue.2
    have hfin := hi.F₁_affine (lin P.a y) hlin
    have hdef : gluedMap P g hi.e y = g (lin P.a y) := by
      simp [gluedMap, hyG]
    have harg : lin hi.r (lin P.b y) = hi.e (g (lin P.a y)) := by
      rw [hfin.2, hp]
    rw [hdef, harg, hi.e.left_inv hfin.1]
  · simp [gluedMap, hyG]

lemma gluedMap_eq_g_of_mem_Ga
    {y : W → ℝ} (hy : y ∈ real P.Ga) :
    gluedMap P g hi.e y = g (lin P.a y) := by
  simp [gluedMap, hy]

lemma e_gluedMap_of_Gstar
    {S : Finset W}
    (hS : ∀ A ∈ P.Ga, S ⊆ A → lin P.a '' face A ⊆ real hi.F₁)
    {y : W → ℝ} (hy : y ∈ real (P.Ga.filter (fun A => S ⊆ A))) :
    hi.e (gluedMap P g hi.e y) = lin hi.p (lin P.a y) := by
  rw [mem_real_iff] at hy
  obtain ⟨A, hA, hyA⟩ := hy
  obtain ⟨hAGa, hSA⟩ := Finset.mem_filter.1 hA
  have hyGa : y ∈ real P.Ga := (mem_real_iff).2 ⟨A, hAGa, hyA⟩
  have hlin : lin P.a y ∈ real hi.F₁ := hS A hAGa hSA ⟨y, hyA, rfl⟩
  rw [gluedMap_eq_g_of_mem_Ga hi P hyGa]
  exact (hi.F₁_affine (lin P.a y) hlin).2



lemma lin_mem_face_of_mem_face {V W : Type} [Fintype V] [Fintype W]
    {A : Finset W} {A' : Finset V} {p : W → V → ℝ}
    (hp : ∀ w ∈ A, p w ∈ face A') {z : W → ℝ} (hz : z ∈ face A) :
    lin p z ∈ face A' := by
  have hz0 : ∀ w, 0 ≤ z w := hz.1
  have hzsum : ∑ w, z w = 1 := hz.2.1
  have hzsupp : ∀ w, z w ≠ 0 → w ∈ A := hz.2.2
  have hcoord : ∀ v, (lin p z) v = ∑ w, z w * p w v := by
    intro v
    simp [lin, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have hterm_nonneg : ∀ w v, 0 ≤ z w * p w v := by
    intro w v
    by_cases hw : w ∈ A
    · exact mul_nonneg (hz0 w) ((hp w hw).1 v)
    · have hzw : z w = 0 := by
        by_contra hne
        exact hw (hzsupp w hne)
      simp [hzw]
  refine ⟨?_, ?_, ?_⟩
  · intro v
    rw [hcoord v]
    exact Finset.sum_nonneg fun w _ => hterm_nonneg w v
  · have h1 : ∑ v, (lin p z) v = ∑ v, ∑ w, z w * p w v :=
      Finset.sum_congr rfl fun v _ => hcoord v
    rw [h1]
    calc ∑ v, ∑ w, z w * p w v = ∑ w, ∑ v, z w * p w v := Finset.sum_comm
      _ = ∑ w, z w * ∑ v, p w v := by
            refine Finset.sum_congr rfl fun w _ => ?_
            rw [Finset.mul_sum]
      _ = ∑ w, z w := by
            refine Finset.sum_congr rfl fun w _ => ?_
            by_cases hw : w ∈ A
            · rw [(hp w hw).2.1]; ring
            · have hzw : z w = 0 := by
                by_contra hne
                exact hw (hzsupp w hne)
              rw [hzw]; ring
      _ = 1 := hzsum
  · intro v hv
    by_contra hvA'
    apply hv
    rw [hcoord v]
    exact Finset.sum_eq_zero fun w _ => by
      by_cases hw : w ∈ A
      · have hpv : p w v = 0 := by
          by_contra hpne
          exact hvA' ((hp w hw).2.2 v hpne)
        simp [hpv]
      · have hzw : z w = 0 := by
          by_contra hne
          exact hw (hzsupp w hne)
        simp [hzw]

lemma lin_r_injOn {n : ℕ} {r : Fin (n + 1) → VFC.Rn n}
    (hr : AffineIndependent ℝ r) :
    Set.InjOn (lin r) (stdSimplex ℝ (Fin (n + 1))) := by
  intro u hu v hv h
  have hsum : ∑ i, (u i - v i) = 0 := by
    rw [Finset.sum_sub_distrib, hu.2, hv.2, sub_self]
  have hvec : ∑ i, (u i - v i) • r i = 0 := by
    have h1 : ∑ i, u i • r i = ∑ i, v i • r i := by
      simpa [lin] using h
    have h2 : ∑ i, (u i - v i) • r i =
        ∑ i, u i • r i - ∑ i, v i • r i := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => sub_smul (u i) (v i) (r i)
    rw [h2, h1, sub_self]
  have hall := (affineIndependent_iff.mp hr) Finset.univ
    (fun i => u i - v i) hsum hvec
  funext i
  exact sub_eq_zero.mp (hall i (Finset.mem_univ i))


lemma lin_b_mem_stdSimplex {y : W → ℝ} (hy : y ∈ real P.Gb) :
    lin P.b y ∈ stdSimplex ℝ (Fin (n + 1)) := by
  have h := P.bij_b.mapsTo hy
  rwa [real_simplexComplex] at h

lemma lin_a_mem_real_F {y : W → ℝ} (hy : y ∈ real P.Ga) :
    lin P.a y ∈ real F := P.bij_a.mapsTo hy

lemma Bclm_injOn (hr : AffineIndependent ℝ hi.r) :
    Set.InjOn ((linCLM hi.r).comp (linCLM P.b)) (real P.Gb) := by
  intro y hy z hz h
  have hb : lin P.b y = lin P.b z := by
    have hyS := lin_b_mem_stdSimplex (hi := hi) (P := P) hy
    have hzS := lin_b_mem_stdSimplex (hi := hi) (P := P) hz
    have hlin : lin hi.r (lin P.b y) = lin hi.r (lin P.b z) := by
      simpa [ContinuousLinearMap.comp_apply, linCLM_apply] using h
    exact lin_r_injOn hr hyS hzS hlin
  exact P.bij_b.injOn hy hz hb

lemma lin_a_face_subset_F₁
    {x : W → ℝ} {A : Finset W} (hxGa : x ∈ real P.Ga) (hxGb : x ∈ real P.Gb)
    (hA : A ∈ P.Ga) (hxfaceA : x ∈ face A) :
    lin P.a '' face A ⊆ real hi.F₁ := by
  obtain ⟨A_F, hA_F, ha_mem⟩ := P.face_a A hA
  have hlinx_face : lin P.a x ∈ face A_F := lin_mem_face_of_mem_face ha_mem hxfaceA
  have hglue := (P.glue x hxGa x hxGb).mp rfl
  obtain ⟨hlinx_F₁, hpx_eq⟩ := hglue
  have hfin := hi.F₁_affine (lin P.a x) hlinx_F₁
  have hbxS := lin_b_mem_stdSimplex (hi := hi) (P := P) hxGb
  have hcapture : A_F ∈ hi.F₁ := by
    refine hi.F₁_capture A_F hA_F ⟨lin P.a x, hlinx_face, hfin.1, ?_⟩
    refine ⟨lin P.b x, hbxS, ?_⟩
    rw [hfin.2, hpx_eq]
  intro z hz
  obtain ⟨w, hw, rfl⟩ := hz
  exact (mem_real_iff).2 ⟨A_F, hcapture, lin_mem_face_of_mem_face ha_mem hw⟩

lemma lin_a_mem_F₁_of_mem_Gstar
    {x : W → ℝ} {S : Finset W} (hxGa : x ∈ real P.Ga) (hxGb : x ∈ real P.Gb)
    (hxS : ∀ A ∈ P.Ga, S ⊆ A → x ∈ face A)
    {y : W → ℝ} (hy : y ∈ real (P.Ga.filter (fun A => S ⊆ A))) :
    lin P.a y ∈ real hi.F₁ := by
  rw [mem_real_iff] at hy
  obtain ⟨A, hA, hyA⟩ := hy
  obtain ⟨hAGa, hSA⟩ := Finset.mem_filter.1 hA
  exact lin_a_face_subset_F₁ (hi := hi) (P := P) hxGa hxGb hAGa (hxS A hAGa hSA)
    ⟨y, hyA, rfl⟩

lemma mem_Ga_of_mem_Gstar {S : Finset W}
    {y : W → ℝ} (hy : y ∈ real (P.Ga.filter (fun A => S ⊆ A))) :
    y ∈ real P.Ga := by
  rw [mem_real_iff] at hy ⊢
  obtain ⟨A, hA, hyA⟩ := hy
  exact ⟨A, (Finset.mem_filter.1 hA).1, hyA⟩

lemma Aclm_injOn_Gstar (hr : AffineIndependent ℝ hi.r)
    {x : W → ℝ} {S : Finset W} (hxGa : x ∈ real P.Ga) (hxGb : x ∈ real P.Gb)
    (hxS : ∀ A ∈ P.Ga, S ⊆ A → x ∈ face A) :
    Set.InjOn ((linCLM hi.p).comp (linCLM P.a))
      (real (P.Ga.filter (fun A => S ⊆ A))) := by
  intro y hy z hz hEq
  have hliny : lin P.a y ∈ real hi.F₁ :=
    lin_a_mem_F₁_of_mem_Gstar (hi := hi) (P := P) hxGa hxGb hxS hy
  have hlinz : lin P.a z ∈ real hi.F₁ :=
    lin_a_mem_F₁_of_mem_Gstar (hi := hi) (P := P) hxGa hxGb hxS hz
  have hyGa : y ∈ real P.Ga := mem_Ga_of_mem_Gstar (hi := hi) (P := P) hy
  have hzGa : z ∈ real P.Ga := mem_Ga_of_mem_Gstar (hi := hi) (P := P) hz
  have hp_eq : lin hi.p (lin P.a y) = lin hi.p (lin P.a z) := by
    simpa [ContinuousLinearMap.comp_apply, linCLM_apply] using hEq
  have hgy : g (lin P.a y) = g (lin P.a z) := by
    refine hi.e.injOn (hi.F₁_affine _ hliny).1 (hi.F₁_affine _ hlinz).1 ?_
    rw [(hi.F₁_affine _ hliny).2, (hi.F₁_affine _ hlinz).2, hp_eq]
  have hlin_eq : lin P.a y = lin P.a z := by
    refine hi.good.injOn (real_mono hi.F₁_sub hliny) (real_mono hi.F₁_sub hlinz) hgy
  exact P.bij_a.injOn hyGa hzGa hlin_eq

lemma Aclm_eq_Bclm_Gstar_Gb
    {x : W → ℝ} {S : Finset W} (hxGa : x ∈ real P.Ga) (hxGb : x ∈ real P.Gb)
    (hxS : ∀ A ∈ P.Ga, S ⊆ A → x ∈ face A)
    {y z : W → ℝ} (hy : y ∈ real (P.Ga.filter (fun A => S ⊆ A)))
    (hz : z ∈ real P.Gb)
    (hEq : ((linCLM hi.p).comp (linCLM P.a)) y =
      ((linCLM hi.r).comp (linCLM P.b)) z) :
    y = z := by
  have hliny : lin P.a y ∈ real hi.F₁ :=
    lin_a_mem_F₁_of_mem_Gstar (hi := hi) (P := P) hxGa hxGb hxS hy
  have hyGa : y ∈ real P.Ga := mem_Ga_of_mem_Gstar (hi := hi) (P := P) hy
  have hp_eq : lin hi.p (lin P.a y) = lin hi.r (lin P.b z) := by
    simpa [ContinuousLinearMap.comp_apply, linCLM_apply] using hEq
  exact (P.glue y hyGa z hz).2 ⟨hliny, hp_eq⟩

lemma Aclm_eq_Bclm_mix
    {x : W → ℝ} {S : Finset W} (hxGa : x ∈ real P.Ga) (hxGb : x ∈ real P.Gb)
    (hxS : ∀ A ∈ P.Ga, S ⊆ A → x ∈ face A)
    {w : W → ℝ} (hw : w ∈ real (P.Ga.filter (fun A => S ⊆ A)))
    (hwGb : w ∈ real P.Gb) :
    ((linCLM hi.p).comp (linCLM P.a)) w = ((linCLM hi.r).comp (linCLM P.b)) w := by
  have hwGa : w ∈ real P.Ga := mem_Ga_of_mem_Gstar (hi := hi) (P := P) hw
  have hglue := (P.glue w hwGa w hwGb).mp rfl
  simpa [ContinuousLinearMap.comp_apply, linCLM_apply] using hglue.2

lemma lower_case_Ga
    (e' : PartialHomeomorph B (VFC.Rn n)) (he' : e' ∈ atlas (VFC.Rn n) B)
    {x : W → ℝ} (hxGa : x ∈ real P.Ga) (hxGb : x ∉ real P.Gb)
    (hxsrc : gluedMap P g hi.e x ∈ e'.source) :
    ∃ c : ℝ, 0 < c ∧ ∃ s : ℝ, 0 < s ∧
      ∀ y ∈ real (gluedComplex P), ∀ z ∈ real (gluedComplex P),
        dist y x < s → dist z x < s →
        gluedMap P g hi.e y ∈ e'.source ∧ gluedMap P g hi.e z ∈ e'.source ∧
        c * dist y z ≤ dist (e' (gluedMap P g hi.e y)) (e' (gluedMap P g hi.e z)) := by
  classical
  have hGb_open : IsOpen ((real P.Gb)ᶜ) := (isClosed_real P.Gb).isOpen_compl
  obtain ⟨s0, hs0, hball0⟩ := Metric.isOpen_iff.1 hGb_open x hxGb
  have hlinx : lin P.a x ∈ real F := P.bij_a.mapsTo hxGa
  have hgx : gluedMap P g hi.e x = g (lin P.a x) := gluedMap_eq_g_of_mem_Ga hi P hxGa
  have hgxsrc : g (lin P.a x) ∈ e'.source := by rwa [← hgx]
  obtain ⟨cg, hcgpos, sg, hsgpos, hglow⟩ :=
    hi.good.lower (lin P.a x) hlinx e' he' hgxsrc
  obtain ⟨ca, hcapos, hca⟩ :=
    linear_lower_of_injOn_real P.Ga (linCLM P.a) P.bij_a.injOn
  let La : ℝ := ‖linCLM P.a‖
  have hLa_nonneg : 0 ≤ La := norm_nonneg _
  let s : ℝ := min s0 (sg / (La + 1))
  have hdenpos : 0 < La + 1 := by linarith
  have hs_pos : 0 < s := lt_min hs0 (div_pos hsgpos hdenpos)
  refine ⟨cg * ca, mul_pos hcgpos hcapos, s, hs_pos, ?_⟩
  intro y hyU z hzU hyx hzx
  have hys0 : dist y x < s0 := lt_of_lt_of_le hyx (min_le_left _ _)
  have hzs0 : dist z x < s0 := lt_of_lt_of_le hzx (min_le_left _ _)
  have hy_notGb : y ∉ real P.Gb := by
    have hmem : y ∈ Metric.ball x s0 := by simpa [Metric.mem_ball] using hys0
    exact hball0 hmem
  have hz_notGb : z ∉ real P.Gb := by
    have hmem : z ∈ Metric.ball x s0 := by simpa [Metric.mem_ball] using hzs0
    exact hball0 hmem
  have hy_union : y ∈ real P.Ga ∪ real P.Gb := by
    have hmem : y ∈ real (gluedComplex P) := hyU
    rw [gluedComplex, real_union] at hmem
    exact hmem
  have hz_union : z ∈ real P.Ga ∪ real P.Gb := by
    have hmem : z ∈ real (gluedComplex P) := hzU
    rw [gluedComplex, real_union] at hmem
    exact hmem
  have hyGa : y ∈ real P.Ga := hy_union.resolve_right hy_notGb
  have hzGa : z ∈ real P.Ga := hz_union.resolve_right hz_notGb
  have hyF : lin P.a y ∈ real F := P.bij_a.mapsTo hyGa
  have hzF : lin P.a z ∈ real F := P.bij_a.mapsTo hzGa
  have hlin_close : ∀ u : W → ℝ, dist u x < s →
      dist (lin P.a u) (lin P.a x) < sg := by
    intro u hux
    have hu_small : dist u x < sg / (La + 1) := lt_of_lt_of_le hux (min_le_right _ _)
    have hupper : dist (lin P.a u) (lin P.a x) ≤ La * dist u x := by
      rw [dist_eq_norm, dist_eq_norm]
      have h1 : linCLM P.a u - linCLM P.a x = linCLM P.a (u - x) := by
        rw [map_sub]
      rw [← linCLM_apply, ← linCLM_apply, h1]
      simpa [La] using ContinuousLinearMap.le_opNorm (linCLM P.a) (u - x)
    have hmul : La * dist u x < sg := by
      calc La * dist u x ≤ (La + 1) * dist u x := by
              exact mul_le_mul_of_nonneg_right (by linarith) dist_nonneg
        _ < (La + 1) * (sg / (La + 1)) := by
              exact mul_lt_mul_of_pos_left hu_small hdenpos
        _ = sg := by field_simp
    exact lt_of_le_of_lt hupper hmul
  have hy_close : dist (lin P.a y) (lin P.a x) < sg := hlin_close y hyx
  have hz_close : dist (lin P.a z) (lin P.a x) < sg := hlin_close z hzx
  have hglow_yz := hglow (lin P.a y) hyF (lin P.a z) hzF hy_close hz_close
  have hy_src : gluedMap P g hi.e y ∈ e'.source := by
    rw [gluedMap_eq_g_of_mem_Ga hi P hyGa]
    exact hglow_yz.1
  have hz_src : gluedMap P g hi.e z ∈ e'.source := by
    rw [gluedMap_eq_g_of_mem_Ga hi P hzGa]
    exact hglow_yz.2.1
  have hca_yz : ca * dist y z ≤ dist (lin P.a y) (lin P.a z) := by
    have h := hca y hyGa z hzGa
    simpa [linCLM_apply] using h
  have hdist : cg * ca * dist y z ≤
      dist (e' (gluedMap P g hi.e y)) (e' (gluedMap P g hi.e z)) := by
    have h1 : cg * ca * dist y z = cg * (ca * dist y z) := by ring
    rw [h1]
    have h2 : cg * (ca * dist y z) ≤ cg * dist (lin P.a y) (lin P.a z) :=
      mul_le_mul_of_nonneg_left hca_yz hcgpos.le
    have h3 : cg * dist (lin P.a y) (lin P.a z) ≤
        dist (e' (g (lin P.a y))) (e' (g (lin P.a z))) := hglow_yz.2.2
    calc cg * (ca * dist y z) ≤ cg * dist (lin P.a y) (lin P.a z) := h2
      _ ≤ dist (e' (g (lin P.a y))) (e' (g (lin P.a z))) := h3
      _ = dist (e' (gluedMap P g hi.e y)) (e' (gluedMap P g hi.e z)) := by
            rw [gluedMap_eq_g_of_mem_Ga hi P hyGa, gluedMap_eq_g_of_mem_Ga hi P hzGa]
  exact ⟨hy_src, hz_src, hdist⟩

lemma lower_case_Gb
    (e' : PartialHomeomorph B (VFC.Rn n)) (he' : e' ∈ atlas (VFC.Rn n) B)
    {x : W → ℝ} (hxGa : x ∉ real P.Ga) (hxGb : x ∈ real P.Gb)
    (hxsrc : gluedMap P g hi.e x ∈ e'.source) :
    ∃ c : ℝ, 0 < c ∧ ∃ s : ℝ, 0 < s ∧
      ∀ y ∈ real (gluedComplex P), ∀ z ∈ real (gluedComplex P),
        dist y x < s → dist z x < s →
        gluedMap P g hi.e y ∈ e'.source ∧ gluedMap P g hi.e z ∈ e'.source ∧
        c * dist y z ≤ dist (e' (gluedMap P g hi.e y)) (e' (gluedMap P g hi.e z)) := by
  classical
  have hGa_open : IsOpen ((real P.Ga)ᶜ) := (isClosed_real P.Ga).isOpen_compl
  obtain ⟨s0, hs0, hball0⟩ := Metric.isOpen_iff.1 hGa_open x hxGa
  let Bclm : (W → ℝ) →L[ℝ] (VFC.Rn n) := (linCLM hi.r).comp (linCLM P.b)
  have hB_apply : ∀ y, Bclm y = lin hi.r (lin P.b y) := by
    intro y
    simp [Bclm, ContinuousLinearMap.comp_apply, linCLM_apply]
  obtain ⟨cb, hcbpos, hcb⟩ :=
    linear_lower_of_injOn_real P.Gb (linCLM P.b) P.bij_b.injOn
  have hr_inj : Set.InjOn (linCLM hi.r) (real (simplexComplex (Fin (n + 1)))) := by
    rw [real_simplexComplex]
    simpa [linCLM_apply] using lin_r_injOn hi.r_ind
  obtain ⟨cr, hcrpos, hcr⟩ :=
    linear_lower_of_injOn_real (simplexComplex (Fin (n + 1))) (linCLM hi.r) hr_inj
  let u0 : VFC.Rn n := lin hi.r (lin P.b x)
  have hu0target : u0 ∈ hi.e.target := by
    refine hi.r_sub ⟨lin P.b x, ?_, rfl⟩
    exact lin_b_mem_stdSimplex (hi := hi) (P := P) hxGb
  have hus : hi.e.symm u0 ∈ e'.source := by
    rw [← gluedMap_eq_symm_of_mem_Gb hi P hxGb]
    exact hxsrc
  obtain ⟨cτ, hcτpos, sτ, hsτpos, hτ⟩ :=
    chart_transition_local_lower (B := B) (n := n) (e := hi.e) (e' := e')
      hi.e_mem he' hu0target hus
  let LB : ℝ := ‖Bclm‖
  have hLB_nonneg : 0 ≤ LB := norm_nonneg _
  let s : ℝ := min s0 (sτ / (LB + 1))
  have hdenpos : 0 < LB + 1 := by linarith
  have hs_pos : 0 < s := lt_min hs0 (div_pos hsτpos hdenpos)
  refine ⟨cτ * cr * cb, mul_pos (mul_pos hcτpos hcrpos) hcbpos, s, hs_pos, ?_⟩
  intro y hyU z hzU hyx hzx
  have hys0 : dist y x < s0 := lt_of_lt_of_le hyx (min_le_left _ _)
  have hzs0 : dist z x < s0 := lt_of_lt_of_le hzx (min_le_left _ _)
  have hy_notGa : y ∉ real P.Ga := by
    have hmem : y ∈ Metric.ball x s0 := by simpa [Metric.mem_ball] using hys0
    exact hball0 hmem
  have hz_notGa : z ∉ real P.Ga := by
    have hmem : z ∈ Metric.ball x s0 := by simpa [Metric.mem_ball] using hzs0
    exact hball0 hmem
  have hy_union : y ∈ real P.Ga ∪ real P.Gb := by
    have hmem : y ∈ real (gluedComplex P) := hyU
    rw [gluedComplex, real_union] at hmem
    exact hmem
  have hz_union : z ∈ real P.Ga ∪ real P.Gb := by
    have hmem : z ∈ real (gluedComplex P) := hzU
    rw [gluedComplex, real_union] at hmem
    exact hmem
  have hyGb : y ∈ real P.Gb := hy_union.resolve_left hy_notGa
  have hzGb : z ∈ real P.Gb := hz_union.resolve_left hz_notGa
  have hB_close : ∀ u : W → ℝ, dist u x < s → dist (Bclm u) u0 < sτ := by
    intro u hux
    have hu_small : dist u x < sτ / (LB + 1) := lt_of_lt_of_le hux (min_le_right _ _)
    have hBx : Bclm x = u0 := hB_apply x
    have hupper : dist (Bclm u) (Bclm x) ≤ LB * dist u x := by
      rw [dist_eq_norm, dist_eq_norm]
      have h1 : Bclm u - Bclm x = Bclm (u - x) := by rw [map_sub]
      rw [h1]
      simpa [LB] using ContinuousLinearMap.le_opNorm Bclm (u - x)
    have hmul : LB * dist u x < sτ := by
      calc LB * dist u x ≤ (LB + 1) * dist u x := by
              exact mul_le_mul_of_nonneg_right (by linarith) dist_nonneg
        _ < (LB + 1) * (sτ / (LB + 1)) := by
              exact mul_lt_mul_of_pos_left hu_small hdenpos
        _ = sτ := by field_simp
    rw [← hBx]
    exact lt_of_le_of_lt hupper hmul
  have hyBclose : dist (Bclm y) u0 < sτ := hB_close y hyx
  have hzBclose : dist (Bclm z) u0 < sτ := hB_close z hzx
  have hτyz := hτ (Bclm y) (Bclm z) hyBclose hzBclose
  have hy_symm : hi.e.symm (Bclm y) = gluedMap P g hi.e y := by
    rw [hB_apply y]
    exact (gluedMap_eq_symm_of_mem_Gb hi P hyGb).symm
  have hz_symm : hi.e.symm (Bclm z) = gluedMap P g hi.e z := by
    rw [hB_apply z]
    exact (gluedMap_eq_symm_of_mem_Gb hi P hzGb).symm
  have hy_src : gluedMap P g hi.e y ∈ e'.source := by
    rw [← hy_symm]
    exact hτyz.2.2.1
  have hz_src : gluedMap P g hi.e z ∈ e'.source := by
    rw [← hz_symm]
    exact hτyz.2.2.2.1
  have hcb_yz : cb * dist y z ≤ dist (lin P.b y) (lin P.b z) := by
    have h := hcb y hyGb z hzGb
    simpa [linCLM_apply] using h
  have hmem_y : lin P.b y ∈ real (simplexComplex (Fin (n + 1))) := by
    rw [real_simplexComplex]
    exact lin_b_mem_stdSimplex (hi := hi) (P := P) hyGb
  have hmem_z : lin P.b z ∈ real (simplexComplex (Fin (n + 1))) := by
    rw [real_simplexComplex]
    exact lin_b_mem_stdSimplex (hi := hi) (P := P) hzGb
  have hcr_yz : cr * dist (lin P.b y) (lin P.b z) ≤
      dist (lin hi.r (lin P.b y)) (lin hi.r (lin P.b z)) := by
    have h := hcr (lin P.b y) hmem_y (lin P.b z) hmem_z
    simpa [linCLM_apply] using h
  have hτ_low : cτ * dist (Bclm y) (Bclm z) ≤
      dist (e' (gluedMap P g hi.e y)) (e' (gluedMap P g hi.e z)) := by
    have h := hτyz.2.2.2.2
    rw [hy_symm, hz_symm] at h
    exact h
  have hdistB : dist (Bclm y) (Bclm z) =
      dist (lin hi.r (lin P.b y)) (lin hi.r (lin P.b z)) := by
    rw [hB_apply y, hB_apply z]
  have hdist : cτ * cr * cb * dist y z ≤
      dist (e' (gluedMap P g hi.e y)) (e' (gluedMap P g hi.e z)) := by
    have h1 : cτ * cr * cb * dist y z = cτ * (cr * (cb * dist y z)) := by ring
    rw [h1]
    have h2 : cτ * (cr * (cb * dist y z)) ≤ cτ * (cr * dist (lin P.b y) (lin P.b z)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcb_yz hcrpos.le) hcτpos.le
    have h3 : cτ * (cr * dist (lin P.b y) (lin P.b z)) ≤
        cτ * dist (lin hi.r (lin P.b y)) (lin hi.r (lin P.b z)) :=
      mul_le_mul_of_nonneg_left hcr_yz hcτpos.le
    calc cτ * (cr * (cb * dist y z))
        ≤ cτ * (cr * dist (lin P.b y) (lin P.b z)) := h2
      _ ≤ cτ * dist (lin hi.r (lin P.b y)) (lin hi.r (lin P.b z)) := h3
      _ = cτ * dist (Bclm y) (Bclm z) := by rw [hdistB]
      _ ≤ dist (e' (gluedMap P g hi.e y)) (e' (gluedMap P g hi.e z)) := hτ_low
  exact ⟨hy_src, hz_src, hdist⟩

lemma mem_face_of_supportOf_subset_real_gen {x : W → ℝ} {S : Finset W}
    (hS : S = supportOf x) (hx : x ∈ real P.Ga) {A : Finset W} (hSA : S ⊆ A) :
    x ∈ face A := by
  refine mem_face_of_support_subset (nonneg_of_mem_real hx) (sum_of_mem_real hx) ?_
  simpa [hS] using hSA

lemma mem_Ga_near_to_Gstar {x y : W → ℝ} {S : Finset W}
    (hS : S = supportOf x) (hyGa : y ∈ real P.Ga)
    {δ : ℝ} (hδpos : 0 < δ) (hδle : ∀ w ∈ S, δ ≤ x w)
    (hyx : dist y x < δ) :
    y ∈ real (P.Ga.filter (fun A => S ⊆ A)) := by
  classical
  have hSsub : S ⊆ supportOf y := by
    intro w hwS
    have hdist_w : dist (y w) (x w) ≤ dist y x := dist_le_pi_dist y x w
    rw [Real.dist_eq] at hdist_w
    have hlt : |y w - x w| < x w :=
      lt_of_le_of_lt hdist_w (lt_of_lt_of_le hyx (hδle w hwS))
    have hpos : 0 < y w := by
      have := (abs_lt.mp hlt).1
      linarith
    exact (mem_supportOf y w).2 hpos.ne'
  have hsupp_mem : supportOf y ∈ P.Ga := supportOf_mem_of_mem_real P.complex_a hyGa
  rw [mem_real_iff]
  refine ⟨supportOf y, ?_, ?_⟩
  · refine Finset.mem_filter.2 ⟨hsupp_mem, hSsub⟩
  · exact mem_face_of_support_subset (nonneg_of_mem_real hyGa) (sum_of_mem_real hyGa)
      (subset_refl _)

lemma lower_case_mix
    (e' : PartialHomeomorph B (VFC.Rn n)) (he' : e' ∈ atlas (VFC.Rn n) B)
    {x : W → ℝ} (hxGa : x ∈ real P.Ga) (hxGb : x ∈ real P.Gb)
    (hxsrc : gluedMap P g hi.e x ∈ e'.source) :
    ∃ c : ℝ, 0 < c ∧ ∃ s : ℝ, 0 < s ∧
      ∀ y ∈ real (gluedComplex P), ∀ z ∈ real (gluedComplex P),
        dist y x < s → dist z x < s →
        gluedMap P g hi.e y ∈ e'.source ∧ gluedMap P g hi.e z ∈ e'.source ∧
        c * dist y z ≤ dist (e' (gluedMap P g hi.e y)) (e' (gluedMap P g hi.e z)) := by
  classical
  let S : Finset W := supportOf x
  have hSGa : S ∈ P.Ga := supportOf_mem_of_mem_real P.complex_a hxGa
  have hxSface : ∀ A ∈ P.Ga, S ⊆ A → x ∈ face A := fun A _ hSA =>
    mem_face_of_support_subset (nonneg_of_mem_real hxGa) (sum_of_mem_real hxGa)
      (by simpa [S] using hSA)
  have hxGstar : x ∈ real (P.Ga.filter (fun A => S ⊆ A)) := by
    rw [mem_real_iff]
    refine ⟨S, ?_, ?_⟩
    · exact Finset.mem_filter.2 ⟨hSGa, subset_rfl⟩
    · exact mem_face_of_support_subset (nonneg_of_mem_real hxGa) (sum_of_mem_real hxGa)
        (by simp [S])
  let Aclm : (W → ℝ) →L[ℝ] (VFC.Rn n) := (linCLM hi.p).comp (linCLM P.a)
  let Bclm : (W → ℝ) →L[ℝ] (VFC.Rn n) := (linCLM hi.r).comp (linCLM P.b)
  have hA_apply : ∀ y, Aclm y = lin hi.p (lin P.a y) := by
    intro y
    simp [Aclm, ContinuousLinearMap.comp_apply, linCLM_apply]
  have hB_apply : ∀ y, Bclm y = lin hi.r (lin P.b y) := by
    intro y
    simp [Bclm, ContinuousLinearMap.comp_apply, linCLM_apply]
  have hAinj : Set.InjOn Aclm (real (P.Ga.filter (fun A => S ⊆ A))) := by
    simpa [Aclm] using Aclm_injOn_Gstar (hi := hi) (P := P) hi.r_ind hxGa hxGb hxSface
  have hBinj : Set.InjOn Bclm (real P.Gb) := by
    simpa [Bclm] using Bclm_injOn (hi := hi) (P := P) hi.r_ind
  have hAB : ∀ y ∈ real (P.Ga.filter (fun A => S ⊆ A)),
      ∀ z ∈ real P.Gb, Aclm y = Bclm z → y = z := by
    intro y hy z hz hEq
    exact Aclm_eq_Bclm_Gstar_Gb (hi := hi) (P := P) hxGa hxGb hxSface hy hz (by simpa [Aclm, Bclm] using hEq)
  have hmix : ∀ w ∈ real (P.Ga.filter (fun A => S ⊆ A)),
      w ∈ real P.Gb → Aclm w = Bclm w := by
    intro w hw hwGb
    exact Aclm_eq_Bclm_mix (hi := hi) (P := P) hxGa hxGb hxSface hw hwGb
  obtain ⟨cGa, hcGa_pos, hcGa⟩ :=
    linear_lower_of_injOn_real (P.Ga.filter (fun A => S ⊆ A)) Aclm hAinj
  obtain ⟨cGb, hcGb_pos, hcGb⟩ :=
    linear_lower_of_injOn_real P.Gb Bclm hBinj
  obtain ⟨cAB, hcAB_pos, hcAB⟩ :=
    linear_cross_lower (P.Ga.filter (fun A => S ⊆ A)) P.Gb Aclm Bclm hAB hmix
  -- minimum of the coordinates of x on its support
  have hxsum := sum_of_mem_real hxGa
  have hSne : S.Nonempty := by
    by_contra h
    have hzero : ∀ w, x w = 0 := by
      intro w
      by_contra hne
      exact h ⟨w, by simpa [S] using (mem_supportOf x w).2 hne⟩
    have hsum0 : ∑ w, x w = 0 := Finset.sum_eq_zero fun w _ => hzero w
    rw [hsum0] at hxsum
    norm_num at hxsum
  let δ : ℝ := (S.image (fun w => x w)).min' (hSne.image _)
  have hδmem := Finset.min'_mem (S.image (fun w => x w)) (hSne.image _)
  have hδpos : 0 < δ := by
    rw [Finset.mem_image] at hδmem
    obtain ⟨w, hwS, hwx⟩ := hδmem
    have hwS' : w ∈ supportOf x := by simpa [S] using hwS
    have hne : x w ≠ 0 := (mem_supportOf x w).1 hwS'
    have hpos : 0 < x w := lt_of_le_of_ne (nonneg_of_mem_real hxGa w) (Ne.symm hne)
    rw [show δ = x w from hwx.symm]
    exact hpos
  have hδle : ∀ w ∈ S, δ ≤ x w := by
    intro w hw
    refine Finset.min'_le (S.image (fun w => x w)) (x w) ?_
    exact Finset.mem_image.2 ⟨w, hw, rfl⟩
  -- evaluations in the chart e
  have hG_eval : ∀ y ∈ real (P.Ga.filter (fun A => S ⊆ A)),
      hi.e (gluedMap P g hi.e y) = Aclm y := by
    intro y hy
    have hyGa := mem_Ga_of_mem_Gstar (hi := hi) (P := P) hy
    have hlin := lin_a_mem_F₁_of_mem_Gstar (hi := hi) (P := P) hxGa hxGb hxSface hy
    calc hi.e (gluedMap P g hi.e y) = hi.e (g (lin P.a y)) := by
          rw [gluedMap_eq_g_of_mem_Ga hi P hyGa]
      _ = lin hi.p (lin P.a y) := (hi.F₁_affine _ hlin).2
      _ = Aclm y := by rw [hA_apply]
  have hGb_eval : ∀ y ∈ real P.Gb, hi.e (gluedMap P g hi.e y) = Bclm y := by
    intro y hy
    have htarget : lin hi.r (lin P.b y) ∈ hi.e.target :=
      hi.r_sub ⟨lin P.b y, lin_b_mem_stdSimplex (hi := hi) (P := P) hy, rfl⟩
    calc hi.e (gluedMap P g hi.e y) = hi.e (hi.e.symm (lin hi.r (lin P.b y))) := by
          rw [gluedMap_eq_symm_of_mem_Gb hi P hy]
      _ = lin hi.r (lin P.b y) := hi.e.right_inv htarget
      _ = Bclm y := by rw [hB_apply]
  -- lower bound in the chart e
  let c0 : ℝ := min cGa (min cGb cAB)
  have hc0_pos : 0 < c0 := lt_min hcGa_pos (lt_min hcGb_pos hcAB_pos)
  have hc0_le_Ga : c0 ≤ cGa := min_le_left _ _
  have hc0_le_Gb : c0 ≤ cGb := le_trans (min_le_right _ _) (min_le_left _ _)
  have hc0_le_AB : c0 ≤ cAB := le_trans (min_le_right _ _) (min_le_right _ _)
  have hlocal_e : ∀ y ∈ real (gluedComplex P), ∀ z ∈ real (gluedComplex P),
      dist y x < δ → dist z x < δ →
      c0 * dist y z ≤ dist (hi.e (gluedMap P g hi.e y)) (hi.e (gluedMap P g hi.e z)) := by
    intro y hyU z hzU hyx hzx
    have hyU' : y ∈ real P.Ga ∪ real P.Gb := by
      have hmem : y ∈ real (gluedComplex P) := hyU
      rw [gluedComplex, real_union] at hmem
      exact hmem
    have hzU' : z ∈ real P.Ga ∪ real P.Gb := by
      have hmem : z ∈ real (gluedComplex P) := hzU
      rw [gluedComplex, real_union] at hmem
      exact hmem
    by_cases hyGa : y ∈ real P.Ga
    · have hyG : y ∈ real (P.Ga.filter (fun A => S ⊆ A)) :=
        mem_Ga_near_to_Gstar (hi := hi) (P := P) (S := S) rfl hyGa hδpos hδle hyx
      by_cases hzGa : z ∈ real P.Ga
      · have hzG : z ∈ real (P.Ga.filter (fun A => S ⊆ A)) :=
          mem_Ga_near_to_Gstar (hi := hi) (P := P) (S := S) rfl hzGa hδpos hδle hzx
        have hle := hcGa y hyG z hzG
        have hmono : c0 * dist y z ≤ cGa * dist y z :=
          mul_le_mul_of_nonneg_right hc0_le_Ga dist_nonneg
        rw [hG_eval y hyG, hG_eval z hzG]
        exact le_trans hmono hle
      · have hzGb : z ∈ real P.Gb := hzU'.resolve_left hzGa
        have hle := hcAB y hyG z hzGb
        have hmono : c0 * dist y z ≤ cAB * dist y z :=
          mul_le_mul_of_nonneg_right hc0_le_AB dist_nonneg
        rw [hG_eval y hyG, hGb_eval z hzGb]
        exact le_trans hmono hle
    · have hyGb : y ∈ real P.Gb := hyU'.resolve_left hyGa
      by_cases hzGa : z ∈ real P.Ga
      · have hzG : z ∈ real (P.Ga.filter (fun A => S ⊆ A)) :=
          mem_Ga_near_to_Gstar (hi := hi) (P := P) (S := S) rfl hzGa hδpos hδle hzx
        have hle := hcAB z hzG y hyGb
        have hmono : c0 * dist z y ≤ cAB * dist z y :=
          mul_le_mul_of_nonneg_right hc0_le_AB dist_nonneg
        rw [hGb_eval y hyGb, hG_eval z hzG]
        calc c0 * dist y z = c0 * dist z y := by rw [dist_comm]
          _ ≤ cAB * dist z y := hmono
          _ ≤ dist (Aclm z) (Bclm y) := hle
          _ = dist (Bclm y) (Aclm z) := dist_comm _ _
      · have hzGb : z ∈ real P.Gb := hzU'.resolve_left hzGa
        have hle := hcGb y hyGb z hzGb
        have hmono : c0 * dist y z ≤ cGb * dist y z :=
          mul_le_mul_of_nonneg_right hc0_le_Gb dist_nonneg
        rw [hGb_eval y hyGb, hGb_eval z hzGb]
        exact le_trans hmono hle
  -- upper bound in the chart e
  let L : ℝ := max ‖Aclm‖ ‖Bclm‖
  have hL_nonneg : 0 ≤ L := le_trans (norm_nonneg _) (le_max_left _ _)
  have hlocal_upper : ∀ y ∈ real (gluedComplex P), dist y x < δ →
      dist (hi.e (gluedMap P g hi.e y)) (hi.e (gluedMap P g hi.e x)) ≤ L * dist y x := by
    intro y hyU hyx
    have hyU' : y ∈ real P.Ga ∪ real P.Gb := by
      have hmem : y ∈ real (gluedComplex P) := hyU
      rw [gluedComplex, real_union] at hmem
      exact hmem
    have hux_G : hi.e (gluedMap P g hi.e x) = Aclm x := hG_eval x hxGstar
    have hux_B : hi.e (gluedMap P g hi.e x) = Bclm x := hGb_eval x hxGb
    by_cases hyGa : y ∈ real P.Ga
    · have hyG : y ∈ real (P.Ga.filter (fun A => S ⊆ A)) :=
        mem_Ga_near_to_Gstar (hi := hi) (P := P) (S := S) rfl hyGa hδpos hδle hyx
      rw [hG_eval y hyG, hux_G]
      have hnorm : dist (Aclm y) (Aclm x) ≤ ‖Aclm‖ * dist y x := by
        rw [dist_eq_norm, dist_eq_norm]
        have h1 : Aclm y - Aclm x = Aclm (y - x) := by rw [map_sub]
        rw [h1]
        simpa using ContinuousLinearMap.le_opNorm Aclm (y - x)
      exact le_trans hnorm (mul_le_mul_of_nonneg_right (le_max_left _ _) dist_nonneg)
    · have hyGb : y ∈ real P.Gb := hyU'.resolve_left hyGa
      rw [hGb_eval y hyGb, hux_B]
      have hnorm : dist (Bclm y) (Bclm x) ≤ ‖Bclm‖ * dist y x := by
        rw [dist_eq_norm, dist_eq_norm]
        have h1 : Bclm y - Bclm x = Bclm (y - x) := by rw [map_sub]
        rw [h1]
        simpa using ContinuousLinearMap.le_opNorm Bclm (y - x)
      exact le_trans hnorm (mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg)
  -- source membership in chart e near x
  have hglued_e_source : ∀ u ∈ real (gluedComplex P), dist u x < δ →
      gluedMap P g hi.e u ∈ hi.e.source := by
    intro u huU hux
    have huU' : u ∈ real P.Ga ∪ real P.Gb := by
      have hmem : u ∈ real (gluedComplex P) := huU
      rw [gluedComplex, real_union] at hmem
      exact hmem
    by_cases huGa : u ∈ real P.Ga
    · have huG : u ∈ real (P.Ga.filter (fun A => S ⊆ A)) :=
        mem_Ga_near_to_Gstar (hi := hi) (P := P) (S := S) rfl huGa hδpos hδle hux
      have hlin := lin_a_mem_F₁_of_mem_Gstar (hi := hi) (P := P) hxGa hxGb hxSface huG
      rw [gluedMap_eq_g_of_mem_Ga hi P huGa]
      exact (hi.F₁_affine _ hlin).1
    · have huGb : u ∈ real P.Gb := huU'.resolve_left huGa
      rw [gluedMap_eq_symm_of_mem_Gb hi P huGb]
      exact hi.e.map_target
        (hi.r_sub ⟨lin P.b u, lin_b_mem_stdSimplex (hi := hi) (P := P) huGb, rfl⟩)
  -- chart transition e -> e'
  have hlinx : lin P.a x ∈ real hi.F₁ := ((P.glue x hxGa x hxGb).mp rfl).1
  have hx_esrc : gluedMap P g hi.e x ∈ hi.e.source := by
    have hfin := (hi.F₁_affine (lin P.a x) hlinx).1
    rwa [gluedMap_eq_g_of_mem_Ga hi P hxGa]
  let u0 : VFC.Rn n := hi.e (gluedMap P g hi.e x)
  have hu0target : u0 ∈ hi.e.target := hi.e.map_source hx_esrc
  have husymm : hi.e.symm u0 = gluedMap P g hi.e x := hi.e.left_inv hx_esrc
  have hus : hi.e.symm u0 ∈ e'.source := by
    rw [husymm]
    exact hxsrc
  obtain ⟨cτ, hcτ_pos, sτ, hsτ_pos, hτ⟩ :=
    chart_transition_local_lower (B := B) (n := n) (e := hi.e) (e' := e')
      hi.e_mem he' hu0target hus
  let s : ℝ := min δ (sτ / (L + 1))
  have hdenpos : 0 < L + 1 := by linarith
  have hs_pos : 0 < s := lt_min hδpos (div_pos hsτ_pos hdenpos)
  refine ⟨c0 * cτ, mul_pos hc0_pos hcτ_pos, s, hs_pos, ?_⟩
  intro y hyU z hzU hyx hzx
  have hyδ : dist y x < δ := lt_of_lt_of_le hyx (min_le_left _ _)
  have hzδ : dist z x < δ := lt_of_lt_of_le hzx (min_le_left _ _)
  have hy_small : dist y x < sτ / (L + 1) := lt_of_lt_of_le hyx (min_le_right _ _)
  have hz_small : dist z x < sτ / (L + 1) := lt_of_lt_of_le hzx (min_le_right _ _)
  have hy_close : dist (hi.e (gluedMap P g hi.e y)) u0 < sτ := by
    have hup := hlocal_upper y hyU hyδ
    have hmul : L * dist y x < sτ := by
      calc L * dist y x ≤ (L + 1) * dist y x :=
            mul_le_mul_of_nonneg_right (by linarith) dist_nonneg
        _ < (L + 1) * (sτ / (L + 1)) := by
              exact mul_lt_mul_of_pos_left hy_small hdenpos
        _ = sτ := by field_simp
    exact lt_of_le_of_lt hup hmul
  have hz_close : dist (hi.e (gluedMap P g hi.e z)) u0 < sτ := by
    have hup := hlocal_upper z hzU hzδ
    have hmul : L * dist z x < sτ := by
      calc L * dist z x ≤ (L + 1) * dist z x :=
            mul_le_mul_of_nonneg_right (by linarith) dist_nonneg
        _ < (L + 1) * (sτ / (L + 1)) := by
              exact mul_lt_mul_of_pos_left hz_small hdenpos
        _ = sτ := by field_simp
    exact lt_of_le_of_lt hup hmul
  have hτyz := hτ (hi.e (gluedMap P g hi.e y)) (hi.e (gluedMap P g hi.e z)) hy_close hz_close
  have hy_esrc_map := hglued_e_source y hyU hyδ
  have hz_esrc_map := hglued_e_source z hzU hzδ
  have hy_symm_eq : hi.e.symm (hi.e (gluedMap P g hi.e y)) = gluedMap P g hi.e y :=
    hi.e.left_inv hy_esrc_map
  have hz_symm_eq : hi.e.symm (hi.e (gluedMap P g hi.e z)) = gluedMap P g hi.e z :=
    hi.e.left_inv hz_esrc_map
  have hy_src : gluedMap P g hi.e y ∈ e'.source := by
    have h := hτyz.2.2.1
    rwa [hy_symm_eq] at h
  have hz_src : gluedMap P g hi.e z ∈ e'.source := by
    have h := hτyz.2.2.2.1
    rwa [hz_symm_eq] at h
  have hlow_e := hlocal_e y hyU z hzU hyδ hzδ
  have hlow_trans := hτyz.2.2.2.2
  have hdist : c0 * cτ * dist y z ≤
      dist (e' (gluedMap P g hi.e y)) (e' (gluedMap P g hi.e z)) := by
    have h1 : c0 * cτ * dist y z = cτ * (c0 * dist y z) := by ring
    rw [h1]
    have h2 := mul_le_mul_of_nonneg_left hlow_e hcτ_pos.le
    have h3 := hlow_trans
    rw [hy_symm_eq, hz_symm_eq] at h3
    calc cτ * (c0 * dist y z)
        ≤ cτ * dist (hi.e (gluedMap P g hi.e y)) (hi.e (gluedMap P g hi.e z)) := h2
      _ ≤ dist (e' (gluedMap P g hi.e y)) (e' (gluedMap P g hi.e z)) := h3
  exact ⟨hy_src, hz_src, hdist⟩

theorem lower_step : LowerStep := by
  intro B _ _ _ _ n _ _ V _ F g hi W _ P x hx e' he' hxsrc
  have hxU : x ∈ real P.Ga ∪ real P.Gb := by
    have hmem : x ∈ real (gluedComplex P) := hx
    rw [gluedComplex, real_union] at hmem
    exact hmem
  by_cases hxGa : x ∈ real P.Ga
  · by_cases hxGb : x ∈ real P.Gb
    · exact lower_case_mix (hi := hi) (P := P) e' he' hxGa hxGb hxsrc
    · exact lower_case_Ga (hi := hi) (P := P) e' he' hxGa hxGb hxsrc
  · have hxGb : x ∈ real P.Gb := hxU.resolve_left hxGa
    exact lower_case_Gb (hi := hi) (P := P) e' he' hxGa hxGb hxsrc

end ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.NeighborhoodShadow.Cofinal.TriangFromTube.Glue.Main.Fit.Assembly.Gluing.Lower
end

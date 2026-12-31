import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Insert.SmoothCoeff

/-!
# Pregluing Insertion `preRaw` and Bounded Linear Pushforward `forward` (Pardon B.6–7)

Combines the core (`CompactSq`), retained-node (`p.1 j = 0`), and smoothed-node (`p.1 j ≠ 0`)
weighted Sobolev estimates to show that `insertedField S p blendEarly ξ` lies in the range
of `(S.fld p, S.coeff p)` with norm bounded linearly in `‖ξ‖`, and constructs `preRaw` and
`forward : S.X 0 →L[ℝ] S.X p` satisfying `ImplicitAtlas.Full.GW.AtlasFamilyFibres.InsertExist`.
-/

noncomputable section
open scoped Manifold ContDiff
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.GW.AtlasRegularityStages ImplicitAtlas.Full.GW.AtlasFamily
open ImplicitAtlas.Full.GW.AtlasFamilyFibres
open Set Topology Filter MeasureTheory AN EL DM

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Insert

section Basic

variable {I : Context} {g : G I}

/-! ### Congruence and uniqueness for `CompactSq`, `CylSq`, and `SourceSq` -/

theorem compactSq_congr {ι : Type} [Fintype ι] {k : ℕ} {f₁ f₂ : PlaneCoord → ι → ℝ} {r : ℝ}
    (heq : ∀ z ∈ disk 2, f₁ z = f₂ z) (h : CompactSq k f₁ r) : CompactSq k f₂ r := by
  rcases h with ⟨hcont, J, hJ, hfin, hr⟩
  have hdisk2_open : IsOpen (disk 2) := Metric.isOpen_ball
  have hsub : disk 1 ⊆ disk 2 := fun z hz => by
    simp only [disk, Metric.mem_ball] at hz ⊢; linarith
  have hae2 : f₁ =ᵐ[volume.restrict (disk 2)] f₂ := by
    filter_upwards [ae_restrict_mem hdisk2_open.measurableSet] with z hz
    exact heq z hz
  have hJ2 : HasCovJet (disk 2) 0 k f₂ J := fun w hw =>
    chartWeakCovWord_zero_congr_left hae2 (hJ w hw)
  have hjets : ∀ᵐ z ∂(volume.restrict (disk 1)),
      (∑ l ∈ Finset.range (k + 1), (pieceJets 0 f₁ J z l) ^ 2) * Real.exp (2 * 0 * 0) =
      (∑ l ∈ Finset.range (k + 1), (pieceJets 0 f₂ J z l) ^ 2) * Real.exp (2 * 0 * 0) := by
    filter_upwards [ae_restrict_mem (Metric.isOpen_ball (x := (0 : PlaneCoord)) (ε := 1)).measurableSet] with z hz
    congr 1
    refine Finset.sum_congr rfl fun l _ => ?_
    cases l with
    | zero => simp [pieceJets, heq z (hsub hz)]
    | succ l => rfl
  refine ⟨hcont.congr fun z hz => (heq z hz).symm, J, hJ2, hfin.congr hjets, ?_⟩
  rw [hr]
  congr 1
  unfold weightedIntegral
  exact integral_congr_ae hjets

theorem hasPieceNormSq_bubbleEnd_congr {ι : Type*} [Fintype ι] {k : ℕ} {δ : ℝ}
    {c : ι → ℝ} {f₁ f₂ : PlaneCoord → ι → ℝ} {s : ℝ}
    (heq : ∀ y : PlaneCoord, y ∈ wide 0 → f₁ y = f₂ y)
    (h : HasPieceNormSq PieceKind.bubbleEnd.region 0 k δ c f₁ s) :
    HasPieceNormSq PieceKind.bubbleEnd.region 0 k δ c f₂ s := by
  rcases h with ⟨G, hG, hfin, hs⟩
  have hstrip : f₁ =ᵐ[volume.restrict PieceKind.bubbleEnd.region.strip] f₂ := by
    filter_upwards [ae_restrict_mem PieceKind.bubbleEnd.region.isOpen_strip.measurableSet] with y hy
    have hy1 : 0 < y 1 := hy
    exact heq y ⟨by linarith, Or.inl rfl⟩
  have hG2 : HasCovJet PieceKind.bubbleEnd.region.strip 0 k f₂ G := fun w hw =>
    chartWeakCovWord_zero_congr_left hstrip (hG w hw)
  have hP_meas : MeasurableSet PieceKind.bubbleEnd.region.period := by
    have h1 : MeasurableSet {y : PlaneCoord | 0 ≤ y 0} :=
      measurableSet_le measurable_const
        (ContinuousLinearMap.measurable (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)))
    have h2 : MeasurableSet {y : PlaneCoord | y 0 < 1} :=
      measurableSet_lt
        (ContinuousLinearMap.measurable (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2))) measurable_const
    have h3 : MeasurableSet {y : PlaneCoord | 0 ≤ y 1} :=
      measurableSet_le measurable_const
        (ContinuousLinearMap.measurable (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)))
    exact h1.inter (h2.inter h3)
  have hjets : ∀ᵐ y ∂(volume.restrict PieceKind.bubbleEnd.region.period),
      (∑ l ∈ Finset.range (k + 1), (pieceJets c f₁ G y l) ^ 2) *
        Real.exp (2 * δ * PieceKind.bubbleEnd.region.distance y) =
      (∑ l ∈ Finset.range (k + 1), (pieceJets c f₂ G y l) ^ 2) *
        Real.exp (2 * δ * PieceKind.bubbleEnd.region.distance y) := by
    filter_upwards [ae_restrict_mem hP_meas] with y hy
    have hy1 : 0 ≤ y 1 := hy.2.2
    congr 1
    refine Finset.sum_congr rfl fun l _ => ?_
    cases l with
    | zero => simp [pieceJets, heq y ⟨by linarith, Or.inl rfl⟩]
    | succ l => rfl
  refine ⟨G, hG2, hfin.congr hjets, ?_⟩
  rw [hs]
  congr 1
  unfold weightedIntegral
  exact integral_congr_ae hjets

theorem cylSq_zero_congr {ι : Type} [Fintype ι] {k : ℕ} {δ : ℝ}
    {f₁ f₂ : Bool → PlaneCoord → ι → ℝ} {v₁ v₂ : ι → ℝ} {r : ℝ}
    (hf : ∀ b y, y ∈ wide 0 → f₁ b y = f₂ b y) (hv : v₁ = v₂)
    (h : CylSq true k δ 0 f₁ v₁ r) : CylSq true k δ 0 f₂ v₂ r := by
  subst hv
  unfold CylSq at h ⊢
  simp only [↓reduceIte] at h ⊢
  rcases h with ⟨x, y, hx, hy, rfl⟩
  have hpiece : ∀ (b : Bool) (s : ℝ),
      (ContinuousOn (f₁ b) {y | valid 0 (y 1)} ∧
        IsPeriodicIn PieceKind.bubbleEnd.region (f₁ b) ∧
        PieceKind.bubbleEnd.IsConstant (f₁ b) v₁ ∧
        HasPieceNormSq PieceKind.bubbleEnd.region 0 k δ v₁ (f₁ b) s) →
      (ContinuousOn (f₂ b) {y | valid 0 (y 1)} ∧
        IsPeriodicIn PieceKind.bubbleEnd.region (f₂ b) ∧
        PieceKind.bubbleEnd.IsConstant (f₂ b) v₁ ∧
        HasPieceNormSq PieceKind.bubbleEnd.region 0 k δ v₁ (f₂ b) s) := by
    intro b s ⟨hcont, hper, hconst, hnorm⟩
    refine ⟨hcont.congr fun z hz => (hf b z (valid_mem_wide hz)).symm, ?_, ?_,
      hasPieceNormSq_bubbleEnd_congr (hf b) hnorm⟩
    · filter_upwards [hper, ae_restrict_mem PieceKind.bubbleEnd.region.isOpen_strip.measurableSet] with z hz hzs
      have hzs1 : 0 < z 1 := hzs
      have hz1 : (z + planeDir 0) 1 = z 1 := by simp [planeDir, EuclideanSpace.single_apply]
      rw [← hf b (z + planeDir 0) ⟨by rw [hz1]; linarith, Or.inl rfl⟩,
        ← hf b z ⟨by linarith, Or.inl rfl⟩, hz]
    · intro ε hε
      obtain ⟨R, hR⟩ := hconst ε hε
      refine ⟨R, fun z hz1 hzR => ?_⟩
      rw [← hf b z ⟨by linarith, Or.inl rfl⟩]
      exact hR z hz1 hzR
  exact ⟨x, y, hpiece true x hx, hpiece false y hy, rfl⟩

theorem compactSq_unique {ι : Type} [Fintype ι] {k : ℕ} {f : PlaneCoord → ι → ℝ} {r₁ r₂ : ℝ}
    (h₁ : CompactSq k f r₁) (h₂ : CompactSq k f r₂) : r₁ = r₂ := by
  rcases h₁ with ⟨_, J₁, hJ₁, _, hr₁⟩
  rcases h₂ with ⟨_, J₂, hJ₂, _, hr₂⟩
  have hdisk2_open : IsOpen (disk 2) := Metric.isOpen_ball
  have hsub : disk 1 ⊆ disk 2 := fun z hz => by
    simp only [disk, Metric.mem_ball] at hz ⊢; linarith
  have hword : ∀ w : List (Fin 2), w.length ≤ k →
      J₁ w =ᵐ[volume.restrict (disk 1)] J₂ w := fun w hw =>
    ae_restrict_of_ae_restrict_of_subset hsub
      (chartWeakCovWord_zero_ae_unique hdisk2_open w EventuallyEq.rfl (hJ₁ w hw) (hJ₂ w hw))
  let words : Finset (List (Fin 2)) :=
    (Finset.range (k + 1)).biUnion fun l => Finset.univ.image (fun w : Fin l → Fin 2 => List.ofFn w)
  have hall : ∀ᵐ z ∂(volume.restrict (disk 1)), ∀ w ∈ words, J₁ w z = J₂ w z := by
    change ∀ᵐ z ∂(volume.restrict (disk 1)), ∀ w ∈ (words : Set (List (Fin 2))), J₁ w z = J₂ w z
    rw [ae_ball_iff words.countable_toSet]
    intro w hw
    simp only [Finset.mem_coe, words, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image,
      Finset.mem_univ, true_and] at hw
    rcases hw with ⟨l, hl, fn, rfl⟩
    exact hword (List.ofFn fn) (by simp; omega)
  rw [hr₁, hr₂]
  congr 1
  unfold weightedIntegral
  refine integral_congr_ae ?_
  filter_upwards [hall] with z hz
  congr 1
  refine Finset.sum_congr rfl fun l hl => ?_
  cases l with
  | zero => rfl
  | succ l =>
    simp only [pieceJets, covTensorNormSq]
    congr 2
    refine Finset.sum_congr rfl fun fn _ => ?_
    have hmem : List.ofFn fn ∈ words := by
      simp only [words, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image, Finset.mem_univ, true_and]
      exact ⟨l + 1, Finset.mem_range.mp hl, fn, rfl⟩
    rw [hz _ hmem]

theorem hasPieceNormSq_unique {ι : Type*} [Fintype ι] {reg : CylinderRegion} {k : ℕ} {δ : ℝ}
    {c : ι → ℝ} {f : PlaneCoord → ι → ℝ} {v₁ v₂ : ℝ}
    (h₁ : HasPieceNormSq reg 0 k δ c f v₁) (h₂ : HasPieceNormSq reg 0 k δ c f v₂) : v₁ = v₂ := by
  rcases h₁ with ⟨G₁, hG₁, _, hv₁⟩
  rcases h₂ with ⟨G₂, hG₂, _, hv₂⟩
  have hP_eq : volume.restrict reg.period = volume.restrict (reg.period ∩ reg.strip) := by
    have hdiff : volume (reg.period \ (reg.period ∩ reg.strip)) = 0 := by
      refine measure_mono_null ?_ (volume_period_diff_strip reg)
      intro y ⟨hp, hn⟩; exact ⟨hp, fun hu => hn ⟨hp, hu⟩⟩
    exact Measure.restrict_congr_set
      (ae_eq_set.mpr ⟨hdiff, by simp [Set.diff_eq_empty.mpr Set.inter_subset_left]⟩)
  have hword : ∀ w : List (Fin 2), w.length ≤ k →
      G₁ w =ᵐ[volume.restrict reg.period] G₂ w := fun w hw => by
    rw [hP_eq]
    exact ae_restrict_of_ae_restrict_of_subset
      (Set.inter_subset_right (s := reg.period) (t := reg.strip))
      (chartWeakCovWord_zero_ae_unique reg.isOpen_strip w EventuallyEq.rfl (hG₁ w hw) (hG₂ w hw))
  let words : Finset (List (Fin 2)) :=
    (Finset.range (k + 1)).biUnion fun l => Finset.univ.image (fun w : Fin l → Fin 2 => List.ofFn w)
  have hall : ∀ᵐ z ∂(volume.restrict reg.period), ∀ w ∈ words, G₁ w z = G₂ w z := by
    change ∀ᵐ z ∂(volume.restrict reg.period), ∀ w ∈ (words : Set (List (Fin 2))), G₁ w z = G₂ w z
    rw [ae_ball_iff words.countable_toSet]
    intro w hw
    simp only [Finset.mem_coe, words, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image,
      Finset.mem_univ, true_and] at hw
    rcases hw with ⟨l, hl, fn, rfl⟩
    exact hword (List.ofFn fn) (by simp; omega)
  rw [hv₁, hv₂]
  congr 1
  unfold weightedIntegral
  refine integral_congr_ae ?_
  filter_upwards [hall] with z hz
  congr 1
  refine Finset.sum_congr rfl fun l hl => ?_
  cases l with
  | zero => rfl
  | succ l =>
    simp only [pieceJets, covTensorNormSq]
    congr 2
    refine Finset.sum_congr rfl fun fn _ => ?_
    have hmem : List.ofFn fn ∈ words := by
      simp only [words, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image, Finset.mem_univ, true_and]
      exact ⟨l + 1, Finset.mem_range.mp hl, fn, rfl⟩
    rw [hz _ hmem]

theorem cylSq_unique {ι : Type} [Fintype ι] {k : ℕ} {δ : ℝ} {a : ℂ}
    {f : Bool → PlaneCoord → ι → ℝ} {v : ι → ℝ} {r₁ r₂ : ℝ}
    (h₁ : CylSq true k δ a f v r₁) (h₂ : CylSq true k δ a f v r₂) : r₁ = r₂ := by
  unfold CylSq at h₁ h₂
  by_cases ha : a = 0
  · simp only [ha, ↓reduceIte] at h₁ h₂
    rcases h₁ with ⟨x₁, y₁, hx₁, hy₁, rfl⟩
    rcases h₂ with ⟨x₂, y₂, hx₂, hy₂, rfl⟩
    rw [hasPieceNormSq_unique hx₁.2.2.2 hx₂.2.2.2, hasPieceNormSq_unique hy₁.2.2.2 hy₂.2.2.2]
  · simp only [ha, ↓reduceIte] at h₁ h₂
    rcases h₁ with ⟨c₁, _, _, hc₁, hnorm₁⟩
    rcases h₂ with ⟨c₂, _, _, hc₂, hnorm₂⟩
    have hceq : c₁ = c₂ := hc₁.2.2.trans hc₂.2.2.symm
    subst hceq
    exact hasPieceNormSq_unique hnorm₁ hnorm₂

theorem sourceSq_unique {p : g.D.P} {w : g.Field p} {e : g.D.S.E} {r₁ r₂ : ℝ}
    (h₁ : g.SourceSq p w e r₁) (h₂ : g.SourceSq p w e r₂) : r₁ = r₂ := by
  rcases h₁ with ⟨_, a₁, b₁, ha₁, hb₁, rfl⟩
  rcases h₂ with ⟨_, a₂, b₂, ha₂, hb₂, rfl⟩
  have ha : a₁ = a₂ := funext fun i => compactSq_unique (ha₁ i) (ha₂ i)
  have hb : b₁ = b₂ := funext fun j => cylSq_unique (hb₁ j) (hb₂ j)
  rw [ha, hb]

/-! ### Full `SourceSq` bound for `insertedField` -/

theorem sourceSq_insertedField (hg : g.Good) {S : FiberSpaces g} (hS : S.Good)
    {p : g.D.P} (hp : p ∈ g.D.Ω) (blendEarly : Bool) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ ξ : S.X 0,
        ∃ r : ℝ, g.SourceSq p (insertedField S p blendEarly ξ) (S.coeff 0 ξ) r ∧
          r ≤ C * ‖ξ‖ ^ 2 := by
  have hSpaces0 : S.SpacesAt 0 := hS.2.self_of_nhds
  have hδ : 0 ≤ g.D.δ := hg.1.2.2.2.2.2.2.2.2.2.1.le
  -- Per-node `CylSq` bound covering both retained (`p.1 j = 0`) and smoothed (`p.1 j ≠ 0`) nodes
  have hnode : ∀ j : Fin g.D.N, ∃ Cj : ℝ, 0 ≤ Cj ∧
      ∀ ξ : S.X 0, ∃ bj : ℝ,
        CylSq true g.D.k g.D.δ (p.1 j)
          (g.neckField p (insertedField S p blendEarly ξ) j)
          (g.nodeFrame j (insertedField S p blendEarly ξ (g.c.pair p j 0))) bj ∧
        bj ≤ Cj * ‖ξ‖ ^ 2 := by
    intro j
    by_cases ha : p.1 j = 0
    · refine ⟨1, zero_le_one, fun ξ => ?_⟩
      rcases hSpaces0.2.2.1 ξ with ⟨_, a_core, b_neck, ha_core, hb_neck, hnorm0⟩
      refine ⟨b_neck j, ?_, ?_⟩
      · rw [ha]
        refine cylSq_zero_congr (fun b y hy => ?_) ?_ (hb_neck j)
        · exact (neckField_eq_zero_of_param_zero hg S hp blendEarly ξ j ha b (by rwa [ha])).symm
        · rw [insertedField_pair_zero hg S hp blendEarly ξ j ha]
      · have ha_nn : 0 ≤ ∑ i, a_core i := Finset.sum_nonneg fun i _ => compactSq_nonneg (ha_core i)
        have hb_nn : ∀ j', 0 ≤ b_neck j' := fun j' => cylSq_zero_nonneg (hb_neck j')
        have hbj_le : b_neck j ≤ ∑ j', b_neck j' :=
          Finset.single_le_sum (fun j' _ => hb_nn j') (Finset.mem_univ j)
        have he_nn : 0 ≤ ‖S.coeff 0 ξ‖ ^ 2 := sq_nonneg _
        linarith
    · exact cylSq_insertedField_smoothed hg hS hp blendEarly j ha
  choose Cnode hCnode_nn hCnode using hnode
  refine ⟨1 + ∑ j : Fin g.D.N, Cnode j, by
    have : 0 ≤ ∑ j : Fin g.D.N, Cnode j := Finset.sum_nonneg fun j _ => hCnode_nn j
    linarith, fun ξ => ?_⟩
  rcases hSpaces0.2.2.1 ξ with ⟨htip0, a_core, b_neck0, ha_core, hb_neck0, hnorm0⟩
  choose b_neck hb_cyl hb_le using fun j => hCnode j ξ
  refine ⟨‖S.coeff 0 ξ‖ ^ 2 + (∑ i, a_core i) + ∑ j, b_neck j, ?_, ?_⟩
  · refine ⟨fun i => insertedField_tip hg S hp blendEarly htip0 i, a_core, b_neck, ?_, hb_cyl, rfl⟩
    intro i
    exact compactSq_congr (fun z hz => (insertedField_coreField hg S hp blendEarly ξ i hz).symm)
      (ha_core i)
  · have hb0_nn : 0 ≤ ∑ j, b_neck0 j :=
      Finset.sum_nonneg fun j _ => cylSq_zero_nonneg (hb_neck0 j)
    have hcore_le : ‖S.coeff 0 ξ‖ ^ 2 + ∑ i, a_core i ≤ ‖ξ‖ ^ 2 := by linarith
    have hsum_b : ∑ j, b_neck j ≤ (∑ j, Cnode j) * ‖ξ‖ ^ 2 := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun j _ => hb_le j
    linarith

/-! ### Bounded linear insertion operator at a good parameter `p` -/

/-- Bounded linear insertion operator `S.X 0 →L[ℝ] S.X p` when `p ∈ g.D.Ω` and `S.SpacesAt p`. -/
def insertOpAt (hg : g.Good) {S : FiberSpaces g} (hS : S.Good)
    {p : g.D.P} (hp : p ∈ g.D.Ω) (hSp : S.SpacesAt p) (blendEarly : Bool) :
    S.X 0 →L[ℝ] S.X p :=
  let hEx := sourceSq_insertedField hg hS hp blendEarly
  let C : ℝ := hEx.choose
  let hC_nn : 0 ≤ C := hEx.choose_spec.1
  let hBound := hEx.choose_spec.2
  let lift : S.X 0 → S.X p := fun ξ =>
    (hSp.1 (insertedField S p blendEarly ξ) (S.coeff 0 ξ)).mpr
      (let ⟨r, hr, _⟩ := hBound ξ; ⟨r, hr⟩) |>.choose
  have hlift_spec : ∀ ξ, S.fld p (lift ξ) = insertedField S p blendEarly ξ ∧
      S.coeff p (lift ξ) = S.coeff 0 ξ := fun ξ =>
    ((hSp.1 (insertedField S p blendEarly ξ) (S.coeff 0 ξ)).mpr
      (let ⟨r, hr, _⟩ := hBound ξ; ⟨r, hr⟩)).choose_spec
  let lin : S.X 0 →ₗ[ℝ] S.X p :=
    { toFun := lift
      map_add' := fun ξ₁ ξ₂ => by
        apply hSp.2.2.2.2.1
        show (S.fld p (lift (ξ₁ + ξ₂)), S.coeff p (lift (ξ₁ + ξ₂))) =
          (S.fld p (lift ξ₁ + lift ξ₂), S.coeff p (lift ξ₁ + lift ξ₂))
        rw [map_add, map_add, (hlift_spec (ξ₁ + ξ₂)).1, (hlift_spec (ξ₁ + ξ₂)).2,
          (hlift_spec ξ₁).1, (hlift_spec ξ₁).2, (hlift_spec ξ₂).1, (hlift_spec ξ₂).2,
          insertedField_add, map_add]
      map_smul' := fun c ξ => by
        apply hSp.2.2.2.2.1
        show (S.fld p (lift (c • ξ)), S.coeff p (lift (c • ξ))) =
          (S.fld p (c • lift ξ), S.coeff p (c • lift ξ))
        rw [_root_.map_smul, _root_.map_smul, (hlift_spec (c • ξ)).1, (hlift_spec (c • ξ)).2,
          (hlift_spec ξ).1, (hlift_spec ξ).2, insertedField_smul, _root_.map_smul] }
  lin.mkContinuous (Real.sqrt C) fun ξ => by
    obtain ⟨r, hr_src, hr_le⟩ := hBound ξ
    have hnorm_src : g.SourceSq p (insertedField S p blendEarly ξ) (S.coeff 0 ξ) (‖lift ξ‖ ^ 2) := by
      rw [← (hlift_spec ξ).1, ← (hlift_spec ξ).2]
      exact hSp.2.2.1 (lift ξ)
    have hreq : ‖lift ξ‖ ^ 2 = r := sourceSq_unique hnorm_src hr_src
    have hsq : ‖lift ξ‖ ^ 2 ≤ (Real.sqrt C * ‖ξ‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hC_nn, hreq]
      exact hr_le
    change ‖lift ξ‖ ≤ Real.sqrt C * ‖ξ‖
    nlinarith [norm_nonneg (lift ξ), mul_nonneg (Real.sqrt_nonneg C) (norm_nonneg ξ)]

theorem insertOpAt_insert (hg : g.Good) {S : FiberSpaces g} (hS : S.Good)
    {p : g.D.P} (hp : p ∈ g.D.Ω) (hSp : S.SpacesAt p) (blendEarly : Bool) (ξ : S.X 0) :
    S.Insert p blendEarly ξ (insertOpAt hg hS hp hSp blendEarly ξ) := by
  have hspec : S.fld p (insertOpAt hg hS hp hSp blendEarly ξ) = insertedField S p blendEarly ξ ∧
      S.coeff p (insertOpAt hg hS hp hSp blendEarly ξ) = S.coeff 0 ξ := by
    unfold insertOpAt
    dsimp only [LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
    exact ((hSp.1 (insertedField S p blendEarly ξ) (S.coeff 0 ξ)).mpr
      (let ⟨r, hr, _⟩ := (sourceSq_insertedField hg hS hp blendEarly).choose_spec.2 ξ; ⟨r, hr⟩)).choose_spec
  refine ⟨hspec.2, fun i z hz => ?_, fun j => ⟨fun ha => ?_, fun b y hy => ?_⟩⟩
  · rw [hspec.1]
    exact insertedField_coreField hg S hp blendEarly ξ i hz
  · rw [hspec.1]
    exact insertedField_pair_zero hg S hp blendEarly ξ j ha
  · rw [hspec.1]
    exact insertedField_endPt hg S hp blendEarly ξ j b hy

/-! ### Main theorem `InsertExist` -/

theorem Basic.proved : ImplicitAtlas.Full.GW.AtlasFamilyFibres.InsertExist := by
  intro I g S hg hS
  classical
  let op : ∀ (p : g.D.P) (blendEarly : Bool), S.X 0 →L[ℝ] S.X p := fun p blendEarly =>
    if h : p ∈ g.D.Ω ∧ S.SpacesAt p then insertOpAt hg hS h.1 h.2 blendEarly else 0
  refine ⟨fun p ξ => op p true ξ, fun p => op p false, fun p => map_zero (op p true), ?_⟩
  have hΩ_nhds : ∀ᶠ p in 𝓝 (0 : g.D.P), p ∈ g.D.Ω :=
    hg.1.2.2.2.2.2.2.2.2.2.2.2.2.1.mem_nhds hg.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  filter_upwards [hΩ_nhds, hS.2] with p hp hSp
  have hcond : p ∈ g.D.Ω ∧ S.SpacesAt p := ⟨hp, hSp⟩
  refine ⟨fun ξ => ?_, fun ξ => ?_⟩
  · simp only [op, dif_pos hcond]
    exact insertOpAt_insert hg hS hp hSp true ξ
  · simp only [op, dif_pos hcond]
    exact insertOpAt_insert hg hS hp hSp false ξ

end Basic

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Insert

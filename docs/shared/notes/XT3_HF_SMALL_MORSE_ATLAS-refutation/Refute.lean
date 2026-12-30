import ImplicitAtlas.Specs.Full.HF.HamiltonianFloerSplit
import ImplicitAtlas.Impl.Full.HF.SpecRegression.Statements

/-!
# Counterexample & Unprovability Analysis for `XT3_HF_SMALL_MORSE_ATLAS`

This file machine-checks two independent obstructions to
`ImplicitAtlas.Full.HF.HamiltonianFloerSplit.SmallMorseAtlasStep`:

1. **Bug 1 (`refute_SmallMorseAtlasAll_Bm0`) — Internally refutable (`False`)**:
   `SmallMorseAtlasAll` universally quantifies over `{Bm Cm : ℕ → Type}` and
   `U : ∀ r, 1 ≤ r → AN.FloerUniversalCurve r (Bm r) (Cm r) (IBm r) (ICm r)` with
   `∀ r h, (U r h).IsUniversal`. Nothing constrains the unused slot `Bm 0` beyond
   `ChartedSpace (HBm 0) (Bm 0)`. Yet `HF06LocalContracts` requires
   `RevisedMetricFaithful ∅ (P ∅).data.md`, which demands `∀ r : ℕ, ∃ D : GraphMetric (Bm r), ...`
   (including `r = 0`), forcing `T2Space (Bm 0)`. Setting `Bm 0 := TwoOrigin` (the non-Hausdorff
   line with two origins, a `ChartedSpace ℝ`) while keeping any universal curve family on `r ≥ 1`
   refutes `SmallMorseAtlasAll` on the 0-dimensional closed connected symplectic manifold `PUnit`.

2. **Bug 2 (`smallPointAtlas_implies_small_FloerObstruction`) — Universe-level unprovability**:
   Even for a completely valid universal curve family `U` (e.g. with `Bm 0 = PUnit`),
   `HF06SmallPointAtlasStatement` (and `HF08ConnectedFloerOutput` in the parent card) requires
   `MorseRevisedBReadout.label_complete`, forcing a `Type 0` set (`FA.cornerIndex ...`) to surject
   onto the admissible elements of `FloerThickeningIndex : Type 1`. Using the empty codimension-2
   submanifold `D.carrier = ∅` (`r = 1`) and the zero perturbation `lam = 0`, this yields
   `Small.{0} (AN.FloerObstruction 1)` on `PUnit`, which is false in the standard Grothendieck-
   universe set model of Lean 4 (`Type 0 = V_κ`), hence unprovable in Lean 4.
-/

noncomputable section

open scoped Classical Manifold ContDiff Topology
open Set Filter ImplicitAtlas.Full ImplicitAtlas.Full.HF

namespace SmallMorseAtlasRefute

/-! ## Part 1: Non-Hausdorff `ChartedSpace ℝ` (`TwoOrigin`) -/

def glueRel (p q : ℝ × Bool) : Prop := p.1 = q.1 ∧ (p.2 = q.2 ∨ p.1 ≠ 0)

theorem glueRel_equiv : Equivalence glueRel := by
  refine ⟨fun ⟨_, _⟩ => ⟨rfl, Or.inl rfl⟩, ?_, ?_⟩
  · rintro ⟨x, b⟩ ⟨y, c⟩ ⟨h1, h2⟩
    refine ⟨h1.symm, h2.imp Eq.symm fun h => h1 ▸ h⟩
  · rintro ⟨x, b⟩ ⟨y, c⟩ ⟨z, d⟩ ⟨h1, h2⟩ ⟨h3, h4⟩
    refine ⟨h1.trans h3, ?_⟩
    rcases h2 with h | h
    · rcases h4 with h' | h'
      · exact Or.inl (h.trans h')
      · exact Or.inr (h1 ▸ h')
    · exact Or.inr h

def glueSetoid : Setoid (ℝ × Bool) := ⟨glueRel, glueRel_equiv⟩

abbrev TwoOrigin : Type := Quotient glueSetoid

instance : TopologicalSpace TwoOrigin :=
  inferInstanceAs (TopologicalSpace (Quotient glueSetoid))

def qTwo : ℝ × Bool → TwoOrigin := Quotient.mk glueSetoid
def stdTwo (x : ℝ) : TwoOrigin := qTwo (x, false)
def altTwo (x : ℝ) : TwoOrigin := qTwo (x, true)

theorem stdTwo_inj : Function.Injective stdTwo := fun _ _ h => (Quotient.exact h).1
theorem altTwo_inj : Function.Injective altTwo := fun _ _ h => (Quotient.exact h).1
theorem stdTwo_eq_altTwo {x : ℝ} (hx : x ≠ 0) : stdTwo x = altTwo x :=
  Quotient.sound ⟨rfl, Or.inr hx⟩

theorem stdTwo_zero_ne_altTwo_zero : stdTwo 0 ≠ altTwo 0 := by
  intro h
  rcases (Quotient.exact h).2 with h' | h'
  · exact Bool.false_ne_true h'
  · exact h' rfl

theorem isOpen_stdTwo_image {V : Set ℝ} (hV : IsOpen V) : IsOpen (stdTwo '' V) := by
  rw [isOpen_coinduced]
  have hpre : qTwo ⁻¹' (stdTwo '' V) = (V ×ˢ {false}) ∪ ((V ∩ {0}ᶜ) ×ˢ {true}) := by
    ext ⟨x, b⟩
    simp only [mem_preimage, mem_union, mem_prod, mem_singleton_iff, mem_inter_iff, mem_compl_iff]
    cases b with
    | false =>
      constructor
      · rintro ⟨y, hyV, hyx⟩
        have hxy : y = x := (Quotient.exact hyx).1
        rw [← hxy]
        exact Or.inl ⟨hyV, rfl⟩
      · rintro (⟨hxV, _⟩ | ⟨_, h⟩)
        · exact ⟨x, hxV, rfl⟩
        · exact absurd h Bool.false_ne_true
    | true =>
      constructor
      · rintro ⟨y, hyV, hyx⟩
        have h := Quotient.exact hyx
        rcases h.2 with h' | h'
        · exact absurd h' Bool.false_ne_true
        · have hxy : y = x := h.1
          rw [← hxy]
          exact Or.inr ⟨⟨hyV, h'⟩, rfl⟩
      · rintro (⟨_, h⟩ | ⟨⟨hxV, hx0⟩, _⟩)
        · exact absurd h Bool.false_ne_true.symm
        · exact ⟨x, hxV, stdTwo_eq_altTwo hx0⟩
  change IsOpen (qTwo ⁻¹' (stdTwo '' V))
  rw [hpre]
  exact (hV.prod (isOpen_discrete _)).union
    ((hV.inter isOpen_compl_singleton).prod (isOpen_discrete _))

theorem isOpen_altTwo_image {V : Set ℝ} (hV : IsOpen V) : IsOpen (altTwo '' V) := by
  rw [isOpen_coinduced]
  have hpre : qTwo ⁻¹' (altTwo '' V) = ((V ∩ {0}ᶜ) ×ˢ {false}) ∪ (V ×ˢ {true}) := by
    ext ⟨x, b⟩
    simp only [mem_preimage, mem_union, mem_prod, mem_singleton_iff, mem_inter_iff, mem_compl_iff]
    cases b with
    | false =>
      constructor
      · rintro ⟨y, hyV, hyx⟩
        have h := Quotient.exact hyx
        rcases h.2 with h' | h'
        · exact absurd h' Bool.false_ne_true.symm
        · have hxy : y = x := h.1
          rw [← hxy]
          exact Or.inl ⟨⟨hyV, h'⟩, rfl⟩
      · rintro (⟨⟨hxV, hx0⟩, _⟩ | ⟨_, h⟩)
        · exact ⟨x, hxV, (stdTwo_eq_altTwo hx0).symm⟩
        · exact absurd h Bool.false_ne_true
    | true =>
      constructor
      · rintro ⟨y, hyV, hyx⟩
        have hxy : y = x := (Quotient.exact hyx).1
        rw [← hxy]
        exact Or.inr ⟨hyV, rfl⟩
      · rintro (⟨_, h⟩ | ⟨hxV, _⟩)
        · exact absurd h Bool.false_ne_true.symm
        · exact ⟨x, hxV, rfl⟩
  change IsOpen (qTwo ⁻¹' (altTwo '' V))
  rw [hpre]
  exact ((hV.inter isOpen_compl_singleton).prod (isOpen_discrete _)).union
    (hV.prod (isOpen_discrete _))

def projTwo : TwoOrigin → ℝ :=
  Quotient.lift Prod.fst fun _ _ h => h.1

theorem projTwo_stdTwo (x : ℝ) : projTwo (stdTwo x) = x := rfl
theorem projTwo_altTwo (x : ℝ) : projTwo (altTwo x) = x := rfl

def chartStdTwo : PartialHomeomorph TwoOrigin ℝ where
  toFun := projTwo
  invFun := stdTwo
  source := Set.range stdTwo
  target := Set.univ
  map_source' _ _ := mem_univ _
  map_target' x _ := ⟨x, rfl⟩
  left_inv' p hp := by rcases hp with ⟨x, rfl⟩; rfl
  right_inv' _ _ := rfl
  open_source := by
    show IsOpen (Set.range stdTwo)
    rw [← image_univ]
    exact isOpen_stdTwo_image isOpen_univ
  open_target := isOpen_univ
  continuousOn_toFun := by
    rw [continuousOn_iff_continuous_restrict, continuous_def]
    intro V hV
    have hpre : (Set.range stdTwo).restrict projTwo ⁻¹' V = Subtype.val ⁻¹' (stdTwo '' V) := by
      ext ⟨p, hp⟩
      rcases hp with ⟨x, rfl⟩
      simp only [mem_preimage, restrict_apply, projTwo_stdTwo]
      exact ⟨fun hx => ⟨x, hx, rfl⟩, fun ⟨y, hy, hyx⟩ => stdTwo_inj hyx ▸ hy⟩
    rw [hpre]
    exact (isOpen_stdTwo_image hV).preimage continuous_subtype_val
  continuousOn_invFun := (continuous_quotient_mk'.comp
    (continuous_id.prod_mk continuous_const)).continuousOn

def chartAltTwo : PartialHomeomorph TwoOrigin ℝ where
  toFun := projTwo
  invFun := altTwo
  source := Set.range altTwo
  target := Set.univ
  map_source' _ _ := mem_univ _
  map_target' x _ := ⟨x, rfl⟩
  left_inv' p hp := by rcases hp with ⟨x, rfl⟩; rfl
  right_inv' _ _ := rfl
  open_source := by
    show IsOpen (Set.range altTwo)
    rw [← image_univ]
    exact isOpen_altTwo_image isOpen_univ
  open_target := isOpen_univ
  continuousOn_toFun := by
    rw [continuousOn_iff_continuous_restrict, continuous_def]
    intro V hV
    have hpre : (Set.range altTwo).restrict projTwo ⁻¹' V = Subtype.val ⁻¹' (altTwo '' V) := by
      ext ⟨p, hp⟩
      rcases hp with ⟨x, rfl⟩
      simp only [mem_preimage, restrict_apply, projTwo_altTwo]
      exact ⟨fun hx => ⟨x, hx, rfl⟩, fun ⟨y, hy, hyx⟩ => altTwo_inj hyx ▸ hy⟩
    rw [hpre]
    exact (isOpen_altTwo_image hV).preimage continuous_subtype_val
  continuousOn_invFun := (continuous_quotient_mk'.comp
    (continuous_id.prod_mk continuous_const)).continuousOn

def isAltZero : TwoOrigin → Bool :=
  Quotient.lift (fun p => p.2 && decide (p.1 = 0)) fun p q ⟨h1, h2⟩ => by
    by_cases hp : p.1 = 0
    · have hq : q.1 = 0 := h1.symm.trans hp
      rcases h2 with hb | hne
      · simp [hp, hq, hb]
      · exact absurd hp hne
    · have hq : q.1 ≠ 0 := fun h => hp (h1.trans h)
      simp [hp, hq]

instance : ChartedSpace ℝ TwoOrigin where
  atlas := {chartStdTwo, chartAltTwo}
  chartAt p := if isAltZero p then chartAltTwo else chartStdTwo
  mem_chart_source p := by
    obtain ⟨⟨x, b⟩, rfl⟩ := Quotient.exists_rep p
    dsimp only
    cases b with
    | false =>
      have hflag : isAltZero (qTwo (x, false)) = false := by simp [isAltZero, qTwo]
      change qTwo (x, false) ∈ (if isAltZero (qTwo (x, false)) then chartAltTwo else chartStdTwo).source
      rw [hflag]
      exact ⟨x, rfl⟩
    | true =>
      by_cases hx : x = 0
      · subst hx
        have hflag : isAltZero (qTwo (0, true)) = true := by simp [isAltZero, qTwo]
        change qTwo (0, true) ∈ (if isAltZero (qTwo (0, true)) then chartAltTwo else chartStdTwo).source
        rw [hflag]
        exact ⟨0, rfl⟩
      · have hflag : isAltZero (qTwo (x, true)) = false := by simp [isAltZero, qTwo, hx]
        change qTwo (x, true) ∈ (if isAltZero (qTwo (x, true)) then chartAltTwo else chartStdTwo).source
        rw [hflag]
        exact ⟨x, stdTwo_eq_altTwo hx⟩
  chart_mem_atlas p := by
    dsimp only
    split_ifs <;> simp

theorem t2_of_metricSpace {Y : Type} [m : MetricSpace Y] :
    @T2Space Y m.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace :=
  @T2Space.mk Y m.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace fun x y hxy =>
    ⟨Metric.ball x (dist x y / 2), Metric.ball y (dist x y / 2),
     Metric.isOpen_ball, Metric.isOpen_ball,
     Metric.mem_ball_self (half_pos (dist_pos.mpr hxy)),
     Metric.mem_ball_self (half_pos (dist_pos.mpr hxy)),
     Set.disjoint_left.mpr fun z hzx hzy => by
       have h1 : dist x z < dist x y / 2 := by simpa [dist_comm] using Metric.mem_ball.mp hzx
       have h2 : dist z y < dist x y / 2 := Metric.mem_ball.mp hzy
       linarith [dist_triangle x z y]⟩

theorem not_t2_TwoOrigin : ¬ T2Space TwoOrigin := by
  intro hT2
  obtain ⟨U, V, hUo, hVo, h0U, h0V, hdisj⟩ := t2_separation stdTwo_zero_ne_altTwo_zero
  have h1 : IsOpen (stdTwo ⁻¹' U) :=
    hUo.preimage (continuous_quotient_mk'.comp (continuous_id.prod_mk continuous_const))
  have h2 : IsOpen (altTwo ⁻¹' V) :=
    hVo.preimage (continuous_quotient_mk'.comp (continuous_id.prod_mk continuous_const))
  obtain ⟨r₁, hr₁, hB₁⟩ := Metric.isOpen_iff.mp h1 0 h0U
  obtain ⟨r₂, hr₂, hB₂⟩ := Metric.isOpen_iff.mp h2 0 h0V
  let ε : ℝ := min r₁ r₂ / 2
  have hmin : 0 < min r₁ r₂ := lt_min hr₁ hr₂
  have hε_pos : 0 < ε := half_pos hmin
  have hε1 : ε ∈ Metric.ball (0 : ℝ) r₁ := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hε_pos]
    exact lt_of_lt_of_le (half_lt_self hmin) (min_le_left r₁ r₂)
  have hε2 : ε ∈ Metric.ball (0 : ℝ) r₂ := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hε_pos]
    exact lt_of_lt_of_le (half_lt_self hmin) (min_le_right r₁ r₂)
  have hU : stdTwo ε ∈ U := hB₁ hε1
  have hV : stdTwo ε ∈ V := by rw [stdTwo_eq_altTwo hε_pos.ne']; exact hB₂ hε2
  exact Set.disjoint_left.mp hdisj hU hV

theorem no_graphMetric_TwoOrigin : IsEmpty (GraphMetric TwoOrigin) :=
  ⟨fun D => not_t2_TwoOrigin (D.compatible ▸ @t2_of_metricSpace TwoOrigin D.metric)⟩

/-! ## Part 2: Explicit `DiskChain` (cone over `rim`) -/

theorem circle_norm_one (z : Circle) : ‖(z : ℂ)‖ = 1 :=
  mem_sphere_zero_iff_norm.mp z.2

def diskConeFun (x : stdSimplex ℝ (Fin 3)) : CappingDisk :=
  ⟨if x.1 0 = 1 then 0
   else ((1 - x.1 0 : ℝ) : ℂ) *
     (Circle.exp (2 * Real.pi * (x.1 2 / (1 - x.1 0))) : ℂ), by
    split_ifs with h
    · simp
    · have h0 : 0 ≤ x.1 0 := x.2.1 0
      have h1 : 0 ≤ x.1 1 := x.2.1 1
      have h2 : 0 ≤ x.1 2 := x.2.1 2
      have hsum : x.1 0 + x.1 1 + x.1 2 = 1 := by
        simpa [Fin.sum_univ_three, add_assoc] using x.2.2
      have hle : 0 ≤ 1 - x.1 0 := by linarith
      have hle1 : 1 - x.1 0 ≤ 1 := by linarith
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hle, circle_norm_one, mul_one]
      exact hle1⟩

theorem continuous_diskConeFun : Continuous diskConeFun := by
  apply Continuous.subtype_mk
  rw [continuous_iff_continuousAt]
  intro x
  by_cases h0 : x.1 0 = 1
  · rw [ContinuousAt, if_pos h0, Metric.tendsto_nhds]
    intro ε hε
    have hcont : ContinuousAt (fun y : stdSimplex ℝ (Fin 3) => 1 - y.1 0) x :=
      (continuous_const.sub ((continuous_apply 0).comp continuous_subtype_val)).continuousAt
    have hlim : Tendsto (fun y : stdSimplex ℝ (Fin 3) => 1 - y.1 0) (𝓝 x) (𝓝 0) := by
      have hsub : 1 - x.1 0 = 0 := sub_eq_zero.mpr h0.symm
      rw [← hsub]
      exact hcont.tendsto
    filter_upwards [Metric.tendsto_nhds.mp hlim ε hε] with y hy
    rw [Real.dist_eq, sub_zero] at hy
    rw [dist_zero_right]
    change ‖if y.1 0 = 1 then (0 : ℂ) else _‖ < ε
    split_ifs with hy0
    · simpa using hε
    · have h1 : 0 ≤ y.1 1 := y.2.1 1
      have h2 : 0 ≤ y.1 2 := y.2.1 2
      have hsum : y.1 0 + y.1 1 + y.1 2 = 1 := by
        simpa [Fin.sum_univ_three, add_assoc] using y.2.2
      have hle : 0 ≤ 1 - y.1 0 := by linarith
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hle, circle_norm_one, mul_one]
      simpa [abs_of_nonneg hle] using hy
  · have hne : 1 - x.1 0 ≠ 0 := sub_ne_zero.mpr (Ne.symm h0)
    have hev : ∀ᶠ y in 𝓝 x, y.1 0 ≠ 1 := by
      have hc : ContinuousAt (fun y : stdSimplex ℝ (Fin 3) => y.1 0) x :=
        ((continuous_apply 0).comp continuous_subtype_val).continuousAt
      exact hc.eventually_ne h0
    have hcont : ContinuousAt
        (fun y : stdSimplex ℝ (Fin 3) =>
          ((1 - y.1 0 : ℝ) : ℂ) * (Circle.exp (2 * Real.pi * (y.1 2 / (1 - y.1 0))) : ℂ)) x := by
      refine ContinuousAt.mul ?_ ?_
      · exact (Complex.continuous_ofReal.comp
          (continuous_const.sub ((continuous_apply 0).comp continuous_subtype_val))).continuousAt
      · refine (continuous_subtype_val.comp Circle.exp.continuous).continuousAt.comp ?_
        refine ContinuousAt.mul continuousAt_const ?_
        refine ContinuousAt.div (((continuous_apply 2).comp continuous_subtype_val).continuousAt)
          ((continuous_const.sub ((continuous_apply 0).comp continuous_subtype_val)).continuousAt) hne
    refine hcont.congr ?_
    filter_upwards [hev] with y hy
    simp only [diskConeFun, if_neg hy]

def diskConeSimplex : AN.SingHom.Simplex 2 CappingDisk :=
  ⟨diskConeFun, continuous_diskConeFun⟩

theorem diskCone_face0 : diskConeSimplex.comp (AN.SingHom.faceMap 1 0) = rim := by
  ext p
  change (diskConeFun (AN.SingHom.faceMap 1 0 p)).1 = (rim p).1
  have h0 : (AN.SingHom.faceMap 1 0 p).1 0 = 0 := by
    simp only [AN.SingHom.faceMap, ContinuousMap.coe_mk, Fin.insertNth_apply_same]
  have h2 : (AN.SingHom.faceMap 1 0 p).1 2 = p.1 1 :=
    Fin.insertNth_apply_succAbove (n := 2) (α := fun _ => ℝ) (0 : Fin 3) 0 p.1 (1 : Fin 2)
  simp only [diskConeFun, h0, zero_ne_one, ↓reduceIte, sub_zero, div_one, h2,
    Complex.ofReal_one, one_mul, rim, boundaryPoint, circleModel]
  rfl

theorem diskCone_face1_eq_face2 :
    diskConeSimplex.comp (AN.SingHom.faceMap 1 1) =
    diskConeSimplex.comp (AN.SingHom.faceMap 1 2) := by
  ext p
  change (diskConeFun (AN.SingHom.faceMap 1 1 p)).1 = (diskConeFun (AN.SingHom.faceMap 1 2 p)).1
  have ha0 : (AN.SingHom.faceMap 1 1 p).1 0 = p.1 0 :=
    Fin.insertNth_apply_succAbove (n := 2) (α := fun _ => ℝ) (1 : Fin 3) 0 p.1 (0 : Fin 2)
  have hb0 : (AN.SingHom.faceMap 1 2 p).1 0 = p.1 0 :=
    Fin.insertNth_apply_succAbove (n := 2) (α := fun _ => ℝ) (2 : Fin 3) 0 p.1 (0 : Fin 2)
  have ha2 : (AN.SingHom.faceMap 1 1 p).1 2 = p.1 1 :=
    Fin.insertNth_apply_succAbove (n := 2) (α := fun _ => ℝ) (1 : Fin 3) 0 p.1 (1 : Fin 2)
  have hb2 : (AN.SingHom.faceMap 1 2 p).1 2 = 0 := by
    simp only [AN.SingHom.faceMap, ContinuousMap.coe_mk, Fin.insertNth_apply_same]
  have hsum : p.1 0 + p.1 1 = 1 := by simpa [Fin.sum_univ_two] using p.2.2
  simp only [diskConeFun, ha0, hb0, ha2, hb2]
  split_ifs with hp
  · rfl
  · have h1 : p.1 1 = 1 - p.1 0 := by linarith
    have hne : 1 - p.1 0 ≠ 0 := sub_ne_zero.mpr (Ne.symm hp)
    rw [h1, div_self hne, zero_div, mul_one, mul_zero]
    congr 1
    simp [Circle.exp]

def unitDiskChain : DiskChain where
  chain := Finsupp.single diskConeSimplex 1
  oriented := by
    change (AN.SingHom.boundaryPos 1) (Finsupp.single diskConeSimplex 1) = Finsupp.single rim 1
    rw [AN.SingHom.boundaryPos, Finsupp.lift_apply,
      Finsupp.sum_single_index (by simp)]
    have hfin : (∑ i : Fin 3, ((-1 : ℤ) ^ (i : ℕ)) •
        Finsupp.single (diskConeSimplex.comp (AN.SingHom.faceMap 1 i)) (1 : ℤ)) =
        Finsupp.single rim 1 := by
      rw [Fin.sum_univ_three]
      simp only [Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one, pow_two,
        one_smul, neg_smul, neg_mul, one_mul, neg_neg]
      rw [diskCone_face0, diskCone_face1_eq_face2]
      abel
    simpa only [one_smul] using hfin

/-! ## Part 3: 0-dimensional closed connected symplectic manifold (`PUnit`) -/

abbrev E0 : Type := Fin 0 → ℝ
abbrev X0 : Type := PUnit

def pointChart : PartialHomeomorph X0 E0 where
  toFun _ := 0
  invFun _ := PUnit.unit
  source := Set.univ
  target := Set.univ
  map_source' _ _ := mem_univ _
  map_target' _ _ := mem_univ _
  left_inv' _ _ := Subsingleton.elim _ _
  right_inv' _ _ := Subsingleton.elim _ _
  open_source := isOpen_univ
  open_target := isOpen_univ
  continuousOn_toFun := continuousOn_const
  continuousOn_invFun := continuousOn_const

instance : ChartedSpace E0 X0 where
  atlas := {pointChart}
  chartAt _ := pointChart
  mem_chart_source _ := trivial
  chart_mem_atlas _ := rfl

instance (x : X0) : Subsingleton (TangentSpace 𝓘(ℝ, E0) x) :=
  inferInstanceAs (Subsingleton E0)

instance : Subsingleton (TangentBundle 𝓘(ℝ, E0) X0) :=
  ⟨fun a b => by
    rcases a with ⟨⟨⟩, u⟩
    rcases b with ⟨⟨⟩, v⟩
    exact congrArg (fun w : TangentSpace 𝓘(ℝ, E0) PUnit.unit => (⟨PUnit.unit, w⟩ : TangentBundle 𝓘(ℝ, E0) X0))
      (Subsingleton.elim u v)⟩

instance : IsManifold 𝓘(ℝ, E0) ∞ X0 := by
  refine isManifold_of_contDiffOn (I := 𝓘(ℝ, E0)) (n := ∞) (M := X0) fun e e' he he' => ?_
  have h1 : e = pointChart := he
  have h2 : e' = pointChart := he'
  subst h1 h2
  exact (contDiffOn_const (c := (0 : E0))).congr fun x _ => Subsingleton.elim _ (0 : E0)

def symp0 : AN.SymplecticStructure 𝓘(ℝ, E0) X0 where
  manifold := inferInstance
  finite := inferInstance
  omega _ := 0
  skew _ _ _ := by simp
  nondegenerate _ _ _ := Subsingleton.elim _ _
  smooth _ _ _ := by
    simpa [AN.chartTwoForm] using (contDiffOn_const : ContDiffOn ℝ ∞ (fun _ : E0 => (0 : ℝ)) _)
  closed _ _ _ _ _ _ := by
    simp [AN.extDeriv, AN.chartTwoForm]

def M0 : GW.ClosedSymplectic E0 X0 where
  compact := inferInstance
  hausdorff := inferInstance
  symp := symp0

def ac0 : AN.AlmostComplexStructure 𝓘(ℝ, E0) X0 where
  manifold := inferInstance
  finite := inferInstance
  endo _ := 0
  sq _ _ := Subsingleton.elim _ _
  smooth Y _ := by
    change ContMDiff 𝓘(ℝ, E0) 𝓘(ℝ, E0).tangent ∞ (fun x : X0 => (⟨x, 0⟩ : TangentBundle 𝓘(ℝ, E0) X0))
    have heq : (fun x : X0 => (⟨x, 0⟩ : TangentBundle 𝓘(ℝ, E0) X0)) =
        fun _ => (⟨PUnit.unit, 0⟩ : TangentBundle 𝓘(ℝ, E0) X0) :=
      funext fun _ => Subsingleton.elim _ _
    rw [heq]
    exact contMDiff_const

def J0 : MC.CompatibleJ M0 :=
  ⟨⟨ac0, by
      change ContMDiff 𝓘(ℝ, E0).tangent 𝓘(ℝ, E0).tangent ∞
        (fun v : TangentBundle 𝓘(ℝ, E0) X0 => (⟨v.1, 0⟩ : TangentBundle 𝓘(ℝ, E0) X0))
      have heq : (fun v : TangentBundle 𝓘(ℝ, E0) X0 => (⟨v.1, 0⟩ : TangentBundle 𝓘(ℝ, E0) X0)) =
          fun _ => (⟨PUnit.unit, 0⟩ : TangentBundle 𝓘(ℝ, E0) X0) :=
        funext fun _ => Subsingleton.elim _ _
      rw [heq]
      exact contMDiff_const,
    fun _ v hv => absurd (Subsingleton.elim v 0) hv⟩,
   ⟨fun _ v hv => absurd (Subsingleton.elim v 0) hv, fun _ _ _ => rfl⟩⟩

def H0 : X0 → ℝ := fun _ => 0

theorem isMorse_H0 : MC.IsMorse E0 H0 :=
  ⟨contMDiff_const, fun _ _ _ _ _ => Subsingleton.elim _ _⟩

def F0 : MC.GradientFlow J0 H0 where
  act _ x := x
  initial _ := rfl
  compose _ _ _ := rfl
  smooth := contMDiff_snd
  solves _ _ := ⟨mdifferentiableAt_const, Subsingleton.elim _ _⟩

theorem isMorseSmale_F0 : MC.IsMorseSmale F0 := by
  refine ⟨isMorse_H0, fun _ _ _ _ x _ => ?_⟩
  change MC.leafTangent F0 atBot x ⊔ MC.leafTangent F0 atTop x = ⊤
  rw [eq_top_iff]
  intro v _
  rw [Subsingleton.elim v 0]
  exact Submodule.zero_mem _

def constSimplex0 (ε : ℝ) : AN.FloerHamiltonianSimplex M0.symp 0 where
  hamiltonian _ _ _ := smallMorse H0 ε PUnit.unit
  almostComplex _ := J0.val.ac
  hamiltonian_smooth := ⟨fun _ => smallMorse H0 ε PUnit.unit, contMDiffOn_const, fun _ _ _ => rfl⟩
  complex_smooth :=
    ⟨fun _ => (⟨PUnit.unit, 0⟩ : TangentBundle 𝓘(ℝ, E0) X0),
     contMDiffOn_const,
     fun _ _ _ => Subsingleton.elim _ _⟩
  tame _ := J0.val.tame
  constantNear _ := Eventually.of_forall fun _ => ⟨rfl, rfl⟩
  compatible _ := J0.property
  flow _ :=
    { evolution := fun _ x => x
      initial := fun _ => rfl
      smooth := contMDiffOn_snd
      solves := fun _ _ _ => ⟨mdifferentiableAt_const, Subsingleton.elim _ _⟩
      timeOne_smooth := contMDiff_id
      nondegenerate := fun _ _ v _ => Subsingleton.elim v 0 }

theorem isAutonomous_constSimplex0 (ε : ℝ) :
    IsAutonomousSimplex J0 (smallMorse H0 ε) (constSimplex0 ε) :=
  ⟨fun _ _ _ => rfl, fun _ => rfl⟩

/-! ## Part 4: Bug 1 — Internal Refutation of `SmallMorseAtlasAll` via `Bm 0 := TwoOrigin` -/

theorem refute_SmallMorseAtlasAll_Bm0
    {Bm' Cm' : ℕ → Type} [∀ r, TopologicalSpace (Bm' r)] [∀ r, TopologicalSpace (Cm' r)]
    {EBm' : ℕ → Type} [∀ r, NormedAddCommGroup (EBm' r)] [∀ r, NormedSpace ℝ (EBm' r)]
    {HBm' : ℕ → Type} [∀ r, TopologicalSpace (HBm' r)]
    {ECm' : ℕ → Type} [∀ r, NormedAddCommGroup (ECm' r)] [∀ r, NormedSpace ℝ (ECm' r)]
    {HCm' : ℕ → Type} [∀ r, TopologicalSpace (HCm' r)]
    {IBm' : ∀ r, ModelWithCorners ℝ (EBm' r) (HBm' r)}
    {ICm' : ∀ r, ModelWithCorners ℝ (ECm' r) (HCm' r)}
    [∀ r, ChartedSpace (HBm' r) (Bm' r)] [∀ r, ChartedSpace (HCm' r) (Cm' r)]
    (U' : ∀ r, 1 ≤ r → AN.FloerUniversalCurve r (Bm' r) (Cm' r) (IBm' r) (ICm' r))
    (hU' : ∀ r h, (U' r h).IsUniversal)
    (hCap : HamiltonianFloerSplit.CappedGeometryAll) :
    ¬ HamiltonianFloerSplit.SmallMorseAtlasAll := by
  intro hAll
  let Bm : ℕ → Type := fun r => match r with | 0 => TwoOrigin | n + 1 => Bm' (n + 1)
  let Cm : ℕ → Type := fun r => match r with | 0 => PUnit | n + 1 => Cm' (n + 1)
  let EBm : ℕ → Type := fun r => match r with | 0 => ℝ | n + 1 => EBm' (n + 1)
  let HBm : ℕ → Type := fun r => match r with | 0 => ℝ | n + 1 => HBm' (n + 1)
  let ECm : ℕ → Type := fun r => match r with | 0 => E0 | n + 1 => ECm' (n + 1)
  let HCm : ℕ → Type := fun r => match r with | 0 => E0 | n + 1 => HCm' (n + 1)
  letI topBm : ∀ r, TopologicalSpace (Bm r) := fun r =>
    match r with | 0 => inferInstance | n + 1 => inferInstanceAs (TopologicalSpace (Bm' (n + 1)))
  letI topCm : ∀ r, TopologicalSpace (Cm r) := fun r =>
    match r with | 0 => inferInstance | n + 1 => inferInstanceAs (TopologicalSpace (Cm' (n + 1)))
  letI grpEBm : ∀ r, NormedAddCommGroup (EBm r) := fun r =>
    match r with | 0 => inferInstance | n + 1 => inferInstanceAs (NormedAddCommGroup (EBm' (n + 1)))
  letI spEBm : ∀ r, NormedSpace ℝ (EBm r) := fun r =>
    match r with | 0 => inferInstance | n + 1 => inferInstanceAs (NormedSpace ℝ (EBm' (n + 1)))
  letI topHBm : ∀ r, TopologicalSpace (HBm r) := fun r =>
    match r with | 0 => inferInstance | n + 1 => inferInstanceAs (TopologicalSpace (HBm' (n + 1)))
  letI grpECm : ∀ r, NormedAddCommGroup (ECm r) := fun r =>
    match r with | 0 => inferInstance | n + 1 => inferInstanceAs (NormedAddCommGroup (ECm' (n + 1)))
  letI spECm : ∀ r, NormedSpace ℝ (ECm r) := fun r =>
    match r with | 0 => inferInstance | n + 1 => inferInstanceAs (NormedSpace ℝ (ECm' (n + 1)))
  letI topHCm : ∀ r, TopologicalSpace (HCm r) := fun r =>
    match r with | 0 => inferInstance | n + 1 => inferInstanceAs (TopologicalSpace (HCm' (n + 1)))
  let IBm : ∀ r, ModelWithCorners ℝ (EBm r) (HBm r) := fun r =>
    match r with | 0 => 𝓘(ℝ, ℝ) | n + 1 => IBm' (n + 1)
  let ICm : ∀ r, ModelWithCorners ℝ (ECm r) (HCm r) := fun r =>
    match r with | 0 => 𝓘(ℝ, E0) | n + 1 => ICm' (n + 1)
  letI chartBm : ∀ r, ChartedSpace (HBm r) (Bm r) := fun r =>
    match r with | 0 => inferInstance | n + 1 => inferInstanceAs (ChartedSpace (HBm' (n + 1)) (Bm' (n + 1)))
  letI chartCm : ∀ r, ChartedSpace (HCm r) (Cm r) := fun r =>
    match r with | 0 => inferInstance | n + 1 => inferInstanceAs (ChartedSpace (HCm' (n + 1)) (Cm' (n + 1)))
  let U : ∀ r, 1 ≤ r → AN.FloerUniversalCurve r (Bm r) (Cm r) (IBm r) (ICm r) := fun r h =>
    match r, h with
    | 0, h => absurd h (by omega)
    | n + 1, h => U' (n + 1) h
  have hU : ∀ r h, (U r h).IsUniversal := by
    intro r h
    cases r with
    | zero => exact absurd h (by omega)
    | succ n => exact hU' (n + 1) h
  have hLoc := (hAll E0 X0 M0 U hU).1 J0 H0
  obtain ⟨δ, hδ, hε⟩ := hLoc F0 isMorseSmale_F0 isMorse_H0
  have hmem : δ / 2 ∈ Set.Ioo (0 : ℝ) δ := ⟨half_pos hδ, half_lt_self hδ⟩
  obtain ⟨H, flow, _, hD⟩ := hε (δ / 2) hmem
  have hCap0 := hCap E0 X0 M0
  obtain ⟨c, hc, _⟩ := (hCap0.2.2.2.1 unitDiskChain PUnit.unit).1
  have hT : TriangleStatement X0 := hCap0.2.2.2.2.2.1
  obtain ⟨T⟩ := hT.1
  obtain ⟨capIso, e, _, _, _, _, _, hSimp⟩ := hD unitDiskChain PUnit.unit c hc T hT
  obtain ⟨V, orbit, _, hPkg⟩ := hSimp 0 (constSimplex0 (δ / 2)) (isAutonomous_constSimplex0 (δ / 2))
  have hcrit : PUnit.unit ∈ MC.criticalLocus E0 (smallMorse H0 (δ / 2)) := by
    change fderiv ℝ _ _ = 0
    ext v; exact (Subsingleton.elim v 0).symm ▸ map_zero _
  let p0 : P_H unitDiskChain H PUnit.unit :=
    e.symm (⟨PUnit.unit, hcrit, Joined.refl PUnit.unit⟩, 0)
  let γ0 : (constSimplex0 (δ / 2)).Orbit 0 := (orbit 0).symm p0
  obtain ⟨P, hContracts⟩ := hPkg γ0 γ0
  have hFaithful := hContracts.1 ∅
  obtain ⟨D0, _⟩ := hFaithful.1 0
  exact no_graphMetric_TwoOrigin.false D0

/-! ## Part 5: Bug 2 — `HF06SmallPointAtlasStatement` implies `Small.{0} (AN.FloerObstruction 1)` -/

def pointSimpBase : FA.SimpBase.{0} where
  cell _ := PUnit
  map _ _ _ := PUnit.unit
  map_id _ := rfl
  map_comp _ _ _ _ _ := rfl

theorem pointSimpBase_unique (n : ℕ) : Nonempty (Unique (pointSimpBase.cell n)) :=
  ⟨inferInstanceAs (Unique PUnit)⟩

theorem contDiff_flowWave : ContDiff ℝ ⊤ flowWave := by
  have hf : flowWave = fun t => (2 / Real.pi) * Real.arctan (Real.exp (Real.pi ^ 2 * t)) := by
    funext t; simp only [flowWave, wave]
    rw [show Real.pi * (Real.pi * t) = Real.pi ^ 2 * t by ring]
  rw [hf]
  exact contDiff_const.mul (Real.contDiff_arctan.comp
    (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)))

def oneMorsePath : AN.FloerMorsePath 1 1 where
  positive := zero_lt_one
  vertex i := if i.val = 0 then 0 else Fin.last 1
  first := rfl
  last := rfl
  ordered i j hij := by
    change i.val ≤ j.val at hij
    dsimp only
    split_ifs <;> first | exact le_rfl | exact Fin.zero_le _ | omega
  line _ s := ⟨fun _ => flowWave s, by
    refine ⟨fun i j _ => by simp [Subsingleton.elim i j], fun _ => ?_⟩
    have hw := ImplicitAtlas.Impl.Full.HF.SpecRegression.waveLaws_holds.2.2.2.1 s
    exact ⟨hw.1.le, hw.2.le⟩⟩
  smooth _ := contDiff_pi.mpr fun _ => contDiff_flowWave
  flow _ s _ := by
    simpa [AN.FloerSimplex.velocity] using
      ImplicitAtlas.Impl.Full.HF.SpecRegression.waveLaws_holds.2.1 s
  leftLimit i := by
    have hi : i = 0 := Subsingleton.elim i 0
    subst hi
    rw [tendsto_subtype_rng, tendsto_pi_nhds]
    intro j
    have hj : j = 0 := Subsingleton.elim j 0
    subst hj
    have hv : (AN.FloerSimplex.vertex (0 : Fin 2)).val 0 = 0 := by
      simp [AN.FloerSimplex.vertex]
    change Tendsto flowWave atBot (𝓝 ((AN.FloerSimplex.vertex (0 : Fin 2)).val 0))
    rw [hv]
    exact ImplicitAtlas.Impl.Full.HF.SpecRegression.waveLaws_holds.2.2.1.1
  rightLimit i := by
    have hi : i = 0 := Subsingleton.elim i 0
    subst hi
    rw [tendsto_subtype_rng, tendsto_pi_nhds]
    intro j
    have hj : j = 0 := Subsingleton.elim j 0
    subst hj
    have hv : (AN.FloerSimplex.vertex (Fin.last 1)).val 0 = 1 := by
      simp [AN.FloerSimplex.vertex]
    change Tendsto flowWave atTop (𝓝 ((AN.FloerSimplex.vertex (Fin.last 1)).val 0))
    rw [hv]
    exact ImplicitAtlas.Impl.Full.HF.SpecRegression.waveLaws_holds.2.2.1.2

theorem point_orbit_subsingleton {H : X0 → AN.FloerTime → ℝ} :
    Subsingleton (AN.FloerCappedOrbit M0.symp H) := by
  refine ⟨fun a b => ?_⟩
  cases a with | mk la sa oa ca =>
  cases b with | mk lb sb ob cb =>
  have hl : la = lb := funext fun _ => Subsingleton.elim _ _
  subst hl
  congr
  obtain ⟨da, rfl⟩ := Quotient.exists_rep ca
  obtain ⟨db, rfl⟩ := Quotient.exists_rep cb
  congr
  cases da; cases db
  congr
  ext _

theorem point_orbit_heq {n : ℕ} {σ : AN.FloerHamiltonianSimplex M0.symp n}
    {v w : Fin (n + 1)} (h : v = w) (a : σ.Orbit v) (b : σ.Orbit w) : HEq a b := by
  subst h
  exact heq_of_eq (point_orbit_subsingleton.elim a b)

def emptyCornerSubmanifold (m : ℕ) : AN.FloerCornerSubmanifold 𝓘(ℝ, E0) X0 m where
  carrier := ∅
  isCompact := isCompact_empty
  tangent _ := ⊥
  localModel _ h := h.elim

def emptyThickeningCore (m : ℕ) : AN.FloerThickeningCore 𝓘(ℝ, E0) X0 m where
  D := emptyCornerSubmanifold m
  r := 1
  one_le_r := le_rfl

def zeroPerturbation
    {B C : Type} [TopologicalSpace B] [TopologicalSpace C]
    {EB : Type} [NormedAddCommGroup EB] [NormedSpace ℝ EB] {HB : Type} [TopologicalSpace HB]
    {EC : Type} [NormedAddCommGroup EC] [NormedSpace ℝ EC] {HC : Type} [TopologicalSpace HC]
    {IB : ModelWithCorners ℝ EB HB} {IC : ModelWithCorners ℝ EC HC}
    [ChartedSpace HB B] [ChartedSpace HC C]
    (Uc : AN.FloerUniversalCurve 1 B C IB IC) (V : AN.FloerObstruction 1) :
    AN.FloerVerticalPerturbation Uc V 𝓘(ℝ, E0) X0 where
  manifold := inferInstance
  value := 0
  equivariant _ _ _ _ _ := by ext _; exact Subsingleton.elim _ _
  smooth _ := by
    letI := Uc.geometry.total
    refine ⟨fun _ => (⟨PUnit.unit, 0⟩ : TangentBundle 𝓘(ℝ, E0) X0), contMDiffOn_const, ?_⟩
    intro c hc x v
    exact Subsingleton.elim _ _
  zero_near_special := ⟨Set.univ, isOpen_univ, subset_univ _, fun _ _ _ _ _ => rfl⟩

theorem smallPointAtlas_implies_small_FloerObstruction
    {Bm Cm : ℕ → Type} [∀ r, TopologicalSpace (Bm r)] [∀ r, TopologicalSpace (Cm r)]
    {EBm : ℕ → Type} [∀ r, NormedAddCommGroup (EBm r)] [∀ r, NormedSpace ℝ (EBm r)]
    {HBm : ℕ → Type} [∀ r, TopologicalSpace (HBm r)]
    {ECm : ℕ → Type} [∀ r, NormedAddCommGroup (ECm r)] [∀ r, NormedSpace ℝ (ECm r)]
    {HCm : ℕ → Type} [∀ r, TopologicalSpace (HCm r)]
    {IBm : ∀ r, ModelWithCorners ℝ (EBm r) (HBm r)}
    {ICm : ∀ r, ModelWithCorners ℝ (ECm r) (HCm r)}
    [∀ r, ChartedSpace (HBm r) (Bm r)] [∀ r, ChartedSpace (HCm r) (Cm r)]
    (U : ∀ r, 1 ≤ r → AN.FloerUniversalCurve r (Bm r) (Cm r) (IBm r) (ICm r))
    (hCap : HamiltonianFloerSplit.CappedGeometryAll)
    (hPt : HF06SmallPointAtlasStatement (M := M0) U pointSimpBase J0 H0) :
    Small.{0} (AN.FloerObstruction 1) := by
  obtain ⟨δ, hδ, hε⟩ := hPt pointSimpBase_unique F0 isMorseSmale_F0 isMorse_H0
  have hmem : δ / 2 ∈ Set.Ioo (0 : ℝ) δ := ⟨half_pos hδ, half_lt_self hδ⟩
  obtain ⟨Ham, flow, hAuto, hD⟩ := hε (δ / 2) hmem
  have hCap0 := hCap E0 X0 M0
  obtain ⟨c, hc, _⟩ := (hCap0.2.2.2.1 unitDiskChain PUnit.unit).1
  obtain ⟨area, harea, _⟩ := (hCap0.2.2.2.1 unitDiskChain PUnit.unit).2.1
  have hT : TriangleStatement X0 := hCap0.2.2.2.2.2.1
  obtain ⟨T⟩ := hT.1
  obtain ⟨capIso, e, he1, _, he3, he4, _, hSpec⟩ :=
    hD unitDiskChain PUnit.unit c area hc harea T hT
  obtain ⟨P, G, B, R, orbit, _, _, _, _, hTriples, _⟩ :=
    hSpec pointSimpBase_unique hAuto hc harea he4 he1 he3
  have hcrit : PUnit.unit ∈ MC.criticalLocus E0 (smallMorse H0 (δ / 2)) := by
    change fderiv ℝ _ _ = 0
    ext v; exact (Subsingleton.elim v 0).symm ▸ map_zero _
  let p0 : P.gen PUnit.unit :=
    (orbit PUnit.unit).symm (e.symm (⟨PUnit.unit, hcrit, Joined.refl PUnit.unit⟩, 0))
  let t : FA.FlowTriple P := ⟨1, PUnit.unit, p0, p0, Or.inl zero_lt_one⟩
  have ht := hTriples t
  have hCapEq :
      ((R.vertexLabels t).label 0 (R.minus t)).2 =
      ((R.vertexLabels t).label (Fin.last 1) (R.plus t)).2 := by
    apply capIso.injective
    exact ht.2.2.2.1.trans ht.2.2.2.2.2.1.symm
  have hCritDesc : PUnit.unit ∈ MC.criticalLocus E0 (morseDescentPotential (smallMorse H0 (δ / 2))) := by
    change fderiv ℝ _ _ = 0
    ext v; exact (Subsingleton.elim v 0).symm ▸ map_zero _
  let pM : X0 × capChangeGroup X0 :=
    (((R.vertexLabels t).label 0 (R.minus t)).1.val, ((R.vertexLabels t).label 0 (R.minus t)).2)
  let qM : X0 × capChangeGroup X0 :=
    (((R.vertexLabels t).label (Fin.last 1) (R.plus t)).1.val,
     ((R.vertexLabels t).label (Fin.last 1) (R.plus t)).2)
  let mTraj : MC.MorseTrajectory J0 (morseDescentPotential (smallMorse H0 (δ / 2))) 1 (capChangeGroup X0) :=
    { k := 1
      positive := zero_lt_one
      line := oneMorsePath
      u := fun _ _ => PUnit.unit
      crit := fun _ => PUnit.unit
      critLocus := fun _ => hCritDesc
      flow := fun _ _ => ⟨mdifferentiableAt_const, Subsingleton.elim _ _⟩
      ends := fun _ => ⟨tendsto_const_nhds, tendsto_const_nhds⟩
      labelFrom := pM.2
      labelTo := qM.2
      label_agree := hCapEq }
  have hmStable : MC.Stable mTraj := by
    have hsub : mTraj.automorphisms ⊆ {0} := by
      intro a ha
      ext i
      have hi : i = 0 := Subsingleton.elim i 0
      subst hi
      have h0 := (ha 0 0).1
      have hw : flowWave 0 = flowWave (0 + a 0) :=
        congrFun (congrArg Subtype.val h0) 0
      have hinj : (0 : ℝ) = 0 + a 0 :=
        ImplicitAtlas.Impl.Full.HF.SpecRegression.waveLaws_holds.2.2.2.2.injective hw
      simpa using hinj.symm
    exact (Set.finite_singleton 0).subset hsub
  have hmSrc : mTraj.source = pM := Prod.ext (Subsingleton.elim _ _) rfl
  have hmTgt : mTraj.target = qM := Prod.ext (Subsingleton.elim _ _) rfl
  let xM : MC.MorseSpace J0 (morseDescentPotential (smallMorse H0 (δ / 2))) 1 (capChangeGroup X0) pM qM :=
    Quotient.mk _ ⟨mTraj, hmStable, hmSrc, hmTgt⟩
  letI : TopologicalSpace (FloerModuli (R.simplex t) (R.minus t) (R.plus t)) :=
    gromovTopology (R.package t ∅).data.md.old.graph
  obtain ⟨eM, _⟩ := R.morse_homeo t (R.autonomous t) (R.rotation_actual t)
  let yBase : ↥(G.X.obj t) := (R.base t).symm (eM.symm xM).val
  have hSupp : G.X.Supp t := by
    apply FA.FModule.Supp.nonzero
    intro hInit
    obtain ⟨hInit⟩ := hInit
    let fFalse : G.X.obj t ⟶ TopCat.of Bool := ContinuousMap.const _ false
    let fTrue : G.X.obj t ⟶ TopCat.of Bool := ContinuousMap.const _ true
    have heq : fFalse = fTrue := hInit.hom_ext fFalse fTrue
    have hval : fFalse yBase = fTrue yBase := congrArg (fun f => f yBase) heq
    exact Bool.false_ne_true hval
  let s : G.X.Strata t := FA.FModule.Strata.top G.X t hSupp
  let st : AN.FloerStratum t.n (R.simplex t).Orbit := R.stratum t s
  let b0 : Fin st.blocks := ⟨0, st.blocks_pos⟩
  let mkIdx : AN.FloerObstruction 1 → FloerThickeningIndex U (R.simplex t) (R.minus t) (R.plus t) :=
    fun V =>
      { stratum := st
        block := b0
        datum :=
          { core := emptyThickeningCore (st.blockDim b0)
            obstruction := V
            lam := zeroPerturbation (U 1 le_rfl) V }
        starts := point_orbit_heq (by rw [st.cut_first, st.vertex_first]) _ _
        ends := point_orbit_heq (by rw [st.cut_last, st.vertex_last]) _ _ }
  have hAdm : ∀ V : AN.FloerObstruction 1, RevisedAdmissibleFor {mkIdx V} st := by
    intro V α k p γ hfit
    have hα : α.val = mkIdx V := Finset.mem_singleton.mp α.property
    rw [hα]
    exact hfit
  have hInj : Function.Injective mkIdx := by
    intro V₁ V₂ h
    cases h
    rfl
  have hMem : ∀ V : AN.FloerObstruction 1, ∃ i : FA.cornerIndex G.toFlowCategoryDiagram B.index t s,
      R.label t s i = mkIdx V := fun V => R.label_complete t s (mkIdx V) (hAdm V)
  let g : AN.FloerObstruction 1 → FA.cornerIndex G.toFlowCategoryDiagram B.index t s :=
    fun V => Classical.choose (hMem V)
  have hg_inj : Function.Injective g := by
    intro V₁ V₂ h
    apply hInj
    have h1 : R.label t s (g V₁) = mkIdx V₁ := Classical.choose_spec (hMem V₁)
    have h2 : R.label t s (g V₂) = mkIdx V₂ := Classical.choose_spec (hMem V₂)
    rw [← h1, ← h2, h]
  exact small_of_injective hg_inj

end SmallMorseAtlasRefute

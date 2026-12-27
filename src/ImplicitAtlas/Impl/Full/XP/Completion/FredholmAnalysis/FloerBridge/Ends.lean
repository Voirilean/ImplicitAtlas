import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerBridge.Glue
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Coordinate.Basic

/-!
# The two ends: weighted tails and end Sobolev classes

Pardon, arXiv:1309.2370v6, (B.4.3)–(B.4.6) and C.4: the weighted tail classes relative to the
orbit tubes and the weighted end classes of EL04 describe the same functions.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerBridge

open MeasureTheory Set Filter ImplicitAtlas.Full.EL ImplicitAtlas.Full.AN
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap
open ImplicitAtlas.Full.EL.Impl.SobolevChartCalculus
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Local.Regularity.Bootstrap
  (word_unique indices_mem)
open scoped ENNReal Topology ContDiff Manifold Matrix

/-! ### Tails as weighted Sobolev classes -/

theorem isFloerTail_iff_sob {n k : ℕ} {δ N : ℝ} {f : PlaneCoord → Fin n → ℝ}
    (hp : Function.Periodic f (planeDir 0)) :
    IsFloerTail k δ N f ↔ ∀ i, WeightedSob δ N k (fun y => f y i) := by
  constructor
  · rintro ⟨G, hG, hfin⟩ i
    have hGL : ∀ ab ∈ chartMultiIndices k,
        chartWeakDerivMulti (endStrip N) ab (fun y => f y i) (G i ab) ∧
          WeightedL2 δ N (G i ab) := by
      intro ab hab
      have h := hG i ab hab
      refine ⟨h.1, h.2.1, h.2.2, lt_of_le_of_lt ?_ hfin⟩
      unfold floerTailJetPow
      refine le_trans ?_ (Finset.single_le_sum (fun j _ => zero_le _) (Finset.mem_univ i))
      exact Finset.single_le_sum (f := fun ab => ∫⁻ y in endPeriod N,
        ENNReal.ofReal ((G i ab y) ^ 2 * Real.exp (2 * δ * y 1))) (fun _ _ => zero_le _) hab
    have h00 : ((0, 0) : ℕ × ℕ) ∈ chartMultiIndices k := indices_mem.mpr (by omega)
    refine sob_congr (tail_sob hGL k 0 0 (by omega)) (fun y => congrFun (hp y) i) ?_
    have h : (fun y => f y i) =ᵐ[volume.restrict (endStrip N)] G i (0, 0) := (hGL _ h00).1
    exact h.symm
  · intro hf
    have ex : ∀ (i : Fin n) (ab : ℕ × ℕ), ∃ g : PlaneCoord → ℝ,
        ab ∈ chartMultiIndices k →
          chartWeakDerivMulti (endStrip N) ab (fun y => f y i) g ∧ WeightedL2 δ N g := by
      intro i ab
      by_cases h : ab ∈ chartMultiIndices k
      · have hab : ab.1 + ab.2 ≤ k := indices_mem.mp h
        obtain ⟨g, hw, hg⟩ := sob_word (hf i)
          (List.replicate ab.1 0 ++ List.replicate ab.2 1) (by simpa using hab)
        refine ⟨g, fun _ => ⟨?_, sob_l2 _ _ hg⟩⟩
        simpa only [chartWeakDerivMulti, chartDirectionWord, List.map_append,
          List.map_replicate] using hw
      · exact ⟨0, fun h' => absurd h' h⟩
    choose G hG using ex
    refine ⟨G, fun i ab hab => ⟨(hG i ab hab).1, (hG i ab hab).2.1, (hG i ab hab).2.2.1⟩, ?_⟩
    unfold floerTailJetPow
    exact ENNReal.sum_lt_top.mpr fun i _ =>
      ENNReal.sum_lt_top.mpr fun ab hab => (hG i ab hab).2.2.2

/-! ### Changing the exponential weight -/

theorem l2_expweight {δ N : ℝ} (τ : ℝ) {h : PlaneCoord → ℝ} (hh : WeightedL2 δ N h) :
    WeightedL2 (δ + τ) N (fun y => Real.exp (-(τ * y 1)) * h y) := by
  have hc : Continuous fun y : PlaneCoord => Real.exp (-(τ * y 1)) :=
    Real.continuous_exp.comp (continuous_const.mul Tube.cont1).neg
  refine ⟨fun y => ?_, hc.aestronglyMeasurable.mul hh.2.1, lt_of_eq_of_lt ?_ hh.2.2⟩
  · have e1 : (y + planeDir 0) 1 = y 1 := by simp [planeDir]
    show Real.exp (-(τ * (y + planeDir 0) 1)) * h (y + planeDir 0) = Real.exp (-(τ * y 1)) * h y
    rw [e1, hh.1 y]
  · refine lintegral_congr fun y => congrArg ENNReal.ofReal ?_
    have e : Real.exp (-(τ * y 1)) ^ 2 * Real.exp (2 * (δ + τ) * y 1) =
        Real.exp (2 * δ * y 1) := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      congr 1
      push_cast
      ring
    rw [mul_pow, mul_right_comm, e, mul_comm]

theorem sob_expweight {δ N : ℝ} (τ : ℝ) : ∀ (n : ℕ) (h : PlaneCoord → ℝ), WeightedSob δ N n h →
    WeightedSob (δ + τ) N n (fun y => Real.exp (-(τ * y 1)) * h y)
  | 0, _, hh => l2_expweight τ hh
  | n + 1, h, hh => ⟨l2_expweight τ hh.1, fun d => by
      obtain ⟨g, hd, hg⟩ := hh.2 d
      set a : PlaneCoord → ℝ := fun y => Real.exp (-(τ * y 1)) with ha
      have has : ContDiff ℝ ∞ a := by
        have h1 : ContDiff ℝ ∞ (fun y : PlaneCoord => y 1) :=
          (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
        exact Real.contDiff_exp.comp (contDiff_const.mul h1).neg
      have hm := weakMultiplier (endStrip N) (isOpen_endStrip N) (planeDir d) a h g
        (fun r => (has.of_le (by exact_mod_cast le_top)).contDiffOn) hd
      have hder : ∀ x, (fderiv ℝ a x) (planeDir d) = -(τ * (planeDir d : PlaneCoord) 1) * a x := by
        intro x
        have hf : HasFDerivAt a (a x • -(τ • (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)))) x :=
          (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt.const_mul τ).neg).exp
        rw [hf.fderiv]
        show a x * -(τ * (planeDir d : PlaneCoord) 1) = -(τ * (planeDir d : PlaneCoord) 1) * a x
        ring
      refine ⟨_, hm, ?_⟩
      have e : (fun x => a x * g x + h x * (fderiv ℝ a x) (planeDir d)) =
          (fun x => a x * g x) + fun x => (-(τ * (planeDir d : PlaneCoord) 1)) * (a x * h x) := by
        funext x
        simp only [Pi.add_apply, hder]
        ring
      rw [e]
      exact sob_add n _ _ (sob_expweight τ n g hg)
        (sob_mul n (fun _ => -(τ * (planeDir d : PlaneCoord) 1)) ⟨contDiff_const, fun _ => rfl⟩ _
          (sob_expweight τ n h (sob_down n h hh)))⟩

/-! ### Multiplication by coefficients with bounded jets -/

structure BdCoeff (N : ℝ) (n : ℕ) (c : PlaneCoord → ℝ) : Prop where
  smooth : ∀ r : ℕ, ContDiffOn ℝ r c (endStrip N)
  periodic : Function.Periodic c (planeDir 0)
  bd : ∀ m ≤ n, ∃ C : ℝ, ∀ y ∈ endStrip N, ‖iteratedFDeriv ℝ m c y‖ ≤ C

theorem BdCoeff.mono {N : ℝ} {n m : ℕ} {c : PlaneCoord → ℝ} (hc : BdCoeff N n c) (h : m ≤ n) :
    BdCoeff N m c :=
  ⟨hc.smooth, hc.periodic, fun l hl => hc.bd l (hl.trans h)⟩

theorem BdCoeff.deriv {N : ℝ} {n : ℕ} {c : PlaneCoord → ℝ} (hc : BdCoeff N (n + 1) c)
    (v : PlaneCoord) : BdCoeff N n (fun y => fderiv ℝ c y v) where
  smooth r := by
    have h := (hc.smooth (r + 1)).fderiv_of_isOpen (isOpen_endStrip N) (m := (r : WithTop ℕ∞))
      (by exact_mod_cast le_rfl)
    exact h.clm_apply contDiffOn_const
  periodic y := by
    have e : (fun x => c (x + planeDir 0)) = c := funext hc.periodic
    show fderiv ℝ c (y + planeDir 0) v = fderiv ℝ c y v
    rw [← fderiv_comp_add_right, e]
  bd m hm := by
    obtain ⟨C, hC⟩ := hc.bd (m + 1) (by omega)
    refine ⟨‖v‖ * C, fun y hy => ?_⟩
    have hs : ContDiffAt ℝ (m : WithTop ℕ∞) (fderiv ℝ c) y :=
      ((hc.smooth (m + 1)).fderiv_of_isOpen (isOpen_endStrip N) (m := (m : WithTop ℕ∞))
        (by exact_mod_cast le_rfl)).contDiffAt ((isOpen_endStrip N).mem_nhds hy)
    refine (norm_iteratedFDeriv_clm_apply_const hs le_rfl).trans ?_
    rw [norm_iteratedFDeriv_fderiv]
    exact mul_le_mul_of_nonneg_left (hC y hy) (norm_nonneg _)

theorem l2_bdd {δ N : ℝ} {c h : PlaneCoord → ℝ} (hc : BdCoeff N 0 c) (hh : WeightedL2 δ N h) :
    WeightedL2 δ N (fun y => c y * h y) := by
  obtain ⟨C, hC⟩ := hc.bd 0 le_rfl
  have hcm : AEStronglyMeasurable c (volume.restrict (endStrip N)) :=
    (hc.smooth 0).continuousOn.aestronglyMeasurable (isOpen_endStrip N).measurableSet
  refine ⟨fun y => ?_, hcm.mul hh.2.1, ?_⟩
  · show c (y + planeDir 0) * h (y + planeDir 0) = c y * h y
    rw [hc.periodic y, hh.1 y]
  · have bound : ∀ᵐ y ∂(volume.restrict (endPeriod N)),
        ENNReal.ofReal ((c y * h y) ^ 2 * Real.exp (2 * δ * y 1)) ≤
          ENNReal.ofReal (C ^ 2) * ENNReal.ofReal ((h y) ^ 2 * Real.exp (2 * δ * y 1)) := by
      have hae : ∀ᵐ y ∂(volume.restrict (endPeriod N)), y ∈ endStrip N :=
        ae_mono (period_le N) (ae_restrict_mem (isOpen_endStrip N).measurableSet)
      filter_upwards [hae] with y hy
      have h1 : |c y| ≤ C := by
        have h := hC y hy
        rwa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h
      rw [← ENNReal.ofReal_mul (sq_nonneg C), mul_pow, mul_assoc]
      refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (by positivity))
      exact sq_le_sq' (neg_le_of_abs_le h1) (le_of_abs_le h1)
    refine lt_of_le_of_lt (lintegral_mono_ae bound) ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hh.2.2.ne).lt_top

theorem sob_bdd {δ N : ℝ} : ∀ (n : ℕ) (c h : PlaneCoord → ℝ), BdCoeff N n c →
    WeightedSob δ N n h → WeightedSob δ N n (fun y => c y * h y)
  | 0, _, _, hc, hh => l2_bdd hc hh
  | n + 1, c, h, hc, hh => ⟨l2_bdd (hc.mono (Nat.zero_le _)) hh.1, fun d => by
      obtain ⟨g, hd, hg⟩ := hh.2 d
      have hm := weakMultiplier (endStrip N) (isOpen_endStrip N) (planeDir d) c h g hc.smooth hd
      refine ⟨_, hm, ?_⟩
      have e : (fun x => c x * g x + h x * (fderiv ℝ c x) (planeDir d)) =
          (fun x => c x * g x) + fun x => (fderiv ℝ c x) (planeDir d) * h x := by
        funext x
        simp only [Pi.add_apply]
        ring
      rw [e]
      exact sob_add n _ _ (sob_bdd n c g (hc.mono (Nat.le_succ n)) hg)
        (sob_bdd n _ h (hc.deriv (planeDir d)) (sob_down n h hh))⟩

/-! ### The reflection of the cylinder and the frames of the ends -/

def reflIso (b : Bool) : PlaneCoord ≃ₗᵢ[ℝ] PlaneCoord :=
  if b then LinearIsometryEquiv.refl ℝ PlaneCoord else Tube.refl1

theorem reflIso_apply (b : Bool) (y : PlaneCoord) : reflIso b y = reflectAt b y := by
  cases b with
  | true => rfl
  | false =>
    ext i
    fin_cases i
    · show Tube.refl1 y 0 = reflectAt false y 0
      rw [reflectAt_apply_zero]
      rfl
    · show Tube.refl1 y 1 = reflectAt false y 1
      rw [reflectAt_apply_one]
      rfl

theorem reflect_shift (b : Bool) (n : ℤ) (y : PlaneCoord) :
    reflectAt b (shift n y) = shift n (reflectAt b y) := by
  ext i
  fin_cases i
  · show reflectAt b (shift n y) 0 = shift n (reflectAt b y) 0
    rw [reflectAt_apply_zero, shift_apply_zero, shift_apply_zero, reflectAt_apply_zero]
  · show reflectAt b (shift n y) 1 = shift n (reflectAt b y) 1
    rw [reflectAt_apply_one, shift_apply_one, shift_apply_one, reflectAt_apply_one]

theorem reflect_period (b : Bool) (y : PlaneCoord) :
    reflectAt b (y + planeDir 0) = reflectAt b y + planeDir 0 := by
  rw [← shift_one_eq, reflect_shift, shift_one_eq]

variable {X : FloerCylinderInput} {ι : Type} [Fintype ι] [DecidableEq ι]
  {D : CylindricalEllipticData ι} (dict : FloerEL04Dictionary X D)

theorem distance_add (b : Bool) (y : PlaneCoord) :
    (reg dict b).distance (y + planeDir 0) = (reg dict b).distance y := by
  rw [← shift_one_eq, distance_shift]

theorem mem_strip_iff_distance (b : Bool) (y : PlaneCoord) :
    y ∈ (reg dict b).strip ↔ 0 < (reg dict b).distance y := by
  rw [mem_strip, distance_eq, sub_pos]

theorem contDiff_reflect_one (b : Bool) : ContDiff ℝ ∞ (fun y : PlaneCoord => reflectAt b y 1) := by
  have h : (fun y : PlaneCoord => reflectAt b y 1) =
      fun y => (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) (reflIso b y) := by
    funext y
    rw [reflIso_apply]
    rfl
  rw [h]
  exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp
    (reflIso b).toContinuousLinearEquiv.contDiff

theorem contDiff_weight (b : Bool) (δ : ℝ) :
    ContDiff ℝ ∞ (fun y => Real.exp (δ * (reg dict b).distance y)) := by
  have e : (fun y => Real.exp (δ * (reg dict b).distance y)) =
      fun y => Real.exp (δ * (reflectAt b y 1 - sig dict b)) := by
    funext y
    rw [distance_eq]
  rw [e]
  exact Real.contDiff_exp.comp (contDiff_const.mul ((contDiff_reflect_one b).sub contDiff_const))

/-- Reflected frame coefficients have bounded jets far out. -/
theorem bdCoeff_reflect {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {k : ℕ} {N : ℝ}
    (b : Bool) (T : PlaneCoord → V) (hp : ∀ y, T (y + planeDir 0) = T y)
    (hs : ∀ m : ℕ, ContDiffOn ℝ m T (reg dict b).strip)
    (hb : HasUniformJetBound k (reg dict b).strip T) (hN : sig dict b ≤ N) (L : V →L[ℝ] ℝ) :
    BdCoeff N k (fun w => L (T (reflectAt b w))) := by
  have maps : MapsTo (reflIso b) (endStrip N) (reg dict b).strip := by
    intro w hw
    rw [reflIso_apply, mem_strip, reflect_reflect]
    exact lt_of_le_of_lt hN hw
  have e : (fun w => L (T (reflectAt b w))) = L ∘ (T ∘ reflIso b) := by
    funext w
    simp only [Function.comp_apply, reflIso_apply]
  refine ⟨fun r => ?_, fun w => ?_, fun m hm => ?_⟩
  · rw [e]
    exact L.contDiff.comp_contDiffOn
      ((hs r).comp (reflIso b).toContinuousLinearEquiv.contDiff.contDiffOn maps)
  · show L (T (reflectAt b (w + planeDir 0))) = L (T (reflectAt b w))
    rw [reflect_period, hp]
  · obtain ⟨C, hC⟩ := hb
    refine ⟨‖L‖ * C, fun w hw => ?_⟩
    have hf : ContDiffAt ℝ (m : WithTop ℕ∞) (T ∘ reflIso b) w :=
      ((hs m).contDiffAt ((isOpen_reg_strip dict b).mem_nhds (maps hw))).comp w
        (reflIso b).toContinuousLinearEquiv.contDiff.contDiffAt
    rw [e, L.iteratedFDeriv_comp_left hf le_rfl]
    refine (L.norm_compContinuousMultilinearMap_le _).trans
      (mul_le_mul_of_nonneg_left ?_ (norm_nonneg L))
    rw [(reflIso b).norm_iteratedFDeriv_comp_right]
    exact hC _ (maps hw) m hm

theorem clm_apply_eq_sum {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β]
    (T : (α → ℝ) →L[ℝ] (β → ℝ)) (v : α → ℝ) (i : β) : T v i = ∑ j, T (Pi.single j 1) i * v j := by
  conv_lhs => rw [← Finset.univ_sum_single v]
  rw [map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  have e : (Pi.single j (v j) : α → ℝ) = v j • (Pi.single j (1 : ℝ) : α → ℝ) := by
    funext l
    by_cases h : l = j
    · subst h
      simp
    · simp [h]
  rw [e, _root_.map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]

theorem tubeExpr_periodic (b : Bool) (A : FloerTube (floerOrbitAt X.p X.q b)) {ξ : FloerAlong X}
    (hξ : Function.Periodic ξ (planeDir 0)) :
    Function.Periodic (X.tubeExpr b A ξ) (planeDir 0) := by
  intro w
  have h1 : (w + planeDir 0) 0 = w 0 + 1 := by simp [planeDir]
  have h2 : ((w 0 + 1 : ℝ) : FloerTime) = (w 0 : FloerTime) := AddCircle.coe_add_period 1 (w 0)
  have h3 : X.map.outward b (w + planeDir 0) = X.map.outward b w :=
    Tube.outward_periodic X.map b w
  unfold FloerCylinderInput.tubeExpr
  rw [reflect_period, hξ]
  generalize ξ (reflectAt b w) = v
  rw [h1, h2, h3]

theorem tubeExpr_frame {k : ℕ} {N : ℝ} (b : Bool)
    (R : FloerRelativeFrame X (dict.tube b) ι k (reg dict b).strip) (hN : sig dict b ≤ N)
    (ξ : FloerAlong X) {w : PlaneCoord} (hw : w ∈ endStrip N) :
    X.tubeExpr b (dict.tube b) ξ w =
      R.toTube (reflectAt b w) ((R.frame (reflectAt b w)).symm (ξ (reflectAt b w))) := by
  have hy : reflectAt b w ∈ (reg dict b).strip := by
    rw [mem_strip, reflect_reflect]
    exact lt_of_le_of_lt hN hw
  have h := R.frame_rel _ hy ((R.frame (reflectAt b w)).symm (ξ (reflectAt b w)))
  rw [ContinuousLinearEquiv.apply_symm_apply, reflectAt_apply_zero, liftMap_reflect] at h
  exact h

/-- Weighted end classes give weighted tails. -/
theorem tail_of_frame {k : ℕ} {δ N : ℝ} (b : Bool)
    (R : FloerRelativeFrame X (dict.tube b) ι k (reg dict b).strip) (hN : sig dict b ≤ N)
    (ξ : FloerAlong X) (hξp : Function.Periodic ξ (planeDir 0)) (ρ : PlaneCoord → ι → ℝ)
    (hρ : ∀ i, WeightedSob 0 N k (fun w => ρ (reflectAt b w) i))
    (hξ : ∀ y ∈ (reg dict b).strip,
      ξ y = R.frame y (Real.exp (-(δ * (reg dict b).distance y)) • ρ y)) :
    IsFloerTail k δ N (X.tubeExpr b (dict.tube b) ξ) := by
  have hqp := tubeExpr_periodic b (dict.tube b) hξp
  rw [isFloerTail_iff_sob hqp]
  intro i
  have hc : ∀ j, BdCoeff N k (fun w => R.toTube (reflectAt b w) (Pi.single j 1) i) := fun j =>
    bdCoeff_reflect dict b R.toTube R.periodic_toTube R.smooth_toTube R.bound_toTube hN
      ((ContinuousLinearMap.proj i).comp (ContinuousLinearMap.apply ℝ (Fin (dict.tube b).n → ℝ)
        (Pi.single j (1 : ℝ) : ι → ℝ)))
  have hw : ∀ j, WeightedSob δ N k (fun w => Real.exp (-(δ * w 1)) * ρ (reflectAt b w) j) := by
    intro j
    have h := sob_expweight δ k _ (hρ j)
    rwa [zero_add] at h
  have hsum := sob_sum (δ := δ) (N := N) Finset.univ k
    (fun j w => R.toTube (reflectAt b w) (Pi.single j 1) i *
      (Real.exp (-(δ * w 1)) * ρ (reflectAt b w) j))
    (fun j _ => sob_bdd k _ _ (hc j) (hw j))
  have h := sob_mul k (fun _ => Real.exp (δ * sig dict b)) ⟨contDiff_const, fun _ => rfl⟩ _ hsum
  refine sob_congr h (fun w => congrFun (hqp w) i) ?_
  filter_upwards [ae_restrict_mem (isOpen_endStrip N).measurableSet] with w hw'
  have hy : reflectAt b w ∈ (reg dict b).strip := by
    rw [mem_strip, reflect_reflect]
    exact lt_of_le_of_lt hN hw'
  show Real.exp (δ * sig dict b) * ∑ j, R.toTube (reflectAt b w) (Pi.single j 1) i *
      (Real.exp (-(δ * w 1)) * ρ (reflectAt b w) j) = X.tubeExpr b (dict.tube b) ξ w i
  rw [tubeExpr_frame dict b R hN ξ hw', hξ _ hy, ContinuousLinearEquiv.symm_apply_apply,
    clm_apply_eq_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Pi.smul_apply, smul_eq_mul, distance_eq, reflect_reflect]
  have e : Real.exp (-(δ * (w 1 - sig dict b))) =
      Real.exp (δ * sig dict b) * Real.exp (-(δ * w 1)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [e]
  ring

/-- Weighted tails give the far part of the weighted end class. -/
theorem far_of_tail {k : ℕ} {δ N : ℝ} (b : Bool)
    (R : FloerRelativeFrame X (dict.tube b) ι k (reg dict b).strip) (hN : sig dict b ≤ N)
    (ξ : FloerAlong X) (hξp : Function.Periodic ξ (planeDir 0))
    (htail : IsFloerTail k δ N (X.tubeExpr b (dict.tube b) ξ)) (j : ι) :
    WeightedSob 0 N k (fun w => Real.exp (δ * (reg dict b).distance (reflectAt b w)) *
      (R.frame (reflectAt b w)).symm (ξ (reflectAt b w)) j) := by
  have hqp := tubeExpr_periodic b (dict.tube b) hξp
  have hq := (isFloerTail_iff_sob hqp).1 htail
  have hw : ∀ i, WeightedSob 0 N k
      (fun w => Real.exp (δ * w 1) * X.tubeExpr b (dict.tube b) ξ w i) := by
    intro i
    have h := sob_expweight (-δ) k _ (hq i)
    rw [add_neg_cancel] at h
    simpa only [neg_mul, neg_neg] using h
  have hc : ∀ i, BdCoeff N k (fun w => R.ofTube (reflectAt b w) (Pi.single i 1) j) := fun i =>
    bdCoeff_reflect dict b R.ofTube R.periodic_ofTube R.smooth_ofTube R.bound_ofTube hN
      ((ContinuousLinearMap.proj j).comp (ContinuousLinearMap.apply ℝ (ι → ℝ)
        (Pi.single i (1 : ℝ) : Fin (dict.tube b).n → ℝ)))
  have hsum := sob_sum (δ := 0) (N := N) Finset.univ k
    (fun i w => R.ofTube (reflectAt b w) (Pi.single i 1) j *
      (Real.exp (δ * w 1) * X.tubeExpr b (dict.tube b) ξ w i))
    (fun i _ => sob_bdd k _ _ (hc i) (hw i))
  have h := sob_mul k (fun _ => Real.exp (-(δ * sig dict b))) ⟨contDiff_const, fun _ => rfl⟩ _ hsum
  refine sob_congr h (fun w => ?_) ?_
  · show Real.exp (δ * (reg dict b).distance (reflectAt b (w + planeDir 0))) *
        (R.frame (reflectAt b (w + planeDir 0))).symm (ξ (reflectAt b (w + planeDir 0))) j =
      Real.exp (δ * (reg dict b).distance (reflectAt b w)) *
        (R.frame (reflectAt b w)).symm (ξ (reflectAt b w)) j
    rw [reflect_period, distance_add, R.periodic_frame, hξp]
  filter_upwards [ae_restrict_mem (isOpen_endStrip N).measurableSet] with w hw'
  have hy : reflectAt b w ∈ (reg dict b).strip := by
    rw [mem_strip, reflect_reflect]
    exact lt_of_le_of_lt hN hw'
  have hq' := tubeExpr_frame dict b R hN ξ hw'
  set y := reflectAt b w with hyd
  have hinv : (R.frame y).symm (ξ y) = R.ofTube y (X.tubeExpr b (dict.tube b) ξ w) := by
    rw [hq', R.left_inv y hy]
  have hd : (reg dict b).distance y = w 1 - sig dict b := by
    rw [distance_eq, hyd, reflect_reflect]
  show Real.exp (-(δ * sig dict b)) * ∑ i, R.ofTube y (Pi.single i 1) j *
      (Real.exp (δ * w 1) * X.tubeExpr b (dict.tube b) ξ w i) =
    Real.exp (δ * (reg dict b).distance y) * (R.frame y).symm (ξ y) j
  rw [hinv, hd, clm_apply_eq_sum (R.ofTube y), Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have e : Real.exp (δ * (w 1 - sig dict b)) =
      Real.exp (-(δ * sig dict b)) * Real.exp (δ * w 1) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [e]
  ring

/-! ### End Sobolev classes from their local and far parts -/

theorem nn_sq (r : ℝ) : (‖r‖₊ : ℝ≥0∞) ^ (2 : ℝ) = ENNReal.ofReal (r ^ 2) := by
  rw [← Tube.coe_sq]
  norm_num

theorem period_eq (b : Bool) : (reg dict b).period =
    {y | 0 ≤ y 0 ∧ y 0 < 1 ∧ 0 ≤ (reg dict b).distance y} := by
  cases b with
  | false =>
    rw [reg_false]
    ext y
    simp only [CylinderRegion.period, CylinderRegion.distance, mem_setOf_eq, sub_nonneg]
  | true =>
    rw [reg_true]
    ext y
    simp only [CylinderRegion.period, CylinderRegion.distance, mem_setOf_eq, sub_nonneg]

theorem ae_ne_start (b : Bool) : ∀ᵐ y : PlaneCoord, reflectAt b y 1 ≠ sig dict b := by
  have h : ∀ c : ℝ, ∀ᵐ y : PlaneCoord, y 1 ≠ c := fun c => by
    rw [ae_iff]
    simpa using level_null c
  cases b with
  | false =>
    filter_upwards [h (-sig dict false)] with y hy
    intro e
    rw [reflectAt_apply_one] at e
    simp only [Bool.false_eq_true, if_false] at e
    exact hy (by linarith)
  | true => exact h _

theorem period_le_strip (b : Bool) :
    volume.restrict (reg dict b).period ≤ volume.restrict (reg dict b).strip := by
  refine Measure.restrict_mono_ae ?_
  filter_upwards [ae_ne_start dict b] with y hy
  intro hm
  change y ∈ (reg dict b).period at hm
  rw [period_eq] at hm
  have h := hm.2.2
  rw [distance_eq] at h
  show y ∈ (reg dict b).strip
  rw [mem_strip]
  exact lt_of_le_of_ne (by linarith) (Ne.symm hy)

theorem word_reflect (b : Bool) {U : Set PlaneCoord} (hU : IsOpen U) (ab : ℕ × ℕ)
    (f g : PlaneCoord → ℝ) (h : chartWeakDerivWord U (chartDirectionWord ab) f g) :
    ∃ τ : ℝ, τ ^ 2 = 1 ∧ chartWeakDerivWord (reflIso b ⁻¹' U) (chartDirectionWord ab)
      (fun y => f (reflIso b y)) (fun y => τ * g (reflIso b y)) := by
  have hdir : ∀ v ∈ chartDirectionWord ab, ∃ σ : ℝ, σ ^ 2 = 1 ∧ reflIso b v = σ • v := by
    cases b with
    | true => exact fun v _ => ⟨1, one_pow 2, by rw [one_smul]; rfl⟩
    | false => exact Tube.refl1_dir ab
  obtain ⟨τ, hτ, hw⟩ := Tube.word_sign (T := reflIso b) _ hdir _ h
  have hp := Tube.word_affine hU (reflIso b) 0 (chartDirectionWord ab) f _ hw
  simp only [add_zero] at hp
  exact ⟨τ, hτ, hp⟩

/-- A function with local `W^{m,2}` representatives up to the start of the end and with a
weighted tail far out belongs to the end Sobolev class. -/
theorem isEndSobolev_of_parts (b : Bool) {m : ℕ} {N : ℝ} (hN : sig dict b ≤ N)
    (f : PlaneCoord → ℝ) (hp : Function.Periodic f (planeDir 0))
    (hnear : ∀ z, 0 ≤ (reg dict b).distance z → ∃ V : Set PlaneCoord, IsOpen V ∧ z ∈ V ∧
      ∃ g, IsChartSobolev V m 2 g ∧ f =ᵐ[volume.restrict (V ∩ (reg dict b).strip)] g)
    (hfar : WeightedSob 0 N m (fun w => f (reflectAt b w))) :
    IsEndSobolev (reg dict b) m f := by
  refine ⟨Eventually.of_forall hp, ?_⟩
  set S := (reg dict b).strip with hS
  have hSo : IsOpen S := isOpen_reg_strip dict b
  have ex : ∀ ab : ℕ × ℕ, ∃ G : PlaneCoord → ℝ, ab ∈ chartMultiIndices m →
      chartWeakDerivMulti S ab f G ∧
        ∫⁻ y in (reg dict b).period, (‖G y‖₊ : ℝ≥0∞) ^ (2 : ℝ) < ⊤ := by
    intro ab
    by_cases hab : ab ∈ chartMultiIndices m
    swap
    · exact ⟨0, fun h => absurd h hab⟩
    have hab' : ab.1 + ab.2 ≤ m := indices_mem.mp hab
    set w := chartDirectionWord ab with hw
    have hlocal : ∀ z ∈ S, ∃ V, IsOpen V ∧ z ∈ V ∧ V ⊆ S ∧ ∃ g, chartWeakDerivWord V w f g := by
      intro z hz
      have hz' : 0 ≤ (reg dict b).distance z := ((mem_strip_iff_distance dict b z).1 hz).le
      obtain ⟨V, hV, hzV, g, hg, hfg⟩ := hnear z hz'
      obtain ⟨H, hH⟩ := hg
      have h1 := Tube.word_restrict (hV.inter hSo) hV inter_subset_left _ _ _ (hH ab hab).1
      exact ⟨V ∩ S, hV.inter hSo, ⟨hzV, hz⟩, inter_subset_right, H ab,
        Tube.word_congr_left hfg.symm _ _ h1⟩
    obtain ⟨G, hG⟩ := Tube.word_of_local hSo f w hlocal
    refine ⟨G, fun _ => ⟨hG, ?_⟩⟩
    simp only [nn_sq]
    set F : PlaneCoord → ℝ≥0∞ := fun y => ENNReal.ofReal (G y ^ 2) with hF
    set R : ℝ := N - sig dict b + 1 with hR
    set K : Set PlaneCoord := {y | 0 ≤ y 0 ∧ y 0 ≤ 1 ∧ 0 ≤ (reg dict b).distance y ∧
      (reg dict b).distance y ≤ R} with hK
    have hnearK : ∫⁻ y in K ∩ S, F y < ⊤ := by
      have hKc : IsCompact K := by
        have himg : IsCompact ((fun p : ℝ × ℝ => reflectAt b (Tube.pt p.1 p.2)) ''
            (Icc 0 1 ×ˢ Icc (sig dict b) (sig dict b + R))) := by
          refine (isCompact_Icc.prod isCompact_Icc).image ?_
          have h1 : Continuous fun p : ℝ × ℝ => Tube.pt p.1 p.2 := by
            unfold Tube.pt
            exact (continuous_fst.smul continuous_const).add
              (continuous_snd.smul continuous_const)
          have h2 : (fun p : ℝ × ℝ => reflectAt b (Tube.pt p.1 p.2)) =
              fun p => reflIso b (Tube.pt p.1 p.2) := by
            funext p
            rw [reflIso_apply]
          rw [h2]
          exact (reflIso b).continuous.comp h1
        have hdc : Continuous fun y => (reg dict b).distance y := (reg dict b).continuous_distance
        have hclosed : IsClosed K :=
          (isClosed_le continuous_const Tube.cont0).inter
            ((isClosed_le Tube.cont0 continuous_const).inter
              ((isClosed_le continuous_const hdc).inter (isClosed_le hdc continuous_const)))
        refine himg.of_isClosed_subset hclosed fun y hy => ?_
        obtain ⟨h0, h1, h2, h3⟩ := hy
        rw [distance_eq] at h2 h3
        refine ⟨(y 0, reflectAt b y 1), ⟨⟨h0, h1⟩, ⟨by linarith, by linarith⟩⟩, ?_⟩
        have e : Tube.pt (y 0) (reflectAt b y 1) = reflectAt b y := by
          ext i
          fin_cases i
          · show Tube.pt (y 0) (reflectAt b y 1) 0 = reflectAt b y 0
            rw [Tube.pt_zero, reflectAt_apply_zero]
          · exact Tube.pt_one _ _
        show reflectAt b (Tube.pt (y 0) (reflectAt b y 1)) = y
        rw [e, reflect_reflect]
      refine hKc.induction_on (p := fun t => ∫⁻ y in t ∩ S, F y < ⊤) (by simp)
        (fun s t hst ht => lt_of_le_of_lt (lintegral_mono_set (inter_subset_inter_left _ hst)) ht)
        (fun s t hs ht => ?_) (fun z hz => ?_)
      · show ∫⁻ y in (s ∪ t) ∩ S, F y < ⊤
        rw [union_inter_distrib_right]
        exact lt_of_le_of_lt (lintegral_union_le _ _ _) (ENNReal.add_lt_top.2 ⟨hs, ht⟩)
      · obtain ⟨V, hV, hzV, g, hg, hfg⟩ := hnear z hz.2.2.1
        obtain ⟨H, hH⟩ := hg
        refine ⟨V, mem_nhdsWithin_of_mem_nhds (hV.mem_nhds hzV), ?_⟩
        have h1 := Tube.word_restrict (hV.inter hSo) hV inter_subset_left _ _ _ (hH ab hab).1
        have h2 := Tube.word_congr_left hfg.symm _ _ h1
        have h3 := Tube.word_restrict (hV.inter hSo) hSo inter_subset_right _ _ _ hG
        have h4 := word_unique (hV.inter hSo) _ _ _ _ h3 h2
        have h5 : ∫⁻ y in V ∩ S, F y = ∫⁻ y in V ∩ S, ENNReal.ofReal (H ab y ^ 2) := by
          refine lintegral_congr_ae ?_
          filter_upwards [h4] with y hy
          show ENNReal.ofReal (G y ^ 2) = ENNReal.ofReal (H ab y ^ 2)
          rw [hy]
        show ∫⁻ y in V ∩ S, F y < ⊤
        rw [h5]
        exact lt_of_le_of_lt (lintegral_mono_set inter_subset_left)
          (Tube.sq_finite (hH ab hab).2)
    have hfarP : ∫⁻ y in (reg dict b).period ∩ {y | N < reflectAt b y 1}, F y < ⊤ := by
      obtain ⟨H, hH, hHs⟩ := sob_word hfar
        (List.replicate ab.1 0 ++ List.replicate ab.2 1) (by simpa using hab')
      have hH' : chartWeakDerivWord (endStrip N) (chartDirectionWord ab)
          (fun w => f (reflectAt b w)) H := by
        simpa only [chartDirectionWord, List.map_append, List.map_replicate] using hH
      have hH2 := sob_l2 _ _ hHs
      obtain ⟨τ, hτ, hr⟩ := word_reflect b (isOpen_endStrip N) ab _ _ hH'
      have hrr : (fun y => f (reflectAt b (reflIso b y))) = f := by
        funext y
        rw [reflIso_apply, reflect_reflect]
      rw [hrr] at hr
      have hfs : reflIso b ⁻¹' endStrip N = {y | N < reflectAt b y 1} := by
        ext y
        show N < reflIso b y 1 ↔ N < reflectAt b y 1
        rw [reflIso_apply]
      rw [hfs] at hr
      set Fs : Set PlaneCoord := {y | N < reflectAt b y 1} with hFs
      have hFso : IsOpen Fs := isOpen_lt continuous_const (contDiff_reflect_one b).continuous
      have hFsS : Fs ⊆ S := fun y hy => by
        rw [hS, mem_strip]
        exact lt_of_le_of_lt hN hy
      have h3 := Tube.word_restrict hFso hSo hFsS _ _ _ hG
      have h4 := word_unique hFso _ _ _ _ h3 hr
      have h5 : ∫⁻ y in (reg dict b).period ∩ Fs, F y =
          ∫⁻ y in (reg dict b).period ∩ Fs, ENNReal.ofReal (H (reflIso b y) ^ 2) := by
        refine lintegral_congr_ae ?_
        filter_upwards [ae_restrict_of_ae_restrict_of_subset
          (show (reg dict b).period ∩ Fs ⊆ Fs from inter_subset_right) h4] with y hy
        show ENNReal.ofReal (G y ^ 2) = ENNReal.ofReal (H (reflIso b y) ^ 2)
        rw [hy, mul_pow, hτ, one_mul]
      rw [h5]
      have h6 : (reg dict b).period ∩ Fs ⊆ reflIso b ⁻¹' endPeriod N := by
        rintro y ⟨hy, hy'⟩
        rw [period_eq] at hy
        have e0 : reflIso b y 0 = y 0 := by rw [reflIso_apply, reflectAt_apply_zero]
        have e1 : reflIso b y 1 = reflectAt b y 1 := by rw [reflIso_apply]
        refine ⟨?_, ?_, ?_⟩
        · rw [e0]; exact hy.1
        · rw [e0]; exact hy.2.1
        · rw [e1]; exact hy'.le
      refine lt_of_le_of_lt (lintegral_mono_set h6) ?_
      rw [(reflIso b).measurePreserving.setLIntegral_comp_preimage_emb
        (reflIso b).toHomeomorph.measurableEmbedding (fun w => ENNReal.ofReal (H w ^ 2))]
      have h7 := hH2.2.2
      simpa using h7
    have hsplit : ∫⁻ y in (reg dict b).period, F y ≤
        (∫⁻ y in K ∩ S, F y) + ∫⁻ y in (reg dict b).period ∩ {y | N < reflectAt b y 1}, F y := by
      refine le_trans (lintegral_mono' (Measure.restrict_mono_ae ?_) le_rfl)
        (lintegral_union_le F (K ∩ S) ((reg dict b).period ∩ {y | N < reflectAt b y 1}))
      filter_upwards [ae_ne_start dict b] with y hy
      intro hm
      change y ∈ (reg dict b).period at hm
      have hm' := hm
      rw [period_eq] at hm'
      obtain ⟨h0, h1, h2⟩ := hm'
      show y ∈ K ∩ S ∪ (reg dict b).period ∩ {y | N < reflectAt b y 1}
      by_cases hd : (reg dict b).distance y ≤ R
      · refine Or.inl ⟨⟨h0, h1.le, h2, hd⟩, ?_⟩
        rw [hS, mem_strip]
        rw [distance_eq] at h2
        exact lt_of_le_of_ne (by linarith) (Ne.symm hy)
      · refine Or.inr ⟨hm, ?_⟩
        rw [distance_eq, hR] at hd
        show N < reflectAt b y 1
        linarith [not_le.1 hd]
    exact lt_of_le_of_lt hsplit (ENNReal.add_lt_top.2 ⟨hnearK, hfarP⟩)
  choose G hG using ex
  exact ⟨G, fun ab hab => hG ab hab⟩

theorem ae_fund_eq (b : Bool) {f : PlaneCoord → ℝ} (h : IsEndPeriodic (reg dict b) f) :
    ∀ᵐ y ∂(volume.restrict (reg dict b).strip), f (fund y) = f y := by
  classical
  set S := (reg dict b).strip with hS
  have hSm : MeasurableSet S := (isOpen_reg_strip dict b).measurableSet
  set g : PlaneCoord → ℝ := fun y => if y ∈ S then f y else 0 with hg
  have hmem : ∀ (n : ℤ) y, shift n y ∈ S ↔ y ∈ S := fun n y => strip_shift dict b n y
  have hper : IsPeriodicAE g := by
    filter_upwards [(ae_restrict_iff' hSm).1 h] with y hy
    have e : y + planeDir 0 ∈ S ↔ y ∈ S := by
      rw [← shift_one_eq]
      exact hmem 1 y
    by_cases hyS : y ∈ S
    · simp only [hg, if_pos (e.2 hyS), if_pos hyS, hy hyS]
    · simp only [hg, if_neg (mt e.1 hyS), if_neg hyS]
  refine (ae_restrict_iff' hSm).2 ?_
  filter_upwards [ae_periodic_shift hper] with y hy hyS
  have h1 := hy (-⌊y 0⌋)
  have h2 : fund y ∈ S := (hmem _ y).2 hyS
  change g (fund y) = g y at h1
  simp only [hg, if_pos h2, if_pos hyS] at h1
  exact h1

/-- The local and far parts of a function of the end Sobolev class. -/
theorem endSobolev_parts (b : Bool) {m : ℕ} {N : ℝ} (hm : 1 ≤ m) (hN : sig dict b ≤ N)
    (f : PlaneCoord → ℝ) (hf : IsEndSobolev (reg dict b) m f) :
    (∀ z ∈ (reg dict b).strip, ∃ V : Set PlaneCoord, IsOpen V ∧ z ∈ V ∧ V ⊆ (reg dict b).strip ∧
      IsChartSobolev V m 2 (fun y => f (fund y))) ∧
    WeightedSob 0 N m (fun w => f (fund (reflectAt b w))) := by
  set S := (reg dict b).strip with hS
  have hSo : IsOpen S := isOpen_reg_strip dict b
  obtain ⟨hper, G, hG⟩ := hf
  set f' : PlaneCoord → ℝ := fun y => f (fund y) with hf'
  have hf'p : Function.Periodic f' (planeDir 0) := fun y => by
    show f (fund (y + planeDir 0)) = f (fund y)
    rw [fund_add_period]
  have hff : f =ᵐ[volume.restrict S] f' := by
    filter_upwards [ae_fund_eq dict b hper] with y hy
    exact hy.symm
  have hshiftS : ∀ (y : PlaneCoord) (n : ℤ), y + n • planeDir 0 ∈ S ↔ y ∈ S := by
    intro y n
    have e : y + n • planeDir 0 = shift n y := by rw [shift, Int.cast_smul_eq_zsmul]
    rw [e]
    exact strip_shift dict b n y
  have ex : ∀ ab : ℕ × ℕ, ∃ G' : PlaneCoord → ℝ, ab ∈ chartMultiIndices m →
      Function.Periodic G' (planeDir 0) ∧ chartWeakDerivWord S (chartDirectionWord ab) f' G' ∧
        ∫⁻ y in (reg dict b).period, ENNReal.ofReal (G' y ^ 2) < ⊤ := by
    intro ab
    by_cases hab : ab ∈ chartMultiIndices m
    swap
    · exact ⟨0, fun h => absurd h hab⟩
    have h1 : chartWeakDerivWord S (chartDirectionWord ab) f' (G ab) :=
      Tube.word_congr_left hff _ _ (hG ab hab).1
    obtain ⟨G', hG'p, hG'⟩ := Tube.word_periodic hSo hshiftS hf'p (chartDirectionWord ab) (G ab) h1
      (fun y => ⌊y 0⌋) (fun y => by
        have e : (y + planeDir 0) 0 = y 0 + 1 := by simp [planeDir]
        show ⌊(y + planeDir 0) 0⌋ = ⌊y 0⌋ + 1
        rw [e, Int.floor_add_one])
    refine ⟨G', fun _ => ⟨hG'p, hG', ?_⟩⟩
    have h2 := word_unique hSo _ _ _ _ hG' h1
    have h3 : ∫⁻ y in (reg dict b).period, ENNReal.ofReal (G' y ^ 2) =
        ∫⁻ y in (reg dict b).period, (‖G ab y‖₊ : ℝ≥0∞) ^ (2 : ℝ) := by
      refine lintegral_congr_ae ?_
      filter_upwards [ae_mono (period_le_strip dict b) h2] with y hy
      rw [hy, nn_sq]
    rw [h3]
    exact (hG ab hab).2
  choose G' hG' using ex
  have hfm : AEStronglyMeasurable f' (volume.restrict S) := by
    have h1 : ((1, 0) : ℕ × ℕ) ∈ chartMultiIndices m := indices_mem.mpr (by omega)
    have h : chartWeakDerivWord S [planeDir 0] f' (G' (1, 0)) := by
      simpa [chartDirectionWord] using (hG' _ h1).2.1
    obtain ⟨u, hu, hd⟩ := h
    have hu' : f' =ᵐ[volume.restrict S] u := hu
    exact hd.1.aestronglyMeasurable.congr hu'.symm
  refine ⟨fun z hz => ?_, ?_⟩
  · obtain ⟨r, hr, hball⟩ := exists_ball (hSo.inter (show IsOpen (Metric.ball z (1 / 2)) from Metric.isOpen_ball))
      ⟨hz, Metric.mem_ball_self (by norm_num)⟩
    have hsub : Metric.ball z r ⊆ S ∩ Metric.ball z (1 / 2) :=
      (Metric.ball_subset_closedBall.trans
        (Metric.closedBall_subset_closedBall (by linarith))).trans hball
    refine ⟨Metric.ball z r, Metric.isOpen_ball, Metric.mem_ball_self hr,
      hsub.trans inter_subset_left, G', fun ab hab => ⟨Tube.word_restrict Metric.isOpen_ball hSo
        (hsub.trans inter_subset_left) _ _ _ (hG' ab hab).2.1, ?_⟩⟩
    have hbound : ∫⁻ y in Metric.ball z r, ENNReal.ofReal (G' ab y ^ 2) < ⊤ := by
      set F : PlaneCoord → ℝ≥0∞ := fun y => ENNReal.ofReal (G' ab y ^ 2) with hF
      have htr : ∀ n : ℤ, ∫⁻ y in shift n ⁻¹' (reg dict b).period, F y =
          ∫⁻ y in (reg dict b).period, F y := by
        intro n
        have hF' : ∀ y, F y = F (shift n y) := by
          intro y
          have e : shift n y = y + n • planeDir 0 := by rw [shift, Int.cast_smul_eq_zsmul]
          show ENNReal.ofReal (G' ab y ^ 2) = ENNReal.ofReal (G' ab (shift n y) ^ 2)
          rw [e, (hG' ab hab).1.zsmul n y]
        refine (lintegral_congr hF').trans ?_
        exact (measurePreserving_shift n).setLIntegral_comp_preimage_emb
          (MeasurableEquiv.addRight ((n : ℝ) • (planeDir 0 : PlaneCoord))).measurableEmbedding F _
      have hcov : Metric.ball z r ⊆ shift (-(⌊z 0⌋ - 1)) ⁻¹' (reg dict b).period ∪
          (shift (-⌊z 0⌋) ⁻¹' (reg dict b).period ∪
            shift (-(⌊z 0⌋ + 1)) ⁻¹' (reg dict b).period) := by
        intro y hy
        have hyS : y ∈ S := (hsub hy).1
        have hd : 0 ≤ (reg dict b).distance y := ((mem_strip_iff_distance dict b y).1 hyS).le
        have hmemP : ∀ n : ℤ, (n : ℝ) ≤ y 0 → y 0 < n + 1 → shift (-n) y ∈ (reg dict b).period := by
          intro n h1 h2
          rw [period_eq]
          refine ⟨?_, ?_, ?_⟩
          · rw [shift_apply_zero]; push_cast; linarith
          · rw [shift_apply_zero]; push_cast; linarith
          · rw [distance_shift]; exact hd
        have hyz : |y 0 - z 0| < 1 / 2 := by
          have h1 : ‖y - z‖ < 1 / 2 := by
            rw [← dist_eq_norm]
            exact (hsub hy).2
          have h2 : ‖(y - z) 0‖ ≤ ‖y - z‖ := by
            rw [EuclideanSpace.norm_eq (y - z)]
            refine Real.le_sqrt_of_sq_le ?_
            exact Finset.single_le_sum (f := fun i => ‖(y - z) i‖ ^ 2) (fun i _ => sq_nonneg _)
              (Finset.mem_univ (0 : Fin 2))
          rw [Real.norm_eq_abs] at h2
          exact lt_of_le_of_lt h2 h1
        have hz1 := Int.floor_le (z 0)
        have hz2 := Int.lt_floor_add_one (z 0)
        rw [abs_lt] at hyz
        rcases lt_or_le (y 0) (⌊z 0⌋ : ℝ) with h | h
        · refine Or.inl (hmemP _ ?_ ?_)
          · push_cast; linarith [hyz.1]
          · push_cast; linarith
        · rcases lt_or_le (y 0) ((⌊z 0⌋ : ℝ) + 1) with h' | h'
          · exact Or.inr (Or.inl (hmemP _ h h'))
          · refine Or.inr (Or.inr (hmemP _ ?_ ?_))
            · push_cast; linarith
            · push_cast; linarith [hyz.2]
      refine lt_of_le_of_lt (lintegral_mono_set hcov) (lt_of_le_of_lt (lintegral_union_le _ _ _) ?_)
      refine ENNReal.add_lt_top.2 ⟨?_, lt_of_le_of_lt (lintegral_union_le _ _ _)
        (ENNReal.add_lt_top.2 ⟨?_, ?_⟩)⟩ <;>
      · rw [htr]
        exact (hG' ab hab).2.2
    have haesm : AEStronglyMeasurable (G' ab) (volume.restrict (Metric.ball z r)) :=
      (Tube.word_aesm hfm _ _ (hG' ab hab).2.1).mono_set (hsub.trans inter_subset_left)
    exact Tube.memL2_of_sq haesm hbound
  · have hsub : {y | N < reflectAt b y 1} ⊆ S := fun y hy => by
      rw [hS, mem_strip]
      exact lt_of_le_of_lt hN hy
    have hFo : IsOpen {y | N < reflectAt b y 1} :=
      isOpen_lt continuous_const (contDiff_reflect_one b).continuous
    have hfar : ∀ ab ∈ chartMultiIndices m, ∃ H : PlaneCoord → ℝ,
        chartWeakDerivMulti (endStrip N) ab (fun w => f' (reflectAt b w)) H ∧
          WeightedL2 0 N H := by
      intro ab hab
      obtain ⟨hp', hw', hi⟩ := hG' ab hab
      have h1 := Tube.word_restrict hFo hSo hsub _ _ _ hw'
      obtain ⟨τ, hτ, hr⟩ := word_reflect b hFo ab _ _ h1
      have hpre : reflIso b ⁻¹' {y | N < reflectAt b y 1} = endStrip N := by
        ext y
        show N < reflectAt b (reflIso b y) 1 ↔ N < y 1
        rw [reflIso_apply, reflect_reflect]
      rw [hpre] at hr
      have hfe : (fun y => f' (reflIso b y)) = fun w => f' (reflectAt b w) := by
        funext y
        rw [reflIso_apply]
      rw [hfe] at hr
      refine ⟨_, hr, fun y => ?_, ?_, ?_⟩
      · show τ * G' ab (reflIso b (y + planeDir 0)) = τ * G' ab (reflIso b y)
        rw [reflIso_apply, reflIso_apply, reflect_period, hp']
      · have hfm' : AEStronglyMeasurable (fun w => f' (reflectAt b w))
            (volume.restrict (endStrip N)) := by
          have h := (hfm.mono_set hsub).comp_measurePreserving
            ((reflIso b).measurePreserving.restrict_preimage hFo.measurableSet)
          rw [hpre] at h
          have e : f' ∘ reflIso b = fun w => f' (reflectAt b w) := by
            funext w
            simp only [Function.comp_apply, reflIso_apply]
          rwa [e] at h
        exact Tube.word_aesm hfm' _ _ hr
      · have h2 : ∫⁻ y in endPeriod N, ENNReal.ofReal ((τ * G' ab (reflIso b y)) ^ 2 *
            Real.exp (2 * 0 * y 1)) =
            ∫⁻ y in endPeriod N, ENNReal.ofReal (G' ab (reflIso b y) ^ 2) := by
          refine lintegral_congr fun y => ?_
          rw [mul_pow, hτ, one_mul]
          simp
        rw [h2]
        have h3 : endPeriod N ⊆ reflIso b ⁻¹' (reg dict b).period := by
          rintro y ⟨h0, h1', h2'⟩
          show reflIso b y ∈ (reg dict b).period
          rw [period_eq, reflIso_apply]
          refine ⟨?_, ?_, ?_⟩
          · rw [reflectAt_apply_zero]; exact h0
          · rw [reflectAt_apply_zero]; exact h1'
          · rw [distance_eq, reflect_reflect]; linarith
        refine lt_of_le_of_lt (lintegral_mono_set h3) ?_
        rw [(reflIso b).measurePreserving.setLIntegral_comp_preimage_emb
          (reflIso b).toHomeomorph.measurableEmbedding (fun w => ENNReal.ofReal (G' ab w ^ 2))]
        exact hi
    have ex2 : ∀ ab : ℕ × ℕ, ∃ H : PlaneCoord → ℝ, ab ∈ chartMultiIndices m →
        chartWeakDerivMulti (endStrip N) ab (fun w => f' (reflectAt b w)) H ∧
          WeightedL2 0 N H := by
      intro ab
      by_cases hab : ab ∈ chartMultiIndices m
      · obtain ⟨H, hH⟩ := hfar ab hab
        exact ⟨H, fun _ => hH⟩
      · exact ⟨0, fun h => absurd h hab⟩
    choose H hH using ex2
    have h00 : ((0, 0) : ℕ × ℕ) ∈ chartMultiIndices m := indices_mem.mpr (by omega)
    refine sob_congr (tail_sob hH m 0 0 (by omega)) (fun w => ?_) ?_
    · show f' (reflectAt b (w + planeDir 0)) = f' (reflectAt b w)
      rw [reflect_period, hf'p]
    · have h : (fun w => f' (reflectAt b w)) =ᵐ[volume.restrict (endStrip N)] H (0, 0) :=
        (hH _ h00).1
      exact h.symm

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerBridge

end

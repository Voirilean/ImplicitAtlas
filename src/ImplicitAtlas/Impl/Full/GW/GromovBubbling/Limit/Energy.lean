import ImplicitAtlas.Specs.Full.GW.GromovBubblingData

/-!
# Energy of holomorphic maps under holomorphic reparametrization

The energy of a `J`-holomorphic map on a surface is computed in any holomorphic chart, and is
superadditive on disjoint pieces and subadditive on covers.
-/

noncomputable section
open scoped Manifold ContDiff Topology ENNReal
open Set Filter MeasureTheory

namespace ImplicitAtlas.Impl.Full.GW.GromovBubbling.Limit

open ImplicitAtlas.Full ImplicitAtlas.Full.GW

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace X]
  [ChartedSpace E X] {M : ClosedSymplectic E X} (J : TameJ M)

theorem contMDiffAt_real {N N' : Type*} [TopologicalSpace N] [ChartedSpace ℂ N]
    [TopologicalSpace N'] [ChartedSpace ℂ N'] {f : N → N'} {x : N}
    (hf : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω f x) : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f x := by
  have h := hf
  rw [contMDiffAt_iff] at h ⊢
  refine ⟨h.1, ?_⟩
  exact (h.2.restrict_scalars ℝ).of_le le_top

/-- The real derivative of a holomorphic map of complex curves commutes with `i`. -/
theorem mfderiv_real_I {N N' : Type*} [TopologicalSpace N] [ChartedSpace ℂ N]
    [TopologicalSpace N'] [ChartedSpace ℂ N'] {f : N → N'} {x : N}
    (hf : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) f x) (v : ℂ) :
    (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f x (Complex.I * v)) =
      Complex.I * (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f x v) := by
  have h := hf.hasMFDerivAt
  have h2 : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f x
      ((show ℂ →L[ℂ] ℂ from mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) f x).restrictScalars ℝ) := by
    refine ⟨h.1, ?_⟩
    have h' := h.2
    simp only [modelWithCornersSelf_coe, range_id, hasFDerivWithinAt_univ] at h' ⊢
    exact h'.restrictScalars ℝ
  rw [h2.mfderiv]
  show (show ℂ →L[ℂ] ℂ from mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) f x) (Complex.I • v) =
    Complex.I • (show ℂ →L[ℂ] ℂ from mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) f x) v
  exact ContinuousLinearMap.map_smul _ _ _

theorem omega_self (x : X) (v : TangentSpace 𝓘(ℝ, E) x) : M.symp.omega x v v = 0 := by
  have h := M.symp.skew x v v
  linarith

/-- The Cauchy–Riemann equation on a surface. -/
def CR (S : AN.NormalizingSurface) (f : S.carrier → X) : Prop :=
  ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ f ∧ ∀ (z : S.carrier) (v : ℂ),
    (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) f z (Complex.I * v) : E) =
      J.ac.endo (f z) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) f z v)

theorem cr_of_hol {C : Type} {S : AN.NormalizingSurface} {ν : S.carrier → C} {u : C → X}
    (h : IsHolomorphicOnNormalization J S ν u) : CR J S (u ∘ ν) := by
  refine ⟨h.1, fun z v => ?_⟩
  have h2 := h.2 z v
  unfold normalizedDbar curveDbar AN.antilinearPart at h2
  change (1 / 2 : ℝ) • ((show E from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (u ∘ ν) z v) +
    (show E from J.ac.endo (u (ν z))
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (u ∘ ν) z (Complex.I * v)))) = 0 at h2
  have h3 := (smul_eq_zero.mp h2).resolve_left (by norm_num)
  have h4 := congrArg (J.ac.endo (u (ν z))) h3
  rw [map_add, J.ac.sq, map_zero, add_neg_eq_zero] at h4
  exact h4.symm

theorem holomorphicOn_comp {S : AN.NormalizingSurface} {f : S.carrier → X} (hf : CR J S f)
    {lam : ℂ → S.carrier} {U : Set ℂ} (hU : IsOpen U)
    (hlam : ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω lam U) : HolomorphicOn J (f ∘ lam) U := by
  have hat : ∀ w ∈ U, ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω lam w :=
    fun w hw => hlam.contMDiffAt (hU.mem_nhds hw)
  refine ⟨fun w hw => ((hf.1 _).comp w (contMDiffAt_real (hat w hw))).contMDiffWithinAt, ?_⟩
  intro w hw
  have hl : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) lam w :=
    (contMDiffAt_real (hat w hw)).mdifferentiableAt (by simp)
  have hfd : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) f (lam w) :=
    (hf.1 _).mdifferentiableAt (by simp)
  have hc := mfderiv_comp w hfd hl
  have e1 : ∀ v : ℂ, (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (f ∘ lam) w v : E) =
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) f (lam w) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) lam w v) := by
    intro v
    rw [hc]
    rfl
  have e2 : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) lam w Complex.I =
      (Complex.I * (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) lam w (1 : ℂ)) : ℂ) := by
    have h := mfderiv_real_I ((hat w hw).mdifferentiableAt le_top) (1 : ℂ)
    rw [mul_one] at h
    exact h
  change (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (f ∘ lam) w Complex.I : E) =
    J.ac.endo (f (lam w)) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (f ∘ lam) w (1 : ℂ))
  rw [e1, e1, e2]
  exact hf.2 _ _

theorem energyDensity_congr {u u' : ℂ → X} {w : ℂ} (h : u =ᶠ[𝓝 w] u') :
    energyDensity J u w = energyDensity J u' w := by
  unfold energyDensity
  have h1 : (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) u w (1 : ℂ) : E) = mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) u' w (1 : ℂ) :=
    congrArg (fun L : ℂ →L[ℝ] E => L 1) h.mfderiv_eq
  have h2 : u w = u' w := h.eq_of_nhds
  have key : ∀ (x y : X) (a b : E), x = y → a = b →
      M.symp.omega x a (J.ac.endo x a) = M.symp.omega y b (J.ac.endo y b) := by
    rintro x y a b rfl rfl
    rfl
  exact key _ _ _ _ h2 h1

/-- Conformal invariance of the energy density. -/
theorem energyDensity_comp {F : ℂ → X} {τ : ℂ → ℂ} {w a : ℂ} (hτ : HasDerivAt τ a w)
    (hF : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) F (τ w))
    (hcr : (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) F (τ w) Complex.I : E) =
      J.ac.endo (F (τ w)) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) F (τ w) (1 : ℂ))) :
    energyDensity J (F ∘ τ) w = Complex.normSq a * energyDensity J F (τ w) := by
  have hτR : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) τ w
      ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) a).restrictScalars ℝ) :=
    (hτ.hasFDerivAt.restrictScalars ℝ).hasMFDerivAt
  have hc := hF.hasMFDerivAt.comp w hτR
  set v : TangentSpace 𝓘(ℝ, E) (F (τ w)) := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) F (τ w) (1 : ℂ) with hv
  have hI : (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) F (τ w) Complex.I : E) = J.ac.endo (F (τ w)) v := hcr
  have hda : (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (F ∘ τ) w (1 : ℂ) : E) =
      a.re • (v : E) + a.im • (J.ac.endo (F (τ w)) v : E) := by
    rw [hc.mfderiv]
    have ha : ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) a).restrictScalars ℝ) (1 : ℂ) =
        a.re • (1 : ℂ) + a.im • Complex.I := by
      simp
    show mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) F (τ w)
      (((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) a).restrictScalars ℝ) (1 : ℂ)) = _
    rw [ha]
    change (show ℂ →L[ℝ] E from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) F (τ w))
      (a.re • (1 : ℂ) + a.im • Complex.I) = _
    rw [ContinuousLinearMap.map_add, ContinuousLinearMap.map_smul,
      ContinuousLinearMap.map_smul]
    exact congrArg₂ (· + ·) rfl (congrArg (a.im • ·) hI)
  have key : ∀ b : TangentSpace 𝓘(ℝ, E) (F (τ w)),
      b = a.re • v + a.im • J.ac.endo (F (τ w)) v →
      M.symp.omega (F (τ w)) b (J.ac.endo (F (τ w)) b) =
        Complex.normSq a * M.symp.omega (F (τ w)) v (J.ac.endo (F (τ w)) v) := by
    rintro b rfl
    have hsk := M.symp.skew (F (τ w)) (J.ac.endo (F (τ w)) v) v
    have h1 := omega_self (M := M) (F (τ w)) v
    have h2 := omega_self (M := M) (F (τ w)) (J.ac.endo (F (τ w)) v)
    simp only [_root_.map_add, _root_.map_smul, J.ac.sq, _root_.map_neg, smul_neg, LinearMap.add_apply,
      LinearMap.smul_apply, smul_eq_mul, h1, h2, hsk, Complex.normSq_apply]
    ring
  exact key _ hda

/-- Change of variables for the energy under a holomorphic chart. -/
theorem localEnergy_chart {S : AN.NormalizingSurface} {f : S.carrier → X} (hf : CR J S f)
    {lam : ℂ → S.carrier} {U : Set ℂ} (hU : IsOpen U)
    (hlam : ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω lam U) (hinj : InjOn lam U) (z : S.carrier)
    {Q : Set ℂ} (hQ : MeasurableSet Q) (hQU : Q ⊆ U ∩ lam ⁻¹' (chartAt ℂ z).source) :
    MeasurableSet ((fun w => chartAt ℂ z (lam w)) '' Q) ∧
      localEnergy J (f ∘ (chartAt ℂ z).symm) ((fun w => chartAt ℂ z (lam w)) '' Q) =
        localEnergy J (f ∘ lam) Q := by
  set c := chartAt ℂ z with hcdef
  let τ : ℂ → ℂ := fun w => c (lam w)
  have hτd : ∀ w ∈ Q, HasDerivAt τ (deriv τ w) w := by
    intro w hw
    have h1 : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω lam w :=
      hlam.contMDiffAt (hU.mem_nhds (hQU hw).1)
    have h2 : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω c (lam w) :=
      contMDiffOn_chart.contMDiffAt (c.open_source.mem_nhds (hQU hw).2)
    have h3 : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω τ w := h2.comp w h1
    exact ((contMDiffAt_iff_contDiffAt.mp h3).differentiableAt le_top).hasDerivAt
  have hF : HolomorphicOn J (f ∘ c.symm) c.target :=
    holomorphicOn_comp J hf c.open_target contMDiffOn_chart_symm
  let L : ℂ → ℂ →L[ℝ] ℂ := fun w =>
    (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (deriv τ w)).restrictScalars ℝ
  have hfd : ∀ w ∈ Q, HasFDerivWithinAt τ (L w) Q w := fun w hw =>
    ((hτd w hw).hasFDerivAt.restrictScalars ℝ).hasFDerivWithinAt
  have hinjQ : InjOn τ Q := by
    intro a ha b hb hab
    have h := c.injOn (hQU ha).2 (hQU hb).2 hab
    exact hinj (hQU ha).1 (hQU hb).1 h
  have hdet : ∀ w, |(L w).det| = Complex.normSq (deriv τ w) := by
    intro w
    have h : (L w).det = Complex.normSq (deriv τ w) := by
      have e : ((L w : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ) = Algebra.lmul ℝ ℂ (deriv τ w) := by
        refine LinearMap.ext fun x => ?_
        show x • deriv τ w = deriv τ w * x
        rw [smul_eq_mul, mul_comm]
      unfold ContinuousLinearMap.det
      rw [e, ← Algebra.norm_apply, Algebra.norm_complex_apply]
    rw [h, abs_of_nonneg (Complex.normSq_nonneg _)]
  refine ⟨measurable_image_of_fderivWithin hQ hfd hinjQ, ?_⟩
  unfold localEnergy
  rw [show (fun w => c (lam w)) '' Q = τ '' Q from rfl,
    lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hQ hfd hinjQ]
  refine setLIntegral_congr_fun hQ (ae_of_all _ fun w hw => ?_)
  have hwt : τ w ∈ c.target := c.map_source (hQU hw).2
  have h1 := energyDensity_comp J (F := f ∘ c.symm) (hτd w hw)
    ((hF.1.contMDiffAt (c.open_target.mem_nhds hwt)).mdifferentiableAt (by simp))
    (hF.2 _ hwt)
  have h2 : energyDensity J ((f ∘ c.symm) ∘ τ) w = energyDensity J (f ∘ lam) w := by
    refine energyDensity_congr J ?_
    have ho : U ∩ lam ⁻¹' c.source ∈ 𝓝 w :=
      (hlam.continuousOn.isOpen_inter_preimage hU c.open_source).mem_nhds (hQU hw)
    filter_upwards [ho] with y hy
    show f (c.symm (c (lam y))) = f (lam y)
    rw [c.left_inv hy.2]
  rw [hdet, ← ENNReal.ofReal_mul (Complex.normSq_nonneg _), ← h1, h2]

theorem measurableSet_inter_preimage {τ : ℂ → ℂ} {U V : Set ℂ} (hU : IsOpen U)
    (hc : ContinuousOn τ U) (hV : MeasurableSet V) : MeasurableSet (U ∩ τ ⁻¹' V) := by
  have h := (continuousOn_iff_continuous_restrict.1 hc).measurable hV
  have h2 := hU.measurableSet.subtype_image h
  convert h2 using 1
  ext x
  simp [Set.restrict, and_comm]

variable {S : AN.NormalizingSurface} (f : S.carrier → X)

theorem le_surfaceEnergy (A : Set S.carrier) (t : Finset S.carrier) (V : S.carrier → Set ℂ)
    (h1 : ∀ z ∈ t, MeasurableSet (V z) ∧ V z ⊆ (chartAt ℂ z).target ∧
      (chartAt ℂ z).symm '' V z ⊆ A)
    (h2 : (t : Set S.carrier).PairwiseDisjoint fun z => (chartAt ℂ z).symm '' V z) :
    ∑ z ∈ t, localEnergy J (f ∘ (chartAt ℂ z).symm) (V z) ≤ surfaceEnergy J S f A :=
  le_iSup_of_le t (le_iSup_of_le V (le_iSup_of_le h1 (le_iSup_of_le h2 le_rfl)))

theorem surfaceEnergy_mono {A B : Set S.carrier} (h : A ⊆ B) :
    surfaceEnergy J S f A ≤ surfaceEnergy J S f B :=
  iSup_le fun t => iSup_le fun V => iSup_le fun h1 => iSup_le fun h2 =>
    le_surfaceEnergy J f B t V (fun z hz => ⟨(h1 z hz).1, (h1 z hz).2.1,
      (h1 z hz).2.2.trans h⟩) h2

theorem surfaceEnergy_add_le {A B : Set S.carrier} (hAB : Disjoint A B) :
    surfaceEnergy J S f A + surfaceEnergy J S f B ≤ surfaceEnergy J S f (A ∪ B) := by
  classical
  let Fam : Set S.carrier → Type := fun A =>
    {p : Finset S.carrier × (S.carrier → Set ℂ) //
      (∀ z ∈ p.1, MeasurableSet (p.2 z) ∧ p.2 z ⊆ (chartAt ℂ z).target ∧
        (chartAt ℂ z).symm '' p.2 z ⊆ A) ∧
      (p.1 : Set S.carrier).PairwiseDisjoint fun z => (chartAt ℂ z).symm '' p.2 z}
  let val : ∀ A, Fam A → ℝ≥0∞ := fun A p =>
    ∑ z ∈ p.1.1, localEnergy J (f ∘ (chartAt ℂ z).symm) (p.1.2 z)
  have eq : ∀ A, surfaceEnergy J S f A = ⨆ p : Fam A, val A p := by
    intro A
    refine le_antisymm ?_ (iSup_le fun p => le_surfaceEnergy J f A _ _ p.2.1 p.2.2)
    exact iSup_le fun t => iSup_le fun V => iSup_le fun h1 => iSup_le fun h2 =>
      le_iSup_of_le (⟨(t, V), h1, h2⟩ : Fam A) le_rfl
  have ne : ∀ A, Nonempty (Fam A) := fun A => ⟨⟨(∅, fun _ => ∅), by simp, by simp⟩⟩
  haveI := ne A
  haveI := ne B
  rw [eq A, eq B, ENNReal.iSup_add]
  refine iSup_le fun p => ?_
  rw [ENNReal.add_iSup]
  refine iSup_le fun q => ?_
  obtain ⟨⟨t1, V1⟩, h1, d1⟩ := p
  obtain ⟨⟨t2, V2⟩, h2, d2⟩ := q
  let W1 : S.carrier → Set ℂ := fun z => if z ∈ t1 then V1 z else ∅
  let W2 : S.carrier → Set ℂ := fun z => if z ∈ t2 then V2 z else ∅
  have m1 : ∀ z, MeasurableSet (W1 z) ∧ W1 z ⊆ (chartAt ℂ z).target ∧
      (chartAt ℂ z).symm '' W1 z ⊆ A := by
    intro z
    by_cases hz : z ∈ t1
    · simp only [W1, if_pos hz]; exact h1 z hz
    · simp [W1, if_neg hz]
  have m2 : ∀ z, MeasurableSet (W2 z) ∧ W2 z ⊆ (chartAt ℂ z).target ∧
      (chartAt ℂ z).symm '' W2 z ⊆ B := by
    intro z
    by_cases hz : z ∈ t2
    · simp only [W2, if_pos hz]; exact h2 z hz
    · simp [W2, if_neg hz]
  have disj : ∀ z, Disjoint (W1 z) (W2 z) := by
    intro z
    rw [Set.disjoint_left]
    intro x hx hy
    exact hAB.le_bot ⟨(m1 z).2.2 (mem_image_of_mem _ hx), (m2 z).2.2 (mem_image_of_mem _ hy)⟩
  have e1 : ∑ z ∈ t1, localEnergy J (f ∘ (chartAt ℂ z).symm) (V1 z) =
      ∑ z ∈ t1 ∪ t2, localEnergy J (f ∘ (chartAt ℂ z).symm) (W1 z) := by
    refine (Finset.sum_congr rfl fun z hz => by simp [W1, hz]).trans
      (Finset.sum_subset Finset.subset_union_left fun z _ hz => ?_)
    simp [W1, hz, localEnergy]
  have e2 : ∑ z ∈ t2, localEnergy J (f ∘ (chartAt ℂ z).symm) (V2 z) =
      ∑ z ∈ t1 ∪ t2, localEnergy J (f ∘ (chartAt ℂ z).symm) (W2 z) := by
    refine (Finset.sum_congr rfl fun z hz => by simp [W2, hz]).trans
      (Finset.sum_subset Finset.subset_union_right fun z _ hz => ?_)
    simp [W2, hz, localEnergy]
  have e3 : ∑ z ∈ t1 ∪ t2, localEnergy J (f ∘ (chartAt ℂ z).symm) (W1 z ∪ W2 z) =
      val A ⟨(t1, V1), h1, d1⟩ + val B ⟨(t2, V2), h2, d2⟩ := by
    show _ = ∑ z ∈ t1, localEnergy J (f ∘ (chartAt ℂ z).symm) (V1 z) +
      ∑ z ∈ t2, localEnergy J (f ∘ (chartAt ℂ z).symm) (V2 z)
    rw [e1, e2, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun z _ => lintegral_union (m2 z).1 (disj z)
  rw [← e3]
  have dW : ∀ (A' : Set S.carrier) (t : Finset S.carrier) (V : S.carrier → Set ℂ),
      (t : Set S.carrier).PairwiseDisjoint (fun z => (chartAt ℂ z).symm '' V z) →
      ∀ z z', z ≠ z' → Disjoint ((chartAt ℂ z).symm '' (if z ∈ t then V z else ∅))
        ((chartAt ℂ z').symm '' (if z' ∈ t then V z' else ∅)) := by
    intro _ t V d z z' hzz
    by_cases hz : z ∈ t
    · by_cases hz' : z' ∈ t
      · rw [if_pos hz, if_pos hz']
        exact d hz hz' hzz
      · simp [if_neg hz']
    · simp [if_neg hz]
  refine le_surfaceEnergy J f (A ∪ B) _ (fun z => W1 z ∪ W2 z) (fun z _ => ?_) ?_
  · refine ⟨(m1 z).1.union (m2 z).1, union_subset (m1 z).2.1 (m2 z).2.1, ?_⟩
    rw [image_union]
    exact union_subset_union (m1 z).2.2 (m2 z).2.2
  · intro z _ z' _ hzz
    show Disjoint ((chartAt ℂ z).symm '' (W1 z ∪ W2 z)) ((chartAt ℂ z').symm '' (W1 z' ∪ W2 z'))
    rw [image_union, image_union, disjoint_union_left, disjoint_union_right, disjoint_union_right]
    refine ⟨⟨dW A t1 V1 d1 z z' hzz, ?_⟩, ?_, dW B t2 V2 d2 z z' hzz⟩
    · exact hAB.mono (m1 z).2.2 (m2 z').2.2
    · exact hAB.symm.mono (m2 z).2.2 (m1 z').2.2

theorem sum_surfaceEnergy_le {ι : Type*} (s : Finset ι) (A : ι → Set S.carrier)
    (hA : (s : Set ι).PairwiseDisjoint A) (B : Set S.carrier) (hB : ∀ i ∈ s, A i ⊆ B) :
    ∑ i ∈ s, surfaceEnergy J S f (A i) ≤ surfaceEnergy J S f B := by
  classical
  refine le_trans ?_ (surfaceEnergy_mono J f (A := ⋃ i ∈ s, A i) (iUnion₂_subset hB))
  clear hB
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.set_biUnion_insert]
    have hd : Disjoint (A a) (⋃ i ∈ s, A i) := by
      rw [disjoint_iUnion₂_right]
      intro i hi
      exact hA (Finset.mem_insert_self a s) (Finset.mem_insert_of_mem hi)
        (fun h => ha (h ▸ hi))
    refine le_trans (add_le_add le_rfl (ih (hA.subset ?_))) (surfaceEnergy_add_le J f hd)
    exact_mod_cast Finset.subset_insert a s

/-- The energy of a holomorphic disc is at most the energy of a set containing its image. -/
theorem localEnergy_le_surfaceEnergy (hf : CR J S f)
    {lam : ℂ → S.carrier} {U : Set ℂ} (hU : IsOpen U)
    (hlam : ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω lam U) (hinj : InjOn lam U)
    {Q : Set ℂ} (hQ : MeasurableSet Q) (hQU : Q ⊆ U) {A : Set S.carrier} (hA : lam '' Q ⊆ A) :
    localEnergy J (f ∘ lam) Q ≤ surfaceEnergy J S f A := by
  classical
  obtain ⟨t, -, ht⟩ := isCompact_univ.elim_nhds_subcover (fun z : S.carrier => (chartAt ℂ z).source)
    (fun z _ => chart_source_mem_nhds ℂ z)
  let rk : S.carrier → ℕ := fun z => t.toList.indexOf z
  let B : S.carrier → Set ℂ := fun z => Q ∩ lam ⁻¹' (chartAt ℂ z).source
  have hB : ∀ z, MeasurableSet (B z) := by
    intro z
    have h : B z = Q ∩ (U ∩ lam ⁻¹' (chartAt ℂ z).source) := by
      ext w
      exact ⟨fun h => ⟨h.1, hQU h.1, h.2⟩, fun h => ⟨h.1, h.2.2⟩⟩
    rw [h]
    exact hQ.inter (hlam.continuousOn.isOpen_inter_preimage hU
      (chartAt ℂ z).open_source).measurableSet
  let P : S.carrier → Set ℂ := fun z => B z \ ⋃ z' ∈ t.filter (fun z' => rk z' < rk z), B z'
  have hP : ∀ z, MeasurableSet (P z) := fun z =>
    (hB z).diff (Finset.measurableSet_biUnion _ fun z' _ => hB z')
  have hPU : ∀ z, P z ⊆ U ∩ lam ⁻¹' (chartAt ℂ z).source :=
    fun z w hw => ⟨hQU hw.1.1, hw.1.2⟩
  have hPd : (t : Set S.carrier).PairwiseDisjoint P := by
    intro a ha b hb hab
    have hr : rk a ≠ rk b := by
      intro h
      exact hab ((List.indexOf_inj (Finset.mem_toList.2 ha) (Finset.mem_toList.2 hb)).1 h)
    have key : ∀ a b, a ∈ t → rk a < rk b → Disjoint (P a) (P b) := by
      intro a b ha h
      rw [Set.disjoint_left]
      intro w hwa hwb
      exact hwb.2 (mem_biUnion (Finset.mem_filter.2 ⟨ha, h⟩) hwa.1)
    rcases lt_or_gt_of_ne hr with h | h
    · exact key a b ha h
    · exact (key b a hb h).symm
  have hcover : Q = ⋃ z ∈ t, P z := by
    refine Subset.antisymm (fun w hw => ?_) (iUnion₂_subset fun z _ w hw => hw.1.1)
    have hex : ∃ z ∈ t.filter (fun z => w ∈ B z), ∀ z' ∈ t.filter (fun z => w ∈ B z),
        rk z ≤ rk z' := by
      refine Finset.exists_min_image _ rk ?_
      obtain ⟨z, hz, hwz⟩ := mem_iUnion₂.1 (ht (mem_univ (lam w)))
      exact ⟨z, Finset.mem_filter.2 ⟨hz, hw, hwz⟩⟩
    obtain ⟨z, hz, hmin⟩ := hex
    rw [Finset.mem_filter] at hz
    refine mem_biUnion hz.1 ⟨hz.2, fun h => ?_⟩
    obtain ⟨z', hz', hwz'⟩ := mem_iUnion₂.1 h
    rw [Finset.mem_filter] at hz'
    exact absurd (hmin z' (Finset.mem_filter.2 ⟨hz'.1, hwz'⟩)) (not_le.2 hz'.2)
  have key : ∀ z, _ := fun z => localEnergy_chart J hf hU hlam hinj z (hP z) (hPU z)
  have hsum : localEnergy J (f ∘ lam) Q = ∑ z ∈ t, localEnergy J (f ∘ lam) (P z) := by
    unfold localEnergy
    conv_lhs => rw [hcover]
    exact lintegral_biUnion_finset hPd (fun z _ => hP z) _
  rw [hsum]
  refine le_trans (Finset.sum_le_sum fun z _ => (key z).2.ge)
    (le_surfaceEnergy J f A t (fun z => (fun w => chartAt ℂ z (lam w)) '' P z) ?_ ?_)
  · intro z _
    have himg : (chartAt ℂ z).symm '' ((fun w => chartAt ℂ z (lam w)) '' P z) = lam '' P z := by
      rw [image_image]
      exact image_congr fun w hw => (chartAt ℂ z).left_inv hw.1.2
    refine ⟨(key z).1, ?_, ?_⟩
    · rintro _ ⟨w, hw, rfl⟩
      exact (chartAt ℂ z).map_source hw.1.2
    · rw [himg]
      exact (image_subset _ fun w hw => hw.1.1).trans hA
  · have himg : ∀ z, (chartAt ℂ z).symm '' ((fun w => chartAt ℂ z (lam w)) '' P z) = lam '' P z := by
      intro z
      rw [image_image]
      exact image_congr fun w hw => (chartAt ℂ z).left_inv hw.1.2
    intro a ha b hb hab
    show Disjoint ((chartAt ℂ a).symm '' ((fun w => chartAt ℂ a (lam w)) '' P a))
      ((chartAt ℂ b).symm '' ((fun w => chartAt ℂ b (lam w)) '' P b))
    rw [himg, himg, Set.disjoint_left]
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hxy⟩
    have : y = x := hinj (hPU b hy).1 (hPU a hx).1 hxy
    exact (hPd ha hb hab).le_bot ⟨hx, this ▸ hy⟩

theorem lintegral_finset_cover_le {ι : Type*} (s : Finset ι) (A : ι → Set ℂ) (g : ℂ → ℝ≥0∞) :
    ∫⁻ w in ⋃ i ∈ s, A i, g w ≤ ∑ i ∈ s, ∫⁻ w in A i, g w := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.set_biUnion_insert]
    refine le_trans (lintegral_mono' (Measure.restrict_union_le _ _) le_rfl) ?_
    rw [lintegral_add_measure]
    exact add_le_add le_rfl ih

/-- Energy of a set covered by open pieces and holomorphic discs. -/
theorem surfaceEnergy_le_cover (hf : CR J S f) {ι κ : Type*} (s : Finset ι) (t : Finset κ)
    (W : ι → Set S.carrier) (hW : ∀ i ∈ s, IsOpen (W i))
    (lam : κ → ℂ → S.carrier) (U D : κ → Set ℂ) (hU : ∀ k ∈ t, IsOpen (U k))
    (hlam : ∀ k ∈ t, ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (lam k) (U k))
    (hinj : ∀ k ∈ t, InjOn (lam k) (U k)) (hD : ∀ k ∈ t, IsCompact (D k))
    (hDU : ∀ k ∈ t, D k ⊆ U k) (A : Set S.carrier)
    (hA : A ⊆ (⋃ i ∈ s, W i) ∪ ⋃ k ∈ t, lam k '' D k) :
    surfaceEnergy J S f A ≤
      ∑ i ∈ s, surfaceEnergy J S f (W i) + ∑ k ∈ t, localEnergy J (f ∘ lam k) (D k) := by
  classical
  refine iSup_le fun T => iSup_le fun V => iSup_le fun h1 => iSup_le fun h2 => ?_
  let Y : ι → S.carrier → Set ℂ := fun i z =>
    V z ∩ ((chartAt ℂ z).target ∩ (chartAt ℂ z).symm ⁻¹' W i)
  let Z : κ → S.carrier → Set ℂ := fun k z =>
    V z ∩ ((chartAt ℂ z).target ∩ (chartAt ℂ z).symm ⁻¹' (lam k '' D k))
  have hY : ∀ i ∈ s, ∑ z ∈ T, localEnergy J (f ∘ (chartAt ℂ z).symm) (Y i z) ≤
      surfaceEnergy J S f (W i) := by
    intro i hi
    refine le_surfaceEnergy J f (W i) T (Y i) (fun z hz => ?_) ?_
    · refine ⟨(h1 z hz).1.inter ?_, fun x hx => hx.2.1, ?_⟩
      · exact ((chartAt ℂ z).continuousOn_symm.isOpen_inter_preimage
          (chartAt ℂ z).open_target (hW i hi)).measurableSet
      · rintro _ ⟨x, hx, rfl⟩
        exact hx.2.2
    · exact fun a ha b hb hab => (h2 ha hb hab).mono (image_subset _ inter_subset_left)
        (image_subset _ inter_subset_left)
  have hZ : ∀ k ∈ t, ∑ z ∈ T, localEnergy J (f ∘ (chartAt ℂ z).symm) (Z k z) ≤
      localEnergy J (f ∘ lam k) (D k) := by
    intro k hk
    let Q : S.carrier → Set ℂ := fun z =>
      D k ∩ ((U k ∩ lam k ⁻¹' (chartAt ℂ z).source) ∩ (fun w => chartAt ℂ z (lam k w)) ⁻¹' V z)
    have hQm : ∀ z ∈ T, MeasurableSet (Q z) := by
      intro z hz
      refine (hD k hk).measurableSet.inter (measurableSet_inter_preimage
        ((hlam k hk).continuousOn.isOpen_inter_preimage (hU k hk) (chartAt ℂ z).open_source)
        ?_ (h1 z hz).1)
      exact (chartAt ℂ z).continuousOn.comp ((hlam k hk).continuousOn.mono inter_subset_left)
        fun w hw => hw.2
    have himg : ∀ z, (fun w => chartAt ℂ z (lam k w)) '' Q z = Z k z := by
      intro z
      ext y
      constructor
      · rintro ⟨w, hw, rfl⟩
        refine ⟨hw.2.2, (chartAt ℂ z).map_source hw.2.1.2, ?_⟩
        exact ⟨w, hw.1, ((chartAt ℂ z).left_inv hw.2.1.2).symm⟩
      · rintro ⟨hyV, hyt, w, hwD, hw⟩
        have hs : lam k w ∈ (chartAt ℂ z).source := hw ▸ (chartAt ℂ z).map_target hyt
        have he : chartAt ℂ z (lam k w) = y := by rw [hw, (chartAt ℂ z).right_inv hyt]
        exact ⟨w, ⟨hwD, ⟨hDU k hk hwD, hs⟩, show chartAt ℂ z (lam k w) ∈ V z from he ▸ hyV⟩, he⟩
    have heq : ∀ z ∈ T, localEnergy J (f ∘ (chartAt ℂ z).symm) (Z k z) =
        localEnergy J (f ∘ lam k) (Q z) := by
      intro z hz
      rw [← himg z]
      exact (localEnergy_chart J hf (hU k hk) (hlam k hk) (hinj k hk) z (hQm z hz)
        fun w hw => hw.2.1).2
    rw [Finset.sum_congr rfl heq]
    have hQd : (T : Set S.carrier).PairwiseDisjoint Q := by
      intro a ha b hb hab
      show Disjoint (Q a) (Q b)
      rw [Set.disjoint_left]
      intro w hwa hwb
      have ha' : lam k w ∈ (chartAt ℂ a).symm '' V a :=
        ⟨_, hwa.2.2, (chartAt ℂ a).left_inv hwa.2.1.2⟩
      have hb' : lam k w ∈ (chartAt ℂ b).symm '' V b :=
        ⟨_, hwb.2.2, (chartAt ℂ b).left_inv hwb.2.1.2⟩
      exact Set.disjoint_left.1 (h2 ha hb hab) ha' hb'
    unfold localEnergy
    rw [← lintegral_biUnion_finset hQd hQm]
    exact lintegral_mono_set (iUnion₂_subset fun z _ w hw => hw.1)
  have hsplit : ∀ z ∈ T, localEnergy J (f ∘ (chartAt ℂ z).symm) (V z) ≤
      ∑ i ∈ s, localEnergy J (f ∘ (chartAt ℂ z).symm) (Y i z) +
        ∑ k ∈ t, localEnergy J (f ∘ (chartAt ℂ z).symm) (Z k z) := by
    intro z hz
    have hsub : V z ⊆ (⋃ i ∈ s, Y i z) ∪ ⋃ k ∈ t, Z k z := by
      intro x hx
      have hxt := (h1 z hz).2.1 hx
      rcases hA ((h1 z hz).2.2 (mem_image_of_mem _ hx)) with h | h
      · obtain ⟨i, hi, h⟩ := mem_iUnion₂.1 h
        exact Or.inl (mem_biUnion hi ⟨hx, hxt, h⟩)
      · obtain ⟨k, hk, h⟩ := mem_iUnion₂.1 h
        exact Or.inr (mem_biUnion hk ⟨hx, hxt, h⟩)
    unfold localEnergy
    refine le_trans (lintegral_mono_set hsub) (le_trans
      (lintegral_mono' (Measure.restrict_union_le _ _) le_rfl) ?_)
    rw [lintegral_add_measure]
    exact add_le_add (lintegral_finset_cover_le _ _ _) (lintegral_finset_cover_le _ _ _)
  refine le_trans (Finset.sum_le_sum hsplit) ?_
  rw [Finset.sum_add_distrib, Finset.sum_comm (s := T) (t := s), Finset.sum_comm (s := T) (t := t)]
  exact add_le_add (Finset.sum_le_sum hY) (Finset.sum_le_sum hZ)

end ImplicitAtlas.Impl.Full.GW.GromovBubbling.Limit

end

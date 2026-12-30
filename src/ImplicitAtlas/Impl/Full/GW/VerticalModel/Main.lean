import ImplicitAtlas.Impl.Full.GW.VerticalRegularity.Charts
import ImplicitAtlas.Impl.Full.GW.VerticalModel.Family

/-!
Card XT3_GW_VERTICAL_MODEL: a Banach model for the vertical operator exists.

The source space consists of the vector fields along the fixed map whose chart components are
continuous `W^{k,p}`, the target space of the antilinear one forms whose chart components are
continuous `W^{k-1,p}`; the norms are the sums of the chart norms of the given cover.

Reference for the spaces: Pardon, arXiv:1309.2370v6, §9.2 and Appendix B.1.
-/

noncomputable section

namespace ImplicitAtlas.Full.GW.Vertical

open DM Filter
open scoped Manifold ContDiff ENNReal Topology
open ImplicitAtlas.Full.EL

variable {g n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace V X] {W : ClosedSymplectic V X}
  {atlas : ThickeningAtlas} {J : TameJ W} {β : H₂ X} {ι : Type} [Fintype ι]
  {α : ι → ThickeningDatum g n atlas J} {a : ThickenedMap J β α}

namespace Impl

/-! ### The chart derivatives -/

/-- The derivative of the target chart at the image of a chart point. -/
def chartD (H : Cover a) (i : Fin H.count) (y : PlaneCoord) : V →L[ℝ] V :=
  mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V (H.center i))
    (a.u (a.domain.curve.ν ((H.coord i).symm y)))

/-- The derivative of the inverse surface chart. -/
def coordD (H : Cover a) (i : Fin H.count) (y : PlaneCoord) : PlaneCoord →L[ℝ] ℂ :=
  mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (H.coord i).symm y

theorem chartD_injective (H : Cover a) (i : Fin H.count) {y : PlaneCoord} (hy : y ∈ H.core i) :
    Function.Injective (chartD H i y) := by
  haveI : IsManifold 𝓘(ℝ, V) ∞ X := W.symp.manifold
  haveI : IsManifold 𝓘(ℝ, V) 1 X := IsManifold.of_le (n := ∞) (mod_cast le_top)
  exact (mdifferentiable_chart (I := 𝓘(ℝ, V)) (H.center i)).mfderiv_injective
    (H.fits i y (subset_closure hy))

theorem coordD_surjective (H : Cover a) (i : Fin H.count) {y : PlaneCoord} (hy : y ∈ H.core i) :
    Function.Surjective (coordD H i y) := by
  haveI : IsManifold 𝓘(ℝ, ℂ) ∞ a.domain.curve.N := a.domain.curve.surface.smooth
  haveI : IsManifold 𝓘(ℝ, ℂ) 1 a.domain.curve.N :=
    IsManifold.of_le (n := ∞) (mod_cast le_top)
  have md : (H.coord i).MDifferentiable 𝓘(ℝ, ℂ) 𝓘(ℝ, PlaneCoord) :=
    ⟨(H.smooth i).mdifferentiableOn (mod_cast le_top),
      (H.inv i).mdifferentiableOn (mod_cast le_top)⟩
  exact md.symm.mfderiv_surjective ((H.compact i).2 (subset_closure hy))

/-- A sequence converges if its chart components converge. -/
theorem chart_limit [FiniteDimensional ℝ V] (H : Cover a) (i : Fin H.count) {y : PlaneCoord}
    (hy : y ∈ H.core i) (s : ℕ → V) (b : Fin H.dim → ℝ)
    (h : ∀ j, Tendsto (fun n => H.frame (chartD H i y (s n)) j) atTop (𝓝 (b j))) :
    ∃ l : V, Tendsto s atTop (𝓝 l) ∧ ∀ j, H.frame (chartD H i y l) j = b j := by
  have h1 : Tendsto (fun n => H.frame (chartD H i y (s n))) atTop (𝓝 b) := tendsto_pi_nhds.2 h
  have h2 : Tendsto (fun n => chartD H i y (s n)) atTop (𝓝 (H.frame.symm b)) := by
    have := (H.frame.symm.continuous.tendsto b).comp h1
    refine this.congr fun n => ?_
    simp
  obtain ⟨L, hL⟩ := (chartD H i y : V →ₗ[ℝ] V).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 (chartD_injective H i hy))
  have h3 : Tendsto s atTop (𝓝 (L (H.frame.symm b))) := by
    have := (L.continuous_of_finiteDimensional.tendsto (H.frame.symm b)).comp h2
    exact this.congr fun n => LinearMap.congr_fun hL (s n)
  refine ⟨_, h3, fun j => ?_⟩
  have h4 := tendsto_nhds_unique (((chartD H i y).continuous.tendsto _).comp h3) h2
  rw [h4, H.frame.apply_symm_apply]

theorem plane_expand {E : Type*} [AddCommGroup E] [Module ℝ E] (T : PlaneCoord →ₗ[ℝ] E)
    (ξ : PlaneCoord) : T ξ = ∑ l : Fin 2, ξ l • T (planeDir l) := by
  have dec : ξ = ∑ l : Fin 2, ξ l • planeDir l := by
    ext i
    fin_cases i <;> simp [planeDir, Fin.sum_univ_two, EuclideanSpace.single_apply]
  conv_lhs => rw [dec]
  rw [map_sum]
  exact Finset.sum_congr rfl fun l _ => T.map_smul _ _

/-! ### Linearity of the components -/

theorem components_zero (H : Cover a) (i : Fin H.count) (j : Fin H.dim) (y : PlaneCoord) :
    H.components (fun _ => 0) i j y = 0 :=
  (congrArg (fun v => H.frame v j) (chartD H i y).map_zero).trans (congrFun H.frame.map_zero j)

theorem components_add (H : Cover a)
    (s t : ∀ z : a.domain.curve.N, TangentSpace 𝓘(ℝ, V) (a.u (a.domain.curve.ν z)))
    (i : Fin H.count) (j : Fin H.dim) (y : PlaneCoord) :
    H.components (fun z => s z + t z) i j y = H.components s i j y + H.components t i j y :=
  (congrArg (fun v => H.frame v j) ((chartD H i y).map_add _ _)).trans
    (congrFun (H.frame.map_add _ _) j)

theorem components_smul (H : Cover a) (c : ℝ)
    (s : ∀ z : a.domain.curve.N, TangentSpace 𝓘(ℝ, V) (a.u (a.domain.curve.ν z)))
    (i : Fin H.count) (j : Fin H.dim) (y : PlaneCoord) :
    H.components (fun z => c • s z) i j y = c * H.components s i j y :=
  (congrArg (fun v => H.frame v j) ((chartD H i y).map_smul c _)).trans
    (congrFun (H.frame.map_smul c _) j)

theorem sob_zero (H : Cover a) (k : ℕ) (p : ℝ) : H.sobolev k p (fun _ _ _ => 0) := fun i _ =>
  ⟨⟨_, Impl.SobolevChartBanach.zeroJet (H.core i) k (ENNReal.ofReal p)⟩, continuousOn_const⟩

theorem sob_add (H : Cover a) (k : ℕ) (p : ℝ) (hp : IsSobolevExponent (ENNReal.ofReal p))
    {f h : Fin H.count → Fin H.dim → PlaneCoord → ℝ} (hf : H.sobolev k p f)
    (hh : H.sobolev k p h) : H.sobolev k p (fun i j y => f i j y + h i j y) := by
  intro i j
  obtain ⟨F, hF⟩ := (hf i j).1
  obtain ⟨G, hG⟩ := (hh i j).1
  exact ⟨⟨_, Impl.SobolevChartBanach.addJet (H.core i) (H.isOpen i) k _ hp _ _ F G hF hG⟩,
    (hf i j).2.add (hh i j).2⟩

theorem sob_smul (H : Cover a) (k : ℕ) (p : ℝ) (c : ℝ)
    {f : Fin H.count → Fin H.dim → PlaneCoord → ℝ} (hf : H.sobolev k p f) :
    H.sobolev k p (fun i j y => c * f i j y) := by
  intro i j
  obtain ⟨F, hF⟩ := (hf i j).1
  exact ⟨⟨_, Impl.SobolevChartBanach.smulJet (H.core i) k _ c _ F hF⟩,
    continuousOn_const.mul (hf i j).2⟩

theorem sob_congr (H : Cover a) (k : ℕ) (p : ℝ)
    {f h : Fin H.count → Fin H.dim → PlaneCoord → ℝ} (i : Fin H.count) (j : Fin H.dim)
    (hf : IsChartSobolev (H.core i) k (ENNReal.ofReal p) (f i j) ∧
      ContinuousOn (f i j) (H.core i)) (e : Set.EqOn (h i j) (f i j) (H.core i)) :
    IsChartSobolev (H.core i) k (ENNReal.ofReal p) (h i j) ∧
      ContinuousOn (h i j) (H.core i) := by
  obtain ⟨G, hG⟩ := hf.1
  refine ⟨⟨G, (hasChartWeakJet_congr ?_ G).mp hG⟩, hf.2.congr e⟩
  filter_upwards [MeasureTheory.ae_restrict_mem (H.isOpen i).measurableSet] with y hy
  exact (e hy).symm

/-! ### The source space -/

def sourceSub (H : Cover a) (k : ℕ) (p : ℝ) (hp : IsSobolevExponent (ENNReal.ofReal p)) :
    Submodule ℝ (Directions a) where
  carrier := {v | H.sobolev k p (H.source v)}
  zero_mem' := by
    show H.sobolev k p (H.source (0 : Directions a))
    have e : H.source (0 : Directions a) = fun _ _ _ => 0 :=
      funext fun i => funext fun j => funext fun y => components_zero H i j y
    rw [e]
    exact sob_zero H k p
  add_mem' := by
    intro v w hv hw
    show H.sobolev k p (H.source (v + w))
    have e : H.source (v + w) = fun i j y => H.source v i j y + H.source w i j y :=
      funext fun i => funext fun j => funext fun y => components_add H _ _ i j y
    rw [e]
    exact sob_add H k p hp hv hw
  smul_mem' := by
    intro c v hv
    show H.sobolev k p (H.source (c • v))
    have e : H.source (c • v) = fun i j y => c * H.source v i j y :=
      funext fun i => funext fun j => funext fun y => components_smul H c _ i j y
    rw [e]
    exact sob_smul H k p c hv

/-- The source vector space, without the product topology. -/
def Source (H : Cover a) (k : ℕ) (p : ℝ) (hp : IsSobolevExponent (ENNReal.ofReal p)) : Type :=
  ↥(sourceSub H k p hp)

variable (H : Cover a) (k : ℕ) (p : ℝ) (hp : IsSobolevExponent (ENNReal.ofReal p))

instance : AddCommGroup (Source H k p hp) :=
  inferInstanceAs (AddCommGroup ↥(sourceSub H k p hp))

instance : Module ℝ (Source H k p hp) :=
  inferInstanceAs (Module ℝ ↥(sourceSub H k p hp))

def sourceVal : Source H k p hp →ₗ[ℝ] Directions a := (sourceSub H k p hp).subtype

def sourceMk (s : Directions a) (hs : H.sobolev k p (H.source s)) : Source H k p hp :=
  show ↥(sourceSub H k p hp) from ⟨s, hs⟩

theorem sourceVal_mem (v : Source H k p hp) :
    H.sobolev k p (H.source (sourceVal H k p hp v)) :=
  (show ↥(sourceSub H k p hp) from v).2

theorem sourceVal_eq_zero (v : Source H k p hp) (h : sourceVal H k p hp v = 0) : v = 0 := by
  apply (sourceSub H k p hp).injective_subtype
  exact h.trans (map_zero (sourceSub H k p hp).subtype).symm

def sourceFamily [FiniteDimensional ℝ V] :
    ChartFamily (Source H k p hp) (Fin H.count × Fin H.dim) (fun c => H.core c.1) k
      (ENNReal.ofReal p) where
  isOpen c := H.isOpen c.1
  exp := hp
  T :=
    { toFun := fun v c => H.source (sourceVal H k p hp v) c.1 c.2
      map_add' := fun v w => by
        funext c y
        show H.source (sourceVal H k p hp (v + w)) c.1 c.2 y =
          H.source (sourceVal H k p hp v) c.1 c.2 y + H.source (sourceVal H k p hp w) c.1 c.2 y
        rw [(sourceVal H k p hp).map_add]
        exact components_add H _ _ c.1 c.2 y
      map_smul' := fun r v => by
        funext c y
        show H.source (sourceVal H k p hp (r • v)) c.1 c.2 y =
          r * H.source (sourceVal H k p hp v) c.1 c.2 y
        rw [(sourceVal H k p hp).map_smul]
        exact components_smul H r _ c.1 c.2 y }
  sob v c := (sourceVal_mem H k p hp v c.1 c.2).1
  cont v c := (sourceVal_mem H k p hp v c.1 c.2).2
  inj v hv := by
    refine sourceVal_eq_zero H k p hp v (funext fun c => ?_)
    obtain ⟨z, rfl⟩ := a.domain.curve.ν_surjective c
    obtain ⟨i, hz, hy⟩ := H.covers z
    have h0 : chartD H i (H.coord i z)
        (sourceVal H k p hp v (a.domain.curve.ν ((H.coord i).symm (H.coord i z)))) = 0 := by
      apply H.frame.injective
      rw [H.frame.map_zero]
      funext j
      exact hv (i, j) hy
    have h1 : sourceVal H k p hp v (a.domain.curve.ν ((H.coord i).symm (H.coord i z))) = 0 :=
      chartD_injective H i hy (h0.trans (chartD H i (H.coord i z)).map_zero.symm)
    rw [(H.coord i).left_inv hz] at h1
    exact h1
  closed v f hf hfc hlim := by
    have conv : ∀ (i : Fin H.count) (y : PlaneCoord), y ∈ H.core i →
        ∃ l : V, Tendsto (fun n => (sourceVal H k p hp (v n)
            (a.domain.curve.ν ((H.coord i).symm y)) : V)) atTop (𝓝 l) ∧
          ∀ j, H.frame (chartD H i y l) j = f (i, j) y := fun i y hy =>
      chart_limit H i hy _ (fun j => f (i, j) y) (fun j => hlim (i, j) y hy)
    let w : Directions a := fun c =>
      (limUnder atTop (fun n => (sourceVal H k p hp (v n) c : V)) : V)
    have key : ∀ i j, Set.EqOn (H.source w i j) (f (i, j)) (H.core i) := by
      intro i j y hy
      obtain ⟨l, hl, hl'⟩ := conv i y hy
      have e : (w (a.domain.curve.ν ((H.coord i).symm y)) : V) = l := hl.limUnder_eq
      exact (congrArg (fun t : V => H.frame (chartD H i y t) j) e).trans (hl' j)
    have mem : H.sobolev k p (H.source w) := fun i j =>
      sob_congr H k p (f := fun i j => f (i, j)) i j ⟨hf (i, j), hfc (i, j)⟩ (key i j)
    exact ⟨sourceMk H k p hp w mem, fun c => key c.1 c.2⟩

/-! ### The target space -/

theorem form_zero : Form a (0 : NormalizedSections J a.domain a.u) := by
  intro z
  refine ⟨⟨0, rfl⟩, fun v => ?_⟩
  exact (neg_zero.symm.trans
    (congrArg Neg.neg (J.ac.endo (a.u (a.domain.curve.ν z))).map_zero.symm))

theorem form_add {η θ : NormalizedSections J a.domain a.u} (hη : Form a η) (hθ : Form a θ) :
    Form a (η + θ) := by
  intro z
  obtain ⟨⟨L, hL⟩, h⟩ := hη z
  obtain ⟨⟨M, hM⟩, h'⟩ := hθ z
  refine ⟨⟨L + M, funext fun w => ?_⟩, fun v => ?_⟩
  · exact congrArg₂ (· + ·) (congrFun hL w) (congrFun hM w)
  · refine (congrArg₂ (· + ·) (h v) (h' v)).trans ?_
    exact (neg_add _ _).symm.trans
      (congrArg Neg.neg ((J.ac.endo (a.u (a.domain.curve.ν z))).map_add _ _).symm)

theorem form_smul (c : ℝ) {η : NormalizedSections J a.domain a.u} (hη : Form a η) :
    Form a (c • η) := by
  intro z
  obtain ⟨⟨L, hL⟩, h⟩ := hη z
  refine ⟨⟨c • L, funext fun w => ?_⟩, fun v => ?_⟩
  · exact congrArg (fun t => c • t) (congrFun hL w)
  · refine (congrArg (fun t => c • t) (h v)).trans ?_
    exact (smul_neg _ _).trans
      (congrArg Neg.neg ((J.ac.endo (a.u (a.domain.curve.ν z))).map_smul c _).symm)

/-- Evaluation of a one form on a fixed complex tangent coordinate. -/
def pair (η : NormalizedSections J a.domain a.u) (e : ℂ) :
    ∀ z : a.domain.curve.N, TangentSpace 𝓘(ℝ, V) (a.u (a.domain.curve.ν z)) := fun z => η z e

theorem target_eq (η : NormalizedSections J a.domain a.u) (l : Fin 2) (i : Fin H.count)
    (j : Fin H.dim) (y : PlaneCoord) :
    H.target η l i j y = H.components (pair η (coordD H i y (planeDir l))) i j y := rfl

theorem target_zero (l : Fin 2) :
    H.target (0 : NormalizedSections J a.domain a.u) l = fun _ _ _ => 0 :=
  funext fun i => funext fun j => funext fun y => components_zero H i j y

theorem target_add (η θ : NormalizedSections J a.domain a.u) (l : Fin 2) :
    H.target (η + θ) l = fun i j y => H.target η l i j y + H.target θ l i j y :=
  funext fun i => funext fun j => funext fun y =>
    components_add H (pair η (coordD H i y (planeDir l)))
      (pair θ (coordD H i y (planeDir l))) i j y

theorem target_smul (c : ℝ) (η : NormalizedSections J a.domain a.u) (l : Fin 2) :
    H.target (c • η) l = fun i j y => c * H.target η l i j y :=
  funext fun i => funext fun j => funext fun y =>
    components_smul H c (pair η (coordD H i y (planeDir l))) i j y

def targetSub : Submodule ℝ (NormalizedSections J a.domain a.u) where
  carrier := {η | Form a η ∧ ∀ l, H.sobolev (k - 1) p (H.target η l)}
  zero_mem' := by
    refine ⟨form_zero, fun l => ?_⟩
    rw [target_zero]
    exact sob_zero H _ p
  add_mem' := by
    intro η θ hη hθ
    refine ⟨form_add hη.1 hθ.1, fun l => ?_⟩
    rw [target_add]
    exact sob_add H _ p hp (hη.2 l) (hθ.2 l)
  smul_mem' := by
    intro c η hη
    refine ⟨form_smul c hη.1, fun l => ?_⟩
    rw [target_smul]
    exact sob_smul H _ p c (hη.2 l)

/-- The target vector space. -/
def Target (H : Cover a) (k : ℕ) (p : ℝ) (hp : IsSobolevExponent (ENNReal.ofReal p)) : Type :=
  ↥(targetSub H k p hp)

instance : AddCommGroup (Target H k p hp) :=
  inferInstanceAs (AddCommGroup ↥(targetSub H k p hp))

instance : Module ℝ (Target H k p hp) :=
  inferInstanceAs (Module ℝ ↥(targetSub H k p hp))

def targetVal : Target H k p hp →ₗ[ℝ] NormalizedSections J a.domain a.u :=
  (targetSub H k p hp).subtype

def targetMk (η : NormalizedSections J a.domain a.u)
    (hη : Form a η ∧ ∀ l, H.sobolev (k - 1) p (H.target η l)) : Target H k p hp :=
  show ↥(targetSub H k p hp) from ⟨η, hη⟩

theorem targetVal_mem (v : Target H k p hp) :
    Form a (targetVal H k p hp v) ∧
      ∀ l, H.sobolev (k - 1) p (H.target (targetVal H k p hp v) l) :=
  (show ↥(targetSub H k p hp) from v).2

theorem targetVal_eq_zero (v : Target H k p hp) (h : targetVal H k p hp v = 0) : v = 0 := by
  apply (targetSub H k p hp).injective_subtype
  exact h.trans (map_zero (targetSub H k p hp).subtype).symm

def targetFamily [FiniteDimensional ℝ V] :
    ChartFamily (Target H k p hp) (Fin 2 × Fin H.count × Fin H.dim) (fun c => H.core c.2.1)
      (k - 1) (ENNReal.ofReal p) where
  isOpen c := H.isOpen c.2.1
  exp := hp
  T :=
    { toFun := fun v c => H.target (targetVal H k p hp v) c.1 c.2.1 c.2.2
      map_add' := fun v w => by
        funext c y
        show H.target (targetVal H k p hp (v + w)) c.1 c.2.1 c.2.2 y =
          H.target (targetVal H k p hp v) c.1 c.2.1 c.2.2 y +
            H.target (targetVal H k p hp w) c.1 c.2.1 c.2.2 y
        rw [(targetVal H k p hp).map_add, target_add]
      map_smul' := fun r v => by
        funext c y
        show H.target (targetVal H k p hp (r • v)) c.1 c.2.1 c.2.2 y =
          r * H.target (targetVal H k p hp v) c.1 c.2.1 c.2.2 y
        rw [(targetVal H k p hp).map_smul, target_smul] }
  sob v c := ((targetVal_mem H k p hp v).2 c.1 c.2.1 c.2.2).1
  cont v c := ((targetVal_mem H k p hp v).2 c.1 c.2.1 c.2.2).2
  inj v hv := by
    refine targetVal_eq_zero H k p hp v (funext fun z => funext fun w => ?_)
    obtain ⟨i, hz, hy⟩ := H.covers z
    obtain ⟨L, hL⟩ := ((targetVal_mem H k p hp v).1 z).1
    have h0 : ∀ l, targetVal H k p hp v ((H.coord i).symm (H.coord i z))
        (coordD H i (H.coord i z) (planeDir l)) = 0 := by
      intro l
      refine chartD_injective H i hy (Eq.trans ?_ (chartD H i (H.coord i z)).map_zero.symm)
      apply H.frame.injective
      rw [H.frame.map_zero]
      funext j
      exact hv (l, i, j) hy
    rw [(H.coord i).left_inv hz] at h0
    obtain ⟨ξ, hξ⟩ : ∃ ξ : PlaneCoord, coordD H i (H.coord i z) ξ = (w : ℂ) :=
      coordD_surjective H i hy w
    let T : PlaneCoord →ₗ[ℝ] V :=
      (show ℂ →ₗ[ℝ] V from L).comp (coordD H i (H.coord i z) : PlaneCoord →ₗ[ℝ] ℂ)
    have hT : ∀ l : Fin 2, T (planeDir l) = 0 := fun l => (congrFun hL _).symm.trans (h0 l)
    have hTξ : T ξ = 0 := by
      rw [plane_expand T ξ]
      exact Finset.sum_eq_zero fun l _ => by rw [hT l, smul_zero]
    exact (congrFun hL w).trans ((congrArg (show ℂ →ₗ[ℝ] V from L) hξ).symm.trans hTξ)
  closed v f hf hfc hlim := by
    have conv : ∀ (i : Fin H.count) (y : PlaneCoord), y ∈ H.core i → ∀ u : ℂ,
        ∃ l : V, Tendsto (fun n => (targetVal H k p hp (v n) ((H.coord i).symm y) u : V))
          atTop (𝓝 l) := by
      intro i y hy u
      obtain ⟨ξ, rfl⟩ := coordD_surjective H i hy u
      have base : ∀ l : Fin 2, ∃ m : V,
          Tendsto (fun n => (targetVal H k p hp (v n) ((H.coord i).symm y)
            (coordD H i y (planeDir l)) : V)) atTop (𝓝 m) ∧
          ∀ j, H.frame (chartD H i y m) j = f (l, i, j) y := fun l =>
        chart_limit H i hy _ (fun j => f (l, i, j) y) (fun j => hlim (l, i, j) y hy)
      choose m hm _ using base
      refine ⟨∑ l, ξ l • m l, ?_⟩
      refine (tendsto_finset_sum Finset.univ fun l _ => (hm l).const_smul (ξ l)).congr
        fun n => ?_
      obtain ⟨L, hL⟩ := ((targetVal_mem H k p hp (v n)).1 ((H.coord i).symm y)).1
      have e : ∀ u : ℂ, (targetVal H k p hp (v n) ((H.coord i).symm y) u : V) =
          (show ℂ →ₗ[ℝ] V from L) u := fun u => congrFun hL u
      simp only [e]
      exact (plane_expand ((show ℂ →ₗ[ℝ] V from L).comp
        (coordD H i y : PlaneCoord →ₗ[ℝ] ℂ)) ξ).symm
    have conv' : ∀ (z : a.domain.curve.N) (u : ℂ),
        ∃ l : V, Tendsto (fun n => (targetVal H k p hp (v n) z u : V)) atTop (𝓝 l) := by
      intro z u
      obtain ⟨i, hz, hy⟩ := H.covers z
      have := conv i (H.coord i z) hy u
      rwa [(H.coord i).left_inv hz] at this
    let η : NormalizedSections J a.domain a.u := fun z u =>
      (limUnder atTop (fun n => (targetVal H k p hp (v n) z u : V)) : V)
    have limV : ∀ (z : a.domain.curve.N) (u : ℂ),
        Tendsto (fun n => (targetVal H k p hp (v n) z u : V)) atTop (𝓝 (η z u : V)) :=
      fun z u => tendsto_nhds_limUnder (conv' z u)
    have form : Form a η := by
      intro z
      have hn : ∀ n, ∃ L : ℂ →ₗ[ℝ] V, ∀ u : ℂ, (targetVal H k p hp (v n) z u : V) = L u := by
        intro n
        obtain ⟨L, hL⟩ := ((targetVal_mem H k p hp (v n)).1 z).1
        exact ⟨show ℂ →ₗ[ℝ] V from L, fun u => congrFun hL u⟩
      choose L hL using hn
      let M : ℂ →ₗ[ℝ] V :=
        { toFun := fun u => (η z u : V)
          map_add' := fun u₁ u₂ => by
            refine tendsto_nhds_unique (limV z _)
              (((limV z u₁).add (limV z u₂)).congr fun n => ?_)
            rw [hL n, hL n, hL n, (L n).map_add]
          map_smul' := fun c u => by
            refine tendsto_nhds_unique (limV z _) (((limV z u).const_smul c).congr fun n => ?_)
            rw [hL n, hL n, (L n).map_smul] }
      refine ⟨⟨M, rfl⟩, fun u => ?_⟩
      let E : V →L[ℝ] V := J.ac.endo (a.u (a.domain.curve.ν z))
      refine tendsto_nhds_unique (limV z _) ?_
      refine (((E.continuous.tendsto _).comp (limV z u)).neg).congr fun n => ?_
      exact (((targetVal_mem H k p hp (v n)).1 z).2 u).symm
    have key : ∀ l i j, Set.EqOn (H.target η l i j) (f (l, i, j)) (H.core i) := by
      intro l i j y hy
      have h1 : Tendsto (fun n => H.target (targetVal H k p hp (v n)) l i j y) atTop
          (𝓝 (H.target η l i j y)) := by
        have cont : Continuous fun t : V => H.frame (chartD H i y t) j :=
          (continuous_apply j).comp (H.frame.continuous.comp (chartD H i y).continuous)
        exact (cont.tendsto _).comp (limV ((H.coord i).symm y) (coordD H i y (planeDir l)))
      exact tendsto_nhds_unique h1 (hlim (l, i, j) y hy)
    have mem : Form a η ∧ ∀ l, H.sobolev (k - 1) p (H.target η l) :=
      ⟨form, fun l i j => sob_congr H (k - 1) p (f := fun i j => f (l, i, j)) i j
        ⟨hf (l, i, j), hfc (l, i, j)⟩ (key l i j)⟩
    exact ⟨targetMk H k p hp η mem, fun c => key c.1 c.2.1 c.2.2⟩

end Impl

open Impl

/-- A Banach model of the source and target of the vertical operator exists for every cover. -/
theorem exists_model (a : ThickenedMap J β α) (H : Cover a) (k : ℕ) (p : ℝ)
    (h : EL.evaluationOrder k 1 p) : ∃ M : Model a k p, M.H = H := by
  haveI : FiniteDimensional ℝ V := W.symp.finite
  have hp1 : 1 < p := h.1
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have hp : IsSobolevExponent (ENNReal.ofReal p) :=
    ⟨ENNReal.one_lt_ofReal.2 hp1, ENNReal.ofReal_lt_top⟩
  have h2 : 2 < ((k : ℝ) - 1) * p := by simpa using h.2
  have hk1 : 1 ≤ k := by
    by_contra hc
    have : k = 0 := by omega
    rw [this, Nat.cast_zero] at h2
    nlinarith
  have hU : ChartSobolevPointwiseCondition k 0 (ENNReal.ofReal p) := by
    show 2 < ((k : ℝ) - ((0 : ℕ) : ℝ)) * (ENNReal.ofReal p).toReal
    rw [ENNReal.toReal_ofReal hp0.le, Nat.cast_zero, sub_zero]
    nlinarith
  have hY : ChartSobolevPointwiseCondition (k - 1) 0 (ENNReal.ofReal p) := by
    show 2 < (((k - 1 : ℕ) : ℝ) - ((0 : ℕ) : ℝ)) * (ENNReal.ofReal p).toReal
    rw [ENNReal.toReal_ofReal hp0.le, Nat.cast_zero, sub_zero, Nat.cast_sub hk1, Nat.cast_one]
    exact h2
  have fin : ∀ i, Module.Finite ℝ (α i).E := fun i => by
    haveI := (α i).obstruction.finite
    haveI : Module.Finite ℝ (MonoidAlgebra ℝ (α i).family.Γ) :=
      inferInstanceAs (Module.Finite ℝ ((α i).family.Γ →₀ ℝ))
    exact Module.Finite.trans (MonoidAlgebra ℝ (α i).family.Γ) (α i).E
  haveI : FiniteDimensional ℝ (Coeff α) := Module.Finite.pi
  letI gU : NormedAddCommGroup (Source H k p hp) := (sourceFamily H k p hp).group
  letI sU : NormedSpace ℝ (Source H k p hp) := (sourceFamily H k p hp).space
  have cU : CompleteSpace (Source H k p hp) := (sourceFamily H k p hp).complete hU
  letI gY : NormedAddCommGroup (Target H k p hp) := (targetFamily H k p hp).group
  letI sY : NormedSpace ℝ (Target H k p hp) := (targetFamily H k p hp).space
  have cY : CompleteSpace (Target H k p hp) := (targetFamily H k p hp).complete hY
  refine ⟨{ order := h, H := H, U := Source H k p hp, un := gU, us := sU, uc := cU,
            E := Fin (Module.finrank ℝ (Coeff α)) → ℝ, en := inferInstance, es := inferInstance,
            ef := inferInstance, coeff := (Module.finBasis ℝ (Coeff α)).equivFun.symm,
            Y := Target H k p hp, yn := gY, ys := sY, yc := cY,
            ξ := sourceVal H k p hp, η := targetVal H k p hp,
            source := ?_, target := ?_, snorm := ?_, tnorm := ?_ }, rfl⟩
  · intro s
    constructor
    · rintro ⟨v, rfl⟩
      exact sourceVal_mem H k p hp v
    · intro hs
      exact ⟨sourceMk H k p hp s hs, rfl⟩
  · intro s
    constructor
    · rintro ⟨w, rfl⟩
      exact targetVal_mem H k p hp w
    · intro hs
      exact ⟨targetMk H k p hp s hs, rfl⟩
  · intro v
    exact Fintype.sum_prod_type (fun c : Fin H.count × Fin H.dim =>
      chartSobolevNorm (H.core c.1) k (ENNReal.ofReal p)
        (H.source (sourceVal H k p hp v) c.1 c.2))
  · intro w
    refine (Fintype.sum_prod_type (fun c : Fin 2 × Fin H.count × Fin H.dim =>
      chartSobolevNorm (H.core c.2.1) (k - 1) (ENNReal.ofReal p)
        (H.target (targetVal H k p hp w) c.1 c.2.1 c.2.2))).trans ?_
    exact Finset.sum_congr rfl fun l _ => Fintype.sum_prod_type
      (fun c : Fin H.count × Fin H.dim => chartSobolevNorm (H.core c.1) (k - 1)
        (ENNReal.ofReal p) (H.target (targetVal H k p hp w) l c.1 c.2))

end ImplicitAtlas.Full.GW.Vertical

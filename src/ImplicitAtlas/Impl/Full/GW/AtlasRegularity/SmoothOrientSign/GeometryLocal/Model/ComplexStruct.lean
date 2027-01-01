import ImplicitAtlas.Specs.Full.GW.SmoothOrientGeometryLocalStages
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.ClosedRange.LinearizedEstimateAux

/-!
Complex structures `J_U`, `K₀`, and `J₀` on a vertical model `M : Vertical.Model a k p`:
- `components_J_eq`: on `coverFitSet M.H i`, pointwise multiplication by `J.ac.endo` acts on
  `M.H.components` via the smooth matrix `jMat M i`.
- `modelSourceComplexStruct`, `modelTargetComplexStruct`, `modelProductComplexStruct`.
- `exists_source_J_low_norm_bound`: `W^{k-1, p}` norm bound for `J_U`.
-/

noncomputable section
set_option maxHeartbeats 800000

open scoped Manifold ContDiff ENNReal Topology BigOperators
open Set Filter Metric
open ImplicitAtlas.Full ImplicitAtlas.Full.EL ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.EL.Impl.SobolevChartCalculus
open ImplicitAtlas.Full.GW.SmoothOrient.IndexFrame
open ImplicitAtlas.Full.GW.SmoothOrient.IndexFrame.GeometryLocalStages
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.HighOrder.Dbar
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.ClosedRange
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.PathIndependence.GaugeSign

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientSign.GeometryLocal.Model

section ComplexStruct

variable {g n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace V X] {W : ClosedSymplectic V X}
  {atlas : ThickeningAtlas} {J : TameJ W} {β : H₂ X}
  {ι : Type} [Fintype ι] {α : ι → ThickeningDatum g n atlas J}
  {a : ThickenedMap J β α} {k : ℕ} {p : ℝ}

/-- Pointwise multiplication by `J.ac.endo` acts on `M.H.components` via `jMat M i` on
`coverFitSet M.H i`. -/
theorem components_J_eq (M : Vertical.Model a k p)
    (s : ∀ z : a.domain.curve.N, TangentSpace 𝓘(ℝ, V) (a.u (a.domain.curve.ν z)))
    (i : Fin M.H.count) (j : Fin M.H.dim) {y : PlaneCoord} (hy : y ∈ coverFitSet M.H i) :
    M.H.components (fun z => J.ac.endo (a.u (a.domain.curve.ν z)) (s z)) i j y =
      ∑ j' : Fin M.H.dim, jMat M i y j j' * M.H.components s i j' y := by
  letI := J.ac.manifold
  haveI : IsManifold 𝓘(ℝ, V) ∞ X := W.symp.manifold
  haveI : IsManifold 𝓘(ℝ, V) 1 X := IsManifold.of_le (n := ∞) (mod_cast le_top)
  set z := (M.H.coord i).symm y
  set x := a.u (a.domain.curve.ν z)
  have hx : x ∈ (chartAt V (M.H.center i)).source := hy.2
  have hmd1 : MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V (M.H.center i)) x :=
    ((mdifferentiable_chart (I := 𝓘(ℝ, V)) (M.H.center i)).1 x hx).mdifferentiableAt
      ((chartAt V (M.H.center i)).open_source.mem_nhds hx)
  have hmd2 : MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V (M.H.center i)).symm
      ((chartAt V (M.H.center i)) x) :=
    ((mdifferentiable_chart (I := 𝓘(ℝ, V)) (M.H.center i)).2 _
      ((chartAt V (M.H.center i)).map_source hx)).mdifferentiableAt
      ((chartAt V (M.H.center i)).open_target.mem_nhds ((chartAt V (M.H.center i)).map_source hx))
  have hinv_l : (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V (M.H.center i)).symm
        ((chartAt V (M.H.center i)) x)).comp
      (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V (M.H.center i)) x) = ContinuousLinearMap.id ℝ _ := by
    have hcomp := mfderiv_comp x hmd2 hmd1
    have hev : ((chartAt V (M.H.center i)).symm ∘ chartAt V (M.H.center i)) =ᶠ[𝓝 x] id :=
      Filter.eventually_of_mem ((chartAt V (M.H.center i)).open_source.mem_nhds hx) fun z' hz' =>
        (chartAt V (M.H.center i)).left_inv hz'
    rw [← hcomp, hev.mfderiv_eq, mfderiv_id]
  set w : V := mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V (M.H.center i)) x (s z)
  have hsz : mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V (M.H.center i)).symm
      ((chartAt V (M.H.center i)) x) w = s z := DFunLike.congr_fun hinv_l (s z)
  have hdec : w = ∑ j' : Fin M.H.dim, M.H.frame w j' • M.H.frame.symm (Pi.single j' 1) := by
    apply M.H.frame.injective; ext l'; simp [map_sum, map_smul, Pi.single_apply]
  have hJE : mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V (M.H.center i)) x (J.ac.endo x (s z)) =
      jEndoChart M i y w := by unfold jEndoChart; dsimp only; rw [hsz]
  have hlin : jEndoChart M i y w =
      ∑ j' : Fin M.H.dim, M.H.frame w j' • jEndoChart M i y (M.H.frame.symm (Pi.single j' 1)) := by
    conv_lhs => rw [hdec]
    simp only [jEndoChart, map_sum, map_smul]
  change M.H.frame (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V (M.H.center i)) x (J.ac.endo x (s z))) j = _
  rw [hJE, hlin, map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun j' _ => ?_
  rw [map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]; rfl

theorem xi_injective (M : Vertical.Model a k p) : Function.Injective M.ξ := by
  intro v₁ v₂ h
  apply sub_eq_zero.mp; apply norm_eq_zero.mp
  rw [M.snorm, map_sub, h, sub_self]
  simpa only [map_zero, norm_zero] using (M.snorm 0).symm

theorem eta_injective (M : Vertical.Model a k p) : Function.Injective M.η := by
  intro y₁ y₂ h
  apply sub_eq_zero.mp; apply norm_eq_zero.mp
  rw [M.tnorm, map_sub, h, sub_self]
  simpa only [map_zero, norm_zero] using (M.tnorm 0).symm

/-- Smooth matrix multiplication by `jMat` preserves `M.H.sobolev m p` and is bounded in
`M.H.norm m p`. -/
private theorem exists_jMat_cover_bound (M : Vertical.Model a k p) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : Fin M.H.count → Fin M.H.dim → PlaneCoord → ℝ,
      M.H.sobolev m p f →
      M.H.sobolev m p (fun i j y => ∑ j' : Fin M.H.dim, jMat M i y j j' * f i j' y) ∧
      M.H.norm m p (fun i j y => ∑ j' : Fin M.H.dim, jMat M i y j j' * f i j' y) ≤
        C * M.H.norm m p f := by
  classical
  let hp := Coords.sobolevExponent M
  have hmul : ∀ (i : Fin M.H.count) (j j' : Fin M.H.dim),
      ∃ Cij : ℝ, 0 < Cij ∧ ∀ g : PlaneCoord → ℝ,
        IsChartSobolev (M.H.core i) m (ENNReal.ofReal p) g →
        IsChartSobolev (M.H.core i) m (ENNReal.ofReal p) (fun y => jMat M i y j j' * g y) ∧
        chartSobolevNorm (M.H.core i) m (ENNReal.ofReal p) (fun y => jMat M i y j j' * g y) ≤
          Cij * chartSobolevNorm (M.H.core i) m (ENNReal.ofReal p) g := fun i j j' =>
    exists_scalar_mul_bound (isOpen_coverFitSet M.H i) (M.H.isOpen i)
      (relCompact_core_fitSet M.H i)
      (fun r => (contDiffOn_pi.1 ((contDiffOn_pi.1 (contDiffOn_jMat M i r)) j)) j') hp
  choose Cij hCij_pos hCij_bd using hmul
  let C : ℝ := ∑ i : Fin M.H.count, ∑ j : Fin M.H.dim, ∑ j' : Fin M.H.dim, Cij i j j'
  have hC_nn : 0 ≤ C := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
    Finset.sum_nonneg fun j' _ => (hCij_pos i j j').le
  refine ⟨C, hC_nn, fun f hf => ?_⟩
  have hsob_term := fun i j j' => hCij_bd i j j' (f i j') (hf i j').1
  have hsob_sum := fun i j => chartSobolev_sum Finset.univ (M.H.isOpen i) hp
    fun j' _ => (hsob_term i j j').1
  have hcont : ∀ i j, ContinuousOn
      (fun y => ∑ j' : Fin M.H.dim, jMat M i y j j' * f i j' y) (M.H.core i) := fun i j =>
    continuousOn_finset_sum Finset.univ fun j' _ =>
      (((contDiffOn_pi.1 ((contDiffOn_pi.1 (contDiffOn_jMat M i 0)) j)) j').continuousOn.mono
        (subset_closure.trans (relCompact_core_fitSet M.H i).2)).mul (hf i j').2
  refine ⟨fun i j => ⟨(hsob_sum i j).1, hcont i j⟩, ?_⟩
  have hle_norm : ∀ i j',
      chartSobolevNorm (M.H.core i) m (ENNReal.ofReal p) (f i j') ≤ M.H.norm m p f := by
    intro i j'
    unfold Cover.norm
    have h1 : chartSobolevNorm (M.H.core i) m (ENNReal.ofReal p) (f i j') ≤
        ∑ j'' : Fin M.H.dim, chartSobolevNorm (M.H.core i) m (ENNReal.ofReal p) (f i j'') :=
      Finset.single_le_sum (f := fun j'' => chartSobolevNorm (M.H.core i) m (ENNReal.ofReal p) (f i j''))
        (fun _ _ => ENNReal.toReal_nonneg) (Finset.mem_univ j')
    have h2 : ∑ j'' : Fin M.H.dim, chartSobolevNorm (M.H.core i) m (ENNReal.ofReal p) (f i j'') ≤
        ∑ i' : Fin M.H.count, ∑ j'' : Fin M.H.dim,
          chartSobolevNorm (M.H.core i') m (ENNReal.ofReal p) (f i' j'') :=
      Finset.single_le_sum (f := fun i' => ∑ j'' : Fin M.H.dim,
        chartSobolevNorm (M.H.core i') m (ENNReal.ofReal p) (f i' j''))
        (fun _ _ => Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg) (Finset.mem_univ i)
    exact h1.trans h2
  unfold Cover.norm
  calc ∑ i : Fin M.H.count, ∑ j : Fin M.H.dim,
        chartSobolevNorm (M.H.core i) m (ENNReal.ofReal p)
          (fun y => ∑ j' : Fin M.H.dim, jMat M i y j j' * f i j' y)
      ≤ ∑ i : Fin M.H.count, ∑ j : Fin M.H.dim, ∑ j' : Fin M.H.dim,
          Cij i j j' * chartSobolevNorm (M.H.core i) m (ENNReal.ofReal p) (f i j') :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
          (hsob_sum i j).2.trans (Finset.sum_le_sum fun j' _ => (hsob_term i j j').2)
    _ ≤ ∑ i : Fin M.H.count, ∑ j : Fin M.H.dim, ∑ j' : Fin M.H.dim, Cij i j j' * M.H.norm m p f :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun j' _ =>
          mul_le_mul_of_nonneg_left (hle_norm i j') (hCij_pos i j j').le
    _ = C * M.H.norm m p f := by simp only [C, Finset.sum_mul]

/-- `Cover.sobolev` and `Cover.norm` transfer across functions agreeing on each `M.H.core i`. -/
private theorem cover_sobolev_of_congr (M : Vertical.Model a k p) (m : ℕ)
    (f g : Fin M.H.count → Fin M.H.dim → PlaneCoord → ℝ)
    (heq : ∀ i j, ∀ y ∈ M.H.core i, f i j y = g i j y) (hg : M.H.sobolev m p g) :
    M.H.sobolev m p f ∧ M.H.norm m p f = M.H.norm m p g := by
  let hp := Coords.sobolevExponent M
  have h1 : ∀ i j, IsChartSobolev (M.H.core i) m (ENNReal.ofReal p) (f i j) ∧
      chartSobolevNorm (M.H.core i) m (ENNReal.ofReal p) (f i j) =
        chartSobolevNorm (M.H.core i) m (ENNReal.ofReal p) (g i j) := by
    intro i j
    have hae : g i j =ᵐ[MeasureTheory.volume.restrict (M.H.core i)] f i j :=
      (MeasureTheory.ae_restrict_iff' (M.H.isOpen i).measurableSet).2
        (Filter.Eventually.of_forall fun y hy => (heq i j y hy).symm)
    have hinv := aeInvariant (M.H.core i) (M.H.isOpen i) m (ENNReal.ofReal p) hp _ _ hae (hg i j).1
    exact ⟨hinv.1, hinv.2.2.symm⟩
  refine ⟨fun i j => ⟨(h1 i j).1, (hg i j).2.congr fun y hy => heq i j y hy⟩, ?_⟩
  unfold Cover.norm
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => (h1 i j).2

/-- Continuous complex structure on `M.U` induced by pointwise `J.ac.endo`. -/
def modelSourceComplexStruct (M : Vertical.Model a k p) :
    { c : ContinuousComplexStruct M.U //
      ∀ v : M.U, ∀ x : a.domain.curve.C, M.ξ (c.J v) x = J.ac.endo (a.u x) (M.ξ v x) } := by
  classical
  have hbd_ex := exists_jMat_cover_bound M k
  let C := Classical.choose hbd_ex
  have hC_bd := (Classical.choose_spec hbd_ex).2
  have hex : ∀ v : M.U, ∃ v' : M.U,
      (∀ x : a.domain.curve.C, M.ξ v' x = J.ac.endo (a.u x) (M.ξ v x)) ∧ ‖v'‖ ≤ C * ‖v‖ := by
    intro v
    let s : Directions a := fun x => J.ac.endo (a.u x) (M.ξ v x)
    have heq : ∀ i j, ∀ y ∈ M.H.core i,
        M.H.source s i j y = ∑ j' : Fin M.H.dim, jMat M i y j j' * M.H.source (M.ξ v) i j' y :=
      fun i j y hy => components_J_eq M (fun z => M.ξ v (a.domain.curve.ν z)) i j
        ((relCompact_core_fitSet M.H i).2 (subset_closure hy))
    have hmul := hC_bd (M.H.source (M.ξ v)) ((M.source (M.ξ v)).1 ⟨v, rfl⟩)
    have hcongr := cover_sobolev_of_congr M k (M.H.source s) _ heq hmul.1
    obtain ⟨v', hv'⟩ := (M.source s).2 hcongr.1
    refine ⟨v', fun x => congrFun hv' x, ?_⟩
    rw [M.snorm v', hv', hcongr.2, M.snorm v]; exact hmul.2
  let f : M.U → M.U := fun v => Classical.choose (hex v)
  have hf_eq : ∀ v x, M.ξ (f v) x = J.ac.endo (a.u x) (M.ξ v x) :=
    fun v => (Classical.choose_spec (hex v)).1
  have hf_norm : ∀ v, ‖f v‖ ≤ C * ‖v‖ := fun v => (Classical.choose_spec (hex v)).2
  let fLin : M.U →ₗ[ℝ] M.U :=
    { toFun := f
      map_add' := fun v₁ v₂ => xi_injective M (by
        funext x; rw [hf_eq, map_add, map_add, Pi.add_apply, map_add, Pi.add_apply, hf_eq, hf_eq])
      map_smul' := fun r v => xi_injective M (by
        funext x; simp only [RingHom.id_apply, hf_eq, map_smul, Pi.smul_apply]) }
  let Jclm : M.U →L[ℝ] M.U := fLin.mkContinuous C hf_norm
  have hsq : ∀ v : M.U, Jclm (Jclm v) = -v := fun v => xi_injective M (by
    funext x; change M.ξ (f (f v)) x = M.ξ (-v) x
    rw [hf_eq, hf_eq, J.ac.sq, map_neg, Pi.neg_apply])
  let Jeq : M.U ≃L[ℝ] M.U :=
    { toLinearMap := Jclm.toLinearMap, invFun := fun v => -Jclm v
      left_inv := fun v => by simp [hsq], right_inv := fun v => by simp [hsq]
      continuous_toFun := Jclm.continuous, continuous_invFun := Jclm.continuous.neg }
  exact ⟨⟨Jeq, hsq⟩, hf_eq⟩

/-- Continuous complex structure on `M.Y` induced by pointwise `J.ac.endo`. -/
def modelTargetComplexStruct (M : Vertical.Model a k p) :
    { c : ContinuousComplexStruct M.Y //
      ∀ y : M.Y, ∀ z : a.domain.curve.N, ∀ w : TangentSpace 𝓘(ℝ, ℂ) z,
        M.η (c.J y) z w = J.ac.endo (a.u (a.domain.curve.ν z)) (M.η y z w) } := by
  classical
  have hbd_ex := exists_jMat_cover_bound M (k - 1)
  let C := Classical.choose hbd_ex
  have hC_bd := (Classical.choose_spec hbd_ex).2
  have hex : ∀ y : M.Y, ∃ y' : M.Y,
      (∀ z w, M.η y' z w = J.ac.endo (a.u (a.domain.curve.ν z)) (M.η y z w)) ∧
      ‖y'‖ ≤ C * ‖y‖ := by
    intro y
    let s : NormalizedSections J a.domain a.u :=
      fun z w => J.ac.endo (a.u (a.domain.curve.ν z)) (M.η y z w)
    have hy_mem := (M.target (M.η y)).1 ⟨y, rfl⟩
    have hs_form : Form a s := fun z => by
      obtain ⟨⟨L, hL⟩, hant⟩ := hy_mem.1 z
      refine ⟨⟨(J.ac.endo (a.u (a.domain.curve.ν z))).toLinearMap.comp L, ?_⟩, fun v => ?_⟩
      · funext v; simp [s, hL]
      · simp only [s, hant, map_neg]
    have heq : ∀ l i j, ∀ y₀ ∈ M.H.core i,
        M.H.target s l i j y₀ =
          ∑ j' : Fin M.H.dim, jMat M i y₀ j j' * M.H.target (M.η y) l i j' y₀ :=
      fun l i j y₀ hy₀ => components_J_eq M
        (fun z => M.η y z (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (M.H.coord i).symm y₀ (planeDir l)))
        i j ((relCompact_core_fitSet M.H i).2 (subset_closure hy₀))
    have hmul := fun l => hC_bd (M.H.target (M.η y) l) (hy_mem.2 l)
    have hcongr := fun l => cover_sobolev_of_congr M (k - 1) (M.H.target s l) _ (heq l) (hmul l).1
    obtain ⟨y', hy'⟩ := (M.target s).2 ⟨hs_form, fun l => (hcongr l).1⟩
    refine ⟨y', fun z w => congrFun (congrFun hy' z) w, ?_⟩
    rw [M.tnorm y', hy', M.tnorm y, Finset.mul_sum]
    exact Finset.sum_le_sum fun l _ => by rw [(hcongr l).2]; exact (hmul l).2
  let f : M.Y → M.Y := fun y => Classical.choose (hex y)
  have hf_eq : ∀ y z w, M.η (f y) z w = J.ac.endo (a.u (a.domain.curve.ν z)) (M.η y z w) :=
    fun y => (Classical.choose_spec (hex y)).1
  have hf_norm : ∀ y, ‖f y‖ ≤ C * ‖y‖ := fun y => (Classical.choose_spec (hex y)).2
  let fLin : M.Y →ₗ[ℝ] M.Y :=
    { toFun := f
      map_add' := fun y₁ y₂ => eta_injective M (by
        funext z w; rw [hf_eq, map_add, map_add, Pi.add_apply, Pi.add_apply, map_add,
          Pi.add_apply, Pi.add_apply, hf_eq, hf_eq])
      map_smul' := fun r y => eta_injective M (by
        funext z w; simp only [RingHom.id_apply, hf_eq, map_smul, Pi.smul_apply]) }
  let Kclm : M.Y →L[ℝ] M.Y := fLin.mkContinuous C hf_norm
  have hsq : ∀ y : M.Y, Kclm (Kclm y) = -y := fun y => eta_injective M (by
    funext z w; change M.η (f (f y)) z w = M.η (-y) z w
    rw [hf_eq, hf_eq, J.ac.sq, map_neg, Pi.neg_apply, Pi.neg_apply])
  let Keq : M.Y ≃L[ℝ] M.Y :=
    { toLinearMap := Kclm.toLinearMap, invFun := fun y => -Kclm y
      left_inv := fun y => by simp [hsq], right_inv := fun y => by simp [hsq]
      continuous_toFun := Kclm.continuous, continuous_invFun := Kclm.continuous.neg }
  exact ⟨⟨Keq, hsq⟩, hf_eq⟩

/-- Continuous complex structure on `Base g n × M.U × M.E × M.E` matching `hJ₀`. -/
def modelProductComplexStruct (M : Vertical.Model a k p) :
    { c : ContinuousComplexStruct (Base g n × M.U × M.E × M.E) //
      ∀ u v e t, ∃ v' : M.U,
        c.J (u, v, e, t) = (Complex.I • u, v', -t, e) ∧
        ∀ x, M.ξ v' x = J.ac.endo (a.u x) (M.ξ v x) } := by
  let JU := (modelSourceComplexStruct M).1
  have hJU := (modelSourceComplexStruct M).2
  let toFunLin : (Base g n × M.U × M.E × M.E) →ₗ[ℝ] (Base g n × M.U × M.E × M.E) :=
    { toFun := fun q => (Complex.I • q.1, JU.J q.2.1, -q.2.2.2, q.2.2.1)
      map_add' := fun q₁ q₂ => by
        refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
        · funext i; change Complex.I * (q₁.1 i + q₂.1 i) = Complex.I * q₁.1 i + Complex.I * q₂.1 i
          ring
        · exact map_add JU.J _ _
        · exact neg_add q₁.2.2.2 q₂.2.2.2
        · rfl
      map_smul' := fun r q => by
        refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
        · funext i; simp only [RingHom.id_apply, Prod.smul_fst, Pi.smul_apply, smul_eq_mul,
            Complex.real_smul]; ring
        · exact map_smul JU.J _ _
        · exact (smul_neg r q.2.2.2).symm
        · rfl }
  have hcont : Continuous toFunLin :=
    (continuous_const.smul continuous_fst).prod_mk
      ((JU.J.continuous.comp (continuous_fst.comp continuous_snd)).prod_mk
        ((continuous_snd.comp (continuous_snd.comp continuous_snd)).neg.prod_mk
          (continuous_fst.comp (continuous_snd.comp continuous_snd))))
  have hsq : ∀ q, toFunLin (toFunLin q) = -q := by
    intro ⟨u, v, e, t⟩
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
    · funext i; change Complex.I * (Complex.I * u i) = -(u i)
      rw [← mul_assoc, Complex.I_mul_I, neg_one_mul]
    · exact JU.J_sq v
    · simp [toFunLin]
    · simp [toFunLin]
  let Jclm : (Base g n × M.U × M.E × M.E) →L[ℝ] (Base g n × M.U × M.E × M.E) := ⟨toFunLin, hcont⟩
  let Jeq : (Base g n × M.U × M.E × M.E) ≃L[ℝ] (Base g n × M.U × M.E × M.E) :=
    { toLinearEquiv :=
        { toLinearMap := Jclm.toLinearMap
          invFun := fun q => -Jclm q
          left_inv := fun q => by simp [Jclm, hsq]
          right_inv := fun q => by simp [Jclm, hsq] }
      continuous_toFun := Jclm.continuous
      continuous_invFun := Jclm.continuous.neg }
  exact ⟨⟨Jeq, hsq⟩, fun u v e t => ⟨JU.J v, rfl, hJU v⟩⟩

/-- Order monotonicity for `IsChartSobolev`: `W^{k, p} ⊆ W^{k - 1, p}`. -/
theorem isChartSobolev_pred {U : Set PlaneCoord} {m : ℕ} {q : ℝ≥0∞} {f : PlaneCoord → ℝ}
    (hf : IsChartSobolev U m q f) : IsChartSobolev U (m - 1) q f := by
  obtain ⟨G, hG⟩ := hf
  refine ⟨G, fun ab hab => hG ab ?_⟩
  simp only [chartMultiIndices, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hab ⊢
  omega

/-- `W^{k-1, p}` norm bound for `modelSourceComplexStruct`. -/
theorem exists_source_J_low_norm_bound (M : Vertical.Model a k p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v : M.U,
      M.H.norm (k - 1) p (M.H.source (M.ξ ((modelSourceComplexStruct M).1.J v))) ≤
        C * M.H.norm (k - 1) p (M.H.source (M.ξ v)) := by
  obtain ⟨C, hC_nn, hC_bd⟩ := exists_jMat_cover_bound M (k - 1)
  refine ⟨C, hC_nn, fun v => ?_⟩
  have hv_sob : M.H.sobolev (k - 1) p (M.H.source (M.ξ v)) := fun i j => by
    obtain ⟨hsob, hcont⟩ := (M.source (M.ξ v)).1 ⟨v, rfl⟩ i j
    exact ⟨isChartSobolev_pred hsob, hcont⟩
  have heq : ∀ i j, ∀ y ∈ M.H.core i,
      M.H.source (M.ξ ((modelSourceComplexStruct M).1.J v)) i j y =
        ∑ j' : Fin M.H.dim, jMat M i y j j' * M.H.source (M.ξ v) i j' y := by
    intro i j y hy
    rw [show M.ξ ((modelSourceComplexStruct M).1.J v) = fun x => J.ac.endo (a.u x) (M.ξ v x)
      from funext ((modelSourceComplexStruct M).2 v)]
    exact components_J_eq M (fun z => M.ξ v (a.domain.curve.ν z)) i j
      ((relCompact_core_fitSet M.H i).2 (subset_closure hy))
  have hcongr := cover_sobolev_of_congr M (k - 1)
    (M.H.source (M.ξ ((modelSourceComplexStruct M).1.J v))) _ heq (hC_bd _ hv_sob).1
  rw [hcongr.2]; exact (hC_bd _ hv_sob).2

end ComplexStruct

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientSign.GeometryLocal.Model
end

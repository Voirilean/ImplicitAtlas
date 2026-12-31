import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.CappedGeometry.Flow.TimeCircle

/-!
# Flat smooth compact `n`-torus `Fin n → TimeCircle`

Provides the flat smooth manifold `Torus n` whose chart transitions are locally constant
translations, used to lift the simplex family `J^σ(p)` onto a closed symplectic product.
-/

noncomputable section

open scoped Classical Manifold ContDiff Topology
open Set Filter
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.CappedGeometry.Flow

namespace ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactEnergyBubbleGap

/-! ### Smooth compact `n`-torus `Fin n → TimeCircle` -/

/-- Wrapper around `Fin n → TimeCircle` carrying a flat smooth manifold structure with model
`Fin n → ℝ` whose chart transitions are locally constant translations. -/
@[ext]
structure Torus (n : ℕ) where
  coord : Fin n → TimeCircle

namespace Torus

instance instTop (n : ℕ) : TopologicalSpace (Torus n) :=
  TopologicalSpace.induced Torus.coord inferInstance

/-- Canonical homeomorphism `Torus n ≃ₜ (Fin n → TimeCircle)`. -/
def homeomorph (n : ℕ) : Torus n ≃ₜ (Fin n → TimeCircle) where
  toFun := Torus.coord
  invFun := Torus.mk
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_induced_dom
  continuous_invFun := continuous_induced_rng.mpr continuous_id

instance instCompact (n : ℕ) : CompactSpace (Torus n) :=
  (homeomorph n).symm.compactSpace

instance instT2 (n : ℕ) : T2Space (Torus n) :=
  (homeomorph n).isEmbedding.t2Space

/-- Covering projection `(Fin n → ℝ) → Torus n`. -/
def proj {n : ℕ} (y : Fin n → ℝ) : Torus n :=
  ⟨fun j => TimeCircle.proj (y j)⟩

/-- Basepoint `0 ∈ Torus n`. -/
def zero (n : ℕ) : Torus n := proj 0

theorem continuous_proj (n : ℕ) : Continuous (proj (n := n)) :=
  (homeomorph n).symm.continuous.comp
    (continuous_pi fun j => TimeCircle.continuous_proj.comp (continuous_apply j))

/-- Product chart on `Torus n` built from `chartAt ℝ (θ.coord j)` in each coordinate. -/
def torusChart {n : ℕ} (θ : Torus n) : PartialHomeomorph (Torus n) (Fin n → ℝ) where
  toFun p j := chartAt ℝ (θ.coord j) (p.coord j)
  invFun := proj
  source := {p : Torus n | ∀ j, p.coord j ∈ (chartAt ℝ (θ.coord j)).source}
  target := {y : Fin n → ℝ | ∀ j, y j ∈ (chartAt ℝ (θ.coord j)).target}
  map_source' p hp j := (chartAt ℝ (θ.coord j)).map_source (hp j)
  map_target' y hy j := by
    change TimeCircle.proj (y j) ∈ (chartAt ℝ (θ.coord j)).source
    have hsymm : (chartAt ℝ (θ.coord j)).symm (y j) = TimeCircle.proj (y j) := by
      have h := TimeCircle.extChartAt_symm_eq_proj (θ.coord j) (y j)
      simpa [extChartAt] using h
    rw [← hsymm]
    exact (chartAt ℝ (θ.coord j)).map_target (hy j)
  left_inv' p hp := by
    refine Torus.ext (funext fun j => ?_)
    have hsymm : (chartAt ℝ (θ.coord j)).symm (chartAt ℝ (θ.coord j) (p.coord j)) =
        TimeCircle.proj (chartAt ℝ (θ.coord j) (p.coord j)) := by
      have h := TimeCircle.extChartAt_symm_eq_proj (θ.coord j)
        (chartAt ℝ (θ.coord j) (p.coord j))
      simpa [extChartAt] using h
    change TimeCircle.proj (chartAt ℝ (θ.coord j) (p.coord j)) = p.coord j
    rw [← hsymm]
    exact (chartAt ℝ (θ.coord j)).left_inv (hp j)
  right_inv' y hy := by
    funext j
    have hsymm : (chartAt ℝ (θ.coord j)).symm (y j) = TimeCircle.proj (y j) := by
      have h := TimeCircle.extChartAt_symm_eq_proj (θ.coord j) (y j)
      simpa [extChartAt] using h
    change chartAt ℝ (θ.coord j) (TimeCircle.proj (y j)) = y j
    rw [← hsymm]
    exact (chartAt ℝ (θ.coord j)).right_inv (hy j)
  open_source := by
    change IsOpen {p : Torus n | ∀ j, p.coord j ∈ (chartAt ℝ (θ.coord j)).source}
    have heq : {p : Torus n | ∀ j, p.coord j ∈ (chartAt ℝ (θ.coord j)).source} =
        ⋂ j : Fin n, {p : Torus n | p.coord j ∈ (chartAt ℝ (θ.coord j)).source} := by
      ext p; simp
    rw [heq]
    refine isOpen_iInter_of_finite fun j => ?_
    exact (chartAt ℝ (θ.coord j)).open_source.preimage
      ((continuous_apply j).comp (homeomorph n).continuous)
  open_target := by
    change IsOpen {y : Fin n → ℝ | ∀ j, y j ∈ (chartAt ℝ (θ.coord j)).target}
    have heq : {y : Fin n → ℝ | ∀ j, y j ∈ (chartAt ℝ (θ.coord j)).target} =
        ⋂ j : Fin n, {y : Fin n → ℝ | y j ∈ (chartAt ℝ (θ.coord j)).target} := by
      ext y; simp
    rw [heq]
    refine isOpen_iInter_of_finite fun j => ?_
    exact (chartAt ℝ (θ.coord j)).open_target.preimage (continuous_apply j)
  continuousOn_toFun := by
    refine continuousOn_pi.mpr fun j => ?_
    exact ((chartAt ℝ (θ.coord j)).continuousOn.comp
      ((continuous_apply j).comp (homeomorph n).continuous).continuousOn
      (fun p hp => hp j))
  continuousOn_invFun := (continuous_proj n).continuousOn

instance instChartedSpace (n : ℕ) : ChartedSpace (Fin n → ℝ) (Torus n) where
  atlas := Set.range (torusChart (n := n))
  chartAt := torusChart
  mem_chart_source θ j := mem_chart_source ℝ (θ.coord j)
  chart_mem_atlas θ := ⟨θ, rfl⟩

theorem extChartAt_symm_eq_proj {n : ℕ} (θ : Torus n) :
    ⇑(extChartAt 𝓘(ℝ, Fin n → ℝ) θ).symm = proj := rfl

private theorem torusChart_proj_eventuallyEq {n : ℕ} (θ : Torus n)
    (y : Fin n → ℝ) (hy : proj y ∈ (torusChart θ).source) :
    ∃ k : Fin n → ℝ, (fun z => torusChart θ (proj z)) =ᶠ[𝓝 y] fun z => z + k := by
  have hcoord : ∀ j : Fin n, ∃ kj : ℝ,
      (fun t : ℝ => chartAt ℝ (θ.coord j) (TimeCircle.proj t)) =ᶠ[𝓝 (y j)] fun t => t + kj := by
    intro j
    obtain ⟨b, hb⟩ := TimeCircle.chartAt_eq_chartIoo (θ.coord j)
    have hj_mem : TimeCircle.proj (y j) ∈ (TimeCircle.chartIoo b).source := by
      rw [← hb]
      exact hy j
    obtain ⟨kj, _, hev⟩ := TimeCircle.chartIoo_proj_eventuallyEq b (y j) hj_mem
    refine ⟨kj, ?_⟩
    filter_upwards [hev] with t ht
    rw [hb]
    exact ht
  choose k hk using hcoord
  refine ⟨k, ?_⟩
  have hall : ∀ᶠ z : Fin n → ℝ in 𝓝 y, ∀ j : Fin n,
      chartAt ℝ (θ.coord j) (TimeCircle.proj (z j)) = z j + k j := by
    rw [Filter.eventually_all]
    intro j
    exact (continuous_apply j).continuousAt.eventually (hk j)
  filter_upwards [hall] with z hz
  funext j
  exact hz j

instance instIsManifold (n : ℕ) : IsManifold 𝓘(ℝ, Fin n → ℝ) ∞ (Torus n) := by
  apply isManifold_of_contDiffOn
  intro e₁ e₂ he₁ he₂
  obtain ⟨θ₁, rfl⟩ := he₁
  obtain ⟨θ₂, rfl⟩ := he₂
  intro y hy
  simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Set.range_id,
    Set.inter_univ, Set.preimage_id, Function.comp_id, Function.id_comp] at hy ⊢
  obtain ⟨k, hev⟩ := torusChart_proj_eventuallyEq θ₂ y hy.2
  exact ((contDiff_id.add contDiff_const).contDiffAt.congr_of_eventuallyEq hev).contDiffWithinAt

theorem hasMFDerivAt_proj {n : ℕ} (y : Fin n → ℝ) :
    HasMFDerivAt 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, Fin n → ℝ) (proj (n := n)) y
      (ContinuousLinearMap.id ℝ (Fin n → ℝ)) := by
  refine ⟨(continuous_proj n).continuousAt, ?_⟩
  obtain ⟨k, hev⟩ := torusChart_proj_eventuallyEq (proj y) y (mem_chart_source (Fin n → ℝ) (proj y))
  have hfun : writtenInExtChartAt 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, Fin n → ℝ) y (proj (n := n)) =
      fun z => torusChart (proj y) (proj z) := rfl
  rw [hfun, ModelWithCorners.range_eq_univ, hasFDerivWithinAt_univ]
  have hd : HasFDerivAt (fun z : Fin n → ℝ => z + k) (ContinuousLinearMap.id ℝ (Fin n → ℝ)) y := by
    simpa using (hasFDerivAt_id (𝕜 := ℝ) y).add (hasFDerivAt_const k y)
  exact hd.congr_of_eventuallyEq hev

theorem mfderivWithin_extChartAt_symm {n : ℕ} (θ : Torus n) {y : Fin n → ℝ}
    (hy : y ∈ (extChartAt 𝓘(ℝ, Fin n → ℝ) θ).target) :
    mfderivWithin 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, Fin n → ℝ)
      (extChartAt 𝓘(ℝ, Fin n → ℝ) θ).symm (extChartAt 𝓘(ℝ, Fin n → ℝ) θ).target y =
      ContinuousLinearMap.id ℝ (Fin n → ℝ) := by
  have hopen : IsOpen (extChartAt 𝓘(ℝ, Fin n → ℝ) θ).target := isOpen_extChartAt_target θ
  have hsymm_eq : (extChartAt 𝓘(ℝ, Fin n → ℝ) θ).symm =ᶠ[𝓝 y] proj :=
    Filter.Eventually.of_forall fun _ => rfl
  have hmd : HasMFDerivAt 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, Fin n → ℝ)
      (extChartAt 𝓘(ℝ, Fin n → ℝ) θ).symm y (ContinuousLinearMap.id ℝ (Fin n → ℝ)) :=
    (hasMFDerivAt_proj y).congr_of_eventuallyEq hsymm_eq
  rw [mfderivWithin_eq_mfderiv (hopen.uniqueMDiffWithinAt hy) hmd.mdifferentiableAt]
  exact hmd.mfderiv

theorem tangentCoordChange_eq_id {n : ℕ} (θ₁ θ₂ θ : Torus n)
    (h1 : θ ∈ (chartAt (Fin n → ℝ) θ₁).source) (h2 : θ ∈ (chartAt (Fin n → ℝ) θ₂).source) :
    tangentCoordChange 𝓘(ℝ, Fin n → ℝ) θ₁ θ₂ θ = ContinuousLinearMap.id ℝ (Fin n → ℝ) := by
  have hleft : proj (extChartAt 𝓘(ℝ, Fin n → ℝ) θ₁ θ) = θ :=
    (extChartAt 𝓘(ℝ, Fin n → ℝ) θ₁).left_inv (by rwa [extChartAt_source])
  have hmem : proj (extChartAt 𝓘(ℝ, Fin n → ℝ) θ₁ θ) ∈ (torusChart θ₂).source := by
    rw [hleft]; exact h2
  obtain ⟨k, hev⟩ := torusChart_proj_eventuallyEq θ₂ (extChartAt 𝓘(ℝ, Fin n → ℝ) θ₁ θ) hmem
  have hfun : (extChartAt 𝓘(ℝ, Fin n → ℝ) θ₂ ∘ (extChartAt 𝓘(ℝ, Fin n → ℝ) θ₁).symm) =
      fun z => torusChart θ₂ (proj z) := rfl
  rw [tangentCoordChange_def, hfun, ModelWithCorners.range_eq_univ, fderivWithin_univ,
    hev.fderiv_eq]
  exact ((hasFDerivAt_id _).add (hasFDerivAt_const k _)).fderiv.trans (by simp)

theorem contMDiff_coord {n : ℕ} (j : Fin n) :
    ContMDiff 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, ℝ) ∞ (fun θ : Torus n => θ.coord j) := by
  intro θ
  rw [contMDiffAt_iff]
  refine ⟨((continuous_apply j).comp (homeomorph n).continuous).continuousAt, ?_⟩
  obtain ⟨b, hb⟩ := TimeCircle.chartAt_eq_chartIoo (θ.coord j)
  have hmem : TimeCircle.proj ((extChartAt 𝓘(ℝ, Fin n → ℝ) θ θ) j) ∈
      (TimeCircle.chartIoo b).source := by
    have hleft : proj (extChartAt 𝓘(ℝ, Fin n → ℝ) θ θ) = θ :=
      (extChartAt 𝓘(ℝ, Fin n → ℝ) θ).left_inv (mem_extChartAt_source θ)
    have hcoord_eq : TimeCircle.proj ((extChartAt 𝓘(ℝ, Fin n → ℝ) θ θ) j) = θ.coord j :=
      congrFun (congrArg Torus.coord hleft) j
    rw [hcoord_eq, ← hb]
    exact mem_chart_source ℝ (θ.coord j)
  obtain ⟨kj, _, hev⟩ := TimeCircle.chartIoo_proj_eventuallyEq b
    ((extChartAt 𝓘(ℝ, Fin n → ℝ) θ θ) j) hmem
  have hfun : (extChartAt 𝓘(ℝ, ℝ) (θ.coord j) ∘ (fun p : Torus n => p.coord j) ∘
      (extChartAt 𝓘(ℝ, Fin n → ℝ) θ).symm) =
      fun z : Fin n → ℝ => chartAt ℝ (θ.coord j) (TimeCircle.proj (z j)) := by
    funext z; rfl
  rw [hfun, ModelWithCorners.range_eq_univ, contDiffWithinAt_univ]
  have hev_pi : (fun z : Fin n → ℝ => chartAt ℝ (θ.coord j) (TimeCircle.proj (z j))) =ᶠ[
      𝓝 (extChartAt 𝓘(ℝ, Fin n → ℝ) θ θ)] fun z : Fin n → ℝ => z j + kj := by
    have h1 := (continuous_apply j).continuousAt.eventually hev
    filter_upwards [h1] with z hz
    rw [hb]
    exact hz
  exact (((contDiff_apply ℝ ℝ j).add contDiff_const).contDiffAt).congr_of_eventuallyEq hev_pi

end Torus

end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactEnergyBubbleGap
end

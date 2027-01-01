import ImplicitAtlas.Specs.Full.AN.TargetGeometry
import ImplicitAtlas.Impl.Full.EL.MovingIntersectionIFT.TangentKernel

/-!
# Codimension-2 Tangent Kernel and 2×2 Surjectivity Helpers

Standalone versions of `codimTwo_tangent_eq_ker` (independent of `AtlasFamily.Context`) and
openness of surjectivity for `ℝ`-linear maps `ℂ →L[ℝ] ℝ × ℝ`.
-/

noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter
open ImplicitAtlas.Full.AN
open ImplicitAtlas.Full.EL.Impl.MovingIntersectionIFT (definingSubmersionTangent)

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientChart.Banach.Sol.Core.Op.Tuple

set_option maxHeartbeats 2000000

/-- Linear homeomorphism identifying `ℝ × ℝ` with `Fin 2 → ℝ`. -/
def prodToFin2 : (ℝ × ℝ) ≃L[ℝ] (Fin 2 → ℝ) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun p i => if i = 0 then p.1 else p.2
      invFun := fun v => (v 0, v 1)
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun v => by funext i; fin_cases i <;> rfl
      map_add' := fun _ _ => by funext i; fin_cases i <;> rfl
      map_smul' := fun _ _ => by funext i; fin_cases i <;> rfl }

/-- Linear algebra characterization of transversality via a surjective normal map. -/
lemma sup_ker_eq_top_iff_surjective {E F G : Type*}
    [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F] [AddCommGroup G] [Module ℝ G]
    {f : E →ₗ[ℝ] F} {L : F →ₗ[ℝ] G} (hL : Function.Surjective L) :
    LinearMap.range f ⊔ LinearMap.ker L = ⊤ ↔ Function.Surjective (L.comp f) := by
  constructor
  · intro hsup b
    obtain ⟨y, rfl⟩ := hL b
    have hy : y ∈ LinearMap.range f ⊔ LinearMap.ker L := by rw [hsup]; trivial
    rcases Submodule.mem_sup.mp hy with ⟨_, ⟨a, rfl⟩, k, hk, hsum⟩
    refine ⟨a, ?_⟩
    change L (f a) = L y
    rw [← hsum, map_add, LinearMap.mem_ker.mp hk, add_zero]
  · intro hcomp
    rw [eq_top_iff]
    intro y _
    obtain ⟨a, ha⟩ := hcomp (L y)
    have hk : y - f a ∈ LinearMap.ker L := by
      rw [LinearMap.mem_ker, map_sub, ← LinearMap.comp_apply, ha, sub_self]
    have hsum : f a + (y - f a) = y := add_sub_cancel (f a) y
    exact hsum ▸ Submodule.add_mem_sup ⟨a, rfl⟩ hk

/-- A chart `c` in `maximalAtlas 𝓘(ℝ, V) ∞ X` is `ContMDiffOn` on `c.source` and its inverse
`c.symm` is `ContMDiffOn` on `c.target`. -/
lemma contMDiffOn_of_mem_maximalAtlas {V X : Type}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [TopologicalSpace X] [ChartedSpace V X]
    [IsManifold 𝓘(ℝ, V) ∞ X]
    {c : PartialHomeomorph X V} (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ, V) ∞ X) :
    ContMDiffOn 𝓘(ℝ, V) 𝓘(ℝ, V) ∞ c c.source ∧
    ContMDiffOn 𝓘(ℝ, V) 𝓘(ℝ, V) ∞ c.symm c.target := by
  constructor
  · intro x hx
    rw [contMDiffWithinAt_iff]
    refine ⟨c.continuousOn x hx, ?_⟩
    have hcompat := (contDiffGroupoid ∞ 𝓘(ℝ, V)).compatible_of_mem_maximalAtlas
      (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, V)) (n := ∞) x) hc
    have hmem : chartAt V x x ∈ ((chartAt V x).symm.trans c).source := by
      refine ⟨mem_chart_target V x, ?_⟩
      change (chartAt V x).symm (chartAt V x x) ∈ c.source
      rwa [(chartAt V x).left_inv (mem_chart_source V x)]
    exact (hcompat.1.contDiffAt (by
      simpa using ((chartAt V x).symm.trans c).open_source.mem_nhds hmem)).contDiffWithinAt
  · intro y hy
    rw [contMDiffWithinAt_iff]
    refine ⟨c.symm.continuousOn y hy, ?_⟩
    have hcompat := (contDiffGroupoid ∞ 𝓘(ℝ, V)).compatible_of_mem_maximalAtlas hc
      (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, V)) (n := ∞) (c.symm y))
    have hmem : y ∈ (c.symm.trans (chartAt V (c.symm y))).source :=
      ⟨hy, mem_chart_source V (c.symm y)⟩
    exact (hcompat.1.contDiffAt (by
      simpa using (c.symm.trans (chartAt V (c.symm y))).open_source.mem_nhds hmem)).contDiffWithinAt

/-- In an adapted chart `(c, p)` of `D` avoiding `D.bdry`, the tangent space `D.tangent y`
agrees with `ker (p ∘ mfderiv c y)` at every `y ∈ c.source ∩ D.carrier`. -/
lemma codimTwo_tangent_eq_ker {V X : Type}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [TopologicalSpace X] [ChartedSpace V X]
    (D : CodimTwoSubmanifold 𝓘(ℝ, V) X)
    {c : PartialHomeomorph X V}
    (hc : c ∈ (by letI := D.manifold; exact IsManifold.maximalAtlas 𝓘(ℝ, V) ∞ X))
    {p : V →L[ℝ] ℝ × ℝ} (hp : Function.Surjective p)
    (hmod : ∀ y ∈ c.source, (y ∈ D.carrier ↔ p (c y) = 0) ∧ y ∉ D.bdry)
    {y : X} (hyc : y ∈ c.source) (hyD : y ∈ D.carrier) :
    D.tangent y = LinearMap.ker (p.comp (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) c y)).toLinearMap := by
  letI : IsManifold 𝓘(ℝ, V) ∞ X := D.manifold
  letI : FiniteDimensional ℝ V := D.finite
  obtain ⟨c', hc', hyc', p', hp', _, htan', hcases⟩ := D.localModel y hyD
  have hy_nbdry : y ∉ D.bdry := (hmod y hyc).2
  have hmod' : ∀ z ∈ c'.source, z ∈ D.carrier ↔ p' (c' z) = 0 := by
    rcases hcases with ⟨_, h⟩ | ⟨hb, _⟩
    · exact fun z hz => (h z hz).1
    · exact (hy_nbdry hb).elim
  let R := Fin (Module.finrank ℝ V) → ℝ
  let e : V ≃L[ℝ] R := (Module.finBasis ℝ V).equivFun.toContinuousLinearEquiv
  let U : Set X := c.source ∩ c'.source
  have hUo : IsOpen U := c.open_source.inter c'.open_source
  have hyU : y ∈ U := ⟨hyc, hyc'⟩
  let Vset : Set V := c '' U
  have hVo : IsOpen Vset := c.isOpen_image_of_subset_source hUo inter_subset_left
  let N : Set R := e '' Vset
  have hNo : IsOpen N := e.toHomeomorph.isOpenMap Vset hVo
  let D_chart : Set R := e '' (c '' (c.source ∩ D.carrier))
  let a : R := e (c y)
  have haN : a ∈ N := ⟨c y, ⟨y, hyU, rfl⟩, rfl⟩
  have haD : a ∈ D_chart := ⟨c y, ⟨y, ⟨hyc, hyD⟩, rfl⟩, rfl⟩
  have hN_mem : ∀ v ∈ N, e.symm v ∈ c.target ∧ c.symm (e.symm v) ∈ U := by
    rintro v ⟨w, ⟨z, hzU, rfl⟩, rfl⟩
    rw [e.symm_apply_apply]
    refine ⟨c.map_source hzU.1, ?_⟩
    rw [c.left_inv hzU.1]
    exact hzU
  let g₁ : R → Fin 2 → ℝ := fun v => prodToFin2 (p (e.symm v))
  let g₂ : R → Fin 2 → ℝ := fun v => prodToFin2 (p' (c' (c.symm (e.symm v))))
  have hg₁_c1 : ContDiffOn ℝ 1 g₁ N :=
    ((prodToFin2.toContinuousLinearMap.comp (p.comp e.symm.toContinuousLinearMap)).contDiff).contDiffOn
  have hg₁_zero : ∀ v ∈ N, v ∈ D_chart ↔ g₁ v = 0 := by
    intro v hv
    obtain ⟨hvt, hzU⟩ := hN_mem v hv
    set z := c.symm (e.symm v)
    have hcz : c z = e.symm v := c.right_inv hvt
    have hmem : v ∈ D_chart ↔ z ∈ D.carrier := by
      constructor
      · rintro ⟨w, ⟨z', ⟨hz'c, hz'D⟩, rfl⟩, hw⟩
        have h1 : c z' = e.symm v := by rw [← hw, e.symm_apply_apply]
        have h2 : z' = z := by
          change z' = c.symm (e.symm v)
          rw [← h1, c.left_inv hz'c]
        exact h2 ▸ hz'D
      · intro hzD
        exact ⟨e.symm v, ⟨z, ⟨hzU.1, hzD⟩, hcz⟩, e.apply_symm_apply v⟩
    rw [hmem, (hmod z hzU.1).1, hcz]
    simp [g₁, prodToFin2.map_eq_zero_iff]
  have hg₁_surj : ∀ v ∈ N, Function.Surjective (fderiv ℝ g₁ v) := by
    intro v _
    have hfd : fderiv ℝ g₁ v = prodToFin2.toContinuousLinearMap.comp
        (p.comp e.symm.toContinuousLinearMap) :=
      (prodToFin2.toContinuousLinearMap.comp (p.comp e.symm.toContinuousLinearMap)).fderiv
    rw [hfd]
    exact prodToFin2.surjective.comp (hp.comp e.symm.surjective)
  have htrans_smooth : ContDiffOn ℝ ∞ (c' ∘ c.symm) Vset := by
    have hcompat := (contDiffGroupoid ∞ 𝓘(ℝ, V)).compatible_of_mem_maximalAtlas hc hc'
    have hVsub : Vset ⊆ (c.symm.trans c').source := by
      rintro _ ⟨z, hzU, rfl⟩
      refine ⟨c.map_source hzU.1, ?_⟩
      change c.symm (c z) ∈ c'.source
      rw [c.left_inv hzU.1]; exact hzU.2
    have hcd : ContDiffOn ℝ ∞ (c' ∘ c.symm) (c.symm.trans c').source := by
      simpa [contDiffPregroupoid] using hcompat.1
    exact hcd.mono hVsub
  have hg₂_c1 : ContDiffOn ℝ 1 g₂ N := by
    have h1 : ContDiffOn ℝ ∞ (fun v => (c' ∘ c.symm) (e.symm v)) N :=
      htrans_smooth.comp e.symm.contDiff.contDiffOn (by
        rintro v ⟨w, hwV, rfl⟩; simpa using hwV)
    exact ((prodToFin2.toContinuousLinearMap.comp p').contDiff.contDiffOn.comp h1
      (mapsTo_univ _ _)).of_le (by simp)
  have hg₂_zero : ∀ v ∈ N, v ∈ D_chart ↔ g₂ v = 0 := by
    intro v hv
    obtain ⟨hvt, hzU⟩ := hN_mem v hv
    set z := c.symm (e.symm v)
    have hcz : c z = e.symm v := c.right_inv hvt
    have hmem : v ∈ D_chart ↔ z ∈ D.carrier := by
      constructor
      · rintro ⟨w, ⟨z', ⟨hz'c, hz'D⟩, rfl⟩, hw⟩
        have h1 : c z' = e.symm v := by rw [← hw, e.symm_apply_apply]
        have h2 : z' = z := by
          change z' = c.symm (e.symm v)
          rw [← h1, c.left_inv hz'c]
        exact h2 ▸ hz'D
      · intro hzD
        exact ⟨e.symm v, ⟨z, ⟨hzU.1, hzD⟩, hcz⟩, e.apply_symm_apply v⟩
    rw [hmem, hmod' z hzU.2]
    simp [g₂, z, prodToFin2.map_eq_zero_iff]
  have htrans_inv_smooth : ContDiffOn ℝ ∞ (c ∘ c'.symm) (c' '' U) := by
    have hcompat := (contDiffGroupoid ∞ 𝓘(ℝ, V)).compatible_of_mem_maximalAtlas hc' hc
    have hsub : c' '' U ⊆ (c'.symm.trans c).source := by
      rintro _ ⟨z, hzU, rfl⟩
      refine ⟨c'.map_source hzU.2, ?_⟩
      change c'.symm (c' z) ∈ c.source
      rw [c'.left_inv hzU.2]; exact hzU.1
    have hcd : ContDiffOn ℝ ∞ (c ∘ c'.symm) (c'.symm.trans c).source := by
      simpa [contDiffPregroupoid] using hcompat.1
    exact hcd.mono hsub
  have hg₂_surj : ∀ v ∈ N, Function.Surjective (fderiv ℝ g₂ v) := by
    intro v hv
    obtain ⟨hvt, hzU⟩ := hN_mem v hv
    set w := e.symm v
    have hwV : w ∈ Vset := ⟨c.symm w, hzU, c.right_inv hvt⟩
    have hdiff1 : DifferentiableAt ℝ (c' ∘ c.symm) w :=
      (htrans_smooth.contDiffAt (hVo.mem_nhds hwV)).differentiableAt (by simp)
    have hVo' : IsOpen (c' '' U) := c'.isOpen_image_of_subset_source hUo inter_subset_right
    have hwV' : (c' ∘ c.symm) w ∈ c' '' U := ⟨c.symm w, hzU, rfl⟩
    have hdiff2 : DifferentiableAt ℝ (c ∘ c'.symm) ((c' ∘ c.symm) w) :=
      (htrans_inv_smooth.contDiffAt (hVo'.mem_nhds hwV')).differentiableAt (by simp)
    have hcomp_id : (c' ∘ c.symm) ∘ (c ∘ c'.symm) =ᶠ[𝓝 ((c' ∘ c.symm) w)] id := by
      filter_upwards [hVo'.mem_nhds hwV'] with q hq
      rcases hq with ⟨z, hzU', rfl⟩
      simp [c'.left_inv hzU'.2, c.left_inv hzU'.1]
    have hfd_comp : (fderiv ℝ (c' ∘ c.symm) w).comp (fderiv ℝ (c ∘ c'.symm) ((c' ∘ c.symm) w)) =
        ContinuousLinearMap.id ℝ V := by
      have h1 := HasFDerivAt.comp ((c' ∘ c.symm) w)
        (by
          have heq : (c ∘ c'.symm) ((c' ∘ c.symm) w) = w := by
            simp [Function.comp, c'.left_inv hzU.2, c.right_inv hvt]
          rw [heq]; exact hdiff1.hasFDerivAt)
        hdiff2.hasFDerivAt
      have h2 := h1.congr_of_eventuallyEq hcomp_id.symm
      exact h2.unique (hasFDerivAt_id _)
    have htrans_surj : Function.Surjective (fderiv ℝ (c' ∘ c.symm) w) :=
      Function.RightInverse.surjective (fun u => by
        have := congrArg (fun L => L u) hfd_comp
        simpa using this)
    have hg₂_fd : fderiv ℝ g₂ v =
        (prodToFin2.toContinuousLinearMap.comp p').comp
          ((fderiv ℝ (c' ∘ c.symm) w).comp e.symm.toContinuousLinearMap) := by
      have hA : HasFDerivAt (fun x => (c' ∘ c.symm) (e.symm x))
          ((fderiv ℝ (c' ∘ c.symm) w).comp e.symm.toContinuousLinearMap) v :=
        hdiff1.hasFDerivAt.comp v e.symm.hasFDerivAt
      exact ((prodToFin2.toContinuousLinearMap.comp p').hasFDerivAt.comp v hA).fderiv
    rw [hg₂_fd]
    exact prodToFin2.surjective.comp (hp'.comp (htrans_surj.comp e.symm.surjective))
  have hker₁ := (definingSubmersionTangent 1 D_chart a le_rfl haD N g₁ hNo haN hg₁_c1 hg₁_zero hg₁_surj).2
  have hker₂ := (definingSubmersionTangent 1 D_chart a le_rfl haD N g₂ hNo haN hg₂_c1 hg₂_zero hg₂_surj).2
  have hker_eq : (LinearMap.ker (fderiv ℝ g₁ a).toLinearMap : Set R) =
      (LinearMap.ker (fderiv ℝ g₂ a).toLinearMap : Set R) := hker₁.symm.trans hker₂
  have hmd_c : MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, V) c y :=
    ((contMDiffOn_of_mem_maximalAtlas hc).1.contMDiffAt (c.open_source.mem_nhds hyc)).mdifferentiableAt
      (by simp)
  have htrans_md : MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, V) (c' ∘ c.symm) (c y) := by
    have h1 : DifferentiableAt ℝ (c' ∘ c.symm) (c y) :=
      (htrans_smooth.contDiffAt (hVo.mem_nhds ⟨y, hyU, rfl⟩)).differentiableAt (by simp)
    exact h1.mdifferentiableAt
  have hchain : mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) c' y =
      (fderiv ℝ (c' ∘ c.symm) (c y)).comp (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) c y) := by
    have hev : (c' ∘ c.symm) ∘ c =ᶠ[𝓝 y] c' := by
      filter_upwards [c.open_source.mem_nhds hyc] with z hz
      simp [Function.comp, c.left_inv hz]
    rw [← Filter.EventuallyEq.mfderiv_eq hev, mfderiv_comp y htrans_md hmd_c, mfderiv_eq_fderiv]
  have hfd₁_a : fderiv ℝ g₁ a = prodToFin2.toContinuousLinearMap.comp
      (p.comp e.symm.toContinuousLinearMap) :=
    (prodToFin2.toContinuousLinearMap.comp (p.comp e.symm.toContinuousLinearMap)).fderiv
  have hfd₂_a : fderiv ℝ g₂ a =
      (prodToFin2.toContinuousLinearMap.comp p').comp
        ((fderiv ℝ (c' ∘ c.symm) (c y)).comp e.symm.toContinuousLinearMap) := by
    have hdiff1 : DifferentiableAt ℝ (c' ∘ c.symm) (c y) :=
      (htrans_smooth.contDiffAt (hVo.mem_nhds ⟨y, hyU, rfl⟩)).differentiableAt (by simp)
    have hA : HasFDerivAt (fun x => (c' ∘ c.symm) (e.symm x))
        ((fderiv ℝ (c' ∘ c.symm) (c y)).comp e.symm.toContinuousLinearMap) a := by
      have hdiff1' : HasFDerivAt (c' ∘ c.symm) (fderiv ℝ (c' ∘ c.symm) (c y)) (e.symm a) := by
        simpa [a] using hdiff1.hasFDerivAt
      exact hdiff1'.comp a e.symm.hasFDerivAt
    exact ((prodToFin2.toContinuousLinearMap.comp p').hasFDerivAt.comp a hA).fderiv
  rw [htan']
  ext v
  simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply]
  have hmem_eq : e (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) c y v) ∈
      (LinearMap.ker (fderiv ℝ g₁ a).toLinearMap : Set R) ↔
      e (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) c y v) ∈
      (LinearMap.ker (fderiv ℝ g₂ a).toLinearMap : Set R) := by rw [hker_eq]
  simp only [SetLike.mem_coe, LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
    hfd₁_a, hfd₂_a, ContinuousLinearMap.comp_apply, e.symm_apply_apply,
    prodToFin2.map_eq_zero_iff] at hmem_eq
  change p' (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) c' y v) = 0 ↔
    p (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) c y v) = 0
  rw [hchain]
  simpa [ContinuousLinearMap.comp_apply, e.symm_apply_apply, prodToFin2.map_eq_zero_iff] using
    hmem_eq.symm

/-- Real determinant of an `ℝ`-linear map `ℂ →L[ℝ] ℝ × ℝ` in the basis `{1, I}`. -/
def det2 (L : ℂ →L[ℝ] ℝ × ℝ) : ℝ :=
  (L 1).1 * (L Complex.I).2 - (L 1).2 * (L Complex.I).1

lemma continuous_det2 : Continuous det2 := by
  have h1 : Continuous (fun L : ℂ →L[ℝ] ℝ × ℝ => L 1) := ContinuousLinearMap.apply ℝ (ℝ × ℝ) 1 |>.continuous
  have h2 : Continuous (fun L : ℂ →L[ℝ] ℝ × ℝ => L Complex.I) :=
    ContinuousLinearMap.apply ℝ (ℝ × ℝ) Complex.I |>.continuous
  exact ((continuous_fst.comp h1).mul (continuous_snd.comp h2)).sub
    ((continuous_snd.comp h1).mul (continuous_fst.comp h2))

lemma det2_ne_zero_of_surjective (L : ℂ →L[ℝ] ℝ × ℝ) (hL : Function.Surjective L) :
    det2 L ≠ 0 := by
  intro h0
  obtain ⟨z₁, hz₁⟩ := hL (1, 0)
  obtain ⟨z₂, hz₂⟩ := hL (0, 1)
  have hdecomp : ∀ z : ℂ, L z = z.re • L 1 + z.im • L Complex.I := fun z => by
    have hz : z = z.re • (1 : ℂ) + z.im • Complex.I := by
      apply Complex.ext <;> simp
    conv_lhs => rw [hz]
    rw [map_add, map_smul, map_smul]
  have e1 := hdecomp z₁; rw [hz₁] at e1
  have e2 := hdecomp z₂; rw [hz₂] at e2
  have h11 : z₁.re * (L 1).1 + z₁.im * (L Complex.I).1 = 1 := (congrArg Prod.fst e1).symm
  have h12 : z₁.re * (L 1).2 + z₁.im * (L Complex.I).2 = 0 := (congrArg Prod.snd e1).symm
  have h21 : z₂.re * (L 1).1 + z₂.im * (L Complex.I).1 = 0 := (congrArg Prod.fst e2).symm
  have h22 : z₂.re * (L 1).2 + z₂.im * (L Complex.I).2 = 1 := (congrArg Prod.snd e2).symm
  have hdet : (z₁.re * z₂.im - z₁.im * z₂.re) * det2 L = 1 := by
    unfold det2
    nlinarith
  rw [h0, mul_zero] at hdet
  exact zero_ne_one hdet

lemma surjective_of_det2_ne_zero (L : ℂ →L[ℝ] ℝ × ℝ) (h0 : det2 L ≠ 0) :
    Function.Surjective L := by
  intro uv
  let a : ℝ := ((L Complex.I).2 * uv.1 - (L Complex.I).1 * uv.2) / det2 L
  let b : ℝ := (-(L 1).2 * uv.1 + (L 1).1 * uv.2) / det2 L
  refine ⟨a • (1 : ℂ) + b • Complex.I, ?_⟩
  rw [map_add, map_smul, map_smul]
  ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, a, b]
  · field_simp [h0]; unfold det2; ring
  · field_simp [h0]; unfold det2; ring

/-- The manifold derivative of a chart in the smooth maximal atlas is surjective on its source. -/
lemma mfderiv_chart_surjective {V X : Type}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [TopologicalSpace X] [ChartedSpace V X]
    [IsManifold 𝓘(ℝ, V) ∞ X]
    {c : PartialHomeomorph X V} (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ, V) ∞ X)
    {y : X} (hy : y ∈ c.source) :
    Function.Surjective (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) c y) := by
  have hc_md : MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, V) c y :=
    ((contMDiffOn_of_mem_maximalAtlas hc).1.contMDiffAt (c.open_source.mem_nhds hy)).mdifferentiableAt
      (by simp)
  have hcsym_md : MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, V) c.symm (c y) :=
    ((contMDiffOn_of_mem_maximalAtlas hc).2.contMDiffAt
      (c.open_target.mem_nhds (c.map_source hy))).mdifferentiableAt (by simp)
  have hevc : c ∘ c.symm =ᶠ[𝓝 (c y)] id := by
    filter_upwards [c.open_target.mem_nhds (c.map_source hy)] with v hv
    exact c.right_inv hv
  have hlinv : c.symm (c y) = y := c.left_inv hy
  have hcmp := mfderiv_comp (c y) (hlinv.symm ▸ hc_md) hcsym_md
  rw [hevc.mfderiv_eq, mfderiv_id] at hcmp
  intro v
  refine ⟨mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) c.symm (c y) v, ?_⟩
  have hpt : mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) c (c.symm (c y))
      (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) c.symm (c y) v) = v := (DFunLike.congr_fun hcmp v).symm
  generalize hq : c.symm (c y) = q at hpt hlinv
  subst hlinv
  exact hpt

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientChart.Banach.Sol.Core.Op.Tuple

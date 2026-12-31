import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Residual.Branches.DiskReg
import ImplicitAtlas.Impl.Full.EL.MovingIntersectionIFT.LocalZero
import ImplicitAtlas.Impl.Full.EL.MovingIntersectionIFT.TangentKernel

/-!
# Local `p`-independent implicit function theorem for moving incidence points

1. Proves that in any adapted codimension-2 chart `(c, p)` of `Dpt i` avoiding `bdry`,
   `Dpt.tangent y = ker (p ∘ mfderiv c y)` at every `y ∈ c.source ∩ Dpt.carrier`, using
   `definingSubmersionTangent`.
2. Characterizes `IsTransverseAt` at `patch p j z` by surjectivity of the chart normal derivative.
3. Applies `parametricLocalZero` to the `p`-independent `C^1` map
   `Φ : C1Ball z₀ r₀ I.R → PlaneCoord → Fin 2 → ℝ` to obtain a fixed `C^1` branch map `ζ`,
   an open ball neighborhood `Ω_W` of `0` in `C1Ball`, and an open neighborhood `U_z ⊆ disk 1`
   of `z₀` with interior incidence, local uniqueness, and transversality.
-/

noncomputable section
open scoped Manifold ContDiff Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.GW.AtlasRegularityStages ImplicitAtlas.Full.GW.AtlasFamily
open ImplicitAtlas.Full.GW.AtlasFamilyFibres ImplicitAtlas.Full.GW.AtlasFamilyFibresResidual
open ImplicitAtlas.Full.EL.Impl.MovingIntersectionIFT
  (parametricLocalZero definingSubmersionTangent)
open Set Topology Filter Metric AN EL DM

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Residual.Branches
set_option maxHeartbeats 2800000
set_option maxRecDepth 4000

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
lemma codimTwo_tangent_eq_ker {I : Context} (D : CodimTwoSubmanifold 𝓘(ℝ, I.V) I.X)
    {c : PartialHomeomorph I.X I.V} (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ, I.V) ∞ I.X)
    {p : I.V →L[ℝ] ℝ × ℝ} (hp : Function.Surjective p)
    (hmod : ∀ y ∈ c.source, (y ∈ D.carrier ↔ p (c y) = 0) ∧ y ∉ D.bdry)
    {y : I.X} (hyc : y ∈ c.source) (hyD : y ∈ D.carrier) :
    D.tangent y = LinearMap.ker (p.comp (mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) c y)).toLinearMap := by
  letI : IsManifold 𝓘(ℝ, I.V) ∞ I.X := D.manifold
  letI : FiniteDimensional ℝ I.V := D.finite
  obtain ⟨c', hc', hyc', p', hp', _, htan', hcases⟩ := D.localModel y hyD
  have hy_nbdry : y ∉ D.bdry := (hmod y hyc).2
  have hmod' : ∀ z ∈ c'.source, z ∈ D.carrier ↔ p' (c' z) = 0 := by
    rcases hcases with ⟨_, h⟩ | ⟨hb, _⟩
    · exact fun z hz => (h z hz).1
    · exact (hy_nbdry hb).elim
  let e : I.V ≃L[ℝ] I.R := (Module.finBasis ℝ I.V).equivFun.toContinuousLinearEquiv
  let U : Set I.X := c.source ∩ c'.source
  have hUo : IsOpen U := c.open_source.inter c'.open_source
  have hyU : y ∈ U := ⟨hyc, hyc'⟩
  let V : Set I.V := c '' U
  have hVo : IsOpen V := c.isOpen_image_of_subset_source hUo inter_subset_left
  let N : Set I.R := e '' V
  have hNo : IsOpen N := e.toHomeomorph.isOpenMap V hVo
  let D_chart : Set I.R := e '' (c '' (c.source ∩ D.carrier))
  let a : I.R := e (c y)
  have haN : a ∈ N := ⟨c y, ⟨y, hyU, rfl⟩, rfl⟩
  have haD : a ∈ D_chart := ⟨c y, ⟨y, ⟨hyc, hyD⟩, rfl⟩, rfl⟩
  have hN_mem : ∀ v ∈ N, e.symm v ∈ c.target ∧ c.symm (e.symm v) ∈ U := by
    rintro v ⟨w, ⟨z, hzU, rfl⟩, rfl⟩
    rw [e.symm_apply_apply]
    refine ⟨c.map_source hzU.1, ?_⟩
    rw [c.left_inv hzU.1]
    exact hzU
  let g₁ : I.R → Fin 2 → ℝ := fun v => prodToFin2 (p (e.symm v))
  let g₂ : I.R → Fin 2 → ℝ := fun v => prodToFin2 (p' (c' (c.symm (e.symm v))))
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
  have htrans_smooth : ContDiffOn ℝ ∞ (c' ∘ c.symm) V := by
    have hcompat := (contDiffGroupoid ∞ 𝓘(ℝ, I.V)).compatible_of_mem_maximalAtlas hc hc'
    have hVsub : V ⊆ (c.symm.trans c').source := by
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
    have hcompat := (contDiffGroupoid ∞ 𝓘(ℝ, I.V)).compatible_of_mem_maximalAtlas hc' hc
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
    have hwV : w ∈ V := ⟨c.symm w, hzU, c.right_inv hvt⟩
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
        ContinuousLinearMap.id ℝ I.V := by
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
  have hker_eq : (LinearMap.ker (fderiv ℝ g₁ a).toLinearMap : Set I.R) =
      (LinearMap.ker (fderiv ℝ g₂ a).toLinearMap : Set I.R) := hker₁.symm.trans hker₂
  have hmd_c : MDifferentiableAt 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) c y :=
    ((contMDiffOn_of_mem_maximalAtlas hc).1.contMDiffAt (c.open_source.mem_nhds hyc)).mdifferentiableAt
      (by simp)
  have htrans_md : MDifferentiableAt 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) (c' ∘ c.symm) (c y) := by
    have h1 : DifferentiableAt ℝ (c' ∘ c.symm) (c y) :=
      (htrans_smooth.contDiffAt (hVo.mem_nhds ⟨y, hyU, rfl⟩)).differentiableAt (by simp)
    exact h1.mdifferentiableAt
  have hchain : mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) c' y =
      (fderiv ℝ (c' ∘ c.symm) (c y)).comp (mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) c y) := by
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
  have hmem_eq : e (mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) c y v) ∈
      (LinearMap.ker (fderiv ℝ g₁ a).toLinearMap : Set I.R) ↔
      e (mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) c y v) ∈
      (LinearMap.ker (fderiv ℝ g₂ a).toLinearMap : Set I.R) := by rw [hker_eq]
  simp only [SetLike.mem_coe, LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
    hfd₁_a, hfd₂_a, ContinuousLinearMap.comp_apply, e.symm_apply_apply,
    prodToFin2.map_eq_zero_iff] at hmem_eq
  change p' (mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) c' y v) = 0 ↔
    p (mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) c y v) = 0
  rw [hchain]
  simpa [ContinuousLinearMap.comp_apply, e.symm_apply_apply, prodToFin2.map_eq_zero_iff] using
    hmem_eq.symm

/-- Transversality of `u : S → I.X` to `D` at `patch z₀` is equivalent to surjectivity of
`fderiv ℝ (prodToFin2 ∘ p ∘ c ∘ u ∘ patch) z₀` when `mfderiv patch z₀` is bijective. -/
lemma isTransverseAt_iff_fderiv_surjective {I : Context}
    {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℝ, ℂ) ∞ S]
    (D : CodimTwoSubmanifold 𝓘(ℝ, I.V) I.X)
    {c : PartialHomeomorph I.X I.V} (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ, I.V) ∞ I.X)
    {p : I.V →L[ℝ] ℝ × ℝ} (hp : Function.Surjective p)
    (hmod : ∀ y ∈ c.source, (y ∈ D.carrier ↔ p (c y) = 0) ∧ y ∉ D.bdry)
    {u : S → I.X} {patch : PlaneCoord → S} {z₀ : PlaneCoord}
    (hpatch_md : MDifferentiableAt 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) patch z₀)
    (hpatch_bij : Function.Bijective (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) patch z₀))
    (hu_md : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, I.V) u (patch z₀))
    (huc : u (patch z₀) ∈ c.source) (huD : u (patch z₀) ∈ D.carrier) :
    IsTransverseAt 𝓘(ℝ, ℂ) u (patch z₀) D ↔
      Function.Surjective (fderiv ℝ (fun z => prodToFin2 (p (c (u (patch z))))) z₀) := by
  letI : IsManifold 𝓘(ℝ, I.V) ∞ I.X := D.manifold
  have hmd_c : MDifferentiableAt 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) c (u (patch z₀)) :=
    ((contMDiffOn_of_mem_maximalAtlas hc).1.contMDiffAt (c.open_source.mem_nhds huc)).mdifferentiableAt
      (by simp)
  have hmd_csym : MDifferentiableAt 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) c.symm (c (u (patch z₀))) :=
    ((contMDiffOn_of_mem_maximalAtlas hc).2.contMDiffAt
      (c.open_target.mem_nhds (c.map_source huc))).mdifferentiableAt (by simp)
  have hc_surj : Function.Surjective (mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) c (u (patch z₀))) := by
    have hev : c ∘ c.symm =ᶠ[𝓝 (c (u (patch z₀)))] id := by
      filter_upwards [c.open_target.mem_nhds (c.map_source huc)] with w hw
      exact c.right_inv hw
    have hcomp := mfderiv_comp (c (u (patch z₀)))
      (by rwa [c.left_inv huc]) hmd_csym
    rw [Filter.EventuallyEq.mfderiv_eq hev, mfderiv_id] at hcomp
    have hlinv : c.symm (c (u (patch z₀))) = u (patch z₀) := c.left_inv huc
    generalize hx' : c.symm (c (u (patch z₀))) = x' at hcomp hlinv
    subst hlinv
    refine Function.RightInverse.surjective
      (g := mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) c.symm (c (u (patch z₀)))) fun v => ?_
    have hpt := congrArg (fun L => L v) hcomp.symm
    simpa using hpt
  have hL_surj : Function.Surjective (p.comp (mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) c (u (patch z₀)))).toLinearMap :=
    hp.comp hc_surj
  have htan := codimTwo_tangent_eq_ker D hc hp hmod huc huD
  rw [IsTransverseAt, htan, sup_ker_eq_top_iff_surjective hL_surj]
  have hfd_eq : fderiv ℝ (fun z => prodToFin2 (p (c (u (patch z))))) z₀ =
      prodToFin2.toContinuousLinearMap.comp
        ((p.comp (mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) c (u (patch z₀)))).comp
          ((mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, I.V) u (patch z₀)).comp
            (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) patch z₀))) := by
    let qL : I.V →L[ℝ] Fin 2 → ℝ := prodToFin2.toContinuousLinearMap.comp p
    have h1 : MDifferentiableAt 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, I.V) (u ∘ patch) z₀ :=
      hu_md.comp z₀ hpatch_md
    have h2 : MDifferentiableAt 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, I.V) (c ∘ (u ∘ patch)) z₀ :=
      hmd_c.comp z₀ h1
    have h3 : MDifferentiableAt 𝓘(ℝ, I.V) 𝓘(ℝ, Fin 2 → ℝ) qL (c (u (patch z₀))) :=
      qL.differentiableAt.mdifferentiableAt
    have hcomp := mfderiv_comp z₀ h3 h2
    rw [mfderiv_comp z₀ hmd_c h1, mfderiv_comp z₀ hu_md hpatch_md, mfderiv_eq_fderiv,
      mfderiv_eq_fderiv, qL.fderiv] at hcomp
    simpa [qL, Function.comp, ContinuousLinearMap.comp_assoc] using hcomp
  rw [hfd_eq]
  constructor
  · intro hsurj
    exact prodToFin2.surjective.comp (hsurj.comp hpatch_bij.2)
  · intro hsurj b
    obtain ⟨v, hv⟩ := hsurj (prodToFin2 b)
    exact ⟨mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) patch z₀ v, prodToFin2.injective hv⟩

/-- The pairing `z ↦ (z, c1Eval w z)` is manifold-differentiable on `ball z₀ r₀`. -/
private lemma mdifferentiableAt_pair_c1Eval {I : Context} {z₀ : PlaneCoord} {r₀ : ℝ}
    (w : C1Ball z₀ r₀ I.R) {z : PlaneCoord} (hz : z ∈ ball z₀ r₀) :
    MDifferentiableAt 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, PlaneCoord × I.R)
      (fun u => (u, c1Eval w u)) z := by
  have h1 : DifferentiableAt ℝ (fun u : PlaneCoord => u) z := differentiableAt_id
  have h2 : DifferentiableAt ℝ (fun u : PlaneCoord => c1Eval w u) z :=
    (w.mem z hz).differentiableAt
  exact (h1.prod h2).mdifferentiableAt

/-- Pulling back `MDifferentiableAt` through a `C¹` local diffeomorphism `φ : PlaneCoord → M`. -/
private lemma mdifferentiableAt_of_comp_localDiffeo
    {I : Context}
    {M : Type} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ, ℂ) ∞ M]
    {N : Type} [TopologicalSpace N] [ChartedSpace I.V N] [IsManifold 𝓘(ℝ, I.V) ∞ N]
    {φ : PlaneCoord → M} {F : M → N} {z : PlaneCoord}
    (hφ_c1 : ContMDiffAt 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) 1 φ z)
    (hφ_bij : Function.Bijective (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) φ z))
    (hcomp : MDifferentiableAt 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, I.V) (fun u => F (φ u)) z) :
    MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, I.V) F (φ z) := by
  have hφ_md : MDifferentiableAt 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) φ z :=
    hφ_c1.mdifferentiableAt (by simp)
  let q₀ := φ z
  let ch := chartAt ℂ q₀
  have hch_max : ch ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℂ) ∞ M :=
    IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, ℂ)) (n := ∞) q₀
  have hch_smooth : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ch q₀ :=
    (contMDiffOn_of_mem_maximalAtlas hch_max).1.contMDiffAt
      (ch.open_source.mem_nhds (mem_chart_source ℂ q₀))
  have hch_md : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ch q₀ :=
    hch_smooth.mdifferentiableAt (by simp)
  have hch_symm_md : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ch.symm (ch q₀) :=
    ((contMDiffOn_of_mem_maximalAtlas hch_max).2.contMDiffAt
      (ch.open_target.mem_nhds (mem_chart_target ℂ q₀))).mdifferentiableAt (by simp)
  let f_loc : PlaneCoord → ℂ := fun u => ch (φ u)
  have hf_c1 : ContDiffAt ℝ 1 f_loc z :=
    contMDiffAt_iff_contDiffAt.mp ((hch_smooth.of_le (by simp)).comp z hφ_c1)
  have hf_bij : Function.Bijective (fderiv ℝ f_loc z) := by
    have hfd : fderiv ℝ f_loc z =
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ch q₀).comp
          (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) φ z) := by
      rw [← mfderiv_eq_fderiv]; exact mfderiv_comp z hch_md hφ_md
    rw [hfd]
    have hch_inj : Function.Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ch q₀) := by
      have hev : ch.symm ∘ ch =ᶠ[𝓝 q₀] id := by
        filter_upwards [ch.open_source.mem_nhds (mem_chart_source ℂ q₀)] with x hx
        exact ch.left_inv hx
      have hcomp' := mfderiv_comp q₀ hch_symm_md hch_md
      rw [Filter.EventuallyEq.mfderiv_eq hev, mfderiv_id] at hcomp'
      exact Function.LeftInverse.injective (fun u => by
        have := congrArg (fun L => L u) hcomp'.symm
        simpa using this)
    have hch_surj : Function.Surjective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ch q₀) := by
      have hev : ch ∘ ch.symm =ᶠ[𝓝 (ch q₀)] id := by
        filter_upwards [ch.open_target.mem_nhds (mem_chart_target ℂ q₀)] with y hy
        exact ch.right_inv hy
      have hlinv : ch.symm (ch q₀) = q₀ := ch.left_inv (mem_chart_source ℂ q₀)
      have hcomp' := mfderiv_comp (ch q₀) (by rwa [hlinv]) hch_symm_md
      rw [Filter.EventuallyEq.mfderiv_eq hev, mfderiv_id] at hcomp'
      generalize hq' : ch.symm (ch q₀) = q' at hcomp' hlinv
      subst hlinv
      exact Function.RightInverse.surjective
        (g := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ch.symm (ch q₀)) (fun u => by
          have := congrArg (fun L => L u) hcomp'.symm
          simpa using this)
    exact ⟨hch_inj.comp hφ_bij.1, hch_surj.comp hφ_bij.2⟩
  let e_loc := ContinuousLinearEquiv.ofBijective (fderiv ℝ f_loc z)
    (LinearMap.ker_eq_bot.mpr hf_bij.1) (LinearMap.range_eq_top.mpr hf_bij.2)
  have hf_strict : HasStrictFDerivAt f_loc (e_loc : PlaneCoord →L[ℝ] ℂ) z :=
    hf_c1.hasStrictFDerivAt le_rfl
  let inv : ℂ → PlaneCoord := hf_strict.localInverse f_loc e_loc z
  have hinv_strict : HasStrictFDerivAt inv (e_loc.symm : ℂ →L[ℝ] PlaneCoord) (f_loc z) :=
    hf_strict.to_localInverse
  have hinv_eq : inv (f_loc z) = z := hf_strict.localInverse_apply_image
  have hinv_md : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, PlaneCoord) inv (f_loc z) :=
    hinv_strict.hasFDerivAt.differentiableAt.mdifferentiableAt
  have hev_F : F =ᶠ[𝓝 q₀] fun q => F (φ (inv (ch q))) := by
    have hch_cont : ContinuousAt ch q₀ := ch.continuousAt (mem_chart_source ℂ q₀)
    have h1 : ch.source ∈ 𝓝 q₀ := ch.open_source.mem_nhds (mem_chart_source ℂ q₀)
    have h2 : ∀ᶠ q in 𝓝 q₀, f_loc (inv (ch q)) = ch q :=
      hch_cont.eventually hf_strict.eventually_right_inverse
    have h3 : ∀ᶠ q in 𝓝 q₀, φ (inv (ch q)) ∈ ch.source := by
      have hc1 : ContinuousAt (fun q => φ (inv (ch q))) q₀ := by
        have hpa : ContinuousAt φ (inv (ch q₀)) := by
          change ContinuousAt φ (inv (f_loc z))
          rw [hinv_eq]; exact hφ_md.continuousAt
        have hinv_ch : ContinuousAt (fun q => inv (ch q)) q₀ :=
          ContinuousAt.comp (g := inv) (f := ch) hinv_strict.continuousAt hch_cont
        exact ContinuousAt.comp (g := φ) (f := fun q => inv (ch q)) hpa hinv_ch
      exact hc1.eventually (by
        have hq_inv : φ (inv (ch q₀)) = q₀ := by
          change φ (inv (f_loc z)) = q₀
          rw [hinv_eq]
        dsimp only
        rw [hq_inv]
        exact ch.open_source.mem_nhds (mem_chart_source ℂ q₀))
    filter_upwards [h1, h2, h3] with q hq1 hq2 hq3
    have hq_eq : φ (inv (ch q)) = q := ch.injOn hq3 hq1 hq2
    rw [hq_eq]
  refine MDifferentiableAt.congr_of_eventuallyEq ?_ hev_F
  have hcomp2 : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, PlaneCoord) (fun q => inv (ch q)) q₀ :=
    hinv_md.comp q₀ hch_md
  have hcomp_at : MDifferentiableAt 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, I.V) (fun u => F (φ u)) (inv (ch q₀)) := by
    change MDifferentiableAt 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, I.V) _ (inv (f_loc z))
    rwa [hinv_eq]
  exact MDifferentiableAt.comp q₀ (g := fun u => F (φ u)) (f := fun q => inv (ch q))
    hcomp_at hcomp2

/-- Manifold differentiability of `u ↦ exp (u₀(pos 0 j u)) ((frame j u).symm (c1Eval w u))`. -/
private lemma mdifferentiableAt_exp_frame {I : Context} {g : G I} (hg : g.Good)
    (j : Fin g.c.m) {z₀ : PlaneCoord} {r₀ : ℝ}
    (w : C1Ball z₀ r₀ I.R) {z : PlaneCoord}
    (hz_ball : z ∈ ball z₀ r₀) (hz2 : z ∈ disk 2)
    (htube : (⟨g.u 0 (g.c.pos 0 j z), (g.frame j z).symm (c1Eval w z)⟩ : I.TX) ∈ g.tube.source) :
    MDifferentiableAt 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, I.V)
      (fun u => g.tube.exp (g.u 0 (g.c.pos 0 j u)) ((g.frame j u).symm (c1Eval w u))) z := by
  letI : IsManifold 𝓘(ℝ, I.V) ∞ I.X := I.J.ac.manifold
  let ψ : PlaneCoord × I.R → I.TX := fun t =>
    ⟨g.u 0 (g.c.pos 0 j t.1), (g.frame j t.1).symm t.2⟩
  have hopen : IsOpen (disk 2 ×ˢ (univ : Set I.R)) := isOpen_ball.prod isOpen_univ
  have hmem : (z, c1Eval w z) ∈ disk 2 ×ˢ (univ : Set I.R) := ⟨hz2, trivial⟩
  have hψ_sm : ContMDiffAt 𝓘(ℝ, PlaneCoord × I.R) 𝓘(ℝ, I.V).tangent ∞ ψ (z, c1Eval w z) :=
    (hg.2.2.2.2.1.2.1 j).contMDiffAt (hopen.mem_nhds hmem)
  have hψ_at : MDifferentiableAt 𝓘(ℝ, PlaneCoord × I.R) 𝓘(ℝ, I.V).tangent ψ (z, c1Eval w z) :=
    hψ_sm.mdifferentiableAt (by simp)
  have hψ_comp : MDifferentiableAt 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, I.V).tangent
      (fun u => ψ (u, c1Eval w u)) z :=
    hψ_at.comp z (mdifferentiableAt_pair_c1Eval w hz_ball)
  have hexp_sm : ContMDiffAt 𝓘(ℝ, I.V).tangent 𝓘(ℝ, I.V) ∞
      (fun t : I.TX => g.tube.exp t.1 t.2) (ψ (z, c1Eval w z)) :=
    hg.2.2.2.1.2.2.1.contMDiffAt (hg.2.2.2.1.1.mem_nhds htube)
  have hexp_at : MDifferentiableAt 𝓘(ℝ, I.V).tangent 𝓘(ℝ, I.V)
      (fun t : I.TX => g.tube.exp t.1 t.2) (ψ (z, c1Eval w z)) :=
    hexp_sm.mdifferentiableAt (by simp)
  exact hexp_at.comp z hψ_comp

/-- Constructs the `p`-independent local branch data for incidence divisor `Dpt i`. -/
lemma exists_localBranchData {I : Context} {g : G I} (hg : g.Good) (i : Fin I.r) :
    ∃ (j : Fin g.c.m) (z₀ : PlaneCoord) (r₀ : ℝ) (_ : 0 < r₀)
      (_ : closedBall z₀ r₀ ⊆ disk 1)
      (ζ : C1Ball z₀ r₀ I.R → PlaneCoord)
      (ΩW : Set (C1Ball z₀ r₀ I.R)) (Uz : Set PlaneCoord),
      g.c.pos 0 j z₀ = centerPt hg i ∧
      IsOpen ΩW ∧ (0 : C1Ball z₀ r₀ I.R) ∈ ΩW ∧
      IsOpen Uz ∧ z₀ ∈ Uz ∧ Uz ⊆ ball z₀ r₀ ∧
      ζ 0 = z₀ ∧ ContDiffOn ℝ 1 ζ ΩW ∧
      ∀ w ∈ ΩW, ζ w ∈ Uz ∧
        ∀ (p : g.D.P), p ∈ g.D.Ω →
          ∀ (v : g.Field p),
            (∀ z ∈ ball z₀ r₀, g.coreField p v j z = c1Eval w z) →
            g.tube.exp (g.u p (g.c.pos p j (ζ w))) (v (g.c.pos p j (ζ w))) ∈
              (g.D.S.input.Dpt i).interior ∧
            IsTransverseAt 𝓘(ℝ, ℂ)
              (fun q => g.tube.exp (g.u p ((g.D.norm p).ν q)) (v ((g.D.norm p).ν q)))
              (g.c.patch p j (ζ w)) (g.D.S.input.Dpt i) ∧
            (∀ z ∈ Uz, g.tube.exp (g.u p (g.c.pos p j z)) (v (g.c.pos p j z)) ∈
              (g.D.S.input.Dpt i).interior → z = ζ w) := by
  letI : IsManifold 𝓘(ℝ, I.V) ∞ I.X := I.J.ac.manifold
  have h0Ω : (0 : g.D.P) ∈ g.D.Ω := hg_zero_mem_Ω hg
  obtain ⟨j, z₀, hz₀, hpos₀, hint₀, htr₀⟩ := center_point_data hg i
  obtain ⟨r₀, hr₀, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (isOpen_ball.mem_nhds hz₀)
  let D := g.D.S.input.Dpt i
  set x₀ := g.u 0 (g.c.pos 0 j z₀)
  obtain ⟨c, hc, hx₀c, p, hp_surj, _, _, hcases⟩ := D.localModel x₀ hint₀.1
  have hmod : ∀ y ∈ c.source, (y ∈ D.carrier ↔ p (c y) = 0) ∧ y ∉ D.bdry := by
    rcases hcases with ⟨_, h⟩ | ⟨hb, _⟩
    · exact h
    · exact (hint₀.2 hb).elim
  let ψ : PlaneCoord × I.R → I.TX := fun t =>
    ⟨g.u 0 (g.c.pos 0 j t.1), (g.frame j t.1).symm t.2⟩
  let Φ : C1Ball z₀ r₀ I.R → PlaneCoord → Fin 2 → ℝ := fun w z =>
    prodToFin2 (p (c (g.tube.exp (g.u 0 (g.c.pos 0 j z)) ((g.frame j z).symm (c1Eval w z)))))
  have hψ_smooth : ContMDiffAt 𝓘(ℝ, PlaneCoord × I.R) 𝓘(ℝ, I.V).tangent ∞ ψ (z₀, 0) := by
    have hopen : IsOpen (disk 2 ×ˢ (univ : Set I.R)) := isOpen_ball.prod isOpen_univ
    have hmem : (z₀, (0 : I.R)) ∈ disk 2 ×ˢ (univ : Set I.R) :=
      ⟨Metric.ball_subset_ball (by norm_num) hz₀, trivial⟩
    exact (hg.2.2.2.2.1.2.1 j).contMDiffAt (hopen.mem_nhds hmem)
  have hψ0 : ψ (z₀, 0) = ⟨x₀, 0⟩ := by
    simp [ψ, x₀]
  have hexp_smooth : ContMDiffAt 𝓘(ℝ, I.V).tangent 𝓘(ℝ, I.V) ∞
      (fun t : I.TX => g.tube.exp t.1 t.2) (ψ (z₀, 0)) := by
    rw [hψ0]
    exact hg.2.2.2.1.2.2.1.contMDiffAt
      (hg.2.2.2.1.1.mem_nhds (hg.2.2.2.1.2.2.2.2.2.1 x₀).1)
  have hexp0 : g.tube.exp (ψ (z₀, 0)).1 (ψ (z₀, 0)).2 = x₀ := by
    rw [hψ0]; exact (hg.2.2.2.1.2.2.2.2.2.1 x₀).2.1
  have hc_smooth : ContMDiffAt 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) ∞ c
      (g.tube.exp (ψ (z₀, 0)).1 (ψ (z₀, 0)).2) := by
    rw [hexp0]
    exact (contMDiffOn_of_mem_maximalAtlas hc).1.contMDiffAt (c.open_source.mem_nhds hx₀c)
  have hc1Eval_zero : ∀ z : PlaneCoord, c1Eval (0 : C1Ball z₀ r₀ I.R) z = 0 := by
    intro z
    simp only [c1Eval, extBall]
    split_ifs <;> rfl
  have hcomp_inner : ContDiffAt ℝ 1
      (fun t : C1Ball z₀ r₀ I.R × PlaneCoord => (t.2, c1Eval t.1 t.2)) (0, z₀) :=
    contDiffAt_snd.prod (contDiffAt_c1Eval 0 (mem_ball_self hr₀))
  have hΦ_c1 : ContDiffAt ℝ 1 (fun t : C1Ball z₀ r₀ I.R × PlaneCoord => Φ t.1 t.2) (0, z₀) := by
    have h1 : ContMDiffAt 𝓘(ℝ, PlaneCoord × I.R) 𝓘(ℝ, I.V) ∞
        (fun s : PlaneCoord × I.R => c (g.tube.exp (ψ s).1 (ψ s).2)) (z₀, 0) :=
      hc_smooth.comp (z₀, 0) (hexp_smooth.comp (z₀, 0) hψ_smooth)
    have h2 : ContDiffAt ℝ 1
        (fun s : PlaneCoord × I.R => prodToFin2 (p (c (g.tube.exp (ψ s).1 (ψ s).2)))) (z₀, 0) :=
      ((prodToFin2.toContinuousLinearMap.comp p).contDiff.contDiffAt.comp (z₀, 0)
        ((contMDiffAt_iff_contDiffAt.mp h1).of_le (WithTop.coe_le_coe.mpr le_top)))
    have hpt : (fun t : C1Ball z₀ r₀ I.R × PlaneCoord => (t.2, c1Eval t.1 t.2)) (0, z₀) = (z₀, 0) :=
      Prod.ext rfl (hc1Eval_zero z₀)
    have h2' : ContDiffAt ℝ 1
        (fun s : PlaneCoord × I.R => prodToFin2 (p (c (g.tube.exp (ψ s).1 (ψ s).2))))
        ((fun t : C1Ball z₀ r₀ I.R × PlaneCoord => (t.2, c1Eval t.1 t.2)) (0, z₀)) :=
      hpt.symm ▸ h2
    exact ContDiffAt.comp (0, z₀)
      (g := fun s : PlaneCoord × I.R => prodToFin2 (p (c (g.tube.exp (ψ s).1 (ψ s).2))))
      (f := fun t : C1Ball z₀ r₀ I.R × PlaneCoord => (t.2, c1Eval t.1 t.2))
      h2' hcomp_inner
  have hΦ_zero : Φ 0 z₀ = 0 := by
    simp only [Φ, hc1Eval_zero z₀, map_zero]
    change prodToFin2 (p (c (g.tube.exp x₀ 0))) = 0
    rw [(hg.2.2.2.1.2.2.2.2.2.1 x₀).2.1, (hmod x₀ hx₀c).1.mp hint₀.1, map_zero]
  have hΦ_surj : Function.Surjective (fderiv ℝ (Φ 0) z₀) := by
    have hev : Φ 0 =ᶠ[𝓝 z₀] fun z => prodToFin2 (p (c (g.u 0 (g.c.pos 0 j z)))) := by
      refine Filter.Eventually.of_forall fun z => ?_
      simp [Φ, hc1Eval_zero z, (hg.2.2.2.1.2.2.2.2.2.1 _).2.1]
    rw [hev.fderiv_eq]
    have hz₀2 : z₀ ∈ disk 2 := Metric.ball_subset_ball (by norm_num) hz₀
    have hpatch_md : MDifferentiableAt 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (g.c.patch 0 j) z₀ :=
      (((hg.2.1.2 0 h0Ω).2.2.2.1 j).1.contMDiffAt (isOpen_ball.mem_nhds hz₀2)).mdifferentiableAt
        (by simp)
    have hpatch_bij := (((hg.2.1.2 0 h0Ω).2.2.2.1 j).2 z₀ hz₀2).2
    have hu_md : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, I.V)
        (fun q => g.u 0 ((g.D.norm 0).ν q)) (g.c.patch 0 j z₀) :=
      ((hg.2.2.2.2.1.2.2 0 h0Ω).1.contMDiffAt).mdifferentiableAt (by simp)
    exact (isTransverseAt_iff_fderiv_surjective D hc hp_surj hmod hpatch_md hpatch_bij hu_md
      hx₀c hint₀.1).mp htr₀
  -- Open neighborhood of `(0, z₀)` where `ψ (z, c1Eval w z) ∈ tube.source` and `exp ... ∈ c.source`.
  have hgood_nhds : ∀ᶠ t : C1Ball z₀ r₀ I.R × PlaneCoord in 𝓝 (0, z₀),
      ψ (t.2, c1Eval t.1 t.2) ∈ g.tube.source ∧
      g.tube.exp (ψ (t.2, c1Eval t.1 t.2)).1 (ψ (t.2, c1Eval t.1 t.2)).2 ∈ c.source := by
    have hpt : (fun t : C1Ball z₀ r₀ I.R × PlaneCoord => (t.2, c1Eval t.1 t.2)) (0, z₀) = (z₀, 0) :=
      Prod.ext rfl (hc1Eval_zero z₀)
    have hcont_inner : ContinuousAt (fun t : C1Ball z₀ r₀ I.R × PlaneCoord => (t.2, c1Eval t.1 t.2))
        (0, z₀) := hcomp_inner.continuousAt
    have hcont_ψ : ContinuousAt (fun t : C1Ball z₀ r₀ I.R × PlaneCoord => ψ (t.2, c1Eval t.1 t.2))
        (0, z₀) :=
      ContinuousAt.comp (g := ψ)
        (f := fun t : C1Ball z₀ r₀ I.R × PlaneCoord => (t.2, c1Eval t.1 t.2))
        (hpt.symm ▸ hψ_smooth.continuousAt) hcont_inner
    have hψ_at0 : (fun t : C1Ball z₀ r₀ I.R × PlaneCoord => ψ (t.2, c1Eval t.1 t.2)) (0, z₀) =
        ψ (z₀, 0) := by
      dsimp only
      rw [hc1Eval_zero z₀]
    have h1 : ∀ᶠ t in 𝓝 ((0 : C1Ball z₀ r₀ I.R), z₀), ψ (t.2, c1Eval t.1 t.2) ∈ g.tube.source :=
      hcont_ψ.eventually (hg.2.2.2.1.1.mem_nhds (by
        rw [hψ_at0, hψ0]
        exact (hg.2.2.2.1.2.2.2.2.2.1 x₀).1))
    have h2 : ∀ᶠ t in 𝓝 ((0 : C1Ball z₀ r₀ I.R), z₀),
        g.tube.exp (ψ (t.2, c1Eval t.1 t.2)).1 (ψ (t.2, c1Eval t.1 t.2)).2 ∈ c.source := by
      have hcont_exp : ContinuousAt
          (fun t : C1Ball z₀ r₀ I.R × PlaneCoord =>
            g.tube.exp (ψ (t.2, c1Eval t.1 t.2)).1 (ψ (t.2, c1Eval t.1 t.2)).2) (0, z₀) :=
        ContinuousAt.comp (g := fun s : I.TX => g.tube.exp s.1 s.2)
          (f := fun t : C1Ball z₀ r₀ I.R × PlaneCoord => ψ (t.2, c1Eval t.1 t.2))
          (hψ_at0.symm ▸ hexp_smooth.continuousAt) hcont_ψ
      exact hcont_exp.eventually (c.open_source.mem_nhds (by
        change g.tube.exp ((fun t : C1Ball z₀ r₀ I.R × PlaneCoord => ψ (t.2, c1Eval t.1 t.2)) (0, z₀)).1
          ((fun t : C1Ball z₀ r₀ I.R × PlaneCoord => ψ (t.2, c1Eval t.1 t.2)) (0, z₀)).2 ∈ c.source
        rw [hψ_at0, hexp0]
        exact hx₀c))
    exact h1.and h2
  obtain ⟨A, hA_nhds, B, hB_nhds, hAB⟩ := mem_nhds_prod_iff.mp hgood_nhds
  obtain ⟨A₀, hA₀_sub, hA₀_open, h0_A₀⟩ := _root_.mem_nhds_iff.mp hA_nhds
  obtain ⟨B₀, hB₀_sub, hB₀_open, hz₀_B₀⟩ := _root_.mem_nhds_iff.mp hB_nhds
  let V_open := B₀ ∩ ball z₀ r₀
  have hVo : IsOpen V_open := hB₀_open.inter isOpen_ball
  have hz₀_V : z₀ ∈ V_open := ⟨hz₀_B₀, mem_ball_self hr₀⟩
  obtain ⟨ζ, Ω₁, Uz, hΩ₁_open, h0_Ω₁, hUz_open, hz₀_Uz, hUz_V, hζ0, hζ_c1, hζ_spec⟩ :=
    parametricLocalZero 1 le_rfl Φ 0 z₀ V_open hVo hz₀_V hΦ_c1 hΦ_zero hΦ_surj
  let ΩW := Ω₁ ∩ A₀
  have hΩW_open : IsOpen ΩW := hΩ₁_open.inter hA₀_open
  have h0_ΩW : (0 : C1Ball z₀ r₀ I.R) ∈ ΩW := ⟨h0_Ω₁, h0_A₀⟩
  refine ⟨j, z₀, r₀, hr₀, hsub, ζ, ΩW, Uz, hpos₀, hΩW_open, h0_ΩW, hUz_open, hz₀_Uz,
    hUz_V.trans inter_subset_right, hζ0, hζ_c1.mono inter_subset_left, ?_⟩
  intro w hw
  obtain ⟨hζ_Uz, hΦ_eq, hΦ_w_surj, huniq⟩ := hζ_spec w hw.1
  refine ⟨hζ_Uz, ?_⟩
  intro qP hqP v hv_eq
  have hgood_z : ∀ z ∈ Uz,
      ψ (z, c1Eval w z) ∈ g.tube.source ∧
      g.tube.exp (ψ (z, c1Eval w z)).1 (ψ (z, c1Eval w z)).2 ∈ c.source := fun z hz =>
    hAB (show (w, z) ∈ A ×ˢ B from ⟨hA₀_sub hw.2, hB₀_sub (hUz_V hz).1⟩)
  have hmap_eq : ∀ z ∈ ball z₀ r₀,
      g.tube.exp (g.u qP (g.c.pos qP j z)) (v (g.c.pos qP j z)) =
        g.tube.exp (g.u 0 (g.c.pos 0 j z)) ((g.frame j z).symm (c1Eval w z)) := by
    intro z hz
    have hz2 : z ∈ disk 2 := Metric.ball_subset_ball (by norm_num) (hsub (ball_subset_closedBall hz))
    have hu_eq : g.u qP (g.c.pos qP j z) = g.u 0 (g.c.pos 0 j z) :=
      (hg.2.2.2.2.1.2.2 qP hqP).2.1 j z hz2
    have hv_z : v (g.c.pos qP j z) = (g.frame j z).symm (c1Eval w z) := by
      rw [← hv_eq z hz, G.coreField, LinearEquiv.symm_apply_apply]
    rw [hu_eq, hv_z]
  have hζ_ball : ζ w ∈ ball z₀ r₀ := (hUz_V hζ_Uz).2
  have hζ_in_c : g.tube.exp (g.u qP (g.c.pos qP j (ζ w))) (v (g.c.pos qP j (ζ w))) ∈ c.source := by
    rw [hmap_eq (ζ w) hζ_ball]
    exact (hgood_z (ζ w) hζ_Uz).2
  have hint_w : g.tube.exp (g.u qP (g.c.pos qP j (ζ w))) (v (g.c.pos qP j (ζ w))) ∈ D.interior := by
    have hcar : g.tube.exp (g.u qP (g.c.pos qP j (ζ w))) (v (g.c.pos qP j (ζ w))) ∈ D.carrier := by
      rw [(hmod _ hζ_in_c).1, hmap_eq (ζ w) hζ_ball]
      exact prodToFin2.map_eq_zero_iff.mp hΦ_eq
    exact ⟨hcar, (hmod _ hζ_in_c).2⟩
  refine ⟨hint_w, ?_, ?_⟩
  · -- Transversality at `g.c.patch qP j (ζ w)`
    have hζ2 : ζ w ∈ disk 2 :=
      Metric.ball_subset_ball (by norm_num) (hsub (ball_subset_closedBall hζ_ball))
    have hpatch_md : MDifferentiableAt 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (g.c.patch qP j) (ζ w) :=
      (((hg.2.1.2 qP hqP).2.2.2.1 j).1.contMDiffAt (isOpen_ball.mem_nhds hζ2)).mdifferentiableAt
        (by simp)
    have hpatch_bij := (((hg.2.1.2 qP hqP).2.2.2.1 j).2 (ζ w) hζ2).2
    have hcomp_md : MDifferentiableAt 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, I.V)
        (fun z => g.tube.exp (g.u qP (g.c.pos qP j z)) (v (g.c.pos qP j z))) (ζ w) := by
      have hev : (fun z => g.tube.exp (g.u qP (g.c.pos qP j z)) (v (g.c.pos qP j z))) =ᶠ[𝓝 (ζ w)]
          fun z => g.tube.exp (g.u 0 (g.c.pos 0 j z)) ((g.frame j z).symm (c1Eval w z)) := by
        filter_upwards [isOpen_ball.mem_nhds hζ_ball] with z hz
        exact hmap_eq z hz
      exact MDifferentiableAt.congr_of_eventuallyEq
        (mdifferentiableAt_exp_frame hg j w hζ_ball hζ2 (hgood_z (ζ w) hζ_Uz).1) hev
    have hpatch_c1 : ContMDiffAt 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) 1 (g.c.patch qP j) (ζ w) :=
      (((hg.2.1.2 qP hqP).2.2.2.1 j).1.contMDiffAt (isOpen_ball.mem_nhds hζ2)).of_le (by simp)
    have hu_md : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, I.V)
        (fun q => g.tube.exp (g.u qP ((g.D.norm qP).ν q)) (v ((g.D.norm qP).ν q)))
        (g.c.patch qP j (ζ w)) :=
      mdifferentiableAt_of_comp_localDiffeo (I := I) hpatch_c1 hpatch_bij hcomp_md
    rw [isTransverseAt_iff_fderiv_surjective D hc hp_surj hmod hpatch_md hpatch_bij hu_md
      hζ_in_c hint_w.1]
    have hev_Φ : (fun z => prodToFin2 (p (c (g.tube.exp (g.u qP (g.c.pos qP j z))
        (v (g.c.pos qP j z)))))) =ᶠ[𝓝 (ζ w)] Φ w := by
      filter_upwards [isOpen_ball.mem_nhds hζ_ball] with z hz
      simp [Φ, hmap_eq z hz]
    rw [hev_Φ.fderiv_eq]
    exact hΦ_w_surj
  · -- Local uniqueness in `Uz`
    intro z hz hint_z
    apply huniq z hz
    have hz_ball : z ∈ ball z₀ r₀ := (hUz_V hz).2
    have hz_in_c : g.tube.exp (g.u 0 (g.c.pos 0 j z)) ((g.frame j z).symm (c1Eval w z)) ∈ c.source :=
      (hgood_z z hz).2
    have hcar : g.tube.exp (g.u 0 (g.c.pos 0 j z)) ((g.frame j z).symm (c1Eval w z)) ∈ D.carrier := by
      rw [← hmap_eq z hz_ball]; exact hint_z.1
    simp only [Φ]
    rw [(hmod _ hz_in_c).1.mp hcar, map_zero]

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Residual.Branches
end

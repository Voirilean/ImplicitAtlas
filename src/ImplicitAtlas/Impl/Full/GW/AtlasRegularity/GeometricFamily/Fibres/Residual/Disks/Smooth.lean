import ImplicitAtlas.Specs.Full.GW.AtlasFamily

/-!
# Smooth sections of the tangent bundle along maps from a normed space
-/

noncomputable section
namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Residual.Disks

open Set Topology Filter Bundle
open scoped Manifold ContDiff
open ImplicitAtlas.Full ImplicitAtlas.Full.EL ImplicitAtlas.Full.AN

variable {EX : Type*} [NormedAddCommGroup EX] [NormedSpace ℝ EX]
  {X : Type*} [TopologicalSpace X] [ChartedSpace EX X] [IsManifold 𝓘(ℝ, EX) ∞ X]
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- A pair of smooth maps into a normed space is a smooth map into its tangent bundle. -/
lemma contMDiffOn_tangent_space_pair {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {α β : P → F} {O : Set P} (hα : ContDiffOn ℝ ∞ α O) (hβ : ContDiffOn ℝ ∞ β O) :
    ContMDiffOn 𝓘(ℝ, P) 𝓘(ℝ, F).tangent ∞
      (fun n => (⟨α n, β n⟩ : TangentBundle 𝓘(ℝ, F) F)) O := by
  intro n₀ hn₀
  rw [contMDiffWithinAt_totalSpace]
  refine ⟨hα.contMDiffOn n₀ hn₀, ?_⟩
  refine (hβ.contMDiffOn n₀ hn₀).congr (fun n _ => ?_) ?_
  · change tangentCoordChange 𝓘(ℝ, F) (α n) (α n₀) (α n) (β n) = β n
    simp [tangentCoordChange, extChartAt_model_space_eq_id]
  · change tangentCoordChange 𝓘(ℝ, F) (α n₀) (α n₀) (α n₀) (β n₀) = β n₀
    simp [tangentCoordChange, extChartAt_model_space_eq_id]

/-- The derivative of a smooth map, applied to a smooth field, is a smooth section. -/
theorem contMDiffOn_mfderiv_section {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {M : F → X} {U : Set F} (hU : IsOpen U) (hM : ContMDiffOn 𝓘(ℝ, F) 𝓘(ℝ, EX) ∞ M U)
    {α β : P → F} {O : Set P} (hα : ContDiffOn ℝ ∞ α O) (hβ : ContDiffOn ℝ ∞ β O)
    (hm : MapsTo α O U) :
    ContMDiffOn 𝓘(ℝ, P) 𝓘(ℝ, EX).tangent ∞
      (fun n => (⟨M (α n), mfderiv 𝓘(ℝ, F) 𝓘(ℝ, EX) M (α n) (β n)⟩ :
        TangentBundle 𝓘(ℝ, EX) X)) O := by
  have htm := hM.contMDiffOn_tangentMapWithin (m := ∞) (by exact_mod_cast le_rfl) hU.uniqueMDiffOn
  have h := htm.comp (contMDiffOn_tangent_space_pair hα hβ) (fun n hn => hm hn)
  refine h.congr fun n hn => ?_
  simp only [Function.comp_apply, tangentMapWithin]
  rw [mfderivWithin_of_isOpen hU (hm hn)]

/-- Reading a smooth section over `u₀` in a moving frame gives a smooth function. -/
theorem contDiffOn_frameRead {R : Type*} [NormedAddCommGroup R] [NormedSpace ℝ R]
    [FiniteDimensional ℝ R] {u₀ : PlaneCoord → X} {A : PlaneCoord → EX ≃ₗ[ℝ] R}
    {D : Set PlaneCoord} (hD : IsOpen D)
    (hsec : ContMDiffOn 𝓘(ℝ, PlaneCoord × R) 𝓘(ℝ, EX).tangent ∞
      (fun t => (⟨u₀ t.1, (A t.1).symm t.2⟩ : TangentBundle 𝓘(ℝ, EX) X)) (D ×ˢ univ))
    {O : Set P} (hO : IsOpen O) {ζ : P → PlaneCoord} (hζ : ContDiffOn ℝ ∞ ζ O)
    (hζD : MapsTo ζ O D) {σ : P → EX}
    (hσ : ContMDiffOn 𝓘(ℝ, P) 𝓘(ℝ, EX).tangent ∞
      (fun n => (⟨u₀ (ζ n), σ n⟩ : TangentBundle 𝓘(ℝ, EX) X)) O) :
    ContDiffOn ℝ ∞ (fun n => A (ζ n) (σ n)) O := by
  intro n₀ hn₀
  apply ContDiffAt.contDiffWithinAt
  let x₀ := u₀ (ζ n₀)
  let e := trivializationAt EX (TangentSpace 𝓘(ℝ, EX) : X → Type _) x₀
  have hinc : ∀ t : R, ContMDiff 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, PlaneCoord × R) ∞
      (fun z : PlaneCoord => (z, t)) :=
    fun t => (contDiff_id.prod contDiff_const).contMDiff
  have hsect : ∀ t : R, ContMDiffOn 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, EX).tangent ∞
      (fun z => (⟨u₀ z, (A z).symm t⟩ : TangentBundle 𝓘(ℝ, EX) X)) D :=
    fun t => hsec.comp (hinc t).contMDiffOn fun z hz => ⟨hz, mem_univ _⟩
  have hu : ContMDiffOn 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, EX) ∞ u₀ D :=
    (Bundle.contMDiff_proj (TangentSpace 𝓘(ℝ, EX) : X → Type _)).comp_contMDiffOn (hsect 0)
  let V := D ∩ u₀ ⁻¹' e.baseSet
  have hV : IsOpen V := hu.continuousOn.isOpen_inter_preimage hD e.open_baseSet
  have hz₀V : ζ n₀ ∈ V := ⟨hζD hn₀, mem_baseSet_trivializationAt EX (TangentSpace 𝓘(ℝ, EX) : X → Type _) x₀⟩
  have hsnd : ContMDiffOn 𝓘(ℝ, EX).tangent 𝓘(ℝ, EX) ∞
      (fun p : TangentBundle 𝓘(ℝ, EX) X => (e p).2) e.source :=
    (contMDiffOn_snd (s := univ)).comp (e.contMDiffOn (IB := 𝓘(ℝ, EX)) (n := ∞)) fun _ _ => mem_univ _
  let B : PlaneCoord → R →L[ℝ] EX := fun z =>
    LinearMap.toContinuousLinearMap
      ((show EX →ₗ[ℝ] EX from e.linearMapAt ℝ (u₀ z)).comp (A z).symm.toLinearMap)
  have hB : ∀ z ∈ V, ∀ t, B z t = (e ⟨u₀ z, (A z).symm t⟩).2 := by
    intro z hz t
    exact congrFun (e.coe_linearMapAt_of_mem (R := ℝ) hz.2) ((A z).symm t)
  have hBcd : ContDiffOn ℝ ∞ B V := by
    refine contDiffOn_clm_apply.2 fun t => ?_
    have h1 : ContMDiffOn 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, EX) ∞
        (fun z => (e ⟨u₀ z, (A z).symm t⟩).2) V :=
      hsnd.comp ((hsect t).mono inter_subset_left) fun z hz => e.mem_source.2 hz.2
    exact h1.contDiffOn.congr fun z hz => hB z hz t
  have hE : ∀ z ∈ V, ∃ E : R ≃L[ℝ] EX, B z = (E : R →L[ℝ] EX) ∧
      ∀ v : EX, E (A z v) = (e ⟨u₀ z, v⟩).2 := by
    intro z hz
    let E₁ : R ≃L[ℝ] EX := (A z).symm.toContinuousLinearEquiv
    let E₂ : EX ≃L[ℝ] EX := e.continuousLinearEquivAt ℝ (u₀ z) hz.2
    refine ⟨E₁.trans E₂, ?_, fun v => ?_⟩
    · ext t
      rw [hB z hz t]
      rfl
    · show E₂ ((A z).symm (A z v)) = _
      rw [(A z).symm_apply_apply]
      rfl
  let W := O ∩ (fun n => u₀ (ζ n)) ⁻¹' e.baseSet
  have hW : IsOpen W :=
    (hu.continuousOn.comp hζ.continuousOn hζD).isOpen_inter_preimage hO e.open_baseSet
  have hn₀W : n₀ ∈ W := ⟨hn₀, mem_baseSet_trivializationAt EX (TangentSpace 𝓘(ℝ, EX) : X → Type _) x₀⟩
  have hread : ContDiffOn ℝ ∞ (fun n => (e ⟨u₀ (ζ n), σ n⟩).2) W := by
    have h1 : ContMDiffOn 𝓘(ℝ, P) 𝓘(ℝ, EX) ∞ (fun n => (e ⟨u₀ (ζ n), σ n⟩).2) W :=
      hsnd.comp (hσ.mono inter_subset_left) fun n hn => e.mem_source.2 hn.2
    exact h1.contDiffOn
  have hζ₀ : ContDiffAt ℝ ∞ ζ n₀ := hζ.contDiffAt (hO.mem_nhds hn₀)
  have hinv : ContDiffAt ℝ ∞ (fun n => ContinuousLinearMap.inverse (B (ζ n))) n₀ := by
    obtain ⟨E, hBE, -⟩ := hE _ hz₀V
    have h2 : ContDiffAt ℝ ∞ (ContinuousLinearMap.inverse : (R →L[ℝ] EX) → _) (B (ζ n₀)) := by
      rw [hBE]
      exact contDiffAt_map_inverse E
    exact h2.comp n₀ ((hBcd.contDiffAt (hV.mem_nhds hz₀V)).comp n₀ hζ₀)
  refine (hinv.clm_apply (hread.contDiffAt (hW.mem_nhds hn₀W))).congr_of_eventuallyEq ?_
  filter_upwards [hW.mem_nhds hn₀W] with n hn
  obtain ⟨E, hBE, hEA⟩ := hE (ζ n) ⟨hζD hn.1, hn.2⟩
  rw [hBE, ContinuousLinearMap.inverse_equiv, ← hEA (σ n)]
  exact (E.symm_apply_apply _).symm

/-- Parallel transport of a smooth section to a smooth family of nearby base points. -/
theorem contMDiffOn_pt_section {I : GW.AtlasFamily.Context} {g : GW.AtlasFamily.G I} (hg : g.Good)
    {O : Set P} {M y : P → I.X} {σ : P → I.V}
    (hσ : letI := I.J.ac.manifold
      ContMDiffOn 𝓘(ℝ, P) 𝓘(ℝ, I.V).tangent ∞ (fun n => (⟨M n, σ n⟩ : I.TX)) O)
    (hy : letI := I.J.ac.manifold
      ContMDiffOn 𝓘(ℝ, P) 𝓘(ℝ, I.V) ∞ y O)
    (htgt : ∀ n ∈ O, (M n, y n) ∈ g.tube.target) :
    letI := I.J.ac.manifold
    ContMDiffOn 𝓘(ℝ, P) 𝓘(ℝ, I.V).tangent ∞
      (fun n => (⟨y n, g.tube.pt (M n) (y n) (σ n)⟩ : I.TX)) O := by
  letI := I.J.ac.manifold
  have h := hg.2.2.2.1.2.2.2.2.1
  exact h.comp (hσ.prod_mk hy) htgt

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Residual.Disks
end

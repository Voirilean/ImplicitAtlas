import ImplicitAtlas.Specs.Full.GW.SmoothOrientGeometryLocalBanachStages
import ImplicitAtlas.Impl.Full.GW.TamePath.ChartRep
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Local smooth `J`-complex linear parallel transport on a closed symplectic manifold

For any closed symplectic manifold `(W : ClosedSymplectic V X)` with a tame almost complex
structure `(J : TameJ W)`, we construct a `LocalJTransport W J`: an open neighborhood `Ω` of
the diagonal in `X × X` and a family of real continuous linear equivalences
`trans x y : T_x X ≃L[ℝ] T_y X` that equals the identity on the diagonal, intertwines `J.ac.endo`
on `Ω`, and is smooth on `{(y, (x, v)) | (x, y) ∈ Ω}`.

The construction uses a finite chart cover of the compact manifold `X`, a subordinate smooth
partition of unity `ρ`, the averaged chart transport `avP`, and its `J`-complex-linear part
`avQ y x = ½ (avP y x - J_y ∘ avP y x ∘ J_x)`.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Filter
open ImplicitAtlas.Full.GW
open ImplicitAtlas.Full.GW.SmoothOrient.IndexFrame.GeometryLocalBanachStages
open ImplicitAtlas.Impl.Full.GW.TamePath.ChartRep

namespace ImplicitAtlas.Full.GW.SmoothOrient.IndexFrame.GeometryLocalAnchor.Banach.JTransport.Main

section Helpers

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable {X : Type} [TopologicalSpace X] [ChartedSpace V X]

/-- The inverse of the derivative of the chart based at `x₀`, evaluated at `z`. -/
private def chartDi (x₀ z : X) : V →L[ℝ] V :=
  mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (extChartAt 𝓘(ℝ, V) x₀).symm (extChartAt 𝓘(ℝ, V) x₀ z)

variable [IsManifold 𝓘(ℝ, V) ∞ X]

private theorem cmd_symm {x₀ : X} {a : V} (ha : a ∈ (extChartAt 𝓘(ℝ, V) x₀).target) :
    ContMDiffAt 𝓘(ℝ, V) 𝓘(ℝ, V) ∞ (extChartAt 𝓘(ℝ, V) x₀).symm a :=
  (contMDiffOn_extChartAt_symm (I := 𝓘(ℝ, V)) (n := ∞) x₀).contMDiffAt
    ((isOpen_extChartAt_target x₀).mem_nhds ha)

private theorem mdiff_chart {x₀ z : X} (h : z ∈ (extChartAt 𝓘(ℝ, V) x₀).source) :
    MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, V) (extChartAt 𝓘(ℝ, V) x₀) z :=
  mdifferentiableAt_extChartAt (by rwa [extChartAt_source] at h)

private theorem chartD_comp_chartDi {c d z : X} (hc : z ∈ (extChartAt 𝓘(ℝ, V) c).source)
    (hd : z ∈ (extChartAt 𝓘(ℝ, V) d).source) :
    (chartD (E := V) d z).comp (chartDi (V := V) c z) =
      fderiv ℝ (extChartAt 𝓘(ℝ, V) d ∘ (extChartAt 𝓘(ℝ, V) c).symm)
        (extChartAt 𝓘(ℝ, V) c z) := by
  have hback : (extChartAt 𝓘(ℝ, V) c).symm (extChartAt 𝓘(ℝ, V) c z) = z :=
    (extChartAt 𝓘(ℝ, V) c).left_inv hc
  have h1 : MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, V) (extChartAt 𝓘(ℝ, V) c).symm
      (extChartAt 𝓘(ℝ, V) c z) :=
    (cmd_symm ((extChartAt 𝓘(ℝ, V) c).map_source hc)).mdifferentiableAt (by simp)
  have h2 : MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, V) (extChartAt 𝓘(ℝ, V) d)
      ((extChartAt 𝓘(ℝ, V) c).symm (extChartAt 𝓘(ℝ, V) c z)) := by
    rw [hback]
    exact mdiff_chart hd
  have h3 := mfderiv_comp (extChartAt 𝓘(ℝ, V) c z) h2 h1
  rw [mfderiv_eq_fderiv, hback] at h3
  exact h3.symm

private theorem chartD_comp_chartDi_self {c z : X} (hc : z ∈ (extChartAt 𝓘(ℝ, V) c).source) :
    (chartD (E := V) c z).comp (chartDi (V := V) c z) = ContinuousLinearMap.id ℝ V := by
  rw [chartD_comp_chartDi hc hc]
  have hev : (extChartAt 𝓘(ℝ, V) c ∘ (extChartAt 𝓘(ℝ, V) c).symm)
      =ᶠ[𝓝 (extChartAt 𝓘(ℝ, V) c z)] id := by
    filter_upwards [(isOpen_extChartAt_target c).mem_nhds
      ((extChartAt 𝓘(ℝ, V) c).map_source hc)] with a ha
    exact (extChartAt 𝓘(ℝ, V) c).right_inv ha
  rw [hev.fderiv_eq, fderiv_id]

private theorem chartDi_comp_chartD_self {c z : X} (hc : z ∈ (extChartAt 𝓘(ℝ, V) c).source) :
    (chartDi (V := V) c z).comp (chartD (E := V) c z) = ContinuousLinearMap.id ℝ V := by
  have h1 : MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, V) (extChartAt 𝓘(ℝ, V) c).symm
      (extChartAt 𝓘(ℝ, V) c z) :=
    (cmd_symm ((extChartAt 𝓘(ℝ, V) c).map_source hc)).mdifferentiableAt (by simp)
  have h3 := mfderiv_comp z h1 (mdiff_chart hc)
  have hev : ((extChartAt 𝓘(ℝ, V) c).symm ∘ extChartAt 𝓘(ℝ, V) c) =ᶠ[𝓝 z] id := by
    filter_upwards [(isOpen_extChartAt_source c).mem_nhds hc] with a ha
    exact (extChartAt 𝓘(ℝ, V) c).left_inv ha
  rw [hev.mfderiv_eq, mfderiv_id] at h3
  exact h3.symm

private theorem isUnit_chartD {c z : X} (hc : z ∈ (extChartAt 𝓘(ℝ, V) c).source) :
    IsUnit (chartD (E := V) c z) :=
  ⟨⟨chartD (E := V) c z, chartDi (V := V) c z,
      chartD_comp_chartDi_self hc, chartDi_comp_chartD_self hc⟩, rfl⟩

private theorem isUnit_chartDi {c z : X} (hc : z ∈ (extChartAt 𝓘(ℝ, V) c).source) :
    IsUnit (chartDi (V := V) c z) :=
  ⟨⟨chartDi (V := V) c z, chartD (E := V) c z,
      chartDi_comp_chartD_self hc, chartD_comp_chartDi_self hc⟩, rfl⟩

private theorem contDiffAt_transition {c d z : X} (hc : z ∈ (extChartAt 𝓘(ℝ, V) c).source)
    (hd : z ∈ (extChartAt 𝓘(ℝ, V) d).source) :
    ContDiffAt ℝ ∞ (extChartAt 𝓘(ℝ, V) d ∘ (extChartAt 𝓘(ℝ, V) c).symm)
      (extChartAt 𝓘(ℝ, V) c z) := by
  rw [← contMDiffAt_iff_contDiffAt]
  have h1 : ContMDiffAt 𝓘(ℝ, V) 𝓘(ℝ, V) ∞ (extChartAt 𝓘(ℝ, V) d)
      ((extChartAt 𝓘(ℝ, V) c).symm (extChartAt 𝓘(ℝ, V) c z)) := by
    rw [(extChartAt 𝓘(ℝ, V) c).left_inv hc]
    exact contMDiffAt_extChartAt' (by rwa [extChartAt_source] at hd)
  exact h1.comp _ (cmd_symm ((extChartAt 𝓘(ℝ, V) c).map_source hc))

private theorem contDiffAt_fderiv_transition {c d z : X}
    (hc : z ∈ (extChartAt 𝓘(ℝ, V) c).source) (hd : z ∈ (extChartAt 𝓘(ℝ, V) d).source) :
    ContDiffAt ℝ ∞ (fderiv ℝ (extChartAt 𝓘(ℝ, V) d ∘ (extChartAt 𝓘(ℝ, V) c).symm))
      (extChartAt 𝓘(ℝ, V) c z) :=
  (contDiffAt_transition hc hd).fderiv_right (by simp)

private theorem trivializationAt_snd (x₀ x : X) (hx : x ∈ (chartAt V x₀).source) (w : V) :
    (trivializationAt V (TangentSpace 𝓘(ℝ, V)) x₀
      (⟨x, w⟩ : TangentBundle 𝓘(ℝ, V) X)).2 = chartD (E := V) x₀ x w := by
  have h2 : chartD (E := V) x₀ x = fderivWithin ℝ (writtenInExtChartAt 𝓘(ℝ, V) 𝓘(ℝ, V) x
      (extChartAt 𝓘(ℝ, V) x₀)) (range 𝓘(ℝ, V)) (extChartAt 𝓘(ℝ, V) x x) :=
    (mdifferentiableAt_extChartAt hx).mfderiv
  rw [h2, TangentBundle.trivializationAt_apply]
  congr 1

section Average

variable {κ : Type} [Fintype κ] (c : κ → X) (ρ : κ → X → ℝ) (J : X → V →L[ℝ] V)

/-- Averaged chart identification `T_b X → T_a X`. -/
private def avP (a b : X) : V →L[ℝ] V :=
  ∑ j, ρ j a • (chartDi (V := V) (c j) a).comp (chartD (E := V) (c j) b)

/-- The `J`-complex-linear part of `avP`. -/
private def avQ (a b : X) : V →L[ℝ] V :=
  (1 / 2 : ℝ) • (avP c ρ a b - (J a).comp ((avP (V := V) c ρ a b).comp (J b)))

omit [IsManifold 𝓘(ℝ, V) ∞ X] in
private theorem avQ_apply (a b : X) (w : V) :
    avQ c ρ J a b w = (1 / 2 : ℝ) • (avP c ρ a b w - J a (avP c ρ a b (J b w))) := rfl

omit [IsManifold 𝓘(ℝ, V) ∞ X] in
private theorem avQ_intertwine (sq : ∀ x w, J x (J x w) = -w) (a b : X) (w : V) :
    avQ c ρ J a b (J b w) = J a (avQ c ρ J a b w) := by
  rw [avQ_apply, avQ_apply, map_smul, map_sub, sq, sq, map_neg, map_neg, sub_neg_eq_add,
    sub_neg_eq_add, add_comm]

variable (hsub : ∀ j z, ρ j z ≠ 0 → z ∈ (extChartAt 𝓘(ℝ, V) (c j)).source)
  (hsum : ∀ z, ∑ j, ρ j z = 1)

include hsub hsum in
private theorem avP_self (a : X) : avP (V := V) c ρ a a = ContinuousLinearMap.id ℝ V := by
  have h : ∀ j, ρ j a • (chartDi (V := V) (c j) a).comp (chartD (E := V) (c j) a) =
      ρ j a • ContinuousLinearMap.id ℝ V := by
    intro j
    by_cases hj : ρ j a = 0
    · rw [hj, zero_smul, zero_smul]
    · rw [chartDi_comp_chartD_self (hsub j a hj)]
  unfold avP
  rw [Finset.sum_congr rfl (fun j _ => h j), ← Finset.sum_smul, hsum, one_smul]

include hsub hsum in
private theorem avQ_self (sq : ∀ x w, J x (J x w) = -w) (a : X) (w : V) :
    avQ c ρ J a a w = w := by
  rw [avQ_apply, avP_self c ρ hsub hsum]
  simp only [ContinuousLinearMap.coe_id', id_eq]
  rw [sq, sub_neg_eq_add, ← two_smul ℝ w, smul_smul]
  norm_num

/-- `avP` read in the chart at `z`. -/
private def coordP (z : X) (p : V × V) : V →L[ℝ] V :=
  ∑ j, ρ j ((extChartAt 𝓘(ℝ, V) z).symm p.1) •
    (fderiv ℝ (extChartAt 𝓘(ℝ, V) z ∘ (extChartAt 𝓘(ℝ, V) (c j)).symm)
        (extChartAt 𝓘(ℝ, V) (c j) ((extChartAt 𝓘(ℝ, V) z).symm p.1))).comp
      (fderiv ℝ (extChartAt 𝓘(ℝ, V) (c j) ∘ (extChartAt 𝓘(ℝ, V) z).symm) p.2)

/-- `avQ` read in the chart at `z`. -/
private def coordQ (J : X → V →L[ℝ] V) (z : X) (p : V × V) : V →L[ℝ] V :=
  (1 / 2 : ℝ) • (coordP c ρ z p -
    (chartRep (E := V) J z p.1).comp ((coordP (V := V) c ρ z p).comp (chartRep (E := V) J z p.2)))

/-- Pairs `(a, b)` where the coordinate formula in chart `z` is valid. -/
private def Good (z : X) (q : X × X) : Prop :=
  q.1 ∈ (extChartAt 𝓘(ℝ, V) z).source ∧ q.2 ∈ (extChartAt 𝓘(ℝ, V) z).source ∧
    ∀ j, ρ j q.1 ≠ 0 → q.2 ∈ (extChartAt 𝓘(ℝ, V) (c j)).source

include hsub in
private theorem coordQ_eq (J : X → V →L[ℝ] V) (z a b : X) (h : Good (V := V) c ρ z (a, b)) :
    (chartD (E := V) z a).comp ((avQ (V := V) c ρ J a b).comp (chartDi (V := V) z b)) =
      coordQ c ρ J z (extChartAt 𝓘(ℝ, V) z a, extChartAt 𝓘(ℝ, V) z b) := by
  obtain ⟨ha, hb, hj⟩ := h
  have hback : (extChartAt 𝓘(ℝ, V) z).symm (extChartAt 𝓘(ℝ, V) z a) = a :=
    (extChartAt 𝓘(ℝ, V) z).left_inv ha
  have hP : ∀ u : V, chartD (E := V) z a (avP c ρ a b (chartDi (V := V) z b u)) =
      coordP c ρ z (extChartAt 𝓘(ℝ, V) z a, extChartAt 𝓘(ℝ, V) z b) u := by
    intro u
    simp only [avP, coordP, ContinuousLinearMap.sum_apply, map_sum, hback]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h0 : ρ j a = 0
    · simp [h0]
    · have e1 := chartD_comp_chartDi (V := V) (hsub j a h0) ha
      have e2 := chartD_comp_chartDi (V := V) hb (hj j h0)
      rw [← e1, ← e2]
      simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply, map_smul]
  have hD : ∀ u : V, chartD (E := V) z b (chartDi (V := V) z b u) = u := fun u => by
    have := DFunLike.congr_fun (chartD_comp_chartDi_self (V := V) hb) u
    simpa using this
  have hD' : ∀ u : V, chartDi (V := V) z b (chartD (E := V) z b u) = u := fun u => by
    have := DFunLike.congr_fun (chartDi_comp_chartD_self (V := V) hb) u
    simpa using this
  have hJa : ∀ u : V, chartD (E := V) z a (J a u) =
      chartRep (E := V) J z (extChartAt 𝓘(ℝ, V) z a) (chartD (E := V) z a u) :=
    fun u => chartRep_apply J z ha u
  have hJb : ∀ u : V, (J b (chartDi (V := V) z b u) : V) =
      chartDi (V := V) z b (chartRep (E := V) J z (extChartAt 𝓘(ℝ, V) z b) u) := by
    intro u
    have h1 : chartD (E := V) z b (J b (chartDi (V := V) z b u)) =
        chartRep (E := V) J z (extChartAt 𝓘(ℝ, V) z b)
          (chartD (E := V) z b (chartDi (V := V) z b u)) :=
      chartRep_apply J z hb (chartDi (V := V) z b u)
    rw [hD] at h1
    rw [← h1, hD']
  refine ContinuousLinearMap.ext fun u => ?_
  change chartD (E := V) z a ((1 / 2 : ℝ) • (avP c ρ a b (chartDi (V := V) z b u) -
      J a (avP (V := V) c ρ a b (J b (chartDi (V := V) z b u))))) =
    (1 / 2 : ℝ) • (coordP c ρ z (extChartAt 𝓘(ℝ, V) z a, extChartAt 𝓘(ℝ, V) z b) u -
      chartRep (E := V) J z (extChartAt 𝓘(ℝ, V) z a)
        (coordP c ρ z (extChartAt 𝓘(ℝ, V) z a, extChartAt 𝓘(ℝ, V) z b)
          (chartRep (E := V) J z (extChartAt 𝓘(ℝ, V) z b) u)))
  rw [map_smul, map_sub, hJa, hJb, hP, hP]

end Average

end Helpers

/-- Main theorem: every closed symplectic manifold with a tame almost complex structure
admits a local smooth `J`-complex-linear parallel transport family. -/
theorem proved : LocalJTransportStage := by
  classical
  intro V _ _ X _ _ W J
  haveI : CompactSpace X := W.compact
  haveI : T2Space X := W.hausdorff
  haveI : IsManifold 𝓘(ℝ, V) ∞ X := W.symp.manifold
  haveI : FiniteDimensional ℝ V := W.symp.finite
  -- Finite chart cover and subordinate smooth partition of unity
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover (fun z : X => (chartAt V z).source)
    (fun z => (chartAt V z).open_source)
    (fun z _ => mem_iUnion.2 ⟨z, mem_chart_source V z⟩)
  obtain ⟨f, hf⟩ := SmoothPartitionOfUnity.exists_isSubordinate (I := 𝓘(ℝ, V))
    (s := (univ : Set X)) isClosed_univ (fun j : s => (chartAt V (j : X)).source)
    (fun j => (chartAt V (j : X)).open_source)
    (fun z hz => by
      obtain ⟨y, hy, hzy⟩ := mem_iUnion₂.1 (hs hz)
      exact mem_iUnion.2 ⟨⟨y, hy⟩, hzy⟩)
  let c : s → X := fun j => (j : X)
  let ρ : s → X → ℝ := fun j z => f j z
  have hts : ∀ j, tsupport (ρ j) ⊆ (extChartAt 𝓘(ℝ, V) (c j)).source := by
    intro j
    rw [extChartAt_source]
    exact hf j
  have hsub : ∀ j z, ρ j z ≠ 0 → z ∈ (extChartAt 𝓘(ℝ, V) (c j)).source :=
    fun j z h => hts j (subset_tsupport _ h)
  have hsum : ∀ z, ∑ j, ρ j z = 1 := fun z => by
    have := f.sum_eq_one (mem_univ z)
    rwa [finsum_eq_sum_of_fintype] at this
  let J' : X → V →L[ℝ] V := fun z => J.ac.endo z
  have sq' : ∀ z w, J' z (J' z w) = -w := fun z w => J.ac.sq z w
  have hJ : ContMDiff 𝓘(ℝ, V).tangent 𝓘(ℝ, V).tangent ∞
      (fun v : TangentBundle 𝓘(ℝ, V) X => (⟨v.1, J' v.1 v.2⟩ : TangentBundle 𝓘(ℝ, V) X)) :=
    J.smooth
  -- For each base point `z`, an open neighborhood `Vz z` where every chart index is either active
  -- on all of `Vz z` or identically zero on `Vz z`
  let Vz : X → Set X := fun z =>
    (extChartAt 𝓘(ℝ, V) z).source ∩
      ⋂ j : s, if z ∈ (extChartAt 𝓘(ℝ, V) (c j)).source then
        (extChartAt 𝓘(ℝ, V) (c j)).source
      else (tsupport (ρ j))ᶜ
  have hVz_open : ∀ z, IsOpen (Vz z) := fun z => by
    refine (isOpen_extChartAt_source z).inter (isOpen_iInter_of_finite fun j => ?_)
    split_ifs
    · exact isOpen_extChartAt_source (c j)
    · exact (isClosed_tsupport _).isOpen_compl
  have hVz_mem : ∀ z, z ∈ Vz z := fun z => by
    refine ⟨mem_extChartAt_source z, mem_iInter.2 fun j => ?_⟩
    split_ifs with hj
    · exact hj
    · exact fun h => hj (hts j h)
  have hVz_good : ∀ z x y, x ∈ Vz z → y ∈ Vz z → Good (V := V) c ρ z (y, x) := by
    intro z x y hx hy
    refine ⟨hy.1, hx.1, fun j hne => ?_⟩
    have hyj := mem_iInter.1 hy.2 j
    have hxj := mem_iInter.1 hx.2 j
    split_ifs at hyj hxj with hj
    · exact hxj
    · exact (hyj (subset_tsupport _ hne)).elim
  -- Smoothness of `coordQ c ρ J' z` at `(φ_z y, φ_z x)` for any `x, y ∈ Vz z`
  have hcoordQ_smooth : ∀ z x y, x ∈ Vz z → y ∈ Vz z →
      ContDiffAt ℝ ∞ (coordQ c ρ J' z)
        (extChartAt 𝓘(ℝ, V) z y, extChartAt 𝓘(ℝ, V) z x) := by
    intro z x y hx hy
    set φ := extChartAt 𝓘(ℝ, V) z
    set ay : V := φ y
    set ax : V := φ x
    have hayt : ay ∈ φ.target := φ.map_source hy.1
    have haxt : ax ∈ φ.target := φ.map_source hx.1
    have hback_y : φ.symm ay = y := φ.left_inv hy.1
    have hPs : ContDiffAt ℝ ∞ (coordP c ρ z) (ay, ax) := by
      change ContDiffAt ℝ ∞ (fun p : V × V => ∑ j, ρ j (φ.symm p.1) •
        (fderiv ℝ (φ ∘ (extChartAt 𝓘(ℝ, V) (c j)).symm)
            (extChartAt 𝓘(ℝ, V) (c j) (φ.symm p.1))).comp
          (fderiv ℝ (extChartAt 𝓘(ℝ, V) (c j) ∘ φ.symm) p.2)) (ay, ax)
      refine ContDiffAt.sum fun j _ => ?_
      have hyj := mem_iInter.1 hy.2 j
      have hxj := mem_iInter.1 hx.2 j
      split_ifs at hyj hxj with hj
      · have h1 : ContDiffAt ℝ ∞ (fun a => ρ j (φ.symm a)) ay := by
          rw [← contMDiffAt_iff_contDiffAt]
          exact ((f j).contMDiff _).comp ay (cmd_symm hayt)
        have h2 : ContDiffAt ℝ ∞ (fun a => fderiv ℝ (φ ∘ (extChartAt 𝓘(ℝ, V) (c j)).symm)
            (extChartAt 𝓘(ℝ, V) (c j) (φ.symm a))) ay := by
          have t1 : ContDiffAt ℝ ∞ (extChartAt 𝓘(ℝ, V) (c j) ∘ φ.symm) ay :=
            contDiffAt_transition hy.1 hyj
          have t2 : ContDiffAt ℝ ∞ (fderiv ℝ (φ ∘ (extChartAt 𝓘(ℝ, V) (c j)).symm))
              ((extChartAt 𝓘(ℝ, V) (c j) ∘ φ.symm) ay) := by
            rw [Function.comp_apply, hback_y]
            exact contDiffAt_fderiv_transition hyj hy.1
          exact t2.comp ay t1
        have h3 : ContDiffAt ℝ ∞ (fderiv ℝ (extChartAt 𝓘(ℝ, V) (c j) ∘ φ.symm)) ax :=
          contDiffAt_fderiv_transition hx.1 hxj
        exact (h1.comp (ay, ax) contDiffAt_fst).smul
          ((h2.comp (ay, ax) contDiffAt_fst).clm_comp (h3.comp (ay, ax) contDiffAt_snd))
      · have h0 : ρ j =ᶠ[𝓝 y] 0 := not_mem_tsupport_iff_eventuallyEq.1 hyj
        have h1 : ∀ᶠ p : V × V in 𝓝 (ay, ax), ρ j (φ.symm p.1) = 0 := by
          have h2 : ContinuousAt (fun p : V × V => φ.symm p.1) (ay, ax) :=
            (cmd_symm hayt).continuousAt.comp_of_eq continuousAt_fst rfl
          have h3 : Tendsto (fun p : V × V => φ.symm p.1) (𝓝 (ay, ax)) (𝓝 y) := by
            have := h2.tendsto
            rwa [hback_y] at this
          exact h3.eventually h0
        refine (contDiffAt_const (c := (0 : V →L[ℝ] V))).congr_of_eventuallyEq ?_
        filter_upwards [h1] with p hp
        rw [hp, zero_smul]
    have hJsy : ContDiffAt ℝ ∞ (chartRep (E := V) J' z) ay :=
      (contDiffOn_chartRep J' hJ z).contDiffAt ((isOpen_extChartAt_target z).mem_nhds hayt)
    have hJsx : ContDiffAt ℝ ∞ (chartRep (E := V) J' z) ax :=
      (contDiffOn_chartRep J' hJ z).contDiffAt ((isOpen_extChartAt_target z).mem_nhds haxt)
    unfold coordQ
    exact (hPs.sub ((hJsy.comp (ay, ax) contDiffAt_fst).clm_comp
      (hPs.clm_comp (hJsx.comp (ay, ax) contDiffAt_snd)))).const_smul (1 / 2 : ℝ)
  -- Local open set `Wz z` where `coordQ` is a unit
  let Wz : X → Set (X × X) := fun z =>
    (Vz z ×ˢ Vz z) ∩ {q : X × X |
      IsUnit (coordQ c ρ J' z (extChartAt 𝓘(ℝ, V) z q.2, extChartAt 𝓘(ℝ, V) z q.1))}
  have hWz_open : ∀ z, IsOpen (Wz z) := fun z => by
    rw [isOpen_iff_mem_nhds]
    intro q ⟨⟨hx, hy⟩, hunit⟩
    have hopen1 : Vz z ×ˢ Vz z ∈ 𝓝 q :=
      ((hVz_open z).prod (hVz_open z)).mem_nhds ⟨hx, hy⟩
    have hy1 : q.2 ∈ (chartAt V z).source := by
      have := hy.1; rwa [extChartAt_source] at this
    have hx1 : q.1 ∈ (chartAt V z).source := by
      have := hx.1; rwa [extChartAt_source] at this
    have hcont_y : ContinuousAt (fun r : X × X => extChartAt 𝓘(ℝ, V) z r.2) q :=
      (contMDiffAt_extChartAt' (n := ∞) hy1).continuousAt.comp continuousAt_snd
    have hcont_x : ContinuousAt (fun r : X × X => extChartAt 𝓘(ℝ, V) z r.1) q :=
      (contMDiffAt_extChartAt' (n := ∞) hx1).continuousAt.comp continuousAt_fst
    have hcont_Q : ContinuousAt
        (fun r : X × X => coordQ c ρ J' z (extChartAt 𝓘(ℝ, V) z r.2, extChartAt 𝓘(ℝ, V) z r.1)) q :=
      ContinuousAt.comp (g := coordQ c ρ J' z)
        (f := fun r : X × X => (extChartAt 𝓘(ℝ, V) z r.2, extChartAt 𝓘(ℝ, V) z r.1))
        (hcoordQ_smooth z q.1 q.2 hx hy).continuousAt (hcont_y.prod hcont_x)
    have hopen2 : {r : X × X |
        IsUnit (coordQ c ρ J' z (extChartAt 𝓘(ℝ, V) z r.2, extChartAt 𝓘(ℝ, V) z r.1))} ∈ 𝓝 q :=
      hcont_Q.preimage_mem_nhds (Units.isOpen.mem_nhds hunit)
    exact Filter.inter_mem hopen1 hopen2
  have hWz_diag : ∀ z, (z, z) ∈ Wz z := fun z => by
    refine ⟨⟨hVz_mem z, hVz_mem z⟩, ?_⟩
    show IsUnit (coordQ c ρ J' z (extChartAt 𝓘(ℝ, V) z z, extChartAt 𝓘(ℝ, V) z z))
    have hg : Good (V := V) c ρ z (z, z) := hVz_good z z z (hVz_mem z) (hVz_mem z)
    rw [← coordQ_eq c ρ hsub J' z z z hg]
    have hid : avQ (V := V) c ρ J' z z = ContinuousLinearMap.id ℝ V :=
      ContinuousLinearMap.ext (avQ_self c ρ J' hsub hsum sq' z)
    rw [hid, ContinuousLinearMap.id_comp, chartD_comp_chartDi_self (mem_extChartAt_source z)]
    exact isUnit_one
  have hWz_unit_avQ : ∀ z x y, (x, y) ∈ Wz z → IsUnit (avQ (V := V) c ρ J' y x) := by
    intro z x y ⟨⟨hx, hy⟩, hunit⟩
    have hg : Good (V := V) c ρ z (y, x) := hVz_good z x y hx hy
    have hQeq := coordQ_eq c ρ hsub J' z y x hg
    have h1 : avQ (V := V) c ρ J' y x =
        (chartDi (V := V) z y).comp
          ((coordQ c ρ J' z (extChartAt 𝓘(ℝ, V) z y, extChartAt 𝓘(ℝ, V) z x)).comp
            (chartD (E := V) z x)) := by
      rw [← hQeq]
      ext u
      simp only [ContinuousLinearMap.comp_apply]
      have h1x : chartDi (V := V) z x (chartD (E := V) z x u) = u := by
        simpa using DFunLike.congr_fun (chartDi_comp_chartD_self (V := V) hx.1) u
      have h1y : chartDi (V := V) z y (chartD (E := V) z y (avQ c ρ J' y x u)) =
          avQ c ρ J' y x u := by
        simpa using DFunLike.congr_fun (chartDi_comp_chartD_self (V := V) hy.1) (avQ c ρ J' y x u)
      rw [h1x, h1y]
    rw [h1]
    exact (isUnit_chartDi hy.1).mul (hunit.mul (isUnit_chartD hx.1))
  let Ω : Set (X × X) := ⋃ z : X, Wz z
  have hΩ_open : IsOpen Ω := isOpen_iUnion hWz_open
  have hΩ_diag : ∀ x : X, (x, x) ∈ Ω := fun x => mem_iUnion.2 ⟨x, hWz_diag x⟩
  have hΩ_unit : ∀ x y : X, (x, y) ∈ Ω → IsUnit (avQ (V := V) c ρ J' y x) := by
    intro x y hxy
    obtain ⟨z, hz⟩ := mem_iUnion.1 hxy
    exact hWz_unit_avQ z x y hz
  let trans : ∀ x y : X, TangentSpace 𝓘(ℝ, V) x ≃L[ℝ] TangentSpace 𝓘(ℝ, V) y :=
    fun x y =>
      if h : IsUnit (avQ (V := V) c ρ J' y x) then
        ContinuousLinearEquiv.ofUnit h.unit
      else
        ContinuousLinearEquiv.refl ℝ V
  have htrans_apply : ∀ x y : X, (x, y) ∈ Ω → ∀ v : V, trans x y v = avQ c ρ J' y x v := by
    intro x y hxy v
    have hu : IsUnit (avQ (V := V) c ρ J' y x) := hΩ_unit x y hxy
    change (if h : IsUnit (avQ (V := V) c ρ J' y x) then
        ContinuousLinearEquiv.ofUnit h.unit
      else
        ContinuousLinearEquiv.refl ℝ V) v = avQ c ρ J' y x v
    rw [dif_pos hu]
    change (hu.unit : V →L[ℝ] V) v = avQ c ρ J' y x v
    rw [hu.unit_spec]
  refine ⟨{
    Ω := Ω
    open_Ω := hΩ_open
    diag_mem := hΩ_diag
    trans := trans
    trans_diag := fun x => by
      ext v
      exact (htrans_apply x x (hΩ_diag x) v).trans (avQ_self c ρ J' hsub hsum sq' x v)
    trans_J := fun x y hxy v => by
      rw [htrans_apply x y hxy, htrans_apply x y hxy]
      exact avQ_intertwine c ρ J' sq' y x v
    smooth := ?_
  }⟩
  -- Smoothness on `{(y, (x, v)) | (x, y) ∈ Ω}`
  intro p₀ hp₀
  refine ContMDiffAt.contMDiffWithinAt ?_
  rcases p₀ with ⟨y₀, ⟨x₀, v₀⟩⟩
  obtain ⟨z, hz⟩ := mem_iUnion.1 hp₀
  have hx₀ : x₀ ∈ Vz z := hz.1.1
  have hy₀ : y₀ ∈ Vz z := hz.1.2
  set φz := extChartAt 𝓘(ℝ, V) z
  set φy := extChartAt 𝓘(ℝ, V) y₀
  set φx := extChartAt 𝓘(ℝ, V) x₀
  set p0 : X × TangentBundle 𝓘(ℝ, V) X := (y₀, ⟨x₀, v₀⟩)
  have h_fst : ContMDiffAt (𝓘(ℝ, V).prod 𝓘(ℝ, V).tangent) 𝓘(ℝ, V) ∞
      (fun p : X × TangentBundle 𝓘(ℝ, V) X => p.1) p0 :=
    contMDiffAt_fst
  have h_snd : ContMDiffAt (𝓘(ℝ, V).prod 𝓘(ℝ, V).tangent) 𝓘(ℝ, V).tangent ∞
      (fun p : X × TangentBundle 𝓘(ℝ, V) X => p.2) p0 :=
    contMDiffAt_snd
  have h_proj : ContMDiffAt (𝓘(ℝ, V).prod 𝓘(ℝ, V).tangent) 𝓘(ℝ, V) ∞
      (fun p : X × TangentBundle 𝓘(ℝ, V) X => p.2.1) p0 :=
    (Bundle.contMDiffAt_proj (TangentSpace 𝓘(ℝ, V))).comp p0 h_snd
  have h_fib_in : ContMDiffAt (𝓘(ℝ, V).prod 𝓘(ℝ, V).tangent) 𝓘(ℝ, V) ∞
      (fun p : X × TangentBundle 𝓘(ℝ, V) X =>
        (trivializationAt V (TangentSpace 𝓘(ℝ, V)) x₀ p.2).2) p0 :=
    ((Bundle.contMDiffAt_totalSpace (fun p : X × TangentBundle 𝓘(ℝ, V) X => p.2) p0).1 h_snd).2
  have hy₀_chart : y₀ ∈ (chartAt V z).source := by
    have := hy₀.1; rwa [extChartAt_source] at this
  have hx₀_chart : x₀ ∈ (chartAt V z).source := by
    have := hx₀.1; rwa [extChartAt_source] at this
  have h_φz_y : ContMDiffAt (𝓘(ℝ, V).prod 𝓘(ℝ, V).tangent) 𝓘(ℝ, V) ∞
      (fun p : X × TangentBundle 𝓘(ℝ, V) X => φz p.1) p0 :=
    (contMDiffAt_extChartAt' hy₀_chart).comp p0 h_fst
  have h_φz_x : ContMDiffAt (𝓘(ℝ, V).prod 𝓘(ℝ, V).tangent) 𝓘(ℝ, V) ∞
      (fun p : X × TangentBundle 𝓘(ℝ, V) X => φz p.2.1) p0 :=
    (contMDiffAt_extChartAt' hx₀_chart).comp p0 h_proj
  have h_φx_x : ContMDiffAt (𝓘(ℝ, V).prod 𝓘(ℝ, V).tangent) 𝓘(ℝ, V) ∞
      (fun p : X × TangentBundle 𝓘(ℝ, V) X => φx p.2.1) p0 :=
    (contMDiffAt_extChartAt' (mem_chart_source V x₀)).comp p0 h_proj
  -- Four smooth factors composing the fiber coordinate
  have h_f1 : ContMDiffAt (𝓘(ℝ, V).prod 𝓘(ℝ, V).tangent) 𝓘(ℝ, V →L[ℝ] V) ∞
      (fun p : X × TangentBundle 𝓘(ℝ, V) X => fderiv ℝ (φy ∘ φz.symm) (φz p.1))
      p0 :=
    ContDiffAt.comp_contMDiffAt
      (f := fun p : X × TangentBundle 𝓘(ℝ, V) X => φz p.1) (x := p0)
      (contDiffAt_fderiv_transition hy₀.1 (mem_extChartAt_source y₀)) h_φz_y
  have h_f2 : ContMDiffAt (𝓘(ℝ, V).prod 𝓘(ℝ, V).tangent) 𝓘(ℝ, V →L[ℝ] V) ∞
      (fun p : X × TangentBundle 𝓘(ℝ, V) X => coordQ c ρ J' z (φz p.1, φz p.2.1))
      p0 :=
    ContDiffAt.comp_contMDiffAt
      (f := fun p : X × TangentBundle 𝓘(ℝ, V) X => (φz p.1, φz p.2.1)) (x := p0)
      (hcoordQ_smooth z x₀ y₀ hx₀ hy₀) (h_φz_y.prod_mk_space h_φz_x)
  have h_f3 : ContMDiffAt (𝓘(ℝ, V).prod 𝓘(ℝ, V).tangent) 𝓘(ℝ, V →L[ℝ] V) ∞
      (fun p : X × TangentBundle 𝓘(ℝ, V) X => fderiv ℝ (φz ∘ φx.symm) (φx p.2.1))
      p0 :=
    ContDiffAt.comp_contMDiffAt
      (f := fun p : X × TangentBundle 𝓘(ℝ, V) X => φx p.2.1) (x := p0)
      (contDiffAt_fderiv_transition (mem_extChartAt_source x₀) hx₀.1) h_φx_x
  have h_fib_out : ContMDiffAt (𝓘(ℝ, V).prod 𝓘(ℝ, V).tangent) 𝓘(ℝ, V) ∞
      (fun p : X × TangentBundle 𝓘(ℝ, V) X =>
        fderiv ℝ (φy ∘ φz.symm) (φz p.1)
          (coordQ c ρ J' z (φz p.1, φz p.2.1)
            (fderiv ℝ (φz ∘ φx.symm) (φx p.2.1)
              (trivializationAt V (TangentSpace 𝓘(ℝ, V)) x₀ p.2).2)))
      p0 :=
    h_f1.clm_apply (h_f2.clm_apply (h_f3.clm_apply h_fib_in))
  rw [Bundle.contMDiffAt_totalSpace]
  refine ⟨h_fst, h_fib_out.congr_of_eventuallyEq ?_⟩
  have h_ev_Wz : ∀ᶠ p : X × TangentBundle 𝓘(ℝ, V) X in 𝓝 p0, (p.2.1, p.1) ∈ Wz z :=
    (h_proj.continuousAt.prod h_fst.continuousAt).preimage_mem_nhds ((hWz_open z).mem_nhds hz)
  have h_ev_y : ∀ᶠ p : X × TangentBundle 𝓘(ℝ, V) X in 𝓝 p0,
      p.1 ∈ (chartAt V y₀).source :=
    h_fst.continuousAt.preimage_mem_nhds ((chartAt V y₀).open_source.mem_nhds (mem_chart_source V y₀))
  have h_ev_x : ∀ᶠ p : X × TangentBundle 𝓘(ℝ, V) X in 𝓝 p0,
      p.2.1 ∈ (chartAt V x₀).source :=
    h_proj.continuousAt.preimage_mem_nhds ((chartAt V x₀).open_source.mem_nhds (mem_chart_source V x₀))
  filter_upwards [h_ev_Wz, h_ev_y, h_ev_x] with p hpWz hpy hpx
  rcases p with ⟨y, ⟨x, v⟩⟩
  have hxVz : x ∈ Vz z := hpWz.1.1
  have hyVz : y ∈ Vz z := hpWz.1.2
  have hpy_ext : y ∈ φy.source := by rwa [extChartAt_source]
  have hpx_ext : x ∈ φx.source := by rwa [extChartAt_source]
  have htr : trans x y v = avQ c ρ J' y x v := htrans_apply x y (mem_iUnion.2 ⟨z, hpWz⟩) v
  change (trivializationAt V (TangentSpace 𝓘(ℝ, V)) y₀
      (⟨y, trans x y v⟩ : TangentBundle 𝓘(ℝ, V) X)).2 = _
  rw [trivializationAt_snd y₀ y hpy, htr]
  rw [trivializationAt_snd x₀ x hpx]
  rw [← chartD_comp_chartDi (V := V) hpx_ext hxVz.1]
  rw [← coordQ_eq c ρ hsub J' z y x (hVz_good z x y hxVz hyVz)]
  rw [← chartD_comp_chartDi (V := V) hyVz.1 hpy_ext]
  simp only [ContinuousLinearMap.comp_apply]
  have h1x : chartDi (V := V) x₀ x (chartD (E := V) x₀ x v) = v := by
    simpa using DFunLike.congr_fun (chartDi_comp_chartD_self (V := V) hpx_ext) v
  have h2x : chartDi (V := V) z x (chartD (E := V) z x v) = v := by
    simpa using DFunLike.congr_fun (chartDi_comp_chartD_self (V := V) hxVz.1) v
  have h2y : chartDi (V := V) z y (chartD (E := V) z y (avQ c ρ J' y x v)) = avQ c ρ J' y x v := by
    simpa using DFunLike.congr_fun (chartDi_comp_chartD_self (V := V) hyVz.1) (avQ c ρ J' y x v)
  rw [h1x, h2x, h2y]

end ImplicitAtlas.Full.GW.SmoothOrient.IndexFrame.GeometryLocalAnchor.Banach.JTransport.Main
end

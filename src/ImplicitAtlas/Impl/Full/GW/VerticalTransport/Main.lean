import ImplicitAtlas.Impl.Full.GW.TamePath.ChartRep
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Data.Complex.Module
import Mathlib.Data.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.FiniteDimensional

/-!
# `J`-complex linear transport along a local addition

For a compact smooth manifold `X` with an almost complex structure `J` and a map `exp` which is
the identity on the zero section and smooth near it, we construct real linear isomorphisms
`T_(exp x v) X ≃ T_x X` commuting with `J`, equal to the identity at `v = 0`, and smooth near the
zero section when read in a fixed chart (Pardon, arXiv:1309.2370v6, §9.2).
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Filter

namespace ImplicitAtlas.Full.GW.Vertical

open ImplicitAtlas.Impl.Full.GW.TamePath.ChartRep

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-! ### Two complex structures on the same real vector space are conjugate -/

/-- `V` regarded as a complex vector space through an operator `A` with `A * A = -1`. -/
private def Cplx (A : Module.End ℝ V) (_ : A * A = -1) : Type := V

section Cplx

variable (A : Module.End ℝ V) (hA : A * A = -1)

private instance : AddCommGroup (Cplx A hA) := inferInstanceAs (AddCommGroup V)

private instance : Module ℝ (Cplx A hA) := inferInstanceAs (Module ℝ V)

private def rep : ℂ →ₐ[ℝ] Module.End ℝ V := Complex.lift ⟨A, hA⟩

private instance : Module ℂ (Cplx A hA) :=
  (Module.compHom V (rep A hA).toRingHom : Module ℂ V)

private instance : IsScalarTower ℝ ℂ (Cplx A hA) :=
  ⟨fun r c w => by
    change (rep A hA (r • c)) (show V from w) = r • (rep A hA c) (show V from w)
    rw [map_smul]
    rfl⟩

private theorem rep_I : rep A hA Complex.I = A := by
  simp [rep, Complex.lift_apply, Complex.liftAux_apply]

end Cplx

private theorem exists_intertwiner [FiniteDimensional ℝ V] (A B : Module.End ℝ V)
    (hA : A * A = -1) (hB : B * B = -1) : ∃ e : V ≃ₗ[ℝ] V, ∀ w, e (A w) = B (e w) := by
  haveI : Module.Finite ℝ (Cplx A hA) := inferInstanceAs (Module.Finite ℝ V)
  haveI : Module.Finite ℝ (Cplx B hB) := inferInstanceAs (Module.Finite ℝ V)
  haveI : Module.Finite ℂ (Cplx A hA) := Module.Finite.of_restrictScalars_finite ℝ ℂ _
  haveI : Module.Finite ℂ (Cplx B hB) := Module.Finite.of_restrictScalars_finite ℝ ℂ _
  have h : Module.finrank ℂ (Cplx A hA) = Module.finrank ℂ (Cplx B hB) := by
    have h1 := Module.finrank_mul_finrank ℝ ℂ (Cplx A hA)
    have h2 := Module.finrank_mul_finrank ℝ ℂ (Cplx B hB)
    have h3 : Module.finrank ℝ (Cplx A hA) = Module.finrank ℝ (Cplx B hB) := rfl
    rw [Complex.finrank_real_complex] at h1 h2
    omega
  let e : Cplx A hA ≃ₗ[ℂ] Cplx B hB := LinearEquiv.ofFinrankEq _ _ h
  refine ⟨e.restrictScalars ℝ, fun w => ?_⟩
  have key : e (Complex.I • (show Cplx A hA from w)) = Complex.I • e (show Cplx A hA from w) :=
    e.map_smul _ _
  have l : (Complex.I • (show Cplx A hA from w)) = (show Cplx A hA from A w) := by
    change (rep A hA Complex.I) w = A w
    rw [rep_I]
  have r : ∀ z : Cplx B hB, Complex.I • z = (show Cplx B hB from B (show V from z)) := by
    intro z
    change (rep B hB Complex.I) (show V from z) = B (show V from z)
    rw [rep_I]
  rw [l, r] at key
  exact key

/-! ### Derivatives of charts -/

variable {X : Type} [TopologicalSpace X] [ChartedSpace V X]

/-- The inverse of the derivative of the chart based at `x₀`, at the point `z`. -/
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

/-- Chain rule for a change of charts. -/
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
  have h1 := TangentBundle.trivializationAt_continuousLinearMapAt
    (I := 𝓘(ℝ, V)) (b₀ := x₀) (b := x) hx
  have h2 : chartD (E := V) x₀ x = fderivWithin ℝ (writtenInExtChartAt 𝓘(ℝ, V) 𝓘(ℝ, V) x
      (extChartAt 𝓘(ℝ, V) x₀)) (range 𝓘(ℝ, V)) (extChartAt 𝓘(ℝ, V) x x) :=
    (mdifferentiableAt_extChartAt hx).mfderiv
  rw [h2, TangentBundle.trivializationAt_apply]
  congr 1

/-! ### Averaging the chart identifications -/

section Average

variable {κ : Type} [Fintype κ] (c : κ → X) (ρ : κ → X → ℝ)
  (J : X → V →L[ℝ] V)

/-- Average of the chart identifications `T_b X → T_a X`. -/
private def avP (a b : X) : V →L[ℝ] V :=
  ∑ j, ρ j a • (chartDi (V := V) (c j) a).comp (chartD (E := V) (c j) b)

/-- The `J`-linear part of `avP`. -/
private def avQ (a b : X) : V →L[ℝ] V :=
  (1 / 2 : ℝ) • (avP c ρ a b - (J a).comp ((avP (V := V) c ρ a b).comp (J b)))

private theorem avQ_apply (a b : X) (w : V) :
    avQ c ρ J a b w = (1 / 2 : ℝ) • (avP c ρ a b w - J a (avP c ρ a b (J b w))) := rfl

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

/-- `avP` read in the chart at `x`. -/
private def coordP (x : X) (p : V × V) : V →L[ℝ] V :=
  ∑ j, ρ j ((extChartAt 𝓘(ℝ, V) x).symm p.1) •
    (fderiv ℝ (extChartAt 𝓘(ℝ, V) x ∘ (extChartAt 𝓘(ℝ, V) (c j)).symm)
        (extChartAt 𝓘(ℝ, V) (c j) ((extChartAt 𝓘(ℝ, V) x).symm p.1))).comp
      (fderiv ℝ (extChartAt 𝓘(ℝ, V) (c j) ∘ (extChartAt 𝓘(ℝ, V) x).symm) p.2)

/-- `avQ` read in the chart at `x`. -/
private def coordQ (J : X → V →L[ℝ] V) (x : X) (p : V × V) : V →L[ℝ] V :=
  (1 / 2 : ℝ) • (coordP c ρ x p -
    (chartRep (E := V) J x p.1).comp ((coordP (V := V) c ρ x p).comp (chartRep (E := V) J x p.2)))

/-- The pairs on which the coordinate formula is valid. -/
private def Good (x : X) (q : X × X) : Prop :=
  q.1 ∈ (extChartAt 𝓘(ℝ, V) x).source ∧ q.2 ∈ (extChartAt 𝓘(ℝ, V) x).source ∧
    ∀ j, ρ j q.1 ≠ 0 → q.2 ∈ (extChartAt 𝓘(ℝ, V) (c j)).source

include hsub in
private theorem coordQ_eq (J : X → V →L[ℝ] V) (x a b : X) (h : Good (V := V) c ρ x (a, b)) :
    (chartD (E := V) x a).comp ((avQ (V := V) c ρ J a b).comp (chartDi (V := V) x b)) =
      coordQ c ρ J x (extChartAt 𝓘(ℝ, V) x a, extChartAt 𝓘(ℝ, V) x b) := by
  obtain ⟨ha, hb, hj⟩ := h
  have hback : (extChartAt 𝓘(ℝ, V) x).symm (extChartAt 𝓘(ℝ, V) x a) = a :=
    (extChartAt 𝓘(ℝ, V) x).left_inv ha
  have hP : ∀ u : V, chartD (E := V) x a (avP c ρ a b (chartDi (V := V) x b u)) =
      coordP c ρ x (extChartAt 𝓘(ℝ, V) x a, extChartAt 𝓘(ℝ, V) x b) u := by
    intro u
    simp only [avP, coordP, ContinuousLinearMap.sum_apply, map_sum, hback]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h0 : ρ j a = 0
    · simp [h0]
    · have e1 := chartD_comp_chartDi (V := V) (hsub j a h0) ha
      have e2 := chartD_comp_chartDi (V := V) hb (hj j h0)
      rw [← e1, ← e2]
      simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply, map_smul]
  have hD : ∀ u : V, chartD (E := V) x b (chartDi (V := V) x b u) = u := fun u => by
    have := DFunLike.congr_fun (chartD_comp_chartDi_self (V := V) hb) u
    simpa using this
  have hD' : ∀ u : V, chartDi (V := V) x b (chartD (E := V) x b u) = u := fun u => by
    have := DFunLike.congr_fun (chartDi_comp_chartD_self (V := V) hb) u
    simpa using this
  have hJa : ∀ u : V, chartD (E := V) x a (J a u) =
      chartRep (E := V) J x (extChartAt 𝓘(ℝ, V) x a) (chartD (E := V) x a u) :=
    fun u => chartRep_apply J x ha u
  have hJb : ∀ u : V, (J b (chartDi (V := V) x b u) : V) =
      chartDi (V := V) x b (chartRep (E := V) J x (extChartAt 𝓘(ℝ, V) x b) u) := by
    intro u
    have h1 : chartD (E := V) x b (J b (chartDi (V := V) x b u)) =
        chartRep (E := V) J x (extChartAt 𝓘(ℝ, V) x b)
          (chartD (E := V) x b (chartDi (V := V) x b u)) :=
      chartRep_apply J x hb (chartDi (V := V) x b u)
    rw [hD] at h1
    rw [← h1, hD']
  refine ContinuousLinearMap.ext fun u => ?_
  change chartD (E := V) x a ((1 / 2 : ℝ) • (avP c ρ a b (chartDi (V := V) x b u) -
      J a (avP (V := V) c ρ a b (J b (chartDi (V := V) x b u))))) =
    (1 / 2 : ℝ) • (coordP c ρ x (extChartAt 𝓘(ℝ, V) x a, extChartAt 𝓘(ℝ, V) x b) u -
      chartRep (E := V) J x (extChartAt 𝓘(ℝ, V) x a)
        (coordP c ρ x (extChartAt 𝓘(ℝ, V) x a, extChartAt 𝓘(ℝ, V) x b)
          (chartRep (E := V) J x (extChartAt 𝓘(ℝ, V) x b) u)))
  rw [map_smul, map_sub, hJa, hJb, hP, hP]

end Average

/-! ### The theorem -/

theorem exists_complexTransport [FiniteDimensional ℝ V] [CompactSpace X] [T2Space X]
    (J : ∀ x : X, TangentSpace 𝓘(ℝ, V) x →L[ℝ] TangentSpace 𝓘(ℝ, V) x)
    (sq : ∀ x v, J x (J x v) = -v)
    (hJ : ContMDiff 𝓘(ℝ, V).tangent 𝓘(ℝ, V).tangent ∞
      (fun v : TangentBundle 𝓘(ℝ, V) X => (⟨v.1, J v.1 v.2⟩ : TangentBundle 𝓘(ℝ, V) X)))
    (exp : ∀ x : X, TangentSpace 𝓘(ℝ, V) x → X) (based : ∀ x, exp x 0 = x)
    (smooth : ∀ x, ContMDiffAt 𝓘(ℝ, V).tangent 𝓘(ℝ, V) ∞
      (fun t : TangentBundle 𝓘(ℝ, V) X => exp t.1 t.2) ⟨x, 0⟩) :
    ∃ transport : ∀ x (v : TangentSpace 𝓘(ℝ, V) x),
        TangentSpace 𝓘(ℝ, V) (exp x v) ≃ₗ[ℝ] TangentSpace 𝓘(ℝ, V) x,
      (∀ x v w, transport x v (J (exp x v) w) = J x (transport x v w)) ∧
      (∀ x w, transport x 0 w = (w : V)) ∧
      ∀ x : X, ∀ w : V, ContMDiffAt
        (𝓘(ℝ, V).tangent.prod 𝓘(ℝ, V)) 𝓘(ℝ, V).tangent ∞
        (fun r : TangentBundle 𝓘(ℝ, V) X × V =>
          (⟨r.1.1, transport r.1.1 r.1.2
            (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V x).symm
            ((chartAt V x) (exp r.1.1 r.1.2)) r.2)⟩ :
              TangentBundle 𝓘(ℝ, V) X)) (⟨x, 0⟩, w) := by
  -- a finite atlas and a subordinate partition of unity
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
  let J' : X → V →L[ℝ] V := fun z => J z
  have sq' : ∀ z w, J' z (J' z w) = -w := fun z w => sq z w
  -- the transport between two points
  have ex : ∀ a b : X, ∃ e : V ≃ₗ[ℝ] V, (∀ w, e (J' b w) = J' a (e w)) ∧
      (Function.Bijective (avQ c ρ J' a b) → ∀ w, e w = avQ c ρ J' a b w) := by
    intro a b
    by_cases h : Function.Bijective (avQ c ρ J' a b)
    · refine ⟨LinearEquiv.ofBijective (avQ c ρ J' a b).toLinearMap h, fun w => ?_,
        fun _ w => rfl⟩
      exact avQ_intertwine c ρ J' sq' a b w
    · obtain ⟨e, he⟩ := exists_intertwiner (J' b).toLinearMap (J' a).toLinearMap
        (LinearMap.ext fun w => sq' b w) (LinearMap.ext fun w => sq' a w)
      exact ⟨e, he, fun h' => (h h').elim⟩
  choose T hTJ hTQ using ex
  refine ⟨fun x v => T x (exp x v), fun x v w => hTJ x (exp x v) w, fun x w => ?_, fun x w => ?_⟩
  · change T x (exp x 0) w = (w : V)
    rw [based]
    have hid : ∀ u, avQ c ρ J' x x u = u := avQ_self c ρ J' hsub hsum sq' x
    have hbij : Function.Bijective (avQ c ρ J' x x) := by
      have : ⇑(avQ c ρ J' x x) = id := funext hid
      rw [this]
      exact Function.bijective_id
    rw [hTQ x x hbij, hid]
  -- smoothness near the zero section
  set φ := extChartAt 𝓘(ℝ, V) x with hφ
  have hxs : x ∈ φ.source := mem_extChartAt_source x
  set a₀ : V := φ x with ha₀
  have ha₀t : a₀ ∈ φ.target := φ.map_source hxs
  have hback : φ.symm a₀ = x := φ.left_inv hxs
  have hsymm : ContinuousAt φ.symm a₀ := (cmd_symm ha₀t).continuousAt
  -- smoothness of the coordinate formula
  have hPs : ContDiffAt ℝ ∞ (coordP c ρ x) (a₀, a₀) := by
    change ContDiffAt ℝ ∞ (fun p : V × V => ∑ j, ρ j (φ.symm p.1) •
      (fderiv ℝ (φ ∘ (extChartAt 𝓘(ℝ, V) (c j)).symm)
          (extChartAt 𝓘(ℝ, V) (c j) (φ.symm p.1))).comp
        (fderiv ℝ (extChartAt 𝓘(ℝ, V) (c j) ∘ φ.symm) p.2)) (a₀, a₀)
    refine ContDiffAt.sum fun j _ => ?_
    by_cases hj : x ∈ (extChartAt 𝓘(ℝ, V) (c j)).source
    · have h1 : ContDiffAt ℝ ∞ (fun a => ρ j (φ.symm a)) a₀ := by
        rw [← contMDiffAt_iff_contDiffAt]
        exact ((f j).contMDiff _).comp a₀ (cmd_symm ha₀t)
      have h2 : ContDiffAt ℝ ∞ (fun a => fderiv ℝ (φ ∘ (extChartAt 𝓘(ℝ, V) (c j)).symm)
          (extChartAt 𝓘(ℝ, V) (c j) (φ.symm a))) a₀ := by
        have t1 : ContDiffAt ℝ ∞ (extChartAt 𝓘(ℝ, V) (c j) ∘ φ.symm) a₀ :=
          contDiffAt_transition hxs hj
        have t2 : ContDiffAt ℝ ∞ (fderiv ℝ (φ ∘ (extChartAt 𝓘(ℝ, V) (c j)).symm))
            ((extChartAt 𝓘(ℝ, V) (c j) ∘ φ.symm) a₀) := by
          rw [Function.comp_apply, hback]
          exact contDiffAt_fderiv_transition hj hxs
        exact t2.comp a₀ t1
      have h3 : ContDiffAt ℝ ∞ (fderiv ℝ (extChartAt 𝓘(ℝ, V) (c j) ∘ φ.symm)) a₀ :=
        contDiffAt_fderiv_transition hxs hj
      exact (h1.comp (a₀, a₀) contDiffAt_fst).smul
        ((h2.comp (a₀, a₀) contDiffAt_fst).clm_comp (h3.comp (a₀, a₀) contDiffAt_snd))
    · have h0 : ρ j =ᶠ[𝓝 x] 0 := not_mem_tsupport_iff_eventuallyEq.1 fun h => hj (hts j h)
      have h1 : ∀ᶠ p : V × V in 𝓝 (a₀, a₀), ρ j (φ.symm p.1) = 0 := by
        have h2 : ContinuousAt (fun p : V × V => φ.symm p.1) (a₀, a₀) :=
          hsymm.comp_of_eq continuousAt_fst rfl
        have h3 : Tendsto (fun p : V × V => φ.symm p.1) (𝓝 (a₀, a₀)) (𝓝 x) := by
          have := h2.tendsto
          rwa [hback] at this
        exact h3.eventually h0
      refine (contDiffAt_const (c := (0 : V →L[ℝ] V))).congr_of_eventuallyEq ?_
      filter_upwards [h1] with p hp
      rw [hp, zero_smul]
  have hJs : ContDiffAt ℝ ∞ (chartRep (E := V) J' x) a₀ :=
    (contDiffOn_chartRep J' hJ x).contDiffAt ((isOpen_extChartAt_target x).mem_nhds ha₀t)
  have hQs : ContDiffAt ℝ ∞ (coordQ c ρ J' x) (a₀, a₀) := by
    unfold coordQ
    exact (hPs.sub ((hJs.comp (a₀, a₀) contDiffAt_fst).clm_comp
      (hPs.clm_comp (hJs.comp (a₀, a₀) contDiffAt_snd)))).const_smul (1 / 2 : ℝ)
  -- where the formula is valid
  have hgood : ∀ᶠ q : X × X in 𝓝 (x, x), Good (V := V) c ρ x q := by
    have h1 : ∀ᶠ q : X × X in 𝓝 (x, x), q.1 ∈ φ.source :=
      continuousAt_fst.preimage_mem_nhds ((isOpen_extChartAt_source x).mem_nhds hxs)
    have h2 : ∀ᶠ q : X × X in 𝓝 (x, x), q.2 ∈ φ.source :=
      continuousAt_snd.preimage_mem_nhds ((isOpen_extChartAt_source x).mem_nhds hxs)
    have h3 : ∀ᶠ q : X × X in 𝓝 (x, x), ∀ j, ρ j q.1 ≠ 0 →
        q.2 ∈ (extChartAt 𝓘(ℝ, V) (c j)).source := by
      rw [eventually_all]
      intro j
      by_cases hj : x ∈ (extChartAt 𝓘(ℝ, V) (c j)).source
      · have : ∀ᶠ q : X × X in 𝓝 (x, x), q.2 ∈ (extChartAt 𝓘(ℝ, V) (c j)).source :=
          continuousAt_snd.preimage_mem_nhds ((isOpen_extChartAt_source (c j)).mem_nhds hj)
        filter_upwards [this] with q hq _
        exact hq
      · have h0 : ρ j =ᶠ[𝓝 x] 0 := not_mem_tsupport_iff_eventuallyEq.1 fun h => hj (hts j h)
        have : ∀ᶠ q : X × X in 𝓝 (x, x), ρ j q.1 = 0 :=
          (continuousAt_fst (p := (x, x))).eventually h0
        filter_upwards [this] with q hq hne
        exact (hne hq).elim
    filter_upwards [h1, h2, h3] with q q1 q2 q3
    exact ⟨q1, q2, q3⟩
  have hunit : ∀ᶠ p : V × V in 𝓝 (a₀, a₀), IsUnit (coordQ c ρ J' x p) := by
    have h1 : coordQ c ρ J' x (a₀, a₀) = 1 := by
      have hg : Good (V := V) c ρ x (x, x) := hgood.self_of_nhds
      rw [ha₀, ← coordQ_eq c ρ hsub J' x x x hg]
      have hid : avQ (V := V) c ρ J x x = ContinuousLinearMap.id ℝ V :=
        ContinuousLinearMap.ext (avQ_self c ρ J' hsub hsum sq' x)
      rw [hid, ContinuousLinearMap.id_comp, chartD_comp_chartDi_self hxs]
      rfl
    refine hQs.continuousAt.preimage_mem_nhds (Units.isOpen.mem_nhds ?_)
    rw [h1]
    exact isUnit_one
  -- the maps entering the fibre coordinate
  have hsm : ContMDiffAt (𝓘(ℝ, V).tangent.prod 𝓘(ℝ, V)) 𝓘(ℝ, V) ∞
      (fun r : TangentBundle 𝓘(ℝ, V) X × V => r.1.1) (⟨x, 0⟩, w) :=
    (Bundle.contMDiffAt_proj (TangentSpace 𝓘(ℝ, V))).comp
      ((⟨x, 0⟩, w) : TangentBundle 𝓘(ℝ, V) X × V) contMDiffAt_fst
  have hex : ContMDiffAt (𝓘(ℝ, V).tangent.prod 𝓘(ℝ, V)) 𝓘(ℝ, V) ∞
      (fun r : TangentBundle 𝓘(ℝ, V) X × V => exp r.1.1 r.1.2) (⟨x, 0⟩, w) :=
    (smooth x).comp ((⟨x, 0⟩, w) : TangentBundle 𝓘(ℝ, V) X × V) contMDiffAt_fst
  have hpair : Tendsto (fun r : TangentBundle 𝓘(ℝ, V) X × V => (r.1.1, exp r.1.1 r.1.2))
      (𝓝 (⟨x, 0⟩, w)) (𝓝 (x, x)) := by
    have := (hsm.continuousAt.prod hex.continuousAt).tendsto
    simpa only [based] using this
  have hcx : ContMDiffAt 𝓘(ℝ, V) 𝓘(ℝ, V) ∞ φ x :=
    contMDiffAt_extChartAt' (mem_chart_source V x)
  have hA : ContMDiffAt (𝓘(ℝ, V).tangent.prod 𝓘(ℝ, V)) 𝓘(ℝ, V) ∞
      (fun r : TangentBundle 𝓘(ℝ, V) X × V => φ r.1.1) (⟨x, 0⟩, w) :=
    hcx.comp ((⟨x, 0⟩, w) : TangentBundle 𝓘(ℝ, V) X × V) hsm
  have hB : ContMDiffAt (𝓘(ℝ, V).tangent.prod 𝓘(ℝ, V)) 𝓘(ℝ, V) ∞
      (fun r : TangentBundle 𝓘(ℝ, V) X × V => φ (exp r.1.1 r.1.2)) (⟨x, 0⟩, w) := by
    have h1 : ContMDiffAt 𝓘(ℝ, V) 𝓘(ℝ, V) ∞ φ (exp x 0) := by
      rw [based]
      exact hcx
    exact h1.comp ((⟨x, 0⟩, w) : TangentBundle 𝓘(ℝ, V) X × V) hex
  have hval : (φ x, φ (exp x 0)) = (a₀, a₀) := by rw [based]
  have hQm : ContMDiffAt (𝓘(ℝ, V).tangent.prod 𝓘(ℝ, V)) 𝓘(ℝ, V →L[ℝ] V) ∞
      (fun r : TangentBundle 𝓘(ℝ, V) X × V =>
        coordQ c ρ J' x (φ r.1.1, φ (exp r.1.1 r.1.2))) (⟨x, 0⟩, w) := by
    have h1 : ContDiffAt ℝ ∞ (coordQ c ρ J' x) (φ x, φ (exp x 0)) := by
      rw [hval]
      exact hQs
    exact ContDiffAt.comp_contMDiffAt
      (f := fun r : TangentBundle 𝓘(ℝ, V) X × V => (φ r.1.1, φ (exp r.1.1 r.1.2)))
      (x := (⟨x, 0⟩, w)) h1 (hA.prod_mk_space hB)
  have hfib : ContMDiffAt (𝓘(ℝ, V).tangent.prod 𝓘(ℝ, V)) 𝓘(ℝ, V) ∞
      (fun r : TangentBundle 𝓘(ℝ, V) X × V =>
        coordQ c ρ J' x (φ r.1.1, φ (exp r.1.1 r.1.2)) r.2) (⟨x, 0⟩, w) :=
    hQm.clm_apply contMDiffAt_snd
  rw [Bundle.contMDiffAt_totalSpace]
  refine ⟨hsm, hfib.congr_of_eventuallyEq ?_⟩
  have hu : ∀ᶠ r : TangentBundle 𝓘(ℝ, V) X × V in 𝓝 (⟨x, 0⟩, w),
      IsUnit (coordQ c ρ J' x (φ r.1.1, φ (exp r.1.1 r.1.2))) := by
    have h1 : Tendsto (fun r : TangentBundle 𝓘(ℝ, V) X × V => (φ r.1.1, φ (exp r.1.1 r.1.2)))
        (𝓝 (⟨x, 0⟩, w)) (𝓝 (a₀, a₀)) := by
      have := (hA.continuousAt.prod hB.continuousAt).tendsto
      rwa [hval] at this
    exact h1.eventually hunit
  filter_upwards [hpair.eventually hgood, hu] with r hg hunit_r
  set a := r.1.1 with ha
  set b := exp r.1.1 r.1.2 with hb
  have hQeq := coordQ_eq c ρ hsub J' x a b hg
  have hbij : Function.Bijective (avQ c ρ J' a b) := by
    have hG : Function.Bijective (coordQ c ρ J' x (φ a, φ b)) := by
      obtain ⟨u, hu⟩ := hunit_r
      rw [← hu]
      exact (ContinuousLinearEquiv.ofUnit u).bijective
    have key : ∀ z : V, chartD (E := V) x a (avQ c ρ J' a b z) =
        coordQ c ρ J' x (φ a, φ b) (chartD (E := V) x b z) := by
      intro z
      have h1 := DFunLike.congr_fun hQeq (chartD (E := V) x b z)
      have h2 : chartDi (V := V) x b (chartD (E := V) x b z) = z := by
        have := DFunLike.congr_fun (chartDi_comp_chartD_self (V := V) hg.2.1) z
        simpa using this
      simp only [ContinuousLinearMap.comp_apply, h2] at h1
      exact h1
    have hDa : Function.Bijective (chartD (E := V) x a) := by
      refine Function.bijective_iff_has_inverse.2 ⟨chartDi (V := V) x a, fun z => ?_, fun z => ?_⟩
      · have := DFunLike.congr_fun (chartDi_comp_chartD_self (V := V) hg.1) z
        simpa using this
      · have := DFunLike.congr_fun (chartD_comp_chartDi_self (V := V) hg.1) z
        simpa using this
    have hDb : Function.Bijective (chartD (E := V) x b) := by
      refine Function.bijective_iff_has_inverse.2 ⟨chartDi (V := V) x b, fun z => ?_, fun z => ?_⟩
      · have := DFunLike.congr_fun (chartDi_comp_chartD_self (V := V) hg.2.1) z
        simpa using this
      · have := DFunLike.congr_fun (chartD_comp_chartDi_self (V := V) hg.2.1) z
        simpa using this
    have hcomp : Function.Bijective (chartD (E := V) x a ∘ avQ c ρ J' a b) := by
      have : (chartD (E := V) x a ∘ avQ c ρ J' a b) =
          coordQ c ρ J' x (φ a, φ b) ∘ chartD (E := V) x b := funext key
      rw [this]
      exact hG.comp hDb
    exact (Function.Bijective.of_comp_iff' hDa _).1 hcomp
  have has : a ∈ (chartAt V x).source := by
    have := hg.1
    rwa [extChartAt_source] at this
  change (trivializationAt V (TangentSpace 𝓘(ℝ, V)) x
      (⟨a, T a b (chartDi (V := V) x b r.2)⟩ : TangentBundle 𝓘(ℝ, V) X)).2 =
    coordQ c ρ J' x (φ a, φ b) r.2
  rw [trivializationAt_snd x a has, hTQ a b hbij, ← hQeq]
  rfl

end ImplicitAtlas.Full.GW.Vertical
end

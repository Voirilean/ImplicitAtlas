import ImplicitAtlas.Specs.Full.SA.SectionAtlas
import ImplicitAtlas.Impl.PhaseOne.Sections.Transversality.Projection.Main
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.Atlas.IFT

/-!
# The local projection of the cylinder section atlas

Pardon, arXiv:1309.2370, Definition 3.1.1 (ix) and 3.2.1 (ii) for the thickenings of a section
over `B × [0,1]` (Definition 5.3.1).

If `y` is related to a regular point `x` by the footprint map of `I ⊆ J`, then `y` is regular and
`X_J` near `y` is an interior model `ℝ^m × E_{J∖I}` or a boundary model
`[0,∞) × ℝ^m × E_{J∖I}`.

The interval coordinate is replaced by the distance `σ` to the end nearest to the chart at `y`.
Both cases use the same local equation in `(u, e, σ)`: for `σ > 0` the Euclidean implicit function
theorem `zero_set_homeo`, and for `σ = 0` the half space version `IFT.proved`.
-/

open Bundle
open scoped Manifold ContDiff Topology
noncomputable section

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 1000000

namespace ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.Atlas.LProj

open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.SA

/-! ### The interval factor -/

/-- A half line coordinate `σ` on `[0,1]` at the end used by the chart of `t₀`. -/
theorem iccCoord (t₀ : Set.Icc (0 : ℝ) 1) :
    ∃ (σ : Set.Icc (0 : ℝ) 1 → ℝ) (τ : ℝ → Set.Icc (0 : ℝ) 1),
      Continuous σ ∧ Continuous τ ∧ (∀ t, τ (σ t) = t) ∧
      (∀ x, 0 ≤ x → x ≤ 1 → σ (τ x) = x) ∧ (∀ t, 0 ≤ σ t) ∧
      (∀ x : ℝ, 0 ≤ x → x < 1 →
        x • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) ∈ (extChartAt (𝓡∂ 1) t₀).target ∧
        (extChartAt (𝓡∂ 1) t₀).symm (x • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) = τ x) ∧
      extChartAt (𝓡∂ 1) t₀ t₀ = σ t₀ • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) ∧
      σ t₀ < 1 ∧ (∀ t : Set.Icc (0 : ℝ) 1, σ t < 1 → ((t.val = 0 ∨ t.val = 1) ↔ σ t = 0)) := by
  have he0 : ∀ x : ℝ, (x • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 0 = x := fun x => by
    simp
  have hsymm : ∀ (x : ℝ) (hx : 0 ≤ (x • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 0),
      (𝓡∂ 1).symm (x • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) =
        (⟨x • EuclideanSpace.single (0 : Fin 1) (1 : ℝ), hx⟩ : EuclideanHalfSpace 1) :=
    fun x hx => (𝓡∂ 1).left_inv ⟨x • EuclideanSpace.single (0 : Fin 1) (1 : ℝ), hx⟩
  have hrange : ∀ (x : ℝ), 0 ≤ x →
      x • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) ∈ Set.range (𝓡∂ 1) := fun x hx =>
    ⟨⟨x • EuclideanSpace.single (0 : Fin 1) (1 : ℝ), by rw [he0]; exact hx⟩, rfl⟩
  by_cases h : t₀.val < 1
  · have hc : chartAt (EuclideanHalfSpace 1) t₀ = IccLeftChart (0 : ℝ) 1 := if_pos h
    have hext : extChartAt (𝓡∂ 1) t₀ = (IccLeftChart (0 : ℝ) 1).extend (𝓡∂ 1) := by
      unfold extChartAt
      rw [hc]
    refine ⟨fun t => t.val, fun x => Set.projIcc 0 1 zero_le_one x, continuous_subtype_val,
      continuous_projIcc, fun t => Set.projIcc_val zero_le_one t,
      fun x h0 h1 => by
        show (Set.projIcc (0 : ℝ) 1 zero_le_one x).val = x
        rw [Set.projIcc_of_mem zero_le_one ⟨h0, h1⟩],
      fun t => t.2.1, fun x h0 h1 => ?_, ?_, h, fun t ht => ?_⟩
    · have hpos : 0 ≤ (x • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 0 := by
        rw [he0]
        exact h0
      rw [hext]
      refine ⟨?_, ?_⟩
      · rw [PartialHomeomorph.extend_target]
        refine ⟨?_, hrange x h0⟩
        rw [Set.mem_preimage, hsymm x hpos]
        show (x • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 0 < 1 - 0
        rw [he0, sub_zero]
        exact h1
      · rw [PartialHomeomorph.extend_coe_symm, Function.comp_apply, hsymm x hpos]
        refine Subtype.ext ?_
        show min ((x • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 0 + 0) 1 =
          (Set.projIcc (0 : ℝ) 1 zero_le_one x).val
        rw [he0, add_zero, min_eq_left h1.le, Set.projIcc_of_mem zero_le_one ⟨h0, h1.le⟩]
    · rw [hext]
      ext i
      fin_cases i
      show t₀.val - 0 = (t₀.val • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 0
      rw [he0, sub_zero]
    · constructor
      · rintro (h0 | h1)
        · exact h0
        · exact absurd h1 (ne_of_lt ht)
      · exact Or.inl
  · have h1 : t₀.val = 1 := le_antisymm t₀.2.2 (not_lt.1 h)
    have hc : chartAt (EuclideanHalfSpace 1) t₀ = IccRightChart (0 : ℝ) 1 := if_neg h
    have hext : extChartAt (𝓡∂ 1) t₀ = (IccRightChart (0 : ℝ) 1).extend (𝓡∂ 1) := by
      unfold extChartAt
      rw [hc]
    refine ⟨fun t => 1 - t.val, fun x => Set.projIcc 0 1 zero_le_one (1 - x),
      continuous_const.sub continuous_subtype_val,
      continuous_projIcc.comp (continuous_const.sub continuous_id), fun t => ?_,
      fun x hx0 hx1 => ?_, fun t => sub_nonneg.2 t.2.2, fun x hx0 hx1 => ?_, ?_, ?_,
      fun t ht => ?_⟩
    · show Set.projIcc (0 : ℝ) 1 zero_le_one (1 - (1 - t.val)) = t
      rw [sub_sub_cancel]
      exact Set.projIcc_val zero_le_one t
    · show 1 - (Set.projIcc (0 : ℝ) 1 zero_le_one (1 - x)).val = x
      rw [Set.projIcc_of_mem zero_le_one ⟨by linarith, by linarith⟩]
      exact sub_sub_cancel 1 x
    · have hpos : 0 ≤ (x • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 0 := by
        rw [he0]
        exact hx0
      rw [hext]
      refine ⟨?_, ?_⟩
      · rw [PartialHomeomorph.extend_target]
        refine ⟨?_, hrange x hx0⟩
        rw [Set.mem_preimage, hsymm x hpos]
        show (x • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 0 < 1 - 0
        rw [he0, sub_zero]
        exact hx1
      · rw [PartialHomeomorph.extend_coe_symm, Function.comp_apply, hsymm x hpos]
        refine Subtype.ext ?_
        show max (1 - (x • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 0) 0 =
          (Set.projIcc (0 : ℝ) 1 zero_le_one (1 - x)).val
        rw [he0, max_eq_left (by linarith),
          Set.projIcc_of_mem zero_le_one ⟨by linarith, by linarith⟩]
    · rw [hext]
      ext i
      fin_cases i
      show 1 - t₀.val = ((1 - t₀.val) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 0
      rw [he0]
    · show 1 - t₀.val < 1
      rw [h1, sub_self]
      exact zero_lt_one
    · have ht' : 1 - t.val < 1 := ht
      constructor
      · rintro (h0 | h0)
        · linarith
        · show 1 - t.val = 0
          rw [h0, sub_self]
      · intro h0
        have h0' : 1 - t.val = 0 := h0
        exact Or.inr (by linarith)

/-! ### The boundary of the cylinder -/

section Boundary

variable {B : Type} [TopologicalSpace B] [T2Space B] {n : ℕ} [ChartedSpace (VFC.Rn n) B]
  [IsManifold 𝓘(ℝ, VFC.Rn n) ∞ B]

theorem mem_boundary (p : B × Set.Icc (0 : ℝ) 1) :
    p ∈ baseBoundary (𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1)) (B × Set.Icc (0 : ℝ) 1) ↔
      p.2.val = 0 ∨ p.2.val = 1 := by
  constructor
  · intro hp
    by_contra h
    obtain ⟨h0, h1⟩ := not_or.1 h
    have h1' : p.2.val < 1 := lt_of_le_of_ne p.2.2.2 h1
    have h0' : 0 < p.2.val := lt_of_le_of_ne p.2.2.1 (Ne.symm h0)
    have hc : chartAt (EuclideanHalfSpace 1) p.2 = IccLeftChart (0 : ℝ) 1 := if_pos h1'
    have hm := hp ((chartAt (VFC.Rn n) p.1).prod (chartAt (EuclideanHalfSpace 1) p.2))
      ⟨_, chart_mem_atlas _ p.1, _, chart_mem_atlas _ p.2, rfl⟩
      ⟨mem_chart_source _ p.1, mem_chart_source _ p.2⟩
    rw [ModelWithCorners.range_prod, frontier_prod_eq] at hm
    have hu : Set.range (𝓘(ℝ, VFC.Rn n)) = Set.univ := by simp
    rw [hu, frontier_univ, Set.empty_prod, Set.union_empty] at hm
    have h2 := hm.2
    rw [frontier_range_modelWithCornersEuclideanHalfSpace, hc] at h2
    have h3 : (0 : ℝ) = p.2.val - 0 := h2
    linarith
  · rintro (h | h)
    · have hp : p = (p.1, cylBot) := Prod.ext rfl (Subtype.ext h)
      rw [hp]
      exact mk_cylBot_mem_baseBoundary 𝓘(ℝ, VFC.Rn n) p.1
    · intro e he hx
      obtain ⟨e₁, _, e₂, h₂, rfl⟩ := he
      have h₂' : e₂ = IccLeftChart (0 : ℝ) 1 ∨ e₂ = IccRightChart (0 : ℝ) 1 := h₂
      have htop : p.2 ∈ e₂.source := hx.2
      rcases h₂' with rfl | rfl
      · have : p.2.val < 1 := htop
        exact absurd h (ne_of_lt this)
      · rw [ModelWithCorners.range_prod, frontier_prod_eq]
        refine Or.inl ⟨subset_closure (Set.mem_range_self _), ?_⟩
        rw [frontier_range_modelWithCornersEuclideanHalfSpace]
        show (0 : ℝ) = 1 - p.2.val
        rw [h, sub_self]

/-- A direction tangent to both sides at a boundary point has no normal component. -/
theorem tangent_boundary (a : VFC.Rn n) (v : VFC.Rn n × EuclideanSpace ℝ (Fin 1))
    (hv : v ∈ tangentDirections (𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1))
      (a, (0 : EuclideanSpace ℝ (Fin 1)))) : v.2 = 0 := by
  have hv' : ∀ᶠ t in 𝓝 (0 : ℝ), 0 ≤ t * v.2 0 := hv.mono fun t ht => by
    rw [ModelWithCorners.range_prod] at ht
    have h2 := ht.2
    rw [range_modelWithCornersEuclideanHalfSpace] at h2
    simpa using h2
  obtain ⟨δ, hδ, h⟩ := Metric.eventually_nhds_iff.1 hv'
  have h1 := h (y := δ / 2) (by
    rw [Real.dist_eq, sub_zero, abs_of_pos (by linarith)]
    linarith)
  have h2 := h (y := -(δ / 2)) (by
    rw [Real.dist_eq, sub_zero, abs_neg, abs_of_pos (by linarith)]
    linarith)
  have h3 : v.2 0 = 0 := by
    have h4 : 0 ≤ v.2 0 := nonneg_of_mul_nonneg_right h1 (by linarith)
    have h5 : v.2 0 ≤ 0 := by nlinarith
    exact le_antisymm h5 h4
  ext i
  fin_cases i
  exact h3

end Boundary

/-! ### Smoothness of the local equation on a general base -/

section Local

variable {X : Type} [TopologicalSpace X] [T2Space X]
  {EB : Type} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  [ChartedSpace HB X] [IsManifold IB ∞ X] {r : ℕ}
  {F : X → Type} [∀ x, AddCommGroup (F x)] [∀ x, Module ℝ (F x)]
  [TopologicalSpace (TotalSpace (VFC.Rn r) F)] [∀ x, TopologicalSpace (F x)]
  [FiberBundle (VFC.Rn r) F] [VectorBundle ℝ (VFC.Rn r) F]
  [ContMDiffVectorBundle ∞ (VFC.Rn r) F IB]
  {ι : Type}
  (s : ContMDiffSection IB (VFC.Rn r) ∞ F) (φ : ι → ThickeningDatum IB r F)

/-- The chart coordinates on which the local equation is smooth. -/
def localDomain (J : Finset ι) (p₀ : X) : Set (EB × Obs (famDim φ) J) :=
  {u | u.1 ∈ (extChartAt IB p₀).target ∧
    (extChartAt IB p₀).symm u.1 ∈ (trivializationAt (VFC.Rn r) F p₀).baseSet ∧
    ∀ a ∈ J, (extChartAt IB p₀).symm u.1 ∈ (φ a).V}

theorem contDiffOn_localEq (J : Finset ι) (p₀ : X) :
    ContDiffOn ℝ ∞ (localEquation s φ J p₀) (localDomain (IB := IB) φ J p₀) := by
  intro p hp
  have hp1 := hp.1
  have hp2 := hp.2.1
  have hp3 := hp.2.2
  have hdecomp : ∀ q ∈ localDomain (IB := IB) φ J p₀, localEquation s φ J p₀ q =
      (trivializationAt (VFC.Rn r) F p₀ (TotalSpace.mk' (VFC.Rn r)
        ((extChartAt IB p₀).symm q.1) (s ((extChartAt IB p₀).symm q.1)))).2 +
      ∑ a : ↥J, (trivializationAt (VFC.Rn r) F p₀ (TotalSpace.mk' (VFC.Rn r)
        ((extChartAt IB p₀).symm q.1)
        ((φ a.val).L ((extChartAt IB p₀).symm q.1) (q.2 a)))).2 := by
    intro q hq
    have hq2 := hq.2.1
    have hφ : ∀ v : F ((extChartAt IB p₀).symm q.1),
        (trivializationAt (VFC.Rn r) F p₀ (TotalSpace.mk' (VFC.Rn r)
          ((extChartAt IB p₀).symm q.1) v)).2 =
        ((trivializationAt (VFC.Rn r) F p₀).continuousLinearEquivAt ℝ
          ((extChartAt IB p₀).symm q.1) hq2) v := fun v => rfl
    unfold localEquation famEq
    simp only [hφ, map_add, map_sum]
  have hsymm : ContMDiffWithinAt 𝓘(ℝ, EB × Obs (famDim φ) J) IB ∞
      (fun q : EB × Obs (famDim φ) J => (extChartAt IB p₀).symm q.1)
      (localDomain (IB := IB) φ J p₀) p :=
    (contMDiffOn_extChartAt_symm p₀ p.1 hp1).comp p
      (contDiff_fst.contMDiff.contMDiffAt.contMDiffWithinAt) (fun q hq => hq.1)
  have hfib : ∀ f : EB × Obs (famDim φ) J → TotalSpace (VFC.Rn r) F,
      ContMDiffWithinAt 𝓘(ℝ, EB × Obs (famDim φ) J) (IB.prod 𝓘(ℝ, VFC.Rn r)) ∞ f
        (localDomain (IB := IB) φ J p₀) p →
      (f p).proj ∈ (trivializationAt (VFC.Rn r) F p₀).baseSet →
      ContDiffWithinAt ℝ ∞ (fun q => (trivializationAt (VFC.Rn r) F p₀ (f q)).2)
        (localDomain (IB := IB) φ J p₀) p := by
    intro f hf hb
    have hm : f p ∈ (trivializationAt (VFC.Rn r) F p₀).source :=
      (trivializationAt (VFC.Rn r) F p₀).mem_source.mpr hb
    have h2 : ContMDiffAt (IB.prod 𝓘(ℝ, VFC.Rn r)) (IB.prod 𝓘(ℝ, VFC.Rn r)) ∞
        (trivializationAt (VFC.Rn r) F p₀) (f p) :=
      (trivializationAt (VFC.Rn r) F p₀).contMDiffOn.contMDiffAt
        ((trivializationAt (VFC.Rn r) F p₀).open_source.mem_nhds hm)
    exact ((h2.comp_contMDiffWithinAt p hf).snd).contDiffWithinAt
  have hF0 : ContDiffWithinAt ℝ ∞ (fun q : EB × Obs (famDim φ) J =>
      (trivializationAt (VFC.Rn r) F p₀ (TotalSpace.mk' (VFC.Rn r)
        ((extChartAt IB p₀).symm q.1) (s ((extChartAt IB p₀).symm q.1)))).2)
      (localDomain (IB := IB) φ J p₀) p := by
    have hσ : ContMDiff IB (IB.prod 𝓘(ℝ, VFC.Rn r)) ∞
        (fun y : X => TotalSpace.mk' (VFC.Rn r) y (s y)) := s.contMDiff_toFun
    exact hfib (fun q => TotalSpace.mk' (VFC.Rn r) ((extChartAt IB p₀).symm q.1)
      (s ((extChartAt IB p₀).symm q.1))) ((hσ _).comp_contMDiffWithinAt p hsymm) hp2
  have hFa : ∀ a : ↥J, ContDiffWithinAt ℝ ∞ (fun q : EB × Obs (famDim φ) J =>
      (trivializationAt (VFC.Rn r) F p₀ (TotalSpace.mk' (VFC.Rn r)
        ((extChartAt IB p₀).symm q.1)
        ((φ a.val).L ((extChartAt IB p₀).symm q.1) (q.2 a)))).2)
      (localDomain (IB := IB) φ J p₀) p := by
    intro a
    have hpair : ContMDiffWithinAt 𝓘(ℝ, EB × Obs (famDim φ) J)
        (IB.prod 𝓘(ℝ, VFC.Rn (famDim φ a.val))) ∞
        (fun q : EB × Obs (famDim φ) J => ((extChartAt IB p₀).symm q.1, q.2 a))
        (localDomain (IB := IB) φ J p₀) p := by
      refine ContMDiffWithinAt.prod_mk hsymm ?_
      exact ((ContinuousLinearMap.proj (R := ℝ)
        (φ := fun a : ↥J => VFC.Rn (famDim φ a.val)) a).contDiff.comp
          contDiff_snd).contMDiff.contMDiffAt.contMDiffWithinAt
    have hmem : ((extChartAt IB p₀).symm p.1, p.2 a) ∈
        {q : X × VFC.Rn (famDim φ a.val) | q.1 ∈ (φ a.val).V} := hp3 a.val a.property
    have hL := (φ a.val).smooth _ hmem
    exact hfib (fun q => TotalSpace.mk' (VFC.Rn r) ((extChartAt IB p₀).symm q.1)
      ((φ a.val).L ((extChartAt IB p₀).symm q.1) (q.2 a)))
      (hL.comp p hpair (fun q hq => hq.2.2 a.val a.property)) hp2
  have hsum := hF0.add
    (ContDiffWithinAt.sum fun a (_ : a ∈ (Finset.univ : Finset ↥J)) => hFa a)
  exact hsum.congr (fun q hq => hdecomp q hq) (hdecomp p hp)

theorem hasFDerivWithinAt_localEq (J : Finset ι) (p₀ : X) (e : Obs (famDim φ) J)
    (h : ∀ a ∈ J, p₀ ∈ (φ a).V) :
    HasFDerivWithinAt (localEquation s φ J p₀) (jointLinearization s φ J (p₀, e))
      (Set.range IB ×ˢ Set.univ) (extChartAt IB p₀ p₀, e) := by
  have hinv : (extChartAt IB p₀).symm (extChartAt IB p₀ p₀) = p₀ := extChartAt_to_inv p₀
  have hmem : (extChartAt IB p₀ p₀, e) ∈ localDomain (IB := IB) φ J p₀ := by
    refine ⟨mem_extChartAt_target p₀, ?_, fun a ha => ?_⟩
    · show (extChartAt IB p₀).symm (extChartAt IB p₀ p₀) ∈ _
      rw [hinv]
      exact FiberBundle.mem_baseSet_trivializationAt _ _ p₀
    · show (extChartAt IB p₀).symm (extChartAt IB p₀ p₀) ∈ _
      rw [hinv]
      exact h a ha
  have hW : IsOpen ((trivializationAt (VFC.Rn r) F p₀).baseSet ∩ ⋂ a ∈ J, (φ a).V) :=
    (trivializationAt (VFC.Rn r) F p₀).open_baseSet.inter
      (isOpen_biInter_finset fun a _ => (φ a).isOpen_V)
  have hT : (extChartAt IB p₀).target ∩ (extChartAt IB p₀).symm ⁻¹'
      ((trivializationAt (VFC.Rn r) F p₀).baseSet ∩ ⋂ a ∈ J, (φ a).V) ∈
      𝓝[Set.range IB] (extChartAt IB p₀ p₀) := by
    refine Filter.inter_mem (extChartAt_target_mem_nhdsWithin p₀) ?_
    refine mem_nhdsWithin_of_mem_nhds ?_
    refine (continuousAt_extChartAt_symm p₀).preimage_mem_nhds (hW.mem_nhds ?_)
    rw [hinv]
    exact ⟨FiberBundle.mem_baseSet_trivializationAt _ _ p₀, Set.mem_iInter₂.2 h⟩
  have hn : localDomain (IB := IB) φ J p₀ ∈
      𝓝[Set.range IB ×ˢ Set.univ] (extChartAt IB p₀ p₀, e) := by
    rw [nhdsWithin_prod_eq, nhdsWithin_univ]
    refine Filter.mem_of_superset (Filter.prod_mem_prod hT Filter.univ_mem) ?_
    rintro u ⟨⟨h1, h2⟩, -⟩
    exact ⟨h1, h2.1, Set.mem_iInter₂.1 h2.2⟩
  exact ((((contDiffOn_localEq s φ J p₀) _ hmem).differentiableWithinAt
    (by simp)).mono_of_mem_nhdsWithin hn).hasFDerivWithinAt

theorem jointLinearization_obsExtend [DecidableEq ι] (I J : Finset ι) (h : I ⊆ J) (p₀ : X)
    (e : Obs (famDim φ) I) (hV : ∀ a ∈ J, p₀ ∈ (φ a).V) (v : EB) (w : Obs (famDim φ) I) :
    jointLinearization s φ J (p₀, obsExtend I J e) (v, obsExtend I J w) =
      jointLinearization s φ I (p₀, e) (v, w) := by
  let P : EB × Obs (famDim φ) I →L[ℝ] EB × Obs (famDim φ) J :=
    (ContinuousLinearMap.id ℝ EB).prodMap (ImplicitAtlas.PhaseOne.obsExtendL I J)
  have hcomp : localEquation s φ I p₀ = localEquation s φ J p₀ ∘ P := by
    funext u
    have h1 : ∀ x : X, famEq s φ J x (obsExtend I J u.2) = famEq s φ I x u.2 :=
      fun x => famEq_obsExtend s φ I J h x u.2
    show (trivializationAt (VFC.Rn r) F p₀ (TotalSpace.mk' (VFC.Rn r)
        ((extChartAt IB p₀).symm u.1) (famEq s φ I ((extChartAt IB p₀).symm u.1) u.2))).2 =
      (trivializationAt (VFC.Rn r) F p₀ (TotalSpace.mk' (VFC.Rn r)
        ((extChartAt IB p₀).symm u.1)
        (famEq s φ J ((extChartAt IB p₀).symm u.1) (obsExtend I J u.2)))).2
    rw [h1]
  have hJ := hasFDerivWithinAt_localEq s φ J p₀ (obsExtend I J e) hV
  have hP : P (extChartAt IB p₀ p₀, e) = (extChartAt IB p₀ p₀, obsExtend I J e) := rfl
  rw [← hP] at hJ
  have hI := hJ.comp (s := Set.range IB ×ˢ Set.univ) (extChartAt IB p₀ p₀, e)
    P.hasFDerivWithinAt (fun u hu => ⟨hu.1, trivial⟩)
  rw [← hcomp] at hI
  have huniq : UniqueDiffWithinAt ℝ (Set.range IB ×ˢ (Set.univ : Set (Obs (famDim φ) I)))
      (extChartAt IB p₀ p₀, e) :=
    (IB.uniqueDiffOn.prod uniqueDiffOn_univ) _
      ⟨extChartAt_target_subset_range p₀ (mem_extChartAt_target p₀), trivial⟩
  have h2 := hI.fderivWithin huniq
  show _ = fderivWithin ℝ (localEquation s φ I p₀) (Set.range IB ×ˢ Set.univ)
    (extChartAt IB p₀ p₀, e) (v, w)
  rw [h2]
  rfl

end Local

/-! ### The cylinder -/

section Cylinder

variable {B : Type} [TopologicalSpace B] [T2Space B] {n r : ℕ}
  [ChartedSpace (VFC.Rn n) B] [IsManifold 𝓘(ℝ, VFC.Rn n) ∞ B]
  {F : B × Set.Icc (0 : ℝ) 1 → Type} [∀ x, AddCommGroup (F x)] [∀ x, Module ℝ (F x)]
  [TopologicalSpace (TotalSpace (VFC.Rn r) F)] [∀ x, TopologicalSpace (F x)]
  [FiberBundle (VFC.Rn r) F] [VectorBundle ℝ (VFC.Rn r) F]
  [ContMDiffVectorBundle ∞ (VFC.Rn r) F (𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1))]
  {ι : Type}
  (s : ContMDiffSection (𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1)) (VFC.Rn r) ∞ F)
  (φ : ι → ThickeningDatum (𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1)) r F)

/-- `(u, e, σ) ↦ ((u, σ), e)`. -/
def cylLin (J : Finset ι) :
    (VFC.Rn n × Obs (famDim φ) J) × ℝ →L[ℝ]
      (VFC.Rn n × EuclideanSpace ℝ (Fin 1)) × Obs (famDim φ) J :=
  (((ContinuousLinearMap.fst ℝ (VFC.Rn n) (Obs (famDim φ) J)).comp
      (ContinuousLinearMap.fst ℝ (VFC.Rn n × Obs (famDim φ) J) ℝ)).prod
    ((ContinuousLinearMap.snd ℝ (VFC.Rn n × Obs (famDim φ) J) ℝ).smulRight
      (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)))).prod
  ((ContinuousLinearMap.snd ℝ (VFC.Rn n) (Obs (famDim φ) J)).comp
    (ContinuousLinearMap.fst ℝ (VFC.Rn n × Obs (famDim φ) J) ℝ))

theorem cylLin_apply (J : Finset ι) (z : (VFC.Rn n × Obs (famDim φ) J) × ℝ) :
    cylLin φ J z = ((z.1.1, z.2 • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)), z.1.2) := rfl

/-- The local equation in the coordinates `(u, e, σ)`. -/
def cylEq (J : Finset ι) (p₀ : B × Set.Icc (0 : ℝ) 1)
    (z : (VFC.Rn n × Obs (famDim φ) J) × ℝ) : VFC.Rn r :=
  localEquation s φ J p₀ (cylLin φ J z)

/-- The point of `(B × [0,1]) × E_J` with coordinates `z`. -/
def cylPoint (J : Finset ι) (p₀ : B × Set.Icc (0 : ℝ) 1) (τ : ℝ → Set.Icc (0 : ℝ) 1)
    (z : (VFC.Rn n × Obs (famDim φ) J) × ℝ) : (B × Set.Icc (0 : ℝ) 1) × Obs (famDim φ) J :=
  (((chartAt (VFC.Rn n) p₀.1).symm z.1.1, τ z.2), z.1.2)

/-- The coordinates of a point of the thickening. -/
def cylCoords (J : Finset ι) (p₀ : B × Set.Icc (0 : ℝ) 1) (σ : Set.Icc (0 : ℝ) 1 → ℝ)
    (p : ↥(famSpace s φ J)) : (VFC.Rn n × Obs (famDim φ) J) × ℝ :=
  ((chartAt (VFC.Rn n) p₀.1 p.val.1.1, p.val.2), σ p.val.1.2)

/-- The open set of coordinates on which the equation is defined. -/
def cylDomain (J : Finset ι) (p₀ : B × Set.Icc (0 : ℝ) 1) (τ : ℝ → Set.Icc (0 : ℝ) 1) :
    Set ((VFC.Rn n × Obs (famDim φ) J) × ℝ) :=
  {z | z.1.1 ∈ (chartAt (VFC.Rn n) p₀.1).target ∧ z.2 < 1 ∧
    (cylPoint φ J p₀ τ z).1 ∈ (trivializationAt (VFC.Rn r) F p₀).baseSet ∧
    ∀ a ∈ J, (cylPoint φ J p₀ τ z).1 ∈ (φ a).V}

theorem continuousOn_cylPoint (J : Finset ι) (p₀ : B × Set.Icc (0 : ℝ) 1)
    (τ : ℝ → Set.Icc (0 : ℝ) 1) (hτ : Continuous τ) :
    ContinuousOn (cylPoint φ J p₀ τ)
      {z | z.1.1 ∈ (chartAt (VFC.Rn n) p₀.1).target} := by
  refine ContinuousOn.prod (ContinuousOn.prod ?_ (hτ.comp continuous_snd).continuousOn)
    (continuous_snd.comp continuous_fst).continuousOn
  exact (chartAt (VFC.Rn n) p₀.1).continuousOn_symm.comp
    (continuous_fst.comp continuous_fst).continuousOn (fun _ h => h)

theorem isOpen_cylDomain (J : Finset ι) (p₀ : B × Set.Icc (0 : ℝ) 1)
    (τ : ℝ → Set.Icc (0 : ℝ) 1) (hτ : Continuous τ) : IsOpen (cylDomain φ J p₀ τ) := by
  have hW : IsOpen ((trivializationAt (VFC.Rn r) F p₀).baseSet ∩ ⋂ a ∈ J, (φ a).V) :=
    (trivializationAt (VFC.Rn r) F p₀).open_baseSet.inter
      (isOpen_biInter_finset fun a _ => (φ a).isOpen_V)
  have hA : IsOpen {z : (VFC.Rn n × Obs (famDim φ) J) × ℝ |
      z.1.1 ∈ (chartAt (VFC.Rn n) p₀.1).target} :=
    (chartAt (VFC.Rn n) p₀.1).open_target.preimage (continuous_fst.comp continuous_fst)
  have h1 := (continuous_fst.comp_continuousOn
    (continuousOn_cylPoint φ J p₀ τ hτ)).isOpen_inter_preimage hA hW
  have h2 := h1.inter (isOpen_lt (continuous_snd :
    Continuous (fun z : (VFC.Rn n × Obs (famDim φ) J) × ℝ => z.2)) continuous_const
      (g := fun _ => (1 : ℝ)))
  convert h2 using 1
  ext z
  constructor
  · rintro ⟨ha, hb, hc, hd⟩
    exact ⟨⟨ha, hc, Set.mem_iInter₂.2 hd⟩, hb⟩
  · rintro ⟨⟨ha, hc, hd⟩, hb⟩
    exact ⟨ha, hb, hc, Set.mem_iInter₂.1 hd⟩

theorem cylLin_symm (J : Finset ι) (p₀ : B × Set.Icc (0 : ℝ) 1)
    (τ : ℝ → Set.Icc (0 : ℝ) 1)
    (hch : ∀ x : ℝ, 0 ≤ x → x < 1 →
      x • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) ∈ (extChartAt (𝓡∂ 1) p₀.2).target ∧
      (extChartAt (𝓡∂ 1) p₀.2).symm (x • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) = τ x)
    (z : (VFC.Rn n × Obs (famDim φ) J) × ℝ)
    (hz : z.1.1 ∈ (chartAt (VFC.Rn n) p₀.1).target) (h0 : 0 ≤ z.2) (h1 : z.2 < 1) :
    (cylLin φ J z).1 ∈ (extChartAt (𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1)) p₀).target ∧
      (extChartAt (𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1)) p₀).symm (cylLin φ J z).1 =
        (cylPoint φ J p₀ τ z).1 := by
  have hbt : (extChartAt 𝓘(ℝ, VFC.Rn n) p₀.1).target = (chartAt (VFC.Rn n) p₀.1).target := by
    simp [extChartAt, PartialHomeomorph.extend]
  have hbs : ∀ u, (extChartAt 𝓘(ℝ, VFC.Rn n) p₀.1).symm u =
      (chartAt (VFC.Rn n) p₀.1).symm u := fun u => by
    simp [extChartAt, PartialHomeomorph.extend]
  obtain ⟨h2, h3⟩ := hch z.2 h0 h1
  rw [extChartAt_prod]
  refine ⟨⟨?_, h2⟩, Prod.ext (hbs z.1.1) h3⟩
  show z.1.1 ∈ (extChartAt 𝓘(ℝ, VFC.Rn n) p₀.1).target
  rw [hbt]
  exact hz

theorem cylEq_zero_iff (J : Finset ι) (p₀ : B × Set.Icc (0 : ℝ) 1)
    (τ : ℝ → Set.Icc (0 : ℝ) 1)
    (hch : ∀ x : ℝ, 0 ≤ x → x < 1 →
      x • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) ∈ (extChartAt (𝓡∂ 1) p₀.2).target ∧
      (extChartAt (𝓡∂ 1) p₀.2).symm (x • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) = τ x)
    (z : (VFC.Rn n × Obs (famDim φ) J) × ℝ) (hz : z ∈ cylDomain φ J p₀ τ) (h0 : 0 ≤ z.2) :
    cylEq s φ J p₀ z = 0 ↔
      famEq s φ J (cylPoint φ J p₀ τ z).1 (cylPoint φ J p₀ τ z).2 = 0 := by
  have hs := (cylLin_symm φ J p₀ τ hch z hz.1 h0 hz.2.1).2
  have key : ∀ x : B × Set.Icc (0 : ℝ) 1, x = (cylPoint φ J p₀ τ z).1 →
      ((trivializationAt (VFC.Rn r) F p₀ (TotalSpace.mk' (VFC.Rn r) x
        (famEq s φ J x z.1.2))).2 = 0 ↔
        famEq s φ J (cylPoint φ J p₀ τ z).1 z.1.2 = 0) := by
    rintro x rfl
    exact ((trivializationAt (VFC.Rn r) F p₀).continuousLinearEquivAt ℝ _
      hz.2.2.1).map_eq_zero_iff
  exact key _ hs

theorem contDiffOn_cylEq (J : Finset ι) (p₀ : B × Set.Icc (0 : ℝ) 1)
    (τ : ℝ → Set.Icc (0 : ℝ) 1)
    (hch : ∀ x : ℝ, 0 ≤ x → x < 1 →
      x • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) ∈ (extChartAt (𝓡∂ 1) p₀.2).target ∧
      (extChartAt (𝓡∂ 1) p₀.2).symm (x • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) = τ x) :
    ContDiffOn ℝ ∞ (cylEq s φ J p₀) (cylDomain φ J p₀ τ ∩ {z | 0 ≤ z.2}) := by
  refine (contDiffOn_localEq s φ J p₀).comp (cylLin φ J).contDiff.contDiffOn ?_
  rintro z ⟨hz, h0⟩
  obtain ⟨h1, h2⟩ := cylLin_symm φ J p₀ τ hch z hz.1 h0 hz.2.1
  refine ⟨h1, ?_, fun a ha => ?_⟩
  · rw [h2]
    exact hz.2.2.1
  · rw [h2]
    exact hz.2.2.2 a ha

/-- The coordinates give a chart of the thickening onto the zero set of the local equation. -/
theorem cylChart (J : Finset ι) (p₀ : B × Set.Icc (0 : ℝ) 1)
    (σ : Set.Icc (0 : ℝ) 1 → ℝ) (τ : ℝ → Set.Icc (0 : ℝ) 1) (hσ : Continuous σ)
    (hτ : Continuous τ) (hτσ : ∀ t, τ (σ t) = t) (hστ : ∀ x, 0 ≤ x → x ≤ 1 → σ (τ x) = x)
    (hσ0 : ∀ t, 0 ≤ σ t)
    (hch : ∀ x : ℝ, 0 ≤ x → x < 1 →
      x • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) ∈ (extChartAt (𝓡∂ 1) p₀.2).target ∧
      (extChartAt (𝓡∂ 1) p₀.2).symm (x • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) = τ x)
    (O : Set ((VFC.Rn n × Obs (famDim φ) J) × ℝ)) (hO : IsOpen O)
    (hOU : O ⊆ cylDomain φ J p₀ τ) (P : (VFC.Rn n × Obs (famDim φ) J) × ℝ → Prop)
    (hP : ∀ z ∈ O, 0 ≤ z.2 → cylEq s φ J p₀ z = 0 → P z)
    (hP' : ∀ z, P z → z ∈ O → 0 ≤ z.2 ∧ cylEq s φ J p₀ z = 0)
    (y : ↥(famSpace s φ J)) (hy1 : y.val.1.1 ∈ (chartAt (VFC.Rn n) p₀.1).source)
    (hy2 : cylCoords s φ J p₀ σ y ∈ O) :
    ∃ Φ : PartialHomeomorph ↥(famSpace s φ J) {z // P z},
      y ∈ Φ.source ∧ ∀ p ∈ Φ.source,
        (Φ p).val = cylCoords s φ J p₀ σ p ∧ cylCoords s φ J p₀ σ p ∈ O := by
  classical
  let S : Set ↥(famSpace s φ J) :=
    {p | p.val.1.1 ∈ (chartAt (VFC.Rn n) p₀.1).source ∧ cylCoords s φ J p₀ σ p ∈ O}
  let T : Set {z // P z} := {w | w.val ∈ O}
  have hpc : ∀ p : ↥(famSpace s φ J), p.val.1.1 ∈ (chartAt (VFC.Rn n) p₀.1).source →
      cylPoint φ J p₀ τ (cylCoords s φ J p₀ σ p) = p.val := by
    intro p hp
    refine Prod.ext (Prod.ext ?_ (hτσ _)) rfl
    exact (chartAt (VFC.Rn n) p₀.1).left_inv hp
  have h1 : ∀ p ∈ S, P (cylCoords s φ J p₀ σ p) := by
    intro p hp
    refine hP _ hp.2 (hσ0 _) ?_
    rw [cylEq_zero_iff s φ J p₀ τ hch _ (hOU hp.2) (by exact hσ0 _), hpc p hp.1]
    exact p.property.2
  have h2 : ∀ w ∈ T, cylPoint φ J p₀ τ w.val ∈ famSpace s φ J := by
    intro w hw
    have h := hP' _ w.property hw
    exact ⟨(hOU hw).2.2.2, (cylEq_zero_iff s φ J p₀ τ hch _ (hOU hw) h.1).1 h.2⟩
  have hcp : ∀ (w : {z // P z}) (hw : w ∈ T),
      cylCoords s φ J p₀ σ ⟨cylPoint φ J p₀ τ w.val, h2 w hw⟩ = w.val := by
    intro w hw
    have h := hP' _ w.property hw
    refine Prod.ext (Prod.ext ?_ rfl) (hστ _ h.1 (hOU hw).2.1.le)
    exact (chartAt (VFC.Rn n) p₀.1).right_inv (hOU hw).1
  have hyS : y ∈ S := ⟨hy1, hy2⟩
  let f : ↥(famSpace s φ J) → {z // P z} := fun p =>
    if h : p ∈ S then ⟨cylCoords s φ J p₀ σ p, h1 p h⟩
    else ⟨cylCoords s φ J p₀ σ y, h1 y hyS⟩
  let g : {z // P z} → ↥(famSpace s φ J) := fun w =>
    if h : w ∈ T then ⟨cylPoint φ J p₀ τ w.val, h2 w h⟩ else y
  have hf : ∀ p ∈ S, (f p).val = cylCoords s φ J p₀ σ p := by
    intro p hp
    simp only [f, dif_pos hp]
  have hg : ∀ w (hw : w ∈ T), g w = ⟨cylPoint φ J p₀ τ w.val, h2 w hw⟩ := by
    intro w hw
    simp only [g, dif_pos hw]
  have hfT : ∀ p ∈ S, f p ∈ T := by
    intro p hp
    show (f p).val ∈ O
    rw [hf p hp]
    exact hp.2
  have hgS : ∀ w ∈ T, g w ∈ S := by
    intro w hw
    rw [hg w hw]
    refine ⟨(chartAt (VFC.Rn n) p₀.1).map_target (hOU hw).1, ?_⟩
    rw [hcp w hw]
    exact hw
  have hcont : ContinuousOn (cylCoords s φ J p₀ σ)
      {p | p.val.1.1 ∈ (chartAt (VFC.Rn n) p₀.1).source} := by
    refine ContinuousOn.prod (ContinuousOn.prod ?_
      (continuous_snd.comp continuous_subtype_val).continuousOn)
      (hσ.comp (continuous_snd.comp (continuous_fst.comp continuous_subtype_val))).continuousOn
    exact (chartAt (VFC.Rn n) p₀.1).continuousOn.comp
      (continuous_fst.comp (continuous_fst.comp continuous_subtype_val)).continuousOn
      (fun _ h => h)
  have hSopen : IsOpen S :=
    hcont.isOpen_inter_preimage ((chartAt (VFC.Rn n) p₀.1).open_source.preimage
      (continuous_fst.comp (continuous_fst.comp continuous_subtype_val))) hO
  refine ⟨{ toFun := f
            invFun := g
            source := S
            target := T
            map_source' := hfT
            map_target' := hgS
            left_inv' := ?_
            right_inv' := ?_
            open_source := hSopen
            open_target := hO.preimage continuous_subtype_val
            continuousOn_toFun := ?_
            continuousOn_invFun := ?_ }, hyS, fun p hp => ⟨hf p hp, hp.2⟩⟩
  · intro p hp
    rw [hg _ (hfT p hp)]
    refine Subtype.ext ?_
    show cylPoint φ J p₀ τ (f p).val = p.val
    rw [hf p hp]
    exact hpc p hp.1
  · intro w hw
    refine Subtype.ext ?_
    rw [hf _ (hgS w hw), hg w hw]
    exact hcp w hw
  · refine Topology.IsInducing.subtypeVal.continuousOn_iff.2 ?_
    exact (hcont.mono (fun p hp => hp.1)).congr hf
  · refine Topology.IsInducing.subtypeVal.continuousOn_iff.2 ?_
    have h0 : ContinuousOn (fun w : {z // P z} => cylPoint φ J p₀ τ w.val) T :=
      (continuousOn_cylPoint φ J p₀ τ hτ).comp continuous_subtype_val.continuousOn
        (fun w hw => (hOU hw).1)
    refine h0.congr fun w hw => ?_
    exact congrArg Subtype.val (hg w hw)

theorem main [DecidableEq ι] (I J : Finset ι) (y : (famCharts s φ).space J)
    (x : (famCharts s φ).space I) (hf : GA.Foot (famTransitions s φ) I J y x)
    (hx : x ∈ (famCharts s φ).reg I) :
    y ∈ (famCharts s φ).reg J ∧
      GA.LocalProjection (famCharts s φ)
        ((Module.finrank ℝ (VFC.Rn n × EuclideanSpace ℝ (Fin 1)) : ℤ) - (r : ℤ)) I J y := by
  obtain ⟨hIJ, hz, hψ⟩ := hf
  have hz' : ∀ a : ↥J, a.val ∉ I → (show ↥(famSpace s φ J) from y).val.2 a = 0 := hz
  have hxv : (show ↥(famSpace s φ I) from x).val =
      ((show ↥(famSpace s φ J) from y).val.1,
        obsRestrict hIJ (show ↥(famSpace s φ J) from y).val.2) := by
    rw [← hψ]
    rfl
  change ↥(famSpace s φ J) at y
  change ↥(famSpace s φ I) at x
  have hx' : x ∈ famRegular s φ I := hx
  have hx1 : x.val.1 = y.val.1 := congrArg Prod.fst hxv
  have hy2 : obsExtend I J x.val.2 = y.val.2 := by
    have h2 : x.val.2 = obsRestrict hIJ y.val.2 := congrArg Prod.snd hxv
    rw [h2]
    exact obsExtend_obsRestrict hIJ y.val.2 hz'
  have hV : ∀ a ∈ J, y.val.1 ∈ (φ a).V := y.property.1
  have hlin : ∀ (v : VFC.Rn n × EuclideanSpace ℝ (Fin 1)) (w : Obs (famDim φ) I),
      jointLinearization s φ J y.val (v, obsExtend I J w) =
        jointLinearization s φ I x.val (v, w) := by
    intro v w
    have e1 : y.val = (y.val.1, obsExtend I J x.val.2) := Prod.ext rfl hy2.symm
    have e2 : x.val = (y.val.1, x.val.2) := Prod.ext hx1 rfl
    calc jointLinearization s φ J y.val (v, obsExtend I J w)
        = jointLinearization s φ J (y.val.1, obsExtend I J x.val.2) (v, obsExtend I J w) := by
          rw [← e1]
      _ = jointLinearization s φ I (y.val.1, x.val.2) (v, w) :=
          jointLinearization_obsExtend s φ I J hIJ y.val.1 x.val.2 hV v w
      _ = jointLinearization s φ I x.val (v, w) := by rw [← e2]
  have hreg : ∀ w : VFC.Rn r, ∃ v ∈ tangentDirections (𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1))
      (extChartAt (𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1)) y.val.1 y.val.1),
      ∃ e : Obs (famDim φ) I, jointLinearization s φ I x.val (v, e) = w := by
    rw [← hx1]
    exact hx'
  have hyreg : y ∈ famRegular s φ J := by
    intro w
    obtain ⟨v, hv, e, he⟩ := hreg w
    exact ⟨v, hv, obsExtend I J e, (hlin v e).trans he⟩
  refine ⟨hyreg, ?_⟩
  obtain ⟨σ, τ, hσ, hτ, hτσ, hστ, hσ0, hch, hct, hσ1, hbd⟩ := iccCoord y.val.1.2
  have hu₀ : extChartAt (𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1)) y.val.1 y.val.1 =
      (chartAt (VFC.Rn n) y.val.1.1 y.val.1.1,
        σ y.val.1.2 • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) := by
    rw [extChartAt_prod]
    refine Prod.ext ?_ hct
    show extChartAt 𝓘(ℝ, VFC.Rn n) y.val.1.1 y.val.1.1 = _
    simp [extChartAt, PartialHomeomorph.extend]
  let z₀ := cylCoords s φ J y.val.1 σ y
  have hLz : cylLin φ J z₀ =
      (extChartAt (𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1)) y.val.1 y.val.1, y.val.2) := by
    rw [hu₀]
    rfl
  have hpt : cylPoint φ J y.val.1 τ z₀ = y.val :=
    Prod.ext (Prod.ext ((chartAt (VFC.Rn n) y.val.1.1).left_inv (mem_chart_source _ _))
      (hτσ _)) rfl
  have hpt1 : (cylPoint φ J y.val.1 τ z₀).1 = y.val.1 := congrArg Prod.fst hpt
  have hz₀U : z₀ ∈ cylDomain φ J y.val.1 τ := by
    refine ⟨(chartAt (VFC.Rn n) y.val.1.1).map_source (mem_chart_source _ _), hσ1, ?_,
      fun a ha => ?_⟩
    · rw [hpt1]
      exact FiberBundle.mem_baseSet_trivializationAt _ _ _
    · rw [hpt1]
      exact hV a ha
  have hG₀ : cylEq s φ J y.val.1 z₀ = 0 := by
    rw [cylEq_zero_iff s φ J y.val.1 τ hch z₀ hz₀U (hσ0 _), hpt]
    exact y.property.2
  have hderiv : HasFDerivWithinAt (cylEq s φ J y.val.1)
      ((jointLinearization s φ J y.val).comp (cylLin φ J)) {z | 0 ≤ z.2} z₀ := by
    have h := hasFDerivWithinAt_localEq s φ J y.val.1 y.val.2 hV
    rw [← hLz] at h
    refine h.comp z₀ (cylLin φ J).hasFDerivWithinAt ?_
    intro z hz
    refine ⟨?_, trivial⟩
    rw [ModelWithCorners.range_prod]
    refine ⟨?_, ?_⟩
    · show z.1.1 ∈ Set.range (𝓘(ℝ, VFC.Rn n))
      simp
    · rw [range_modelWithCornersEuclideanHalfSpace]
      show 0 ≤ (z.2 • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 0
      simpa using hz
  have hRn : ∀ d : ℕ, Module.finrank ℝ (VFC.Rn d) = d := fun d => finrank_euclideanSpace_fin
  have hE1 : Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) = 1 := finrank_euclideanSpace_fin
  have hfo : ∀ K : Finset ι, Module.finrank ℝ (Obs (famDim φ) K) = ∑ a ∈ K, famDim φ a :=
    fun K => ImplicitAtlas.PhaseOne.finrank_obs K
  have hsplit : ∑ a ∈ J \ I, famDim φ a + ∑ a ∈ I, famDim φ a = ∑ a ∈ J, famDim φ a :=
    Finset.sum_sdiff hIJ
  have hsplitZ : ((∑ a ∈ J \ I, famDim φ a : ℕ) : ℤ) + ((∑ a ∈ I, famDim φ a : ℕ) : ℤ) =
      ((∑ a ∈ J, famDim φ a : ℕ) : ℤ) := by exact_mod_cast hsplit
  have hdimE : (GA.dimE (GA.Trivial.labels (famChartData s φ)) I : ℤ) =
      ((∑ a ∈ I, famDim φ a : ℕ) : ℤ) := by
    rw [Nat.cast_sum]
    exact GA.Trivial.dim_eq (famChartData s φ) I
  have hbound : ∀ (V : Type) [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
      (T : V →ₗ[ℝ] VFC.Rn r), Function.Surjective T → r ≤ Module.finrank ℝ V := by
    intro V _ _ _ T hT
    have hle := LinearMap.finrank_range_le T
    rw [LinearMap.range_eq_top.mpr hT, finrank_top, hRn] at hle
    exact hle
  by_cases h0 : σ y.val.1.2 = 0
  · right
    have hz₀' : (z₀.1, (0 : ℝ)) = z₀ := Prod.ext rfl h0.symm
    have hsurj : ∀ w : VFC.Rn r, ∃ v : VFC.Rn n × Obs (famDim φ) I,
        jointLinearization s φ I x.val ((v.1, 0), v.2) = w := by
      intro w
      obtain ⟨v, hv, e, he⟩ := hreg w
      have hv2 : v.2 = 0 := by
        rw [hu₀, h0, zero_smul] at hv
        exact tangent_boundary _ v hv
      refine ⟨(v.1, e), ?_⟩
      have hv' : ((v.1, 0) : VFC.Rn n × EuclideanSpace ℝ (Fin 1)) = v := Prod.ext rfl hv2.symm
      show jointLinearization s φ I x.val ((v.1, 0), e) = w
      rw [hv']
      exact he
    have hr : r ≤ n + ∑ a ∈ I, famDim φ a := by
      have h := hbound (VFC.Rn n × Obs (famDim φ) I)
        ((jointLinearization s φ I x.val).toLinearMap.comp
          (LinearMap.prodMap (LinearMap.inl ℝ (VFC.Rn n) (EuclideanSpace ℝ (Fin 1)))
            LinearMap.id)) hsurj
      rwa [Module.finrank_prod, hRn, hfo] at h
    obtain ⟨m, hm⟩ : ∃ m : ℕ, m + r = n + ∑ a ∈ I, famDim φ a :=
      ⟨n + ∑ a ∈ I, famDim φ a - r, Nat.sub_add_cancel hr⟩
    have hmZ : (m : ℤ) + (r : ℤ) = (n : ℤ) + ((∑ a ∈ I, famDim φ a : ℕ) : ℤ) := by
      exact_mod_cast hm
    let q : VFC.Rn n × Obs (famDim φ) J →L[ℝ] Obs (famDim φ) (J \ I) :=
      (ImplicitAtlas.PhaseOne.obsAdded I J).comp
        (ContinuousLinearMap.snd ℝ (VFC.Rn n) (Obs (famDim φ) J))
    have hq : Function.Surjective q := by
      intro w
      obtain ⟨g, hg⟩ := ImplicitAtlas.PhaseOne.obsAdded_surjective (k := famDim φ) I J w
      exact ⟨(0, g), hg⟩
    have hU := isOpen_cylDomain φ J y.val.1 τ hτ
    have hz₀U' : (z₀.1, (0 : ℝ)) ∈ cylDomain φ J y.val.1 τ := by
      rw [hz₀']
      exact hz₀U
    have hG₀' : cylEq s φ J y.val.1 (z₀.1, 0) = 0 := by
      rw [hz₀']
      exact hG₀
    have hd : HasFDerivWithinAt (cylEq s φ J y.val.1)
        ((jointLinearization s φ J y.val).comp (cylLin φ J))
        (cylDomain φ J y.val.1 τ ∩ {z | 0 ≤ z.2}) (z₀.1, 0) := by
      rw [hz₀']
      exact hderiv.mono Set.inter_subset_right
    have huniq : UniqueDiffWithinAt ℝ (cylDomain φ J y.val.1 τ ∩ {z | 0 ≤ z.2}) (z₀.1, 0) := by
      have hH : {z : (VFC.Rn n × Obs (famDim φ) J) × ℝ | 0 ≤ z.2} =
          Set.univ ×ˢ Set.Ici 0 := by
        ext z
        simp
      rw [Set.inter_comm, hH]
      exact ((uniqueDiffOn_univ.prod (uniqueDiffOn_Ici 0)).inter hU) _
        ⟨⟨trivial, le_refl (0 : ℝ)⟩, hz₀U'⟩
    have hsurj' : ∀ w : VFC.Rn r, ∃ v : VFC.Rn n × Obs (famDim φ) J, q v = 0 ∧
        fderivWithin ℝ (cylEq s φ J y.val.1) (cylDomain φ J y.val.1 τ ∩ {z | 0 ≤ z.2})
          (z₀.1, 0) (v, 0) = w := by
      intro w
      obtain ⟨v, hv⟩ := hsurj w
      refine ⟨(v.1, obsExtend I J v.2),
        ImplicitAtlas.PhaseOne.obsAdded_obsExtend I J v.2, ?_⟩
      rw [hd.fderivWithin huniq]
      have e : cylLin φ J ((v.1, obsExtend I J v.2), 0) = ((v.1, 0), obsExtend I J v.2) := by
        rw [cylLin_apply, zero_smul]
      show jointLinearization s φ J y.val (cylLin φ J ((v.1, obsExtend I J v.2), 0)) = w
      rw [e, hlin]
      exact hv
    have hmfr : (m : ℤ) = (Module.finrank ℝ (VFC.Rn n × Obs (famDim φ) J) : ℤ) -
        Module.finrank ℝ (VFC.Rn r) - Module.finrank ℝ (Obs (famDim φ) (J \ I)) := by
      rw [Module.finrank_prod, hRn, hRn, hfo, hfo, Nat.cast_add]
      omega
    obtain ⟨e₀, he₀, he₀q⟩ := IFT.proved (VFC.Rn n × Obs (famDim φ) J)
      (Obs (famDim φ) (J \ I)) (VFC.Rn r) (cylDomain φ J y.val.1 τ) hU (cylEq s φ J y.val.1)
      (contDiffOn_cylEq s φ J y.val.1 τ hch) z₀.1 hz₀U' hG₀' q hq hsurj' m hmfr
    obtain ⟨Φ, hΦy, hΦ⟩ := cylChart s φ J y.val.1 σ τ hσ hτ hτσ hστ hσ0 hch
      (cylDomain φ J y.val.1 τ) hU (Set.Subset.refl _)
      (fun z => z ∈ cylDomain φ J y.val.1 τ ∧ 0 ≤ z.2 ∧ cylEq s φ J y.val.1 z = 0)
      (fun z hz h0 hg => ⟨hz, h0, hg⟩) (fun z hz _ => ⟨hz.2.1, hz.2.2⟩) y
      (mem_chart_source _ _) hz₀U
    have hΦy' : Φ y = ⟨(z₀.1, 0), hz₀U', le_refl _, hG₀'⟩ :=
      Subtype.ext ((hΦ y hΦy).1.trans hz₀'.symm)
    refine ⟨m, ?_, Φ.trans e₀, ⟨hΦy, ?_⟩, ?_, ?_⟩
    · rw [hdimE, Module.finrank_prod, hRn, hE1, Nat.cast_add, Nat.cast_one]
      omega
    · show Φ y ∈ e₀.source
      rw [hΦy']
      exact he₀
    · show y.val.1 ∈ baseBoundary (𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1)) (B × Set.Icc (0 : ℝ) 1)
      rw [mem_boundary]
      exact (hbd _ hσ1).2 h0
    · intro z hz
      have hz1 : z ∈ Φ.source := hz.1
      have hz2 : Φ z ∈ e₀.source := hz.2
      have h := he₀q (Φ z) hz2
      have hv := (hΦ z hz1).1
      have hlt : σ (show ↥(famSpace s φ J) from z).val.1.2 < 1 := ((hΦ z hz1).2).2.1
      refine ⟨?_, ?_⟩
      · funext a
        show (e₀ (Φ z)).2 a = (show ↥(famSpace s φ J) from z).val.2
          ⟨a.val, (Finset.mem_sdiff.mp a.property).1⟩
        rw [h.1, hv]
        rfl
      · show (show ↥(famSpace s φ J) from z).val.1 ∈
          baseBoundary (𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1)) (B × Set.Icc (0 : ℝ) 1) ↔
            (e₀ (Φ z)).1.1.val = 0
        rw [mem_boundary, h.2, hv]
        exact hbd _ hlt
  · left
    have hpos : 0 < z₀.2 := lt_of_le_of_ne (hσ0 _) (Ne.symm h0)
    have hU := isOpen_cylDomain φ J y.val.1 τ hτ
    have hO : IsOpen (cylDomain φ J y.val.1 τ ∩ {z | 0 < z.2}) :=
      hU.inter (isOpen_lt continuous_const continuous_snd)
    have hG : ContDiffOn ℝ ∞ (cylEq s φ J y.val.1)
        (cylDomain φ J y.val.1 τ ∩ {z | 0 < z.2}) :=
      (contDiffOn_cylEq s φ J y.val.1 τ hch).mono
        (Set.inter_subset_inter_right _ fun z (hz : 0 < z.2) => le_of_lt hz)
    have hd : HasFDerivAt (cylEq s φ J y.val.1)
        ((jointLinearization s φ J y.val).comp (cylLin φ J)) z₀ :=
      hderiv.hasFDerivAt (Filter.mem_of_superset
        ((isOpen_lt continuous_const continuous_snd).mem_nhds hpos)
        (fun z (hz : 0 < z.2) => le_of_lt hz))
    have hr : r ≤ n + 1 + ∑ a ∈ I, famDim φ a := by
      have h := hbound ((VFC.Rn n × EuclideanSpace ℝ (Fin 1)) × Obs (famDim φ) I)
        (jointLinearization s φ I x.val).toLinearMap (fun w => by
          obtain ⟨v, _, e, he⟩ := hreg w
          exact ⟨(v, e), he⟩)
      rwa [Module.finrank_prod, Module.finrank_prod, hRn, hE1, hfo] at h
    obtain ⟨m, hm⟩ : ∃ m : ℕ, m + r = n + 1 + ∑ a ∈ I, famDim φ a :=
      ⟨n + 1 + ∑ a ∈ I, famDim φ a - r, Nat.sub_add_cancel hr⟩
    have hmZ : (m : ℤ) + (r : ℤ) = (n : ℤ) + 1 + ((∑ a ∈ I, famDim φ a : ℕ) : ℤ) := by
      exact_mod_cast hm
    let q : (VFC.Rn n × Obs (famDim φ) J) × ℝ →L[ℝ] Obs (famDim φ) (J \ I) :=
      (ImplicitAtlas.PhaseOne.obsAdded I J).comp
        ((ContinuousLinearMap.snd ℝ (VFC.Rn n) (Obs (famDim φ) J)).comp
          (ContinuousLinearMap.fst ℝ (VFC.Rn n × Obs (famDim φ) J) ℝ))
    have hq : Function.Surjective q := by
      intro w
      obtain ⟨g, hg⟩ := ImplicitAtlas.PhaseOne.obsAdded_surjective (k := famDim φ) I J w
      exact ⟨((0, g), 0), hg⟩
    have hsurj' : ∀ w : VFC.Rn r, ∃ v : (VFC.Rn n × Obs (famDim φ) J) × ℝ, q v = 0 ∧
        fderiv ℝ (cylEq s φ J y.val.1) z₀ v = w := by
      intro w
      obtain ⟨v, _, e, he⟩ := hreg w
      refine ⟨((v.1, obsExtend I J e), v.2 0),
        ImplicitAtlas.PhaseOne.obsAdded_obsExtend I J e, ?_⟩
      rw [hd.fderiv]
      have hv2 : v.2 0 • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) = v.2 := by
        ext i
        fin_cases i
        simp
      have e' : cylLin φ J ((v.1, obsExtend I J e), v.2 0) = (v, obsExtend I J e) := by
        rw [cylLin_apply]
        exact Prod.ext (Prod.ext rfl hv2) rfl
      show jointLinearization s φ J y.val (cylLin φ J ((v.1, obsExtend I J e), v.2 0)) = w
      rw [e', hlin]
      exact he
    have hmfr : (m : ℤ) =
        (Module.finrank ℝ ((VFC.Rn n × Obs (famDim φ) J) × ℝ) : ℤ) -
          Module.finrank ℝ (VFC.Rn r) - Module.finrank ℝ (Obs (famDim φ) (J \ I)) := by
      rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_self, hRn, hRn, hfo, hfo,
        Nat.cast_add, Nat.cast_add, Nat.cast_one]
      omega
    obtain ⟨e₀, he₀, he₀q⟩ := ImplicitAtlas.PhaseOne.zero_set_homeo hO hG
      (z₀ := z₀) ⟨hz₀U, hpos⟩ hG₀ q hq hsurj' m hmfr
    obtain ⟨Φ, hΦy, hΦ⟩ := cylChart s φ J y.val.1 σ τ hσ hτ hτσ hστ hσ0 hch
      (cylDomain φ J y.val.1 τ ∩ {z | 0 < z.2}) hO Set.inter_subset_left
      (fun z => cylEq s φ J y.val.1 z = 0)
      (fun z _ _ hg => hg) (fun z hz hzO => ⟨le_of_lt hzO.2, hz⟩) y
      (mem_chart_source _ _) ⟨hz₀U, hpos⟩
    have hΦy' : Φ y = ⟨z₀, hG₀⟩ := Subtype.ext (hΦ y hΦy).1
    refine ⟨m, ?_, Φ.trans e₀, ⟨hΦy, ?_⟩, ?_⟩
    · rw [hdimE, Module.finrank_prod, hRn, hE1, Nat.cast_add, Nat.cast_one]
      omega
    · show Φ y ∈ e₀.source
      rw [hΦy']
      exact he₀
    · intro z hz
      have hz1 : z ∈ Φ.source := hz.1
      have hz2 : Φ z ∈ e₀.source := hz.2
      have hv := (hΦ z hz1).1
      have hlt : σ (show ↥(famSpace s φ J) from z).val.1.2 < 1 := ((hΦ z hz1).2).1.2.1
      have hgt : 0 < σ (show ↥(famSpace s φ J) from z).val.1.2 := ((hΦ z hz1).2).2
      refine ⟨?_, ?_⟩
      · funext a
        show (e₀ (Φ z)).2 a = (show ↥(famSpace s φ J) from z).val.2
          ⟨a.val, (Finset.mem_sdiff.mp a.property).1⟩
        rw [he₀q (Φ z) hz2, hv]
        rfl
      · show (show ↥(famSpace s φ J) from z).val.1 ∉
          baseBoundary (𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1)) (B × Set.Icc (0 : ℝ) 1)
        rw [mem_boundary]
        intro hb
        exact absurd ((hbd _ hlt).1 hb) (ne_of_gt hgt)

end Cylinder

theorem proved :
    ∀ (B : Type) [TopologicalSpace B] [T2Space B] [TopologicalSpace.MetrizableSpace B] (n r : ℕ)
      [ChartedSpace (VFC.Rn n) B] [IsManifold 𝓘(ℝ, VFC.Rn n) ∞ B]
      (E : B → Type) [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
      [TopologicalSpace (TotalSpace (VFC.Rn r) E)] [∀ x, TopologicalSpace (E x)]
      [FiberBundle (VFC.Rn r) E] [VectorBundle ℝ (VFC.Rn r) E]
      [ContMDiffVectorBundle ∞ (VFC.Rn r) E 𝓘(ℝ, VFC.Rn n)]
      (S : ContMDiffSection (𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1)) (VFC.Rn r) ∞
        (CylBundle (E := E) 𝓘(ℝ, VFC.Rn n))),
      haveI : VectorBundle ℝ (VFC.Rn r) (CylBundle (E := E) 𝓘(ℝ, VFC.Rn n)) :=
        VectorBundle.pullback ℝ (cylProj 𝓘(ℝ, VFC.Rn n))
      haveI : ContMDiffVectorBundle ∞ (VFC.Rn r) (CylBundle (E := E) 𝓘(ℝ, VFC.Rn n))
          (𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1)) :=
        ContMDiffVectorBundle.pullback (VFC.Rn r) E (𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1))
          (cylProj 𝓘(ℝ, VFC.Rn n))
      ∀ (ι : Type) [DecidableEq ι] (φ : ι → ThickeningDatum (𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1)) r
            (CylBundle (E := E) 𝓘(ℝ, VFC.Rn n)))
        (I J : Finset ι) (y : (famCharts S φ).space J) (x : (famCharts S φ).space I),
        GA.Foot (famTransitions S φ) I J y x → x ∈ (famCharts S φ).reg I →
          y ∈ (famCharts S φ).reg J ∧
            GA.LocalProjection (famCharts S φ)
              ((Module.finrank ℝ (VFC.Rn n × EuclideanSpace ℝ (Fin 1)) : ℤ) - (r : ℤ))
              I J y := by
  intro B _ _ _ n r _ _ E _ _ _ _ _ _ _ S
  haveI : VectorBundle ℝ (VFC.Rn r) (CylBundle (E := E) 𝓘(ℝ, VFC.Rn n)) :=
    VectorBundle.pullback ℝ (cylProj 𝓘(ℝ, VFC.Rn n))
  haveI : ContMDiffVectorBundle ∞ (VFC.Rn r) (CylBundle (E := E) 𝓘(ℝ, VFC.Rn n))
      (𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1)) :=
    ContMDiffVectorBundle.pullback (VFC.Rn r) E (𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1))
      (cylProj 𝓘(ℝ, VFC.Rn n))
  intro ι _ φ I J y x hf hx
  exact main S φ I J y x hf hx

end ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.Atlas.LProj

end

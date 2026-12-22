import ImplicitAtlas.Impl.PhaseOne.Sections.Transversality.LocalEq.Main

/-!
# The local chart of a thickening onto the Euclidean zero set

Pardon, arXiv:1309.2370, Definition 3.1.1 (ix) and equation (5.3.1) (pp. 31–32, 44), in the
boundaryless model with trivial covering groups.

The base chart `chartAt x₀` and the trivialization `trivializationAt x₀` turn a piece of
`thickSpace s D J` into the Euclidean zero set `{z | thickLocal s D J x₀ z = 0}` of the local
equation of `LocalEq`.  The chart is `(x, e) ↦ (chartAt x₀ x, e)`, with inverse
`(u, e) ↦ ((chartAt x₀).symm u, e)`.

## Proved here

* `thickChart_exists`: for every point `y` of `thickSpace s D J` whose base point lies in the
  domain of the chart and in the base set of the trivialization at `x₀`, there is a
  `PartialHomeomorph` from `thickSpace s D J` to the Euclidean zero set whose source contains `y`
  and which is `(chartAt x₀ x, e)` on its source.

No smoothness of the equation and no regularity of the zero set is used or asserted: the chart is a
homeomorphism between two subspaces (of `B × Obs k J` and of `Rn n × Obs k J`).  The zero
condition is transported by `thickLocal_eq_zero_iff`.
-/

open Bundle
open scoped Manifold ContDiff Topology
noncomputable section
namespace ImplicitAtlas.PhaseOne

variable {B : Type} [TopologicalSpace B] {n r : ℕ}
  [ChartedSpace (VFC.Rn n) B] [IsManifold 𝓘(ℝ, VFC.Rn n) ∞ B]
  {E : B → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace (VFC.Rn r) E)] [∀ x, TopologicalSpace (E x)]
  [FiberBundle (VFC.Rn r) E] [VectorBundle ℝ (VFC.Rn r) E]
  [ContMDiffVectorBundle ∞ (VFC.Rn r) E 𝓘(ℝ, VFC.Rn n)]
  {ι : Type} {k : ι → ℕ} (s : VFC.Sec n r E) (D : Thickening n r E k)

/-- The open piece of `thickSpace s D J` over the domain of the base chart `chartAt x₀` and the
base set of the trivialization `trivializationAt x₀`. -/
def thickChartSource (J : Finset ι) (x₀ : B) : Set ↥(thickSpace s D J) :=
  {p | p.val.1 ∈ (chartAt (VFC.Rn n) x₀).source ∧
    p.val.1 ∈ (trivializationAt (VFC.Rn r) E x₀).baseSet}

/-- The open piece of the Euclidean zero set where `thickLocal` is smooth: chart coordinates in
the chart target, over the base set and inside every `D.V a`, `a ∈ J`. -/
def thickChartTarget (J : Finset ι) (x₀ : B) :
    Set {z : VFC.Rn n × Obs k J // thickLocal s D J x₀ z = 0} :=
  {z | z.val ∈ thickLocalDomain D J x₀}

theorem isOpen_thickChartSource (J : Finset ι) (x₀ : B) :
    IsOpen (thickChartSource s D J x₀) := by
  have h : IsOpen ((chartAt (VFC.Rn n) x₀).source ∩
      (trivializationAt (VFC.Rn r) E x₀).baseSet) :=
    (chartAt (VFC.Rn n) x₀).open_source.inter (trivializationAt (VFC.Rn r) E x₀).open_baseSet
  exact h.preimage (continuous_fst.comp continuous_subtype_val)

theorem isOpen_thickChartTarget (J : Finset ι) (x₀ : B) :
    IsOpen (thickChartTarget s D J x₀) :=
  (isOpen_thickLocalDomain D J x₀).preimage continuous_subtype_val

/-- On the source, the chart image of a point lies in the domain of `thickLocal`. -/
theorem thickChart_mem_domain (J : Finset ι) (x₀ : B) (p : ↥(thickSpace s D J))
    (hp : p ∈ thickChartSource s D J x₀) :
    ((chartAt (VFC.Rn n) x₀ p.val.1, p.val.2) : VFC.Rn n × Obs k J) ∈
      thickLocalDomain D J x₀ := by
  have hl : (chartAt (VFC.Rn n) x₀).symm (chartAt (VFC.Rn n) x₀ p.val.1) = p.val.1 :=
    (chartAt (VFC.Rn n) x₀).left_inv hp.1
  refine ⟨(chartAt (VFC.Rn n) x₀).map_source hp.1, ?_, ?_⟩
  · show (chartAt (VFC.Rn n) x₀).symm (chartAt (VFC.Rn n) x₀ p.val.1) ∈ _
    rw [hl]
    exact hp.2
  · intro a ha
    show (chartAt (VFC.Rn n) x₀).symm (chartAt (VFC.Rn n) x₀ p.val.1) ∈ _
    rw [hl]
    exact p.property.1 a ha

/-- On the source, the chart image of a point of the thickening is a zero of `thickLocal`. -/
theorem thickChart_zero (J : Finset ι) (x₀ : B) (p : ↥(thickSpace s D J))
    (hp : p ∈ thickChartSource s D J x₀) :
    thickLocal s D J x₀ ((chartAt (VFC.Rn n) x₀ p.val.1, p.val.2) : VFC.Rn n × Obs k J) = 0 := by
  have hl : (chartAt (VFC.Rn n) x₀).symm (chartAt (VFC.Rn n) x₀ p.val.1) = p.val.1 :=
    (chartAt (VFC.Rn n) x₀).left_inv hp.1
  have hb : (chartAt (VFC.Rn n) x₀).symm
      ((chartAt (VFC.Rn n) x₀ p.val.1, p.val.2) : VFC.Rn n × Obs k J).1 ∈
      (trivializationAt (VFC.Rn r) E x₀).baseSet := by
    show (chartAt (VFC.Rn n) x₀).symm (chartAt (VFC.Rn n) x₀ p.val.1) ∈ _
    rw [hl]
    exact hp.2
  rw [thickLocal_eq_zero_iff s D J x₀ _ hb]
  show thickEq s D J ((chartAt (VFC.Rn n) x₀).symm (chartAt (VFC.Rn n) x₀ p.val.1)) p.val.2 = 0
  rw [hl]
  exact p.property.2

/-- On the target, the inverse chart image of a zero of `thickLocal` is a point of the
thickening. -/
theorem thickInv_mem (J : Finset ι) (x₀ : B)
    (z : {z : VFC.Rn n × Obs k J // thickLocal s D J x₀ z = 0})
    (hz : z ∈ thickChartTarget s D J x₀) :
    (((chartAt (VFC.Rn n) x₀).symm z.val.1, z.val.2) : B × Obs k J) ∈ thickSpace s D J := by
  obtain ⟨_, h2, h3⟩ := hz
  refine ⟨fun a ha => h3 a ha, ?_⟩
  exact (thickLocal_eq_zero_iff s D J x₀ z.val h2).1 z.property

open Classical in
/-- The forward map of the chart: `(x, e) ↦ (chartAt x₀ x, e)` on the source (and the constant
value at the base point `y` off the source, which is irrelevant). -/
def thickChartFun (J : Finset ι) (x₀ : B) (y : ↥(thickSpace s D J))
    (hy : y ∈ thickChartSource s D J x₀) (p : ↥(thickSpace s D J)) :
    {z : VFC.Rn n × Obs k J // thickLocal s D J x₀ z = 0} :=
  if hp : p ∈ thickChartSource s D J x₀ then
    ⟨(chartAt (VFC.Rn n) x₀ p.val.1, p.val.2), thickChart_zero s D J x₀ p hp⟩
  else ⟨(chartAt (VFC.Rn n) x₀ y.val.1, y.val.2), thickChart_zero s D J x₀ y hy⟩

open Classical in
/-- The inverse map of the chart: `(u, e) ↦ ((chartAt x₀).symm u, e)` on the target (and the
point `y` off the target, which is irrelevant). -/
def thickChartInv (J : Finset ι) (x₀ : B) (y : ↥(thickSpace s D J))
    (z : {z : VFC.Rn n × Obs k J // thickLocal s D J x₀ z = 0}) : ↥(thickSpace s D J) :=
  if hz : z ∈ thickChartTarget s D J x₀ then
    ⟨((chartAt (VFC.Rn n) x₀).symm z.val.1, z.val.2), thickInv_mem s D J x₀ z hz⟩
  else y

theorem thickChartFun_val (J : Finset ι) (x₀ : B) (y : ↥(thickSpace s D J))
    (hy : y ∈ thickChartSource s D J x₀) (p : ↥(thickSpace s D J))
    (hp : p ∈ thickChartSource s D J x₀) :
    (thickChartFun s D J x₀ y hy p).val = (chartAt (VFC.Rn n) x₀ p.val.1, p.val.2) := by
  unfold thickChartFun
  rw [dif_pos hp]

theorem thickChartInv_val (J : Finset ι) (x₀ : B) (y : ↥(thickSpace s D J))
    (z : {z : VFC.Rn n × Obs k J // thickLocal s D J x₀ z = 0})
    (hz : z ∈ thickChartTarget s D J x₀) :
    (thickChartInv s D J x₀ y z).val = ((chartAt (VFC.Rn n) x₀).symm z.val.1, z.val.2) := by
  unfold thickChartInv
  rw [dif_pos hz]

theorem thickChartFun_mem_target (J : Finset ι) (x₀ : B) (y : ↥(thickSpace s D J))
    (hy : y ∈ thickChartSource s D J x₀) (p : ↥(thickSpace s D J))
    (hp : p ∈ thickChartSource s D J x₀) :
    thickChartFun s D J x₀ y hy p ∈ thickChartTarget s D J x₀ := by
  show (thickChartFun s D J x₀ y hy p).val ∈ thickLocalDomain D J x₀
  rw [thickChartFun_val s D J x₀ y hy p hp]
  exact thickChart_mem_domain s D J x₀ p hp

theorem thickChartInv_mem_source (J : Finset ι) (x₀ : B) (y : ↥(thickSpace s D J))
    (z : {z : VFC.Rn n × Obs k J // thickLocal s D J x₀ z = 0})
    (hz : z ∈ thickChartTarget s D J x₀) :
    thickChartInv s D J x₀ y z ∈ thickChartSource s D J x₀ := by
  have hv : (thickChartInv s D J x₀ y z).val.1 = (chartAt (VFC.Rn n) x₀).symm z.val.1 :=
    congrArg Prod.fst (thickChartInv_val s D J x₀ y z hz)
  obtain ⟨h1, h2, -⟩ := hz
  show (thickChartInv s D J x₀ y z).val.1 ∈ _ ∧ (thickChartInv s D J x₀ y z).val.1 ∈ _
  rw [hv]
  exact ⟨(chartAt (VFC.Rn n) x₀).map_target h1, h2⟩

/-- The chart of `thickSpace s D J` onto the Euclidean zero set of `thickLocal`, centred at a
point `y` over the chart domain and the trivialization base set. -/
def thickChart (J : Finset ι) (x₀ : B) (y : ↥(thickSpace s D J))
    (hy : y ∈ thickChartSource s D J x₀) :
    PartialHomeomorph ↥(thickSpace s D J)
      {z : VFC.Rn n × Obs k J // thickLocal s D J x₀ z = 0} where
  toFun := thickChartFun s D J x₀ y hy
  invFun := thickChartInv s D J x₀ y
  source := thickChartSource s D J x₀
  target := thickChartTarget s D J x₀
  map_source' := fun p hp => thickChartFun_mem_target s D J x₀ y hy p hp
  map_target' := fun z hz => thickChartInv_mem_source s D J x₀ y z hz
  left_inv' := by
    intro p hp
    apply Subtype.ext
    rw [thickChartInv_val s D J x₀ y _ (thickChartFun_mem_target s D J x₀ y hy p hp),
      thickChartFun_val s D J x₀ y hy p hp]
    refine Prod.ext ?_ rfl
    show (chartAt (VFC.Rn n) x₀).symm (chartAt (VFC.Rn n) x₀ p.val.1) = p.val.1
    exact (chartAt (VFC.Rn n) x₀).left_inv hp.1
  right_inv' := by
    intro z hz
    have hs := thickChartInv_mem_source s D J x₀ y z hz
    apply Subtype.ext
    rw [thickChartFun_val s D J x₀ y hy _ hs, thickChartInv_val s D J x₀ y z hz]
    obtain ⟨h1, -, -⟩ := hz
    refine Prod.ext ?_ rfl
    show (chartAt (VFC.Rn n) x₀) ((chartAt (VFC.Rn n) x₀).symm z.val.1) = z.val.1
    exact (chartAt (VFC.Rn n) x₀).right_inv h1
  open_source := isOpen_thickChartSource s D J x₀
  open_target := isOpen_thickChartTarget s D J x₀
  continuousOn_toFun := by
    refine Topology.IsInducing.subtypeVal.continuousOn_iff.2 ?_
    have h0 : ContinuousOn (fun p : ↥(thickSpace s D J) =>
        ((chartAt (VFC.Rn n) x₀ p.val.1, p.val.2) : VFC.Rn n × Obs k J))
        (thickChartSource s D J x₀) := by
      refine ContinuousOn.prod ?_ (continuous_snd.comp continuous_subtype_val).continuousOn
      exact (chartAt (VFC.Rn n) x₀).continuousOn.comp
        (continuous_fst.comp continuous_subtype_val).continuousOn (fun p hp => hp.1)
    exact h0.congr (fun p hp => thickChartFun_val s D J x₀ y hy p hp)
  continuousOn_invFun := by
    refine Topology.IsInducing.subtypeVal.continuousOn_iff.2 ?_
    have h0 : ContinuousOn
        (fun z : {z : VFC.Rn n × Obs k J // thickLocal s D J x₀ z = 0} =>
          (((chartAt (VFC.Rn n) x₀).symm z.val.1, z.val.2) : B × Obs k J))
        (thickChartTarget s D J x₀) := by
      refine ContinuousOn.prod ?_ (continuous_snd.comp continuous_subtype_val).continuousOn
      exact (chartAt (VFC.Rn n) x₀).continuousOn_symm.comp
        (continuous_fst.comp continuous_subtype_val).continuousOn (fun z hz => hz.1)
    exact h0.congr (fun z hz => thickChartInv_val s D J x₀ y z hz)

/-- **Local chart of a thickening onto the Euclidean zero set** (Pardon, Def. 3.1.1 (ix) and
(5.3.1), pp. 31–32, 44): a point `y` of `thickSpace s D J` over the domain of `chartAt x₀` and the
base set of `trivializationAt x₀` lies in the source of a partial homeomorphism onto the Euclidean
zero set of `thickLocal`, given by `(x, e) ↦ (chartAt x₀ x, e)` on its source. -/
theorem thickChart_exists (J : Finset ι) (x₀ : B) (y : ↥(thickSpace s D J))
    (hc : y.val.1 ∈ (chartAt (VFC.Rn n) x₀).source)
    (he : y.val.1 ∈ (trivializationAt (VFC.Rn r) E x₀).baseSet) :
    ∃ Φ : PartialHomeomorph ↥(thickSpace s D J)
        {z : VFC.Rn n × Obs k J // thickLocal s D J x₀ z = 0},
      y ∈ Φ.source ∧ ∀ p ∈ Φ.source,
        (Φ p).val = (chartAt (VFC.Rn n) x₀ p.val.1, p.val.2) := by
  have hy : y ∈ thickChartSource s D J x₀ := ⟨hc, he⟩
  exact ⟨thickChart s D J x₀ y hy, hy, fun p hp => thickChartFun_val s D J x₀ y hy p hp⟩

end ImplicitAtlas.PhaseOne
end

import ImplicitAtlas.Specs.SectionCompatibility

/-!
# The thickened equation in a fixed chart and trivialization

Pardon, arXiv:1309.2370, Definition 5.3.1, equations (5.3.1)–(5.3.2) (p. 44), and
Definition 3.1.1 (vi)–(x) (pp. 31–32), in the boundaryless model with trivial covering groups.

`thickLocal s D I x₀` is the fibre component of the thickened equation `thickEq` in the base chart
`chartAt x₀` and the trivialization `trivializationAt x₀`, as a function of the chart coordinate
and the obstruction parameter. Its derivative at `(chartAt x x, e)` is `thickVertical s D I (x, e)`
(definitionally).

## Proved here

* `isOpen_thickLocalDomain`: the chart coordinates on which the equation is smooth form an open set;
* `contDiffOn_thickLocal`: `thickLocal` is `C^∞` there (joint smoothness of `D.L`, smoothness of
  `s`, smoothness of the trivialization, linearity of the trivialization on fibres);
* `thickLocal_eq_zero_iff`: it vanishes exactly where `thickEq` vanishes;
* `thickLocal_obsExtend`, `thickVertical_obsExtend`: extension of the obstruction parameter by zero
  does not change the equation, and the derivative of the larger equation restricts to the
  derivative of the smaller one along the extension.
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

/-- The thickened equation (5.3.1) read in the base chart `chartAt x₀` and the bundle
trivialization `trivializationAt x₀`, as a function of the chart coordinate and the obstruction
parameter. -/
def thickLocal (I : Finset ι) (x₀ : B) : VFC.Rn n × Obs k I → VFC.Rn r := fun p =>
  (trivializationAt (VFC.Rn r) E x₀
    (TotalSpace.mk' (VFC.Rn r) ((chartAt (VFC.Rn n) x₀).symm p.1)
      (thickEq s D I ((chartAt (VFC.Rn n) x₀).symm p.1) p.2))).2

/-- The open set of chart coordinates on which `thickLocal` is smooth. -/
def thickLocalDomain (I : Finset ι) (x₀ : B) : Set (VFC.Rn n × Obs k I) :=
  {p | p.1 ∈ (chartAt (VFC.Rn n) x₀).target ∧
    (chartAt (VFC.Rn n) x₀).symm p.1 ∈ (trivializationAt (VFC.Rn r) E x₀).baseSet ∧
    ∀ a ∈ I, (chartAt (VFC.Rn n) x₀).symm p.1 ∈ D.V a}

theorem isOpen_thickLocalDomain (I : Finset ι) (x₀ : B) :
    IsOpen (thickLocalDomain D I x₀) := by
  have hW : IsOpen ((trivializationAt (VFC.Rn r) E x₀).baseSet ∩ ⋂ a ∈ I, D.V a) :=
    (trivializationAt (VFC.Rn r) E x₀).open_baseSet.inter
      (isOpen_biInter_finset fun a _ => D.isOpen_V a)
  have h1 : IsOpen ((chartAt (VFC.Rn n) x₀).target ∩ (chartAt (VFC.Rn n) x₀).symm ⁻¹'
      ((trivializationAt (VFC.Rn r) E x₀).baseSet ∩ ⋂ a ∈ I, D.V a)) :=
    (chartAt (VFC.Rn n) x₀).continuousOn_symm.isOpen_inter_preimage
      (chartAt (VFC.Rn n) x₀).open_target hW
  have h2 := h1.preimage (continuous_fst : Continuous (fun p : VFC.Rn n × Obs k I => p.1))
  convert h2 using 1
  ext p
  simp only [thickLocalDomain, Set.mem_setOf_eq, Set.mem_preimage, Set.mem_inter_iff,
    Set.mem_iInter]

/-- The fibre component of a smooth map into the total space, read in `trivializationAt x₀`,
is smooth at the points lying over its base set. -/
theorem contDiffAt_fibre_comp {α : Type} [NormedAddCommGroup α] [NormedSpace ℝ α]
    (x₀ : B) (f : α → TotalSpace (VFC.Rn r) E) {a : α}
    (hf : ContMDiffAt 𝓘(ℝ, α) (𝓘(ℝ, VFC.Rn n).prod 𝓘(ℝ, VFC.Rn r)) ∞ f a)
    (hb : (f a).proj ∈ (trivializationAt (VFC.Rn r) E x₀).baseSet) :
    ContDiffAt ℝ ∞ (fun p => (trivializationAt (VFC.Rn r) E x₀ (f p)).2) a := by
  have hm : f a ∈ (trivializationAt (VFC.Rn r) E x₀).source :=
    (trivializationAt (VFC.Rn r) E x₀).mem_source.mpr hb
  have h2 : ContMDiffAt (𝓘(ℝ, VFC.Rn n).prod 𝓘(ℝ, VFC.Rn r))
      (𝓘(ℝ, VFC.Rn n).prod 𝓘(ℝ, VFC.Rn r)) ∞ (trivializationAt (VFC.Rn r) E x₀) (f a) :=
    (trivializationAt (VFC.Rn r) E x₀).contMDiffOn.contMDiffAt
      ((trivializationAt (VFC.Rn r) E x₀).open_source.mem_nhds hm)
  exact ((h2.comp a hf).snd).contDiffAt

theorem contDiffOn_thickLocal (I : Finset ι) (x₀ : B) :
    ContDiffOn ℝ ∞ (thickLocal s D I x₀) (thickLocalDomain D I x₀) := by
  intro p hp
  obtain ⟨hp1, hp2, hp3⟩ := hp
  have hdecomp : ∀ q ∈ thickLocalDomain D I x₀, thickLocal s D I x₀ q =
      (trivializationAt (VFC.Rn r) E x₀ (TotalSpace.mk' (VFC.Rn r)
        ((chartAt (VFC.Rn n) x₀).symm q.1) (s ((chartAt (VFC.Rn n) x₀).symm q.1)))).2 +
      ∑ a : ↥I, (trivializationAt (VFC.Rn r) E x₀ (TotalSpace.mk' (VFC.Rn r)
        ((chartAt (VFC.Rn n) x₀).symm q.1)
        (D.L a.val ((chartAt (VFC.Rn n) x₀).symm q.1) (q.2 a)))).2 := by
    rintro q ⟨hq1, hq2, hq3⟩
    have hφ : ∀ v : E ((chartAt (VFC.Rn n) x₀).symm q.1),
        (trivializationAt (VFC.Rn r) E x₀ (TotalSpace.mk' (VFC.Rn r)
          ((chartAt (VFC.Rn n) x₀).symm q.1) v)).2 =
        ((trivializationAt (VFC.Rn r) E x₀).continuousLinearEquivAt ℝ
          ((chartAt (VFC.Rn n) x₀).symm q.1) hq2) v := fun v => rfl
    unfold thickLocal thickEq
    simp only [hφ, map_add, map_sum]
  have hsymm : ContMDiffAt 𝓘(ℝ, VFC.Rn n × Obs k I) 𝓘(ℝ, VFC.Rn n) ∞
      (fun q : VFC.Rn n × Obs k I => (chartAt (VFC.Rn n) x₀).symm q.1) p :=
    (contMDiffOn_chart_symm.contMDiffAt
      ((chartAt (VFC.Rn n) x₀).open_target.mem_nhds hp1)).comp p
      (contDiff_fst.contMDiff.contMDiffAt)
  have hF0 : ContDiffAt ℝ ∞ (fun q : VFC.Rn n × Obs k I =>
      (trivializationAt (VFC.Rn r) E x₀ (TotalSpace.mk' (VFC.Rn r)
        ((chartAt (VFC.Rn n) x₀).symm q.1) (s ((chartAt (VFC.Rn n) x₀).symm q.1)))).2) p := by
    have hσ : ContMDiff 𝓘(ℝ, VFC.Rn n) (𝓘(ℝ, VFC.Rn n).prod 𝓘(ℝ, VFC.Rn r)) ∞
        (fun y : B => TotalSpace.mk' (VFC.Rn r) y (s y)) := s.contMDiff_toFun
    exact contDiffAt_fibre_comp x₀ (fun q : VFC.Rn n × Obs k I => TotalSpace.mk' (VFC.Rn r)
      ((chartAt (VFC.Rn n) x₀).symm q.1) (s ((chartAt (VFC.Rn n) x₀).symm q.1)))
      ((hσ _).comp p hsymm) hp2
  have hFa : ∀ a : ↥I, ContDiffAt ℝ ∞ (fun q : VFC.Rn n × Obs k I =>
      (trivializationAt (VFC.Rn r) E x₀ (TotalSpace.mk' (VFC.Rn r)
        ((chartAt (VFC.Rn n) x₀).symm q.1)
        (D.L a.val ((chartAt (VFC.Rn n) x₀).symm q.1) (q.2 a)))).2) p := by
    intro a
    have hpair : ContMDiffAt 𝓘(ℝ, VFC.Rn n × Obs k I)
        ((𝓘(ℝ, VFC.Rn n)).prod 𝓘(ℝ, VFC.Rn (k a.val))) ∞
        (fun q : VFC.Rn n × Obs k I => ((chartAt (VFC.Rn n) x₀).symm q.1, q.2 a)) p := by
      refine ContMDiffAt.prod_mk hsymm ?_
      exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun a : ↥I => VFC.Rn (k a.val)) a).contDiff.comp
        contDiff_snd).contMDiff.contMDiffAt
    have hmem : ((chartAt (VFC.Rn n) x₀).symm p.1, p.2 a) ∈
        {q : B × VFC.Rn (k a.val) | q.1 ∈ D.V a.val} := hp3 a.val a.property
    have hL := (D.smooth a.val).contMDiffAt
      (((D.isOpen_V a.val).preimage continuous_fst).mem_nhds hmem)
    exact contDiffAt_fibre_comp x₀ (fun q : VFC.Rn n × Obs k I => TotalSpace.mk' (VFC.Rn r)
      ((chartAt (VFC.Rn n) x₀).symm q.1)
      (D.L a.val ((chartAt (VFC.Rn n) x₀).symm q.1) (q.2 a))) (hL.comp p hpair) hp2
  have hsum := hF0.add (ContDiffAt.sum fun a (_ : a ∈ (Finset.univ : Finset ↥I)) => hFa a)
  have heq : (fun q => (trivializationAt (VFC.Rn r) E x₀ (TotalSpace.mk' (VFC.Rn r)
        ((chartAt (VFC.Rn n) x₀).symm q.1) (s ((chartAt (VFC.Rn n) x₀).symm q.1)))).2 +
      ∑ a : ↥I, (trivializationAt (VFC.Rn r) E x₀ (TotalSpace.mk' (VFC.Rn r)
        ((chartAt (VFC.Rn n) x₀).symm q.1)
        (D.L a.val ((chartAt (VFC.Rn n) x₀).symm q.1) (q.2 a)))).2) =ᶠ[𝓝 p]
      thickLocal s D I x₀ :=
    Filter.eventually_of_mem ((isOpen_thickLocalDomain D I x₀).mem_nhds ⟨hp1, hp2, hp3⟩)
      fun q hq => (hdecomp q hq).symm
  exact (hsum.congr_of_eventuallyEq heq.symm).contDiffWithinAt

theorem thickLocal_eq_zero_iff (I : Finset ι) (x₀ : B) (p : VFC.Rn n × Obs k I)
    (hp : (chartAt (VFC.Rn n) x₀).symm p.1 ∈ (trivializationAt (VFC.Rn r) E x₀).baseSet) :
    thickLocal s D I x₀ p = 0 ↔
      thickEq s D I ((chartAt (VFC.Rn n) x₀).symm p.1) p.2 = 0 := by
  unfold thickLocal
  exact ((trivializationAt (VFC.Rn r) E x₀).continuousLinearEquivAt ℝ _ hp).map_eq_zero_iff

section Ext
variable [DecidableEq ι]

theorem thickLocal_obsExtend (I J : Finset ι) (h : I ⊆ J) (x₀ : B) (u : VFC.Rn n)
    (e : Obs k I) :
    thickLocal s D J x₀ (u, obsExtend I J e) = thickLocal s D I x₀ (u, e) := by
  unfold thickLocal
  simp only [thickEq_obsExtend s D I J h]

/-- Extension by zero of obstruction parameters, as a continuous linear map. -/
def obsExtendL (I J : Finset ι) : Obs k I →L[ℝ] Obs k J where
  toFun := obsExtend I J
  map_add' e e' := by
    funext a
    by_cases ha : a.val ∈ I <;> simp [obsExtend, ha]
  map_smul' c e := by
    funext a
    by_cases ha : a.val ∈ I <;> simp [obsExtend, ha]
  cont := continuous_obsExtend I J

theorem thickVertical_obsExtend (I J : Finset ι) (h : I ⊆ J) (x : B)
    (hx : ∀ a ∈ J, x ∈ D.V a) (e : Obs k I) (v : VFC.Rn n) (w : Obs k I) :
    thickVertical s D J (x, obsExtend I J e) (v, obsExtend I J w) =
      thickVertical s D I (x, e) (v, w) := by
  let P : VFC.Rn n × Obs k I →L[ℝ] VFC.Rn n × Obs k J :=
    (ContinuousLinearMap.id ℝ (VFC.Rn n)).prodMap (obsExtendL I J)
  have hcomp : thickLocal s D I x = (thickLocal s D J x) ∘ P := by
    funext q
    exact (thickLocal_obsExtend s D I J h x q.1 q.2).symm
  have hmem : (chartAt (VFC.Rn n) x x, obsExtend I J e) ∈ thickLocalDomain D J x := by
    refine ⟨(chartAt (VFC.Rn n) x).map_source (mem_chart_source _ x), ?_, ?_⟩
    · show (chartAt (VFC.Rn n) x).symm (chartAt (VFC.Rn n) x x) ∈ _
      rw [(chartAt (VFC.Rn n) x).left_inv (mem_chart_source _ x)]
      exact FiberBundle.mem_baseSet_trivializationAt _ _ x
    · intro a ha
      show (chartAt (VFC.Rn n) x).symm (chartAt (VFC.Rn n) x x) ∈ _
      rw [(chartAt (VFC.Rn n) x).left_inv (mem_chart_source _ x)]
      exact hx a ha
  have hdiff : DifferentiableAt ℝ (thickLocal s D J x)
      (chartAt (VFC.Rn n) x x, obsExtend I J e) :=
    ((contDiffOn_thickLocal s D J x).contDiffAt
      ((isOpen_thickLocalDomain D J x).mem_nhds hmem)).differentiableAt (by simp)
  have h1 : fderiv ℝ (thickLocal s D I x) (chartAt (VFC.Rn n) x x, e) =
      (fderiv ℝ (thickLocal s D J x) (chartAt (VFC.Rn n) x x, obsExtend I J e)).comp P := by
    rw [hcomp]
    have := fderiv_comp (𝕜 := ℝ) (g := thickLocal s D J x) (f := P)
      (chartAt (VFC.Rn n) x x, e) hdiff P.differentiableAt
    rw [this, P.fderiv]
    rfl
  show fderiv ℝ (thickLocal s D J x) (chartAt (VFC.Rn n) x x, obsExtend I J e)
      (v, obsExtend I J w) = fderiv ℝ (thickLocal s D I x) (chartAt (VFC.Rn n) x x, e) (v, w)
  rw [h1]
  rfl

end Ext

end ImplicitAtlas.PhaseOne
end

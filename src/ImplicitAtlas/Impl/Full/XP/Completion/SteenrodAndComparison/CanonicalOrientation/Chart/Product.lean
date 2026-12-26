import ImplicitAtlas.Specs.SectionCharts
import ImplicitAtlas.Impl.PhaseOne.Sections.Transversality.LocalEq.Main

/-! The local product structure of the thickened equation (5.3.1) at a regular point, obtained from
the implicit function theorem: a chart of the regular locus modelled on the kernel of the vertical
derivative, and an open embedding `ψ` of a neighbourhood of `(0, y)` in `ℝ^r × X^reg` with
`ψ(0, z) = z` and equation value `ψ(v, z) ↦ v`. -/

noncomputable section
open Bundle TopologicalSpace
open scoped Manifold ContDiff Topology

namespace ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.CanonicalOrientation.Chart

open ImplicitAtlas

variable {B : Type} [TopologicalSpace B] [T2Space B] {n r : ℕ}
  [ChartedSpace (VFC.Rn n) B] [IsManifold 𝓘(ℝ, VFC.Rn n) ∞ B]
  {E : B → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace (VFC.Rn r) E)] [∀ x, TopologicalSpace (E x)]
  [FiberBundle (VFC.Rn r) E] [VectorBundle ℝ (VFC.Rn r) E]
  [ContMDiffVectorBundle ∞ (VFC.Rn r) E 𝓘(ℝ, VFC.Rn n)]
  {ι : Type} {k : ι → ℕ} (s : VFC.Sec n r E) (D : Thickening n r E k)

/-- The equation (5.3.1) read in a trivialization of `E`. -/
def fibreEq (e₀ : Trivialization (VFC.Rn r) (TotalSpace.proj : TotalSpace (VFC.Rn r) E → B))
    (I : Finset ι) (q : B × Obs k I) : VFC.Rn r :=
  (e₀ (TotalSpace.mk' (VFC.Rn r) q.1 (thickEq s D I q.1 q.2))).2

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 400000 in
theorem exists_product (I : Finset ι) (hopen : IsOpen (thickRegular s D I))
    (y : thickRegular s D I) (x : B) (hxy : x = y.val.val.1) :
    ∃ (m : ℕ) (_ : m + r = n + ∑ a ∈ I, k a)
      (κ : PartialHomeomorph (thickRegular s D I) (VFC.Rn m)) (_ : y ∈ κ.source)
      (M : Opens (VFC.Rn r × thickRegular s D I)) (_ : ((0 : VFC.Rn r), y) ∈ M)
      (ψ : C(M, B × Obs k I)),
      Topology.IsOpenEmbedding ψ ∧
      (∀ z : M, z.val.1 = 0 → ψ z = z.val.2.val.val) ∧
      (∀ z : M, (ψ z).1 ∈ (trivializationAt (VFC.Rn r) E x).baseSet ∧
        (ψ z).1 ∈ (chartAt (VFC.Rn n) x).source) ∧
      (∀ z : M, fibreEq s D (trivializationAt (VFC.Rn r) E x) I (ψ z) = z.val.1) := by
  classical
  subst hxy
  set x := y.val.val.1 with hx
  set e₀ := trivializationAt (VFC.Rn r) E x with he₀
  set c := chartAt (VFC.Rn n) x with hc
  let p₀ : VFC.Rn n × Obs k I := (c x, y.val.val.2)
  have hxV : ∀ a ∈ I, x ∈ D.V a := y.val.property.1
  have hxc : x ∈ c.source := mem_chart_source _ x
  have hxe : x ∈ e₀.baseSet := FiberBundle.mem_baseSet_trivializationAt (VFC.Rn r) E x
  have hp₀ : p₀ ∈ PhaseOne.thickLocalDomain D I x := by
    refine ⟨c.map_source hxc, ?_, ?_⟩
    · show c.symm (c x) ∈ e₀.baseSet
      rw [c.left_inv hxc]
      exact hxe
    · intro a ha
      show c.symm (c x) ∈ D.V a
      rw [c.left_inv hxc]
      exact hxV a ha
  have hF : HasStrictFDerivAt (PhaseOne.thickLocal s D I x) (thickVertical s D I y.val.val) p₀ :=
    ((PhaseOne.contDiffOn_thickLocal s D I x).contDiffAt
      ((PhaseOne.isOpen_thickLocalDomain D I x).mem_nhds hp₀)).hasStrictFDerivAt
      (by exact_mod_cast (le_top : (1 : ℕ∞) ≤ ⊤))
  have hsurj : LinearMap.range (thickVertical s D I y.val.val) = ⊤ :=
    LinearMap.range_eq_top.2 y.property
  let Φ := hF.implicitToPartialHomeomorph (PhaseOne.thickLocal s D I x)
    (thickVertical s D I y.val.val) hsurj
  let T : PartialHomeomorph (B × Obs k I) (VFC.Rn n × Obs k I) :=
    c.prod (PartialHomeomorph.refl _)
  let S : Set (B × Obs k I) := {q | q.1 ∈ e₀.baseSet ∧ ∀ a ∈ I, q.1 ∈ D.V a}
  have hS : IsOpen S := by
    have h : IsOpen (e₀.baseSet ∩ ⋂ a ∈ I, D.V a) :=
      e₀.open_baseSet.inter (isOpen_biInter_finset fun a _ => D.isOpen_V a)
    have hS' : S = Prod.fst ⁻¹' (e₀.baseSet ∩ ⋂ a ∈ I, D.V a) := by
      ext q
      simp [S]
    rw [hS']
    exact h.preimage continuous_fst
  let P := (T.restrOpen S hS).trans Φ
  have hsrc : ∀ q ∈ P.source, q.1 ∈ e₀.baseSet ∧ (∀ a ∈ I, q.1 ∈ D.V a) ∧ q.1 ∈ c.source :=
    fun q hq => ⟨hq.1.2.1, hq.1.2.2, hq.1.1.1⟩
  have hPfst : ∀ q ∈ P.source, (P q).1 = fibreEq s D e₀ I q := by
    intro q hq
    have hl : c.symm (c q.1) = q.1 := c.left_inv (hsrc q hq).2.2
    show PhaseOne.thickLocal s D I x (c q.1, q.2) = _
    show fibreEq s D e₀ I (c.symm (c q.1), q.2) = _
    rw [hl]
  have hzero : ∀ q : B × Obs k I, q.1 ∈ e₀.baseSet →
      (fibreEq s D e₀ I q = 0 ↔ thickEq s D I q.1 q.2 = 0) := by
    intro q hq
    show e₀.continuousLinearEquivAt ℝ q.1 hq (thickEq s D I q.1 q.2) = 0 ↔ _
    exact (e₀.continuousLinearEquivAt ℝ q.1 hq).map_eq_zero_iff
  have hq₀ : y.val.val ∈ P.source :=
    ⟨⟨⟨hxc, trivial⟩, hxe, hxV⟩, hF.mem_implicitToPartialHomeomorph_source hsurj⟩
  have hP0 : ∀ z : thickRegular s D I, z.val.val ∈ P.source →
      P z.val.val = (0, (P z.val.val).2) := by
    intro z hz
    refine Prod.ext ?_ rfl
    rw [hPfst _ hz]
    exact (hzero _ (hsrc _ hz).1).2 z.val.property.2
  have hPq₀ : (P y.val.val).2 = 0 := by
    show (Φ p₀).2 = 0
    rw [hF.implicitToPartialHomeomorph_self hsurj]
  have hmem : ∀ j, ((0 : VFC.Rn r), j) ∈ P.target → P.symm (0, j) ∈ thickSpace s D I := by
    intro j hj
    have hs : P.symm (0, j) ∈ P.source := P.map_target hj
    have h0 : fibreEq s D e₀ I (P.symm (0, j)) = 0 := by
      rw [← hPfst _ hs, P.right_inv hj]
    exact ⟨(hsrc _ hs).2.1, (hzero _ (hsrc _ hs).1).1 h0⟩
  let W : Set (LinearMap.ker (thickVertical s D I y.val.val)) :=
    {j | ((0 : VFC.Rn r), j) ∈ P.target ∧
      ∃ h : P.symm (0, j) ∈ thickSpace s D I, (⟨_, h⟩ : thickSpace s D I) ∈ thickRegular s D I}
  have hpair : Continuous fun j : LinearMap.ker (thickVertical s D I y.val.val) =>
      ((0 : VFC.Rn r), j) := continuous_const.prod_mk continuous_id
  have hW : IsOpen W := by
    let N : Set (LinearMap.ker (thickVertical s D I y.val.val)) :=
      (fun j => ((0 : VFC.Rn r), j)) ⁻¹' P.target
    have hN : IsOpen N := P.open_target.preimage hpair
    let Z : N → thickSpace s D I := fun j => ⟨P.symm (0, j.1), hmem _ j.2⟩
    have hZ : Continuous Z := Continuous.subtype_mk
      (P.continuousOn_symm.comp_continuous (hpair.comp continuous_subtype_val) fun j => j.2) _
    have e : W = Subtype.val '' (Z ⁻¹' thickRegular s D I) := by
      ext j
      constructor
      · rintro ⟨h1, _, h3⟩
        exact ⟨⟨j, h1⟩, h3, rfl⟩
      · rintro ⟨j', h, rfl⟩
        exact ⟨j'.2, hmem _ j'.2, h⟩
    rw [e]
    exact hN.isOpenMap_subtype_val _ (hopen.preimage hZ)
  have hWmem : ∀ z : thickRegular s D I, z.val.val ∈ P.source → (P z.val.val).2 ∈ W := by
    intro z hz
    have h1 : ((0 : VFC.Rn r), (P z.val.val).2) ∈ P.target := hP0 z hz ▸ P.map_source hz
    have h2 : P.symm (0, (P z.val.val).2) = z.val.val := by
      rw [← hP0 z hz, P.left_inv hz]
    refine ⟨h1, hmem _ h1, ?_⟩
    have h3 : (⟨P.symm (0, (P z.val.val).2), hmem _ h1⟩ : thickSpace s D I) = z.val :=
      Subtype.ext h2
    rw [h3]
    exact z.property
  let inv : LinearMap.ker (thickVertical s D I y.val.val) → thickRegular s D I := fun j =>
    if h : j ∈ W then ⟨⟨P.symm (0, j), h.2.choose⟩, h.2.choose_spec⟩ else y
  have hinv : ∀ j ∈ W, (inv j).val.val = P.symm (0, j) := by
    intro j hj
    simp only [inv, dif_pos hj]
  let κ₀ : PartialHomeomorph (thickRegular s D I)
      (LinearMap.ker (thickVertical s D I y.val.val)) :=
    { toFun := fun z => (P z.val.val).2
      invFun := inv
      source := {z | z.val.val ∈ P.source}
      target := W
      map_source' := fun z hz => hWmem z hz
      map_target' := fun j hj => by
        show (inv j).val.val ∈ P.source
        rw [hinv j hj]
        exact P.map_target hj.1
      left_inv' := fun z hz => by
        apply Subtype.ext
        apply Subtype.ext
        rw [hinv _ (hWmem z hz), ← hP0 z hz, P.left_inv hz]
      right_inv' := fun j hj => by
        show (P (inv j).val.val).2 = j
        rw [hinv j hj, P.right_inv hj.1]
      open_source := P.open_source.preimage
        (continuous_subtype_val.comp continuous_subtype_val)
      open_target := hW
      continuousOn_toFun := continuous_snd.comp_continuousOn
        (P.continuousOn.comp (continuous_subtype_val.comp continuous_subtype_val).continuousOn
          fun _ hz => hz)
      continuousOn_invFun := by
        rw [continuousOn_iff_continuous_restrict]
        have e : W.restrict inv =
            fun j : W => ⟨⟨P.symm (0, j.1), j.2.2.choose⟩, j.2.2.choose_spec⟩ := by
          funext j
          simp only [Set.restrict_apply, inv, dif_pos j.2]
        rw [e]
        exact Continuous.subtype_mk (Continuous.subtype_mk
          (P.continuousOn_symm.comp_continuous (hpair.comp continuous_subtype_val)
            fun j => j.2.1) _) _ }
  let Q : PartialHomeomorph (VFC.Rn r × thickRegular s D I) (B × Obs k I) :=
    ((PartialHomeomorph.refl (VFC.Rn r)).prod κ₀).trans P.symm
  have hQ : ∀ z ∈ Q.source, z.2.val.val ∈ P.source ∧ (z.1, (P z.2.val.val).2) ∈ P.target :=
    fun z hz => ⟨hz.1.2, hz.2⟩
  have hdim : Module.finrank ℝ (LinearMap.ker (thickVertical s D I y.val.val)) + r =
      n + ∑ a ∈ I, k a := by
    have h := LinearMap.finrank_range_add_finrank_ker
      (thickVertical s D I y.val.val).toLinearMap
    have h1 : Module.finrank ℝ
        (LinearMap.range (thickVertical s D I y.val.val).toLinearMap) = r := by
      have hr : LinearMap.range (thickVertical s D I y.val.val).toLinearMap = ⊤ := hsurj
      rw [hr, finrank_top, finrank_euclideanSpace_fin]
    have h2 : Module.finrank ℝ (Obs k I) = ∑ a ∈ I, k a := by
      rw [Module.finrank_pi_fintype ℝ]
      simp only [finrank_euclideanSpace_fin]
      exact Finset.sum_coe_sort I k
    have h3 : Module.finrank ℝ (VFC.Rn n × Obs k I) = n + ∑ a ∈ I, k a := by
      rw [Module.finrank_prod, finrank_euclideanSpace_fin, h2]
    calc _ = Module.finrank ℝ (LinearMap.range (thickVertical s D I y.val.val).toLinearMap) +
          Module.finrank ℝ (LinearMap.ker (thickVertical s D I y.val.val)) := by
          rw [h1, add_comm]
      _ = _ := h
      _ = _ := h3
  let L : LinearMap.ker (thickVertical s D I y.val.val) ≃L[ℝ]
      VFC.Rn (Module.finrank ℝ (LinearMap.ker (thickVertical s D I y.val.val))) :=
    ContinuousLinearEquiv.ofFinrankEq (by simp)
  have hy0 : ((0 : VFC.Rn r), y) ∈ Q.source := by
    refine ⟨⟨trivial, hq₀⟩, ?_⟩
    show ((0 : VFC.Rn r), (P y.val.val).2) ∈ P.target
    rw [← hP0 y hq₀]
    exact P.map_source hq₀
  refine ⟨_, hdim, κ₀.trans L.toHomeomorph.toPartialHomeomorph, ⟨hq₀, trivial⟩,
    ⟨Q.source, Q.open_source⟩, hy0, ⟨Q.source.restrict Q, Q.isOpenEmbedding_restrict.continuous⟩,
    Q.isOpenEmbedding_restrict, ?_, ?_, ?_⟩
  · intro z hz
    obtain ⟨h1, _⟩ := hQ z.val z.2
    show P.symm (z.val.1, (P z.val.2.val.val).2) = z.val.2.val.val
    rw [hz, ← hP0 _ h1, P.left_inv h1]
  · intro z
    have h : Q z.val ∈ P.source := P.map_target (hQ z.val z.2).2
    exact ⟨(hsrc _ h).1, (hsrc _ h).2.2⟩
  · intro z
    have h : Q z.val ∈ P.source := P.map_target (hQ z.val z.2).2
    show fibreEq s D e₀ I (Q z.val) = z.val.1
    rw [← hPfst _ h]
    show (P (P.symm (z.val.1, (P z.val.2.val.val).2))).1 = z.val.1
    rw [P.right_inv (hQ z.val z.2).2]

end ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.CanonicalOrientation.Chart
end

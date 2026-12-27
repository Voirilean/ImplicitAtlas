import ImplicitAtlas.Specs.Full.SA.CylinderOrientation
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.Atlas.Open

/-! The local product structure of the cylinder atlas at an interior regular point, obtained from
the implicit function theorem in the chart of `B × (0,1)`: a chart of the regular locus modelled
on the kernel of the linearization, and an open embedding `ψ` of a neighbourhood of `(0, y)` in
`ℝ^r × X^reg` with `ψ(0, z) = z` and equation value `ψ(v, z) ↦ v`, taking values over `(0,1)`. -/

noncomputable section
open Bundle TopologicalSpace Set
open scoped Manifold ContDiff Topology

namespace ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.CylinderChart

open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.SA

theorem single_eq_smul (a : ℝ) :
    (EuclideanSpace.single (0 : Fin 1) a : VFC.Rn 1) =
      a • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
  ext i
  fin_cases i
  simp

/-- The chart of `[0,1]` at a point below `1` is the coordinate itself. -/
theorem extChartAt_icc (t₀ t : Set.Icc (0 : ℝ) 1) (h : t₀.val < 1) :
    extChartAt (𝓡∂ 1) t₀ t = EuclideanSpace.single (0 : Fin 1) t.val := by
  have hc : chartAt (EuclideanHalfSpace 1) t₀ = IccLeftChart (0 : ℝ) 1 := if_pos h
  have hext : extChartAt (𝓡∂ 1) t₀ = (IccLeftChart (0 : ℝ) 1).extend (𝓡∂ 1) := by
    unfold extChartAt
    rw [hc]
  rw [hext]
  ext i
  fin_cases i
  show t.val - 0 = (EuclideanSpace.single (0 : Fin 1) t.val : VFC.Rn 1) 0
  simp

theorem extChartAt_icc_symm (t₀ t : Set.Icc (0 : ℝ) 1) (h : t₀.val < 1) (ht : t.val < 1) :
    (extChartAt (𝓡∂ 1) t₀).symm (EuclideanSpace.single (0 : Fin 1) t.val) = t := by
  have hc : chartAt (EuclideanHalfSpace 1) t₀ = IccLeftChart (0 : ℝ) 1 := if_pos h
  have hsrc : t ∈ (extChartAt (𝓡∂ 1) t₀).source := by
    rw [extChartAt_source, hc]
    exact ht
  rw [← extChartAt_icc t₀ t h]
  exact (extChartAt (𝓡∂ 1) t₀).left_inv hsrc

/-- The coordinate of the open interval `(0,1)` as a partial homeomorphism onto `ℝ^1`. -/
def iccLine : PartialHomeomorph (Set.Icc (0 : ℝ) 1) (VFC.Rn 1) where
  toFun t := EuclideanSpace.single (0 : Fin 1) t.val
  invFun v := Set.projIcc 0 1 zero_le_one (v 0)
  source := {t | 0 < t.val ∧ t.val < 1}
  target := {v | 0 < v 0 ∧ v 0 < 1}
  map_source' t ht := by
    have h : (EuclideanSpace.single (0 : Fin 1) t.val : VFC.Rn 1) 0 = t.val := by simp
    show 0 < (EuclideanSpace.single (0 : Fin 1) t.val : VFC.Rn 1) 0 ∧ _
    rw [h]
    exact ht
  map_target' v hv := by
    have h : (Set.projIcc (0 : ℝ) 1 zero_le_one (v 0)).val = v 0 := by
      rw [Set.projIcc_of_mem zero_le_one ⟨hv.1.le, hv.2.le⟩]
    change 0 < (Set.projIcc (0 : ℝ) 1 zero_le_one (v 0)).val ∧
      (Set.projIcc (0 : ℝ) 1 zero_le_one (v 0)).val < 1
    rw [h]
    exact hv
  left_inv' t ht := by
    have h : (EuclideanSpace.single (0 : Fin 1) t.val : VFC.Rn 1) 0 = t.val := by simp
    show Set.projIcc (0 : ℝ) 1 zero_le_one
      ((EuclideanSpace.single (0 : Fin 1) t.val : VFC.Rn 1) 0) = t
    rw [h]
    exact Set.projIcc_val zero_le_one t
  right_inv' v hv := by
    show EuclideanSpace.single (0 : Fin 1) (Set.projIcc (0 : ℝ) 1 zero_le_one (v 0)).val = v
    rw [Set.projIcc_of_mem zero_le_one ⟨hv.1.le, hv.2.le⟩]
    ext i
    fin_cases i
    simp
  open_source := (isOpen_lt continuous_const continuous_subtype_val).inter
    (isOpen_lt continuous_subtype_val continuous_const)
  open_target := by
    have h : Continuous fun v : VFC.Rn 1 => v 0 := (EuclideanSpace.proj (0 : Fin 1)).continuous
    exact (isOpen_lt continuous_const h).inter (isOpen_lt h continuous_const)
  continuousOn_toFun :=
    ((continuous_subtype_val.smul continuous_const :
      Continuous fun t : Set.Icc (0 : ℝ) 1 =>
        t.val • (EuclideanSpace.single (0 : Fin 1) (1 : ℝ) : VFC.Rn 1)).continuousOn).congr
      fun t _ => single_eq_smul t.val
  continuousOn_invFun :=
    ((continuous_projIcc : Continuous (Set.projIcc (0 : ℝ) 1 zero_le_one)).comp
      (EuclideanSpace.proj (0 : Fin 1)).continuous).continuousOn

/-- The product structure given by the implicit function theorem, in abstract form: `Z` is a zero
locus of `G` near `y`, `R` an open part of it, and `G` reads as a submersion in the chart `T`. -/
theorem exists_implicit_product {Q V F : Type*} [TopologicalSpace Q]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (T : PartialHomeomorph Q V) (Sd : Set Q) (hSd : IsOpen Sd) (f : V → F) (G : Q → F)
    (Z : Set Q) (R : Set ↥Z) (hR : IsOpen R) (y : ↥R) (hyT : y.val.val ∈ T.source)
    (hyS : y.val.val ∈ Sd) (L : V →L[ℝ] F) (hf : HasStrictFDerivAt f L (T y.val.val))
    (hL : LinearMap.range L = ⊤) (hfG : ∀ q ∈ T.source, q ∈ Sd → f (T q) = G q)
    (hZ : ∀ q ∈ T.source, q ∈ Sd → (G q = 0 ↔ q ∈ Z)) :
    ∃ (m : ℕ) (_ : m + Module.finrank ℝ F = Module.finrank ℝ V)
      (κ : PartialHomeomorph ↥R (VFC.Rn m)) (_ : y ∈ κ.source)
      (M : Opens (F × ↥R)) (_ : ((0 : F), y) ∈ M) (ψ : C(M, Q)),
      Topology.IsOpenEmbedding ψ ∧
      (∀ z : M, z.val.1 = 0 → ψ z = z.val.2.val.val) ∧
      (∀ z : M, ψ z ∈ T.source ∧ ψ z ∈ Sd) ∧
      (∀ z : M, G (ψ z) = z.val.1) := by
  classical
  haveI : CompleteSpace V := FiniteDimensional.complete ℝ V
  haveI : CompleteSpace F := FiniteDimensional.complete ℝ F
  obtain ⟨Φ, hΦ0, hΦfst⟩ : ∃ Φ : PartialHomeomorph V (F × LinearMap.ker L),
      T y.val.val ∈ Φ.source ∧ ∀ z, (Φ z).1 = f z :=
    ⟨hf.implicitToPartialHomeomorph f L hL, hf.mem_implicitToPartialHomeomorph_source hL,
      fun z => hf.implicitToPartialHomeomorph_fst hL z⟩
  let P := (T.restrOpen Sd hSd).trans Φ
  have hsrc : ∀ q ∈ P.source, q ∈ T.source ∧ q ∈ Sd := fun q hq => ⟨hq.1.1, hq.1.2⟩
  have hPfst : ∀ q ∈ P.source, (P q).1 = G q := fun q hq =>
    (hΦfst (T q)).trans (hfG q (hsrc q hq).1 (hsrc q hq).2)
  have hq₀ : y.val.val ∈ P.source := ⟨⟨hyT, hyS⟩, hΦ0⟩
  have hP0 : ∀ z : ↥R, z.val.val ∈ P.source → P z.val.val = (0, (P z.val.val).2) := by
    intro z hz
    refine Prod.ext ?_ rfl
    rw [hPfst _ hz]
    exact (hZ _ (hsrc _ hz).1 (hsrc _ hz).2).2 z.val.property
  have hmem : ∀ j, ((0 : F), j) ∈ P.target → P.symm (0, j) ∈ Z := by
    intro j hj
    have hs : P.symm (0, j) ∈ P.source := P.map_target hj
    have h0 : G (P.symm (0, j)) = 0 := by
      rw [← hPfst _ hs, P.right_inv hj]
    exact (hZ _ (hsrc _ hs).1 (hsrc _ hs).2).1 h0
  let W : Set (LinearMap.ker L) :=
    {j | ((0 : F), j) ∈ P.target ∧ ∃ h : P.symm (0, j) ∈ Z, (⟨_, h⟩ : Z) ∈ R}
  have hpair : Continuous fun j : LinearMap.ker L => ((0 : F), j) :=
    continuous_const.prod_mk continuous_id
  have hW : IsOpen W := by
    let N : Set (LinearMap.ker L) := (fun j => ((0 : F), j)) ⁻¹' P.target
    have hN : IsOpen N := P.open_target.preimage hpair
    let Y : N → Z := fun j => ⟨P.symm (0, j.1), hmem _ j.2⟩
    have hY : Continuous Y := Continuous.subtype_mk
      (P.continuousOn_symm.comp_continuous (hpair.comp continuous_subtype_val) fun j => j.2) _
    have e : W = Subtype.val '' (Y ⁻¹' R) := by
      ext j
      constructor
      · rintro ⟨h1, _, h3⟩
        exact ⟨⟨j, h1⟩, h3, rfl⟩
      · rintro ⟨j', h, rfl⟩
        exact ⟨j'.2, hmem _ j'.2, h⟩
    rw [e]
    exact hN.isOpenMap_subtype_val _ (hR.preimage hY)
  have hWmem : ∀ z : ↥R, z.val.val ∈ P.source → (P z.val.val).2 ∈ W := by
    intro z hz
    have h1 : ((0 : F), (P z.val.val).2) ∈ P.target := hP0 z hz ▸ P.map_source hz
    have h2 : P.symm (0, (P z.val.val).2) = z.val.val := by
      rw [← hP0 z hz, P.left_inv hz]
    refine ⟨h1, hmem _ h1, ?_⟩
    have h3 : (⟨P.symm (0, (P z.val.val).2), hmem _ h1⟩ : Z) = z.val := Subtype.ext h2
    rw [h3]
    exact z.property
  let inv : LinearMap.ker L → ↥R := fun j =>
    if h : j ∈ W then ⟨⟨P.symm (0, j), h.2.choose⟩, h.2.choose_spec⟩ else y
  have hinv : ∀ j ∈ W, (inv j).val.val = P.symm (0, j) := by
    intro j hj
    simp only [inv, dif_pos hj]
  let κ₀ : PartialHomeomorph ↥R (LinearMap.ker L) :=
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
  let Ξ : PartialHomeomorph (F × ↥R) Q := ((PartialHomeomorph.refl F).prod κ₀).trans P.symm
  have hΞ : ∀ z ∈ Ξ.source, z.2.val.val ∈ P.source ∧ (z.1, (P z.2.val.val).2) ∈ P.target :=
    fun z hz => ⟨hz.1.2, hz.2⟩
  have hdim : Module.finrank ℝ (LinearMap.ker L) + Module.finrank ℝ F = Module.finrank ℝ V := by
    have h := LinearMap.finrank_range_add_finrank_ker L.toLinearMap
    have h1 : LinearMap.range L.toLinearMap = ⊤ := hL
    rw [h1, finrank_top, add_comm] at h
    exact h
  let K : LinearMap.ker L ≃L[ℝ] VFC.Rn (Module.finrank ℝ (LinearMap.ker L)) :=
    ContinuousLinearEquiv.ofFinrankEq (by simp)
  have hy0 : ((0 : F), y) ∈ Ξ.source := by
    refine ⟨⟨trivial, hq₀⟩, ?_⟩
    show ((0 : F), (P y.val.val).2) ∈ P.target
    rw [← hP0 y hq₀]
    exact P.map_source hq₀
  refine ⟨_, hdim, κ₀.trans K.toHomeomorph.toPartialHomeomorph, ⟨hq₀, trivial⟩,
    ⟨Ξ.source, Ξ.open_source⟩, hy0, ⟨Ξ.source.restrict Ξ, Ξ.isOpenEmbedding_restrict.continuous⟩,
    Ξ.isOpenEmbedding_restrict, ?_, ?_, ?_⟩
  · intro z hz
    obtain ⟨h1, _⟩ := hΞ z.val z.2
    show P.symm (z.val.1, (P z.val.2.val.val).2) = z.val.2.val.val
    rw [hz, ← hP0 _ h1, P.left_inv h1]
  · intro z
    have h : Ξ z.val ∈ P.source := P.map_target (hΞ z.val z.2).2
    exact hsrc _ h
  · intro z
    have h : Ξ z.val ∈ P.source := P.map_target (hΞ z.val z.2).2
    show G (Ξ z.val) = z.val.1
    rw [← hPfst _ h]
    show (P (P.symm (z.val.1, (P z.val.2.val.val).2))).1 = z.val.1
    rw [P.right_inv (hΞ z.val z.2).2]

section Cyl

variable {B : Type} [TopologicalSpace B] [T2Space B] {n r : ℕ}
  [ChartedSpace (VFC.Rn n) B] [IsManifold 𝓘(ℝ, VFC.Rn n) ∞ B]
  {E : B → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace (VFC.Rn r) E)] [∀ x, TopologicalSpace (E x)]
  [FiberBundle (VFC.Rn r) E] [VectorBundle ℝ (VFC.Rn r) E]
  [ContMDiffVectorBundle ∞ (VFC.Rn r) E 𝓘(ℝ, VFC.Rn n)]
  (S : ContMDiffSection (𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1)) (VFC.Rn r) ∞
    (CylBundle (E := E) 𝓘(ℝ, VFC.Rn n)))
  {ι : Type} (φ : ι → ThickeningDatum (𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1)) r
    (CylBundle (E := E) 𝓘(ℝ, VFC.Rn n)))

/-- The thickened equation of the cylinder read in a trivialization of `E` over `B`. -/
def cylFibreEq (e₀ : Trivialization (VFC.Rn r) (TotalSpace.proj : TotalSpace (VFC.Rn r) E → B))
    (I : Finset ι) (q : (B × Set.Icc (0 : ℝ) 1) × Obs (famDim φ) I) : VFC.Rn r :=
  (e₀ (TotalSpace.mk' (VFC.Rn r) q.1.1 (famEq S φ I q.1 q.2))).2

/-- The joint linearization read in the chart at the base point of `q`. -/
theorem jointLinearization_of_fst (I : Finset ι) (q : (B × Set.Icc (0 : ℝ) 1) × Obs (famDim φ) I)
    (x0 : B × Set.Icc (0 : ℝ) 1) (hx0 : q.1 = x0) :
    jointLinearization S φ I q =
      fderivWithin ℝ (localEquation S φ I x0) (range (𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1)) ×ˢ univ)
        (extChartAt (𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1)) x0 x0, q.2) := by
  subst hx0
  rfl

/-- A local product structure of the regular locus of the cylinder atlas around `y`, over the
trivialization and chart at `x`. Naming the statement keeps the goal small during the proof. -/
def IsLocalProduct (I : Finset ι) (y : ↥(famRegular S φ I)) (x : B) : Prop :=
    ∃ (m : ℕ) (_ : m + r = n + 1 + ∑ a ∈ I, (φ a).dim)
      (κ : PartialHomeomorph ↥(famRegular S φ I) (VFC.Rn m)) (_ : y ∈ κ.source)
      (M : Opens (VFC.Rn r × ↥(famRegular S φ I))) (_ : ((0 : VFC.Rn r), y) ∈ M)
      (ψ : C(M, (B × Set.Icc (0 : ℝ) 1) × Obs (famDim φ) I)),
      Topology.IsOpenEmbedding ψ ∧
      (∀ z : M, z.val.1 = 0 → ψ z = z.val.2.val.val) ∧
      (∀ z : M, (ψ z).1.1 ∈ (trivializationAt (VFC.Rn r) E x).baseSet ∧
        (ψ z).1.1 ∈ (chartAt (VFC.Rn n) x).source ∧
        0 < ((ψ z).1.2 : ℝ) ∧ ((ψ z).1.2 : ℝ) < 1) ∧
      (∀ z : M, cylFibreEq S φ (trivializationAt (VFC.Rn r) E x) I (ψ z) = z.val.1)

set_option maxHeartbeats 2000000 in
-- the atlas types are large, so elaborating them is slow
set_option synthInstance.maxHeartbeats 1000000 in
theorem exists_product (I : Finset ι) (hopen : IsOpen (famRegular S φ I))
    (y : ↥(famRegular S φ I)) (x0 : B × Set.Icc (0 : ℝ) 1) (hx0 : y.val.val.1 = x0)
    (x : B) (hx : x0.1 = x) (ht0 : 0 < (x0.2 : ℝ)) (ht1 : (x0.2 : ℝ) < 1) :
    IsLocalProduct S φ I y x := by
  classical
  subst hx
  haveI : VectorBundle ℝ (VFC.Rn r) (CylBundle (E := E) 𝓘(ℝ, VFC.Rn n)) :=
    VectorBundle.pullback ℝ (cylProj 𝓘(ℝ, VFC.Rn n))
  haveI : ContMDiffVectorBundle ∞ (VFC.Rn r) (CylBundle (E := E) 𝓘(ℝ, VFC.Rn n))
      (𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1)) :=
    ContMDiffVectorBundle.pullback (VFC.Rn r) E (𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1))
      (cylProj 𝓘(ℝ, VFC.Rn n))
  let e₀ := trivializationAt (VFC.Rn r) E x0.1
  let c := chartAt (VFC.Rn n) x0.1
  let u0 : VFC.Rn n × VFC.Rn 1 := (c x0.1, EuclideanSpace.single (0 : Fin 1) x0.2.val)
  let p₀ : (VFC.Rn n × VFC.Rn 1) × Obs (famDim φ) I := (u0, y.val.val.2)
  have hxV : ∀ a ∈ I, x0 ∈ (φ a).V := hx0 ▸ y.val.property.1
  have hxc : x0.1 ∈ c.source := mem_chart_source _ x0.1
  have hxe : x0.1 ∈ e₀.baseSet := FiberBundle.mem_baseSet_trivializationAt (VFC.Rn r) E x0.1
  have hu0x : extChartAt (𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1)) x0 x0 = u0 := by
    rw [Atlas.Open.extChartAt_cyl, extChartAt_icc x0.2 x0.2 ht1]
  let IB := 𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1)
  let f := localEquation S φ I x0
  let Ob : Set (B × Set.Icc (0 : ℝ) 1) :=
    {z | z.1 ∈ (trivializationAt (VFC.Rn r) E x0.1).baseSet ∧ ∀ a ∈ I, z ∈ (φ a).V}
  have hOb : IsOpen Ob := by
    have h : IsOpen (⋂ a ∈ I, (φ a).V) := isOpen_biInter_finset fun a _ => (φ a).isOpen_V
    have h' : Ob = Prod.fst ⁻¹' (trivializationAt (VFC.Rn r) E x0.1).baseSet ∩
        ⋂ a ∈ I, (φ a).V := by
      ext z
      simp only [Ob, mem_setOf_eq, mem_inter_iff, mem_preimage, mem_iInter]
    rw [h']
    exact ((trivializationAt (VFC.Rn r) E x0.1).open_baseSet.preimage continuous_fst).inter h
  have hx0Ob : x0 ∈ Ob := ⟨hxe, hxV⟩
  have hrange : range IB ∈ 𝓝 u0 := by
    have h1 : IsOpen {v : VFC.Rn n × VFC.Rn 1 | 0 < v.2 0} :=
      isOpen_lt continuous_const
        ((EuclideanSpace.proj (0 : Fin 1)).continuous.comp continuous_snd)
    have h2 : u0 ∈ {v : VFC.Rn n × VFC.Rn 1 | 0 < v.2 0} := by
      show 0 < (EuclideanSpace.single (0 : Fin 1) x0.2.val : VFC.Rn 1) 0
      simpa using ht0
    refine Filter.mem_of_superset (h1.mem_nhds h2) fun v hv => ?_
    exact (Atlas.Open.range_model v).2 (le_of_lt hv)
  have hrange' : range IB ×ˢ (univ : Set (Obs (famDim φ) I)) ∈ 𝓝 p₀ :=
    prod_mem_nhds hrange Filter.univ_mem
  have hdom : ((extChartAt IB x0).target ∩ (extChartAt IB x0).symm ⁻¹' Ob) ×ˢ
      (univ : Set (Obs (famDim φ) I)) ∈ 𝓝 p₀ := by
    refine prod_mem_nhds ?_ Filter.univ_mem
    have h : (extChartAt IB x0).target ∩ (extChartAt IB x0).symm ⁻¹' Ob ∈ 𝓝[range IB] u0 := by
      rw [← hu0x]
      refine Filter.inter_mem (extChartAt_target_mem_nhdsWithin x0) (nhdsWithin_le_nhds ?_)
      refine (continuousAt_extChartAt_symm x0).preimage_mem_nhds (hOb.mem_nhds ?_)
      rw [extChartAt_to_inv]
      exact hx0Ob
    rwa [nhdsWithin_eq_nhds.2 hrange] at h
  have hFc : ContDiffAt ℝ ∞ f p₀ :=
    (Atlas.Open.contDiffOn_localEquation S φ I x0).contDiffAt hdom
  have hL : jointLinearization S φ I y.val.val = fderiv ℝ f p₀ := by
    rw [jointLinearization_of_fst S φ I _ x0 hx0, hu0x]
    exact fderivWithin_of_mem_nhds hrange'
  have hsurj : LinearMap.range (fderiv ℝ f p₀) = ⊤ := by
    refine LinearMap.range_eq_top.2 ?_
    show Function.Surjective (fderiv ℝ f p₀)
    rw [← hL]
    exact famRegular_subset_full S φ I y.property
  let T : PartialHomeomorph ((B × Set.Icc (0 : ℝ) 1) × Obs (famDim φ) I)
      ((VFC.Rn n × VFC.Rn 1) × Obs (famDim φ) I) :=
    (c.prod iccLine).prod (PartialHomeomorph.refl _)
  let Sd : Set ((B × Set.Icc (0 : ℝ) 1) × Obs (famDim φ) I) :=
    {q | q.1.1 ∈ e₀.baseSet ∧ ∀ a ∈ I, q.1 ∈ (φ a).V}
  have hSd : IsOpen Sd := by
    have h : IsOpen (Prod.fst ⁻¹' (Prod.fst ⁻¹' e₀.baseSet) ∩ ⋂ a ∈ I, Prod.fst ⁻¹' (φ a).V :
        Set ((B × Set.Icc (0 : ℝ) 1) × Obs (famDim φ) I)) :=
      ((e₀.open_baseSet.preimage continuous_fst).preimage continuous_fst).inter
        (isOpen_biInter_finset fun a _ => (φ a).isOpen_V.preimage continuous_fst)
    have hS' : Sd = Prod.fst ⁻¹' (Prod.fst ⁻¹' e₀.baseSet) ∩ ⋂ a ∈ I, Prod.fst ⁻¹' (φ a).V := by
      ext q
      simp only [Sd, mem_setOf_eq, mem_inter_iff, mem_preimage, mem_iInter]
    rw [hS']
    exact h
  have hy1 : y.val.val = (x0, y.val.val.2) := Prod.ext hx0 rfl
  have hTy : T y.val.val = p₀ := by
    rw [hy1]
    rfl
  have hyT : y.val.val ∈ T.source := by
    rw [hy1]
    exact ⟨⟨hxc, ht0, ht1⟩, trivial⟩
  have hyS : y.val.val ∈ Sd := by
    rw [hy1]
    exact ⟨hxe, hxV⟩
  have hfs : HasStrictFDerivAt f (fderiv ℝ f p₀) (T y.val.val) := by
    rw [hTy]
    exact hFc.hasStrictFDerivAt (by exact_mod_cast (le_top : (1 : ℕ∞) ≤ ⊤))
  have hfG : ∀ q ∈ T.source, q ∈ Sd → f (T q) = cylFibreEq S φ e₀ I q := by
    intro q hq _
    have h : (extChartAt IB x0).symm (T q).1 = q.1 := by
      rw [Atlas.Open.extChartAt_cyl_symm]
      exact Prod.ext (c.left_inv hq.1.1) (extChartAt_icc_symm x0.2 q.1.2 ht1 hq.1.2.2)
    have key : ∀ z : B × Set.Icc (0 : ℝ) 1, z = q.1 →
        (trivializationAt (VFC.Rn r) (CylBundle (E := E) 𝓘(ℝ, VFC.Rn n)) x0
          (TotalSpace.mk' (VFC.Rn r) z (famEq S φ I z q.2))).2 = cylFibreEq S φ e₀ I q := by
      rintro z rfl
      rfl
    exact key _ h
  have hZ : ∀ q ∈ T.source, q ∈ Sd → (cylFibreEq S φ e₀ I q = 0 ↔ q ∈ famSpace S φ I) := by
    intro q _ hq
    have h : cylFibreEq S φ e₀ I q = 0 ↔ famEq S φ I q.1 q.2 = 0 := by
      show e₀.continuousLinearEquivAt ℝ q.1.1 hq.1 (famEq S φ I q.1 q.2) = 0 ↔ _
      exact (e₀.continuousLinearEquivAt ℝ q.1.1 hq.1).map_eq_zero_iff
    exact ⟨fun h0 => ⟨hq.2, h.1 h0⟩, fun hm => h.2 hm.2⟩
  obtain ⟨m, hm, κ, hκ, M, hyM, ψ, hψ, h0, hmemz, heq⟩ :=
    exists_implicit_product T Sd hSd f (cylFibreEq S φ e₀ I) (famSpace S φ I) (famRegular S φ I)
      hopen y hyT hyS _ hfs hsurj hfG hZ
  have hm' : m + r = n + 1 + ∑ a ∈ I, (φ a).dim := by
    have h2 : Module.finrank ℝ (Obs (famDim φ) I) = ∑ a ∈ I, (φ a).dim := by
      rw [Module.finrank_pi_fintype ℝ]
      simp only [finrank_euclideanSpace_fin]
      exact Finset.sum_coe_sort I fun a => (φ a).dim
    rw [Module.finrank_prod, Module.finrank_prod, finrank_euclideanSpace_fin,
      finrank_euclideanSpace_fin, finrank_euclideanSpace_fin, h2] at hm
    exact hm
  exact ⟨m, hm', κ, hκ, M, hyM, ψ, hψ, h0,
    fun z => ⟨(hmemz z).2.1, (hmemz z).1.1.1, (hmemz z).1.1.2.1, (hmemz z).1.1.2.2⟩, heq⟩

end Cyl

end ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.CylinderChart
end

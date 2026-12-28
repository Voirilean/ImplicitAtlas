import ImplicitAtlas.Specs.Full.SA.CylinderOrientation
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.Atlas.Open

/-! The local product structure of the thickened equation of the cylinder section at a regular
point over an interior time: a chart of the regular locus modelled on the kernel of the vertical
derivative, and an open embedding `ψ` of a neighbourhood of `(0, y)` in `ℝ^r × X^reg` with
`ψ(0, z) = z` and equation value `ψ(v, z) ↦ v`. -/

noncomputable section
open Bundle TopologicalSpace Set
open scoped Manifold ContDiff Topology

namespace ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.CylinderGlueCont

open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.SA
open ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.Atlas.Open
  (icc_symm_val icc_coord fin_one_ext contDiffOn_localEquation range_model extChartAt_cyl
    extChartAt_cyl_symm)

/-- The open interior of `[0,1]` as a chart into `ℝ^1`. -/
def timeChart : PartialHomeomorph (Set.Icc (0 : ℝ) 1) (EuclideanSpace ℝ (Fin 1)) where
  toFun t := EuclideanSpace.single (0 : Fin 1) (t : ℝ)
  invFun u := Set.projIcc 0 1 zero_le_one (u 0)
  source := Subtype.val ⁻¹' Set.Ioo 0 1
  target := (fun u : EuclideanSpace ℝ (Fin 1) => u 0) ⁻¹' Set.Ioo 0 1
  map_source' t ht := by
    show (EuclideanSpace.single (0 : Fin 1) (t : ℝ)) 0 ∈ Set.Ioo (0 : ℝ) 1
    rw [EuclideanSpace.single_apply, if_pos rfl]
    exact ht
  map_target' u hu := by
    show ((Set.projIcc (0 : ℝ) 1 zero_le_one (u 0) : Set.Icc (0 : ℝ) 1) : ℝ) ∈ Set.Ioo (0 : ℝ) 1
    rw [Set.projIcc_of_mem zero_le_one ⟨le_of_lt hu.1, le_of_lt hu.2⟩]
    exact hu
  left_inv' t _ := by
    show Set.projIcc (0 : ℝ) 1 zero_le_one ((EuclideanSpace.single (0 : Fin 1) (t : ℝ)) 0) = t
    rw [EuclideanSpace.single_apply, if_pos rfl]
    exact Set.projIcc_val zero_le_one t
  right_inv' u hu := by
    apply fin_one_ext
    show (EuclideanSpace.single (0 : Fin 1)
      ((Set.projIcc (0 : ℝ) 1 zero_le_one (u 0) : Set.Icc (0 : ℝ) 1) : ℝ)) 0 = u 0
    rw [EuclideanSpace.single_apply, if_pos rfl,
      Set.projIcc_of_mem zero_le_one ⟨le_of_lt hu.1, le_of_lt hu.2⟩]
  open_source := isOpen_Ioo.preimage continuous_subtype_val
  open_target := isOpen_Ioo.preimage (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous
  continuousOn_toFun := by
    refine ((continuous_subtype_val.smul continuous_const :
      Continuous fun t : Set.Icc (0 : ℝ) 1 =>
        (t : ℝ) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)).congr fun t => ?_).continuousOn
    apply fin_one_ext
    show (t : ℝ) * (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 0 =
      (EuclideanSpace.single (0 : Fin 1) (t : ℝ)) 0
    rw [EuclideanSpace.single_apply, EuclideanSpace.single_apply, if_pos rfl, if_pos rfl, mul_one]
  continuousOn_invFun :=
    ((continuous_projIcc (h := (zero_le_one : (0 : ℝ) ≤ 1))).comp
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous).continuousOn

variable {B : Type} [TopologicalSpace B] [T2Space B] {n r : ℕ}
  [ChartedSpace (VFC.Rn n) B] [IsManifold 𝓘(ℝ, VFC.Rn n) ∞ B]
  {E : B → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace (VFC.Rn r) E)] [∀ x, TopologicalSpace (E x)]
  [FiberBundle (VFC.Rn r) E] [VectorBundle ℝ (VFC.Rn r) E]
  [ContMDiffVectorBundle ∞ (VFC.Rn r) E 𝓘(ℝ, VFC.Rn n)]
  {ι : Type} (S : ContMDiffSection (𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1)) (VFC.Rn r) ∞
    (CylBundle (E := E) 𝓘(ℝ, VFC.Rn n)))
  (φ : ι → ThickeningDatum (𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1)) r
    (CylBundle (E := E) 𝓘(ℝ, VFC.Rn n)))

/-- The thickened equation of the cylinder read in a trivialization of `E`. -/
def cylFibreEq (e₀ : Trivialization (VFC.Rn r) (TotalSpace.proj : TotalSpace (VFC.Rn r) E → B))
    (I : Finset ι) (q : (B × Set.Icc (0 : ℝ) 1) × Obs (famDim φ) I) : VFC.Rn r :=
  (e₀ (TotalSpace.mk' (VFC.Rn r) q.1.1 (famEq S φ I q.1 q.2))).2

/-- The local equation at `x0` is the equation read in the pulled back trivialization. -/
theorem localEquation_eq_cylFibreEq (I : Finset ι) (x0 : B × Set.Icc (0 : ℝ) 1)
    (u : VFC.Rn n × EuclideanSpace ℝ (Fin 1)) (e : Obs (famDim φ) I) :
    localEquation S φ I x0 (u, e) = cylFibreEq S φ (trivializationAt (VFC.Rn r) E x0.1) I
      ((extChartAt (𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1)) x0).symm u, e) := rfl

theorem cylFibreEq_eq_zero_iff (e₀ : Trivialization (VFC.Rn r)
      (TotalSpace.proj : TotalSpace (VFC.Rn r) E → B)) [MemTrivializationAtlas e₀]
    (I : Finset ι) (q : (B × Set.Icc (0 : ℝ) 1) × Obs (famDim φ) I) (hq : q.1.1 ∈ e₀.baseSet) :
    cylFibreEq S φ e₀ I q = 0 ↔ (famEq S φ I q.1 q.2 : E q.1.1) = 0 :=
  (e₀.continuousLinearEquivAt ℝ q.1.1 hq).map_eq_zero_iff

theorem jointLinearization_eq_fderiv (I : Finset ι) (x0 : B × Set.Icc (0 : ℝ) 1)
    (e : Obs (famDim φ) I)
    (h : 0 < (extChartAt (𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1)) x0 x0).2 0) :
    jointLinearization S φ I (x0, e) =
      fderiv ℝ (localEquation S φ I x0)
        (extChartAt (𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1)) x0 x0, e) := by
  refine fderivWithin_of_mem_nhds (prod_mem_nhds ?_ Filter.univ_mem)
  have hpos : IsOpen {u : VFC.Rn n × EuclideanSpace ℝ (Fin 1) | 0 < u.2 0} :=
    isOpen_lt continuous_const
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous.comp continuous_snd)
  refine Filter.mem_of_superset (hpos.mem_nhds h) fun u hu => ?_
  exact (range_model u).2 (le_of_lt hu)

/-- The product structure of a regular locus, given a chart of the ambient space in which the
equation is the first coordinate. -/
theorem product_of_chart {Z : Type} [TopologicalSpace Z] {r k : ℕ} (F : Z → VFC.Rn r)
    (Xs : Set Z) (Reg : Set Xs) (hReg : IsOpen Reg)
    (P : PartialHomeomorph Z (VFC.Rn r × VFC.Rn k))
    (hPfst : ∀ q ∈ P.source, (P q).1 = F q)
    (hzero : ∀ q ∈ P.source, q ∈ Xs ↔ F q = 0)
    (y : Reg) (hq₀ : y.val.val ∈ P.source) :
    ∃ (κ : PartialHomeomorph Reg (VFC.Rn k)) (_ : y ∈ κ.source)
      (M : Opens (VFC.Rn r × Reg)) (_ : ((0 : VFC.Rn r), y) ∈ M) (ψ : C(M, Z)),
      Topology.IsOpenEmbedding ψ ∧
      (∀ z : M, z.val.1 = 0 → ψ z = z.val.2.val.val) ∧
      (∀ z : M, ψ z ∈ P.source) ∧
      (∀ z : M, F (ψ z) = z.val.1) := by
  classical
  have hP0 : ∀ z : Reg, z.val.val ∈ P.source → P z.val.val = (0, (P z.val.val).2) := by
    intro z hz
    refine Prod.ext ?_ rfl
    rw [hPfst _ hz]
    exact (hzero _ hz).1 z.val.property
  have hmem : ∀ j, ((0 : VFC.Rn r), j) ∈ P.target → P.symm (0, j) ∈ Xs := by
    intro j hj
    have hs : P.symm (0, j) ∈ P.source := P.map_target hj
    have h0' : F (P.symm (0, j)) = 0 := by
      rw [← hPfst _ hs, P.right_inv hj]
    exact (hzero _ hs).2 h0'
  let W : Set (VFC.Rn k) :=
    {j | ((0 : VFC.Rn r), j) ∈ P.target ∧ ∃ h : P.symm (0, j) ∈ Xs, (⟨_, h⟩ : Xs) ∈ Reg}
  have hpair : Continuous fun j : VFC.Rn k => ((0 : VFC.Rn r), j) :=
    continuous_const.prod_mk continuous_id
  have hW : IsOpen W := by
    let N : Set (VFC.Rn k) := (fun j => ((0 : VFC.Rn r), j)) ⁻¹' P.target
    have hN : IsOpen N := P.open_target.preimage hpair
    let Z0 : N → Xs := fun j => ⟨P.symm (0, j.1), hmem _ j.2⟩
    have hZ : Continuous Z0 := Continuous.subtype_mk
      (P.continuousOn_symm.comp_continuous (hpair.comp continuous_subtype_val) fun j => j.2) _
    have e : W = Subtype.val '' (Z0 ⁻¹' Reg) := by
      ext j
      constructor
      · rintro ⟨h1', _, h3⟩
        exact ⟨⟨j, h1'⟩, h3, rfl⟩
      · rintro ⟨j', h, rfl⟩
        exact ⟨j'.2, hmem _ j'.2, h⟩
    rw [e]
    exact hN.isOpenMap_subtype_val _ (hReg.preimage hZ)
  have hWmem : ∀ z : Reg, z.val.val ∈ P.source → (P z.val.val).2 ∈ W := by
    intro z hz
    have h1' : ((0 : VFC.Rn r), (P z.val.val).2) ∈ P.target := hP0 z hz ▸ P.map_source hz
    have h2 : P.symm (0, (P z.val.val).2) = z.val.val := by
      rw [← hP0 z hz, P.left_inv hz]
    refine ⟨h1', hmem _ h1', ?_⟩
    have h3 : (⟨P.symm (0, (P z.val.val).2), hmem _ h1'⟩ : Xs) = z.val := Subtype.ext h2
    rw [h3]
    exact z.property
  let inv : VFC.Rn k → Reg := fun j =>
    if h : j ∈ W then ⟨⟨P.symm (0, j), h.2.choose⟩, h.2.choose_spec⟩ else y
  have hinv : ∀ j ∈ W, (inv j).val.val = P.symm (0, j) := by
    intro j hj
    simp only [inv, dif_pos hj]
  let κ₀ : PartialHomeomorph Reg (VFC.Rn k) :=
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
  let Q : PartialHomeomorph (VFC.Rn r × Reg) Z :=
    ((PartialHomeomorph.refl (VFC.Rn r)).prod κ₀).trans P.symm
  have hQ : ∀ z ∈ Q.source, z.2.val.val ∈ P.source ∧ (z.1, (P z.2.val.val).2) ∈ P.target :=
    fun z hz => ⟨hz.1.2, hz.2⟩
  have hy0 : ((0 : VFC.Rn r), y) ∈ Q.source := by
    refine ⟨⟨trivial, hq₀⟩, ?_⟩
    show ((0 : VFC.Rn r), (P y.val.val).2) ∈ P.target
    rw [← hP0 y hq₀]
    exact P.map_source hq₀
  refine ⟨κ₀, hq₀, ⟨Q.source, Q.open_source⟩, hy0,
    ⟨Q.source.restrict Q, Q.isOpenEmbedding_restrict.continuous⟩,
    Q.isOpenEmbedding_restrict, ?_, ?_, ?_⟩
  · intro z hz
    obtain ⟨h1', _⟩ := hQ z.val z.2
    show P.symm (z.val.1, (P z.val.2.val.val).2) = z.val.2.val.val
    rw [hz, ← hP0 _ h1', P.left_inv h1']
  · intro z
    exact P.map_target (hQ z.val z.2).2
  · intro z
    have h : Q z.val ∈ P.source := P.map_target (hQ z.val z.2).2
    show F (Q z.val) = z.val.1
    rw [← hPfst _ h]
    show (P (P.symm (z.val.1, (P z.val.2.val.val).2))).1 = z.val.1
    rw [P.right_inv (hQ z.val z.2).2]

set_option maxHeartbeats 3200000 in
set_option synthInstance.maxHeartbeats 400000 in
/-- At an interior regular point, a chart of the ambient space `(B × [0,1]) × E_I` whose first
coordinate is the equation. -/
theorem exists_cylChart (I : Finset ι) (y : famRegular S φ I) (b0 : B) (t0 : Set.Icc (0 : ℝ) 1)
    (h0 : 0 < (t0 : ℝ)) (h1 : (t0 : ℝ) < 1) (hy : y.val.val.1 = (b0, t0)) :
    ∃ (k : ℕ) (P : PartialHomeomorph ((B × Set.Icc (0 : ℝ) 1) × Obs (famDim φ) I)
        (VFC.Rn r × VFC.Rn k)), y.val.val ∈ P.source ∧
      ∀ q ∈ P.source, (P q).1 = cylFibreEq S φ (trivializationAt (VFC.Rn r) E b0) I q ∧
        q.1.1 ∈ (trivializationAt (VFC.Rn r) E b0).baseSet ∧ (∀ a ∈ I, q.1 ∈ (φ a).V) ∧
        q.1.1 ∈ (chartAt (VFC.Rn n) b0).source ∧ 0 < (q.1.2 : ℝ) ∧ (q.1.2 : ℝ) < 1 := by
  classical
  haveI : VectorBundle ℝ (VFC.Rn r) (CylBundle (E := E) 𝓘(ℝ, VFC.Rn n)) :=
    VectorBundle.pullback ℝ (cylProj 𝓘(ℝ, VFC.Rn n))
  haveI : ContMDiffVectorBundle ∞ (VFC.Rn r) (CylBundle (E := E) 𝓘(ℝ, VFC.Rn n))
      (𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1)) :=
    ContMDiffVectorBundle.pullback (VFC.Rn r) E (𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1))
      (cylProj 𝓘(ℝ, VFC.Rn n))
  set x0 : B × Set.Icc (0 : ℝ) 1 := (b0, t0) with hx0
  set e₀ := trivializationAt (VFC.Rn r) E b0 with he₀
  set c := (chartAt (VFC.Rn n) b0).prod timeChart with hc
  have hsymm : ∀ u ∈ c.target, (extChartAt (𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1)) x0).symm u = c.symm u := by
    intro u hu
    have h2 : u.2 0 ∈ Set.Ioo (0 : ℝ) 1 := hu.2
    rw [extChartAt_cyl_symm]
    refine Prod.ext rfl (Subtype.ext ?_)
    show (((extChartAt (𝓡∂ 1) t0).symm u.2 : Set.Icc (0 : ℝ) 1) : ℝ) =
      ((Set.projIcc (0 : ℝ) 1 zero_le_one (u.2 0) : Set.Icc (0 : ℝ) 1) : ℝ)
    rw [icc_symm_val t0 u.2 (le_of_lt h2.1), if_pos h1,
      Set.projIcc_of_mem zero_le_one ⟨le_of_lt h2.1, le_of_lt h2.2⟩, min_eq_left (le_of_lt h2.2)]
  have hext : ∀ x : B × Set.Icc (0 : ℝ) 1, x ∈ c.source →
      extChartAt (𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1)) x0 x = c x := by
    intro x _
    rw [extChartAt_cyl]
    refine Prod.ext rfl (fin_one_ext ?_)
    show (extChartAt (𝓡∂ 1) t0 x.2) 0 = (EuclideanSpace.single (0 : Fin 1) (x.2 : ℝ)) 0
    rw [icc_coord, if_pos h1, EuclideanSpace.single_apply, if_pos rfl]
  have hsrcx : ∀ x : B × Set.Icc (0 : ℝ) 1, x ∈ c.source →
      x ∈ (extChartAt (𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1)) x0).source := by
    intro x hx
    rw [extChartAt_source]
    refine ⟨hx.1, ?_⟩
    show x.2 ∈ (chartAt (EuclideanHalfSpace 1) t0).source
    rw [show chartAt (EuclideanHalfSpace 1) t0 = IccLeftChart 0 1 from if_pos h1]
    exact hx.2.2
  set F : (VFC.Rn n × EuclideanSpace ℝ (Fin 1)) × Obs (famDim φ) I → VFC.Rn r :=
    localEquation S φ I x0 with hFdef
  have hFeq : ∀ u ∈ c.target, ∀ e : Obs (famDim φ) I,
      F (u, e) = cylFibreEq S φ e₀ I (c.symm u, e) := by
    intro u hu e
    rw [← hsymm u hu]
    exact localEquation_eq_cylFibreEq S φ I x0 u e
  let Ω : Set ((VFC.Rn n × EuclideanSpace ℝ (Fin 1)) × Obs (famDim φ) I) :=
    (c.target ∩ c.symm ⁻¹' {x | x.1 ∈ e₀.baseSet ∧ ∀ a ∈ I, x ∈ (φ a).V}) ×ˢ univ
  have hOb : IsOpen {x : B × Set.Icc (0 : ℝ) 1 | x.1 ∈ e₀.baseSet ∧ ∀ a ∈ I, x ∈ (φ a).V} := by
    have h : IsOpen (⋂ a ∈ I, (φ a).V) := isOpen_biInter_finset fun a _ => (φ a).isOpen_V
    have h' : {x : B × Set.Icc (0 : ℝ) 1 | x.1 ∈ e₀.baseSet ∧ ∀ a ∈ I, x ∈ (φ a).V} =
        Prod.fst ⁻¹' e₀.baseSet ∩ ⋂ a ∈ I, (φ a).V := by
      ext x
      simp only [mem_setOf_eq, mem_inter_iff, mem_preimage, mem_iInter]
    rw [h']
    exact (e₀.open_baseSet.preimage continuous_fst).inter h
  have hΩo : IsOpen Ω := (c.isOpen_inter_preimage_symm hOb).prod isOpen_univ
  have hFΩ : ContDiffOn ℝ ∞ F Ω := by
    refine (contDiffOn_localEquation S φ I x0).mono fun z hz => ?_
    have hz1 := hz.1.1
    have hs : c.symm z.1 ∈ c.source := c.map_target hz1
    refine ⟨⟨?_, ?_⟩, mem_univ _⟩
    · have h := (extChartAt (𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1)) x0).map_source (hsrcx _ hs)
      rwa [hext _ hs, c.right_inv hz1] at h
    · show (extChartAt (𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1)) x0).symm z.1 ∈
        {x | x.1 ∈ (trivializationAt (VFC.Rn r) E x0.1).baseSet ∧ ∀ a ∈ I, x ∈ (φ a).V}
      rw [hsymm _ hz1]
      exact hz.1.2
  have hx0c : x0 ∈ c.source := ⟨mem_chart_source _ b0, ⟨h0, h1⟩⟩
  have hx0e : b0 ∈ e₀.baseSet := FiberBundle.mem_baseSet_trivializationAt (VFC.Rn r) E b0
  have hy1 : y.val.val = (x0, y.val.val.2) := Prod.ext hy rfl
  have hxV : ∀ a ∈ I, x0 ∈ (φ a).V := by
    intro a ha
    have h := y.val.property.1 a ha
    rwa [hy] at h
  let p₀ : (VFC.Rn n × EuclideanSpace ℝ (Fin 1)) × Obs (famDim φ) I := (c x0, y.val.val.2)
  have hp₀ : p₀ ∈ Ω := by
    refine ⟨⟨c.map_source hx0c, ?_⟩, mem_univ _⟩
    show c.symm (c x0) ∈ {x | x.1 ∈ e₀.baseSet ∧ ∀ a ∈ I, x ∈ (φ a).V}
    rw [c.left_inv hx0c]
    exact ⟨hx0e, hxV⟩
  have hF : HasStrictFDerivAt F (fderiv ℝ F p₀) p₀ :=
    ((hFΩ.contDiffAt (hΩo.mem_nhds hp₀)).hasStrictFDerivAt
      (by exact_mod_cast (le_top : (1 : ℕ∞) ≤ ⊤)))
  have hsurj : LinearMap.range (fderiv ℝ F p₀) = ⊤ := by
    have hreg := famRegular_subset_full S φ I y.property
    have hext0 : extChartAt (𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1)) x0 x0 = c x0 := hext x0 hx0c
    have hpos : 0 < (extChartAt (𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1)) x0 x0).2 0 := by
      rw [hext0]
      show 0 < (EuclideanSpace.single (0 : Fin 1) (t0 : ℝ)) 0
      rw [EuclideanSpace.single_apply, if_pos rfl]
      exact h0
    have hj := jointLinearization_eq_fderiv S φ I x0 y.val.val.2 hpos
    rw [hext0, ← hy1] at hj
    have hreg' : Function.Surjective (jointLinearization S φ I y.val.val) := hreg
    rw [hj] at hreg'
    exact LinearMap.range_eq_top.2 hreg'
  let Φ := hF.implicitToPartialHomeomorph F (fderiv ℝ F p₀) hsurj
  let T : PartialHomeomorph ((B × Set.Icc (0 : ℝ) 1) × Obs (famDim φ) I)
      ((VFC.Rn n × EuclideanSpace ℝ (Fin 1)) × Obs (famDim φ) I) :=
    c.prod (PartialHomeomorph.refl _)
  let Sd : Set ((B × Set.Icc (0 : ℝ) 1) × Obs (famDim φ) I) :=
    {q | q.1.1 ∈ e₀.baseSet ∧ ∀ a ∈ I, q.1 ∈ (φ a).V}
  have hSd : IsOpen Sd := by
    have h : Sd = Prod.fst ⁻¹' {x | x.1 ∈ e₀.baseSet ∧ ∀ a ∈ I, x ∈ (φ a).V} := rfl
    rw [h]
    exact hOb.preimage continuous_fst
  let P := (T.restrOpen Sd hSd).trans Φ
  have hsrc : ∀ q ∈ P.source, q.1.1 ∈ e₀.baseSet ∧ (∀ a ∈ I, q.1 ∈ (φ a).V) ∧ q.1 ∈ c.source :=
    fun q hq => ⟨hq.1.2.1, hq.1.2.2, hq.1.1.1⟩
  have hPfst : ∀ q ∈ P.source, (P q).1 = cylFibreEq S φ e₀ I q := by
    intro q hq
    have hqc := (hsrc q hq).2.2
    have hl : c.symm (c q.1) = q.1 := c.left_inv hqc
    have h2 : (P q) = Φ (c q.1, q.2) := rfl
    rw [h2, hF.implicitToPartialHomeomorph_fst hsurj, hFeq _ (c.map_source hqc), hl]
  have hq₀ : y.val.val ∈ P.source := by
    have hc0 : y.val.val.1 ∈ c.source := hy ▸ hx0c
    have he0 : y.val.val.1.1 ∈ e₀.baseSet := by
      rw [hy]
      exact hx0e
    refine ⟨⟨⟨hc0, trivial⟩, he0, y.val.property.1⟩, ?_⟩
    have h : T y.val.val = p₀ := by
      have h3 : T y.val.val = (c y.val.val.1, y.val.val.2) := rfl
      rw [h3, hy]
    show T y.val.val ∈ Φ.source
    rw [h]
    exact hF.mem_implicitToPartialHomeomorph_source hsurj
  let L : LinearMap.ker (fderiv ℝ F p₀) ≃L[ℝ]
      VFC.Rn (Module.finrank ℝ (LinearMap.ker (fderiv ℝ F p₀))) :=
    ContinuousLinearEquiv.ofFinrankEq (by simp)
  refine ⟨_, P.trans ((PartialHomeomorph.refl (VFC.Rn r)).prod
    L.toHomeomorph.toPartialHomeomorph), ⟨hq₀, trivial, trivial⟩, fun q hq => ?_⟩
  have hq' : q ∈ P.source := hq.1
  have hs := hsrc q hq'
  refine ⟨?_, hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2⟩
  show (P q).1 = _
  exact hPfst q hq'

end ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.CylinderGlueCont
end

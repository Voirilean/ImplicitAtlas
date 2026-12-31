import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Insert.WeakJet

/-!
# Smooth Coefficient Representation and Smoothed-Node `CylSq` Bound (Pardon B.6–7)

For a fixed parameter `p ∈ g.D.Ω` and a smoothed node `j` (`p.1 j ≠ 0`), represents the
inserted neck field `g.neckField p (insertedField S p blendEarly ξ) j true` on `valid (p.1 j)`
as `A_L · f₁ + A_R · (f₂ ∘ seam) + ψ(y 1) • c₀` with `C^∞` matrix coefficients `A_L, A_R` on
`wide (p.1 j)` and `C^∞` scalar cutoff `ψ`, then applies `hasPieceNormSq_bubbleNeck_bound`
from `WeakJet.lean` to obtain `CylSq` with a linear-in-`‖ξ‖²` bound.
-/

noncomputable section
open scoped Manifold ContDiff
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.GW.AtlasRegularityStages ImplicitAtlas.Full.GW.AtlasFamily
open ImplicitAtlas.Full.GW.AtlasFamilyFibres
open Set Topology Filter MeasureTheory AN EL DM

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Insert

section SmoothCoeff

variable {I : Context} {g : G I}

/-! ### Nonnegativity of `CompactSq`, `HasPieceNormSq`, and `CylSq` at `p = 0` -/

theorem compactSq_nonneg {ι : Type} [Fintype ι] {k : ℕ} {f : PlaneCoord → ι → ℝ} {r : ℝ}
    (h : CompactSq k f r) : 0 ≤ r := by
  rcases h with ⟨_, J, _, _, hr⟩
  rw [hr, zero_add]
  unfold weightedIntegral
  refine integral_nonneg fun y => mul_nonneg ?_ (Real.exp_pos _).le
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem hasPieceNormSq_const_le {ι : Type*} [Fintype ι] {reg : CylinderRegion} {k : ℕ} {δ : ℝ}
    {c : ι → ℝ} {f : PlaneCoord → ι → ℝ} {s : ℝ}
    (h : HasPieceNormSq reg 0 k δ c f s) : frameNormSq c ≤ s ∧ 0 ≤ s := by
  rcases h with ⟨G, _, _, hs⟩
  have hint : 0 ≤ weightedIntegral (volume.restrict reg.period) k δ reg.distance (pieceJets c f G) := by
    unfold weightedIntegral
    refine integral_nonneg fun y => mul_nonneg ?_ (Real.exp_pos _).le
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hc : 0 ≤ frameNormSq c := Finset.sum_nonneg fun _ _ => sq_nonneg _
  exact ⟨by linarith, by linarith⟩

theorem cylSq_zero_nonneg {ι : Type} [Fintype ι] {k : ℕ} {δ : ℝ}
    {f : Bool → PlaneCoord → ι → ℝ} {v : ι → ℝ} {r : ℝ}
    (h : CylSq true k δ 0 f v r) : 0 ≤ r := by
  unfold CylSq at h
  simp only [↓reduceIte] at h
  rcases h with ⟨x, y, hx, hy, rfl⟩
  linarith [(hasPieceNormSq_const_le hx.2.2.2).2, (hasPieceNormSq_const_le hy.2.2.2).2]

theorem chartWeakCovWord_zero_congr_left {ι : Type*} [Fintype ι] {U : Set PlaneCoord}
    {f₁ f₂ : PlaneCoord → ι → ℝ} (heq : f₁ =ᵐ[volume.restrict U] f₂) :
    ∀ {w : List (Fin 2)} {g : PlaneCoord → ι → ℝ},
      chartWeakCovWord U 0 w f₁ g → chartWeakCovWord U 0 w f₂ g
  | [], _, h => heq.symm.trans h
  | _ :: _, _, ⟨m, hm, hd⟩ => ⟨m, chartWeakCovWord_zero_congr_left heq hm, hd⟩

/-! ### Smoothness of `y ↦ g.u p (g.c.endPt p j b y)` and parallel transport matrices -/

theorem contMDiffOn_u_endPt (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω)
    (j : Fin g.D.N) (b : Bool) :
    letI := I.J.ac.manifold
    ContMDiffOn 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, I.V) ∞
      (fun y => g.u p (g.c.endPt p j b y)) (wide (p.1 j)) := by
  letI := I.J.ac.manifold
  have hu : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, I.V) ∞ (g.u p ∘ (g.D.norm p).ν) :=
    (hg.2.2.2.2.1.2.2 p hp).1
  have hcyl : ContMDiffOn 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) ∞ (g.c.cyl p j b) (wide (p.1 j)) :=
    (((hg.2.2.1.2 p hp).2.2 j).2.2.2 b).1
  exact hu.comp_contMDiffOn hcyl

/-- Cutoff `φ_L(s)` for the left end on a smoothed neck of parameter `a ≠ 0`. -/
def leftCutoff (g : G I) (blendEarly : Bool) (a : ℂ) (s : ℝ) : ℝ :=
  if blendEarly then 1 - g.blend.χ (s - length a)
  else g.blend.χ (4 * length a - s)

/-- Cutoff `ψ(s) = 1 - φ_L(s) - φ_L(6S - s)` for the node constant mode. -/
def nodeCutoff (g : G I) (blendEarly : Bool) (a : ℂ) (s : ℝ) : ℝ :=
  1 - leftCutoff g blendEarly a s - leftCutoff g blendEarly a (6 * length a - s)

theorem contDiff_leftCutoff (g : G I) (blendEarly : Bool) (a : ℂ) :
    ContDiff ℝ ∞ (leftCutoff g blendEarly a) := by
  unfold leftCutoff
  cases blendEarly
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact g.blend.smooth.comp (contDiff_const.sub contDiff_id)
  · simp only [↓reduceIte]
    exact contDiff_const.sub (g.blend.smooth.comp (contDiff_id.sub contDiff_const))

theorem contDiff_nodeCutoff (g : G I) (blendEarly : Bool) (a : ℂ) :
    ContDiff ℝ ∞ (nodeCutoff g blendEarly a) := by
  unfold nodeCutoff
  exact (contDiff_const.sub (contDiff_leftCutoff g blendEarly a)).sub
    ((contDiff_leftCutoff g blendEarly a).comp (contDiff_const.sub contDiff_id))

theorem leftCutoff_eq_zero_of_ge (g : G I) (blendEarly : Bool) {a : ℂ} (hS : 4 < length a)
    {s : ℝ} (hs : 4 * length a ≤ s) :
    leftCutoff g blendEarly a s = 0 := by
  unfold leftCutoff
  cases blendEarly
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact g.blend.zero_of_nonpos _ (by linarith)
  · simp only [↓reduceIte]
    rw [g.blend.one_of_one_le _ (by linarith), sub_self]

/-- Transport endomorphism `M_side p j b y : I.R →ₗ[ℝ] I.R` on `y 1 > 0`, extended by `id`
for `y 1 ≤ 0`. -/
def transportSide (g : G I) (p : g.D.P) (j : Fin g.D.N) (b : Bool) (y : PlaneCoord) :
    I.R →ₗ[ℝ] I.R :=
  if y 1 ≤ 0 then LinearMap.id
  else (g.nodeFrame j).toLinearMap.comp
    ((g.tube.pt (g.u p (g.c.endPt p j b y)) (g.node j)).toLinearMap.comp
      ((g.tube.pt (g.u 0 (g.c.endPt 0 j b y)) (g.u p (g.c.endPt p j b y))).toLinearMap.comp
        ((g.tube.pt (g.node j) (g.u 0 (g.c.endPt 0 j b y))).toLinearMap.comp
          (g.nodeFrame j).symm.toLinearMap)))

/-- Smooth matrix coefficient on side `b` of a smoothed neck. -/
def coeffSide (g : G I) (p : g.D.P) (blendEarly : Bool) (j : Fin g.D.N) (b : Bool)
    (y : PlaneCoord) (r col : Fin (Module.finrank ℝ I.V)) : ℝ :=
  leftCutoff g blendEarly (p.1 j) (y 1) * transportSide g p j b y (Pi.single col 1) r

theorem transportSide_eq_id_of_lt_two (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω)
    (j : Fin g.D.N) (ha : p.1 j ≠ 0) (b : Bool) {y : PlaneCoord} (hy : y 1 < 2) :
    transportSide g p j b y = LinearMap.id := by
  unfold transportSide
  by_cases h0 : y 1 ≤ 0
  · rw [if_pos h0]
  · push_neg at h0
    rw [if_neg (not_le.mpr h0)]
    have hS : 4 < length (p.1 j) := ((hg.2.2.1.2 p hp).2.2 j).1 ha
    have hval : valid (p.1 j) (y 1) := ⟨h0.le, Or.inr (by linarith)⟩
    have hval0 : valid ((0 : g.D.P).1 j) (y 1) := ⟨h0.le, Or.inl rfl⟩
    have hp0 : (0 : g.D.P) ∈ g.D.Ω := hg.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hup := ((hg.2.2.2.2.1.2.2 p hp).2.2.2 j).2 b y hval
    have hu0 := ((hg.2.2.2.2.1.2.2 0 hp0).2.2.2 j).2 b y hval0
    have hflat0 : g.flat 0 j b (y 1, y 0) = g.old j b (y 1, y 0) :=
      flat_eq_old_left (p := 0) (Or.inl rfl)
    have hflat : g.flat p j b (y 1, y 0) = g.old j b (y 1, y 0) :=
      flat_eq_old_left (Or.inr (by linarith))
    have hu_eq : g.u p (g.c.endPt p j b y) = g.u 0 (g.c.endPt 0 j b y) := by
      rw [hup.1, hu0.1, hflat, hflat0]
    have htgt : (g.node j, g.u 0 (g.c.endPt 0 j b y)) ∈ g.tube.target := by
      have hsrc : (⟨g.node j, g.old j b (y 1, y 0)⟩ : I.TX) ∈ g.tube.source := by
        simpa [hflat0] using hu0.2.1
      have := (hg.2.2.2.1.2.2.2.2.2.2.1 ⟨g.node j, g.old j b (y 1, y 0)⟩ hsrc).1
      simpa [hu0.1, hflat0] using this
    have hpt_self : ∀ x v, g.tube.pt x x v = v := fun x v => (hg.2.2.2.1.2.2.2.2.2.1 x).2.2.2 v
    have hpt_inv : ∀ v, g.tube.pt (g.u 0 (g.c.endPt 0 j b y)) (g.node j)
        (g.tube.pt (g.node j) (g.u 0 (g.c.endPt 0 j b y)) v) = v :=
      fun v => ((hg.2.2.2.1.2.2.2.2.2.2.2 _ _ htgt).2.2.2 v).1
    ext v r
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearMap.id_apply, hu_eq,
      hpt_self, hpt_inv, LinearEquiv.apply_symm_apply]

/-- A smooth map `γ : PlaneCoord → I.TX` with constant basepoint `x₀ : I.X` has smooth
fibre part `y ↦ (γ y).2 : PlaneCoord → I.V`. -/
private theorem contDiffOn_tangent_snd_of_const_base
    {U : Set PlaneCoord} (x₀ : I.X)
    {γ : PlaneCoord → I.TX} (hbase : ∀ y ∈ U, (γ y).1 = x₀)
    (hγ : letI := I.J.ac.manifold; ContMDiffOn 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, I.V).tangent ∞ γ U) :
    ContDiffOn ℝ ∞ (fun y => (γ y).2) U := by
  letI := I.J.ac.manifold
  let e := trivializationAt I.V (TangentSpace 𝓘(ℝ, I.V)) x₀
  have hx0_base : x₀ ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' x₀
  have hmem : ∀ y ∈ U, γ y ∈ (extChartAt 𝓘(ℝ, I.V).tangent (⟨x₀, 0⟩ : I.TX)).source := by
    intro y hy
    have h1 : (γ y).1 ∈ e.baseSet := by rw [hbase y hy]; exact hx0_base
    have h2 : (γ y).1 ∈ (chartAt I.V x₀).source := by
      rw [hbase y hy]; exact mem_chart_source I.V x₀
    rw [extChartAt_source]
    simp only [FiberBundle.chartedSpace_chartAt, PartialHomeomorph.trans_source,
      PartialHomeomorph.prod_source, Set.mem_inter_iff, Set.mem_preimage, Set.mem_prod]
    exact ⟨h1, by simpa [e] using h2, trivial⟩
  have hcomp : ContDiffOn ℝ ∞ (fun y => extChartAt 𝓘(ℝ, I.V).tangent (⟨x₀, 0⟩ : I.TX) (γ y)) U := by
    intro y hy
    have hmd := hγ y hy
    rw [contMDiffWithinAt_iff] at hmd
    have hchart_eq : chartAt (ModelProd I.V I.V) (γ y) =
        chartAt (ModelProd I.V I.V) (⟨x₀, 0⟩ : I.TX) := by
      simp only [FiberBundle.chartedSpace_chartAt, hbase y hy]
    have hbase_chart : extChartAt 𝓘(ℝ, I.V).tangent (γ y) =
        extChartAt 𝓘(ℝ, I.V).tangent (⟨x₀, 0⟩ : I.TX) := by
      simp only [extChartAt, hchart_eq]
    have hcd := hmd.2
    rw [hbase_chart] at hcd
    simpa [extChartAt, Function.comp_def] using hcd
  have hsnd : ContDiffOn ℝ ∞ (fun y => (extChartAt 𝓘(ℝ, I.V).tangent (⟨x₀, 0⟩ : I.TX) (γ y)).2) U :=
    contDiff_snd.comp_contDiffOn hcomp
  let invL : I.V →L[ℝ] I.V := (e.continuousLinearEquivAt ℝ x₀ hx0_base).symm.toContinuousLinearMap
  have hinv : ContDiffOn ℝ ∞ (fun y => invL (extChartAt 𝓘(ℝ, I.V).tangent (⟨x₀, 0⟩ : I.TX) (γ y)).2) U :=
    invL.contDiff.comp_contDiffOn hsnd
  refine hinv.congr fun y hy => ?_
  have hb : (γ y).1 = x₀ := hbase y hy
  cases hgy : γ y with
  | mk x v =>
    simp only [hgy] at hb
    subst hb
    symm
    simp only [invL, ContinuousLinearEquiv.coe_coe, extChartAt_coe, FiberBundle.chartedSpace_chartAt,
      PartialHomeomorph.trans_apply, PartialHomeomorph.prod_apply, PartialHomeomorph.refl_apply,
      Trivialization.coe_coe]
    exact (e.continuousLinearEquivAt ℝ x hx0_base).symm_apply_apply v

theorem contDiffOn_transportSide_pos (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω)
    (j : Fin g.D.N) (ha : p.1 j ≠ 0) (b : Bool) (col : Fin (Module.finrank ℝ I.V)) :
    ContDiffOn ℝ ∞ (fun y => transportSide g p j b y (Pi.single col 1))
      {y : PlaneCoord | 0 < y 1 ∧ y 1 < 5 * length (p.1 j)} := by
  letI := I.J.ac.manifold
  haveI : FiniteDimensional ℝ I.V := (g.nodeFrame j).symm.finiteDimensional
  set S' := length (p.1 j)
  have hS : 4 < S' := ((hg.2.2.1.2 p hp).2.2 j).1 ha
  have hp0 : (0 : g.D.P) ∈ g.D.Ω := hg.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  set U : Set PlaneCoord := {y : PlaneCoord | 0 < y 1 ∧ y 1 < 5 * S'}
  have hU_sub_p : U ⊆ wide (p.1 j) := fun y hy => ⟨by linarith [hy.1], Or.inr (by linarith [hy.2])⟩
  have hU_sub_0 : U ⊆ wide ((0 : g.D.P).1 j) := fun y hy => ⟨by linarith [hy.1], Or.inl rfl⟩
  have hup_sm : ContMDiffOn 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, I.V) ∞
      (fun y => g.u p (g.c.endPt p j b y)) U :=
    (contMDiffOn_u_endPt hg hp j b).mono hU_sub_p
  have hu0_sm : ContMDiffOn 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, I.V) ∞
      (fun y => g.u 0 (g.c.endPt 0 j b y)) U :=
    (contMDiffOn_u_endPt hg hp0 j b).mono hU_sub_0
  have hpt_sm : ContMDiffOn (𝓘(ℝ, I.V).tangent.prod 𝓘(ℝ, I.V)) 𝓘(ℝ, I.V).tangent ∞
      (fun t : I.TX × I.X => (⟨t.2, g.tube.pt t.1.1 t.2 t.1.2⟩ : I.TX))
      {t | (t.1.1, t.2) ∈ g.tube.target} := hg.2.2.2.1.2.2.2.2.1
  set v₀ : I.V := (g.nodeFrame j).symm (Pi.single col 1)
  have hmem1 : ∀ y ∈ U, (g.node j, g.u 0 (g.c.endPt 0 j b y)) ∈ g.tube.target := by
    intro y hy
    have hu0 := ((hg.2.2.2.2.1.2.2 0 hp0).2.2.2 j).2 b y ⟨hy.1.le, Or.inl rfl⟩
    have hflat0 : g.flat 0 j b (y 1, y 0) = g.old j b (y 1, y 0) :=
      flat_eq_old_left (p := 0) (Or.inl rfl)
    have hsrc : (⟨g.node j, g.old j b (y 1, y 0)⟩ : I.TX) ∈ g.tube.source := by
      simpa [hflat0] using hu0.2.1
    have := (hg.2.2.2.1.2.2.2.2.2.2.1 ⟨g.node j, g.old j b (y 1, y 0)⟩ hsrc).1
    simpa [hu0.1, hflat0] using this
  have hmem2 : ∀ y ∈ U, (g.u 0 (g.c.endPt 0 j b y), g.u p (g.c.endPt p j b y)) ∈ g.tube.target := by
    intro y hy
    exact (((hg.2.2.2.2.1.2.2 p hp).2.2.2 j).2 b y ⟨hy.1.le, Or.inr (by linarith [hy.2])⟩).2.2
  have hmem3 : ∀ y ∈ U, (g.u p (g.c.endPt p j b y), g.node j) ∈ g.tube.target := by
    intro y hy
    have hup := ((hg.2.2.2.2.1.2.2 p hp).2.2.2 j).2 b y ⟨hy.1.le, Or.inr (by linarith [hy.2])⟩
    have h1 := (hg.2.2.2.1.2.2.2.2.2.2.1 ⟨g.node j, g.flat p j b (y 1, y 0)⟩ hup.2.1).1
    have h2 : (g.node j, g.u p (g.c.endPt p j b y)) ∈ g.tube.target := by
      simpa [hup.1] using h1
    exact (hg.2.2.2.1.2.2.2.2.2.2.2 _ _ h2).1
  let γ₁ : PlaneCoord → I.TX := fun y =>
    ⟨g.u 0 (g.c.endPt 0 j b y), g.tube.pt (g.node j) (g.u 0 (g.c.endPt 0 j b y)) v₀⟩
  have hγ₁ : ContMDiffOn 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, I.V).tangent ∞ γ₁ U :=
    hpt_sm.comp ((contMDiffOn_const (c := (⟨g.node j, v₀⟩ : I.TX))).prod_mk hu0_sm)
      (fun y hy => hmem1 y hy)
  let γ₂ : PlaneCoord → I.TX := fun y =>
    ⟨g.u p (g.c.endPt p j b y), g.tube.pt (g.u 0 (g.c.endPt 0 j b y)) (g.u p (g.c.endPt p j b y)) (γ₁ y).2⟩
  have hγ₂ : ContMDiffOn 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, I.V).tangent ∞ γ₂ U :=
    hpt_sm.comp (hγ₁.prod_mk hup_sm) (fun y hy => hmem2 y hy)
  let γ₃ : PlaneCoord → I.TX := fun y =>
    ⟨g.node j, g.tube.pt (g.u p (g.c.endPt p j b y)) (g.node j) (γ₂ y).2⟩
  have hγ₃ : ContMDiffOn 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, I.V).tangent ∞ γ₃ U :=
    hpt_sm.comp (hγ₂.prod_mk (contMDiffOn_const (c := g.node j))) (fun y hy => hmem3 y hy)
  have hsnd : ContDiffOn ℝ ∞ (fun y => (γ₃ y).2) U :=
    contDiffOn_tangent_snd_of_const_base (g.node j) (fun _ _ => rfl) hγ₃
  have hframe : ContDiff ℝ ∞ (g.nodeFrame j) :=
    (LinearMap.toContinuousLinearMap (g.nodeFrame j).toLinearMap).contDiff
  have hcomp : ContDiffOn ℝ ∞ (fun y => g.nodeFrame j (γ₃ y).2) U := hframe.comp_contDiffOn hsnd
  refine hcomp.congr fun y hy => ?_
  unfold transportSide
  rw [if_neg (not_le.mpr hy.1)]
  rfl

theorem contDiffOn_coeffSide (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω)
    (blendEarly : Bool) (j : Fin g.D.N) (ha : p.1 j ≠ 0) (b : Bool)
    (r col : Fin (Module.finrank ℝ I.V)) :
    ContDiffOn ℝ ∞ (fun y => coeffSide g p blendEarly j b y r col) (wide (p.1 j)) := by
  set S' := length (p.1 j)
  have hS : 4 < S' := ((hg.2.2.1.2 p hp).2.2 j).1 ha
  have hφ : ContDiff ℝ ∞ (fun y : PlaneCoord => leftCutoff g blendEarly (p.1 j) (y 1)) :=
    (contDiff_leftCutoff g blendEarly (p.1 j)).comp
      (ContinuousLinearMap.contDiff (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)))
  have hproj_r : ContDiff ℝ ∞ (fun v : I.R => v r) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (Module.finrank ℝ I.V) => ℝ) r).contDiff
  intro y hy
  by_cases h1 : y 1 < 2
  · have hopen : IsOpen {z : PlaneCoord | z 1 < 2} :=
      isOpen_lt (ContinuousLinearMap.continuous (EuclideanSpace.proj 1)) continuous_const
    have hcd : ContDiffOn ℝ ∞ (fun z => leftCutoff g blendEarly (p.1 j) (z 1) *
        ((Pi.single col (1 : ℝ) : I.R) r)) {z : PlaneCoord | z 1 < 2} :=
      (hφ.mul contDiff_const).contDiffOn
    have heq : Set.EqOn (fun z => coeffSide g p blendEarly j b z r col)
        (fun z => leftCutoff g blendEarly (p.1 j) (z 1) * ((Pi.single col (1 : ℝ) : I.R) r))
        {z : PlaneCoord | z 1 < 2} := by
      intro z hz
      simp only [coeffSide, transportSide_eq_id_of_lt_two hg hp j ha b hz, LinearMap.id_apply]
    exact ((hcd.congr heq).contDiffAt (hopen.mem_nhds h1)).contDiffWithinAt
  · by_cases h2 : y 1 < 5 * S'
    · have hyU : y ∈ {z : PlaneCoord | 0 < z 1 ∧ z 1 < 5 * S'} := ⟨by linarith, h2⟩
      have hopen : IsOpen {z : PlaneCoord | 0 < z 1 ∧ z 1 < 5 * S'} :=
        (isOpen_lt continuous_const (ContinuousLinearMap.continuous (EuclideanSpace.proj 1))).inter
          (isOpen_lt (ContinuousLinearMap.continuous (EuclideanSpace.proj 1)) continuous_const)
      have htr := hproj_r.comp_contDiffOn (contDiffOn_transportSide_pos hg hp j ha b col)
      have hcd : ContDiffOn ℝ ∞ (fun z => coeffSide g p blendEarly j b z r col)
          {z : PlaneCoord | 0 < z 1 ∧ z 1 < 5 * S'} :=
        hφ.contDiffOn.mul htr
      exact (hcd.contDiffAt (hopen.mem_nhds hyU)).contDiffWithinAt
    · have hgt : 4 * S' < y 1 := by linarith
      have hopen : IsOpen {z : PlaneCoord | 4 * S' < z 1} :=
        isOpen_lt continuous_const (ContinuousLinearMap.continuous (EuclideanSpace.proj 1))
      have heq : Set.EqOn (fun z => coeffSide g p blendEarly j b z r col) (fun _ => 0)
          {z : PlaneCoord | 4 * S' < z 1} := by
        intro z hz
        simp only [coeffSide, leftCutoff_eq_zero_of_ge g blendEarly hS hz.le, zero_mul]
      exact ((contDiffOn_const.congr heq).contDiffAt (hopen.mem_nhds hgt)).contDiffWithinAt

theorem contDiffOn_coeffSide_seam (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω)
    (blendEarly : Bool) (j : Fin g.D.N) (ha : p.1 j ≠ 0) (b : Bool)
    (r col : Fin (Module.finrank ℝ I.V)) :
    ContDiffOn ℝ ∞ (fun y => coeffSide g p blendEarly j b (seam (p.1 j) y) r col) (wide (p.1 j)) := by
  have hseam_sm : ContDiff ℝ ∞ (seam (p.1 j)) := by
    have h0 : ContDiff ℝ ∞ (fun y : PlaneCoord => twist (p.1 j) - y 0) :=
      contDiff_const.sub (ContinuousLinearMap.contDiff (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)))
    have h1 : ContDiff ℝ ∞ (fun y : PlaneCoord => 6 * length (p.1 j) - y 1) :=
      contDiff_const.sub (ContinuousLinearMap.contDiff (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)))
    have heq : seam (p.1 j) = fun y => (EuclideanSpace.equiv (Fin 2) ℝ).symm
        (fun i => if i = 0 then twist (p.1 j) - y 0 else 6 * length (p.1 j) - y 1) := by
      ext y i; fin_cases i <;> simp [seam, plane]
    rw [heq]
    have hpi : ContDiff ℝ ∞ (fun y : PlaneCoord => fun i : Fin 2 =>
        if i = 0 then twist (p.1 j) - y 0 else 6 * length (p.1 j) - y 1) :=
      contDiff_pi.mpr fun i => by fin_cases i <;> simpa using (by assumption)
    exact ((EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap.contDiff).comp hpi
  exact (contDiffOn_coeffSide hg hp blendEarly j ha b r col).comp hseam_sm.contDiffOn
    (fun y hy => seam_mem_wide ha hy)

/-! ### Exact algebraic identity for `g.neckField p (insertedField ...)` on `valid (p.1 j)` -/

theorem transportSide_apply_neckField (hg : g.Good) (S : FiberSpaces g)
    {p : g.D.P} (hp : p ∈ g.D.Ω) (ξ : S.X 0) (j : Fin g.D.N) (ha : p.1 j ≠ 0) (b : Bool)
    {y : PlaneCoord} (hy : valid (p.1 j) (y 1)) :
    transportSide g p j b y (g.neckField 0 (S.fld 0 ξ) j b y) =
      g.anchored p j b y
        (g.tube.pt (g.tube.exp (g.node j) (g.old j b (y 1, y 0)))
          (g.tube.exp (g.node j) (g.flat p j b (y 1, y 0)))
          (S.fld 0 ξ (g.c.endPt 0 j b y))) := by
  have hp0 : (0 : g.D.P) ∈ g.D.Ω := hg.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hS : 4 < length (p.1 j) := ((hg.2.2.1.2 p hp).2.2 j).1 ha
  have hup := ((hg.2.2.2.2.1.2.2 p hp).2.2.2 j).2 b y hy
  have hu0 := ((hg.2.2.2.2.1.2.2 0 hp0).2.2.2 j).2 b y ⟨hy.1, Or.inl rfl⟩
  have hflat0 : g.flat 0 j b (y 1, y 0) = g.old j b (y 1, y 0) :=
    flat_eq_old_left (p := 0) (Or.inl rfl)
  have hu0_eq : g.u 0 (g.c.endPt 0 j b y) = g.tube.exp (g.node j) (g.old j b (y 1, y 0)) := by
    simpa [hflat0] using hu0.1
  have hsrc0 : (⟨g.node j, g.old j b (y 1, y 0)⟩ : I.TX) ∈ g.tube.source := by
    simpa [hflat0] using hu0.2.1
  have htgt0 : (g.node j, g.u 0 (g.c.endPt 0 j b y)) ∈ g.tube.target := by
    have := (hg.2.2.2.1.2.2.2.2.2.2.1 ⟨g.node j, g.old j b (y 1, y 0)⟩ hsrc0).1
    simpa [hu0_eq] using this
  have htgt0_symm : (g.u 0 (g.c.endPt 0 j b y), g.node j) ∈ g.tube.target :=
    (hg.2.2.2.1.2.2.2.2.2.2.2 _ _ htgt0).1
  have hpt_cancel : ∀ v, g.tube.pt (g.node j) (g.u 0 (g.c.endPt 0 j b y))
      (g.tube.pt (g.u 0 (g.c.endPt 0 j b y)) (g.node j) v) = v :=
    fun v => ((hg.2.2.2.1.2.2.2.2.2.2.2 _ _ htgt0_symm).2.2.2 v).1
  have hpt_self : ∀ x v, g.tube.pt x x v = v := fun x v => (hg.2.2.2.1.2.2.2.2.2.1 x).2.2.2 v
  rw [← hup.1, ← hu0_eq]
  by_cases h0 : y 1 ≤ 0
  · have hy0 : y 1 = 0 := le_antisymm h0 hy.1
    have hflat : g.flat p j b (y 1, y 0) = g.old j b (y 1, y 0) :=
      flat_eq_old_left (Or.inr (by linarith))
    have hueq : g.u p (g.c.endPt p j b y) = g.u 0 (g.c.endPt 0 j b y) := by
      rw [hup.1, hu0_eq, hflat]
    unfold transportSide G.neckField G.anchored
    rw [if_pos h0, LinearMap.id_apply, hueq, hpt_self]
  · unfold transportSide G.neckField G.anchored
    rw [if_neg h0]
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply,
      hpt_cancel]

private theorem linearMap_apply_eq_sum_single {n : ℕ} (L : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ))
    (v : Fin n → ℝ) (r : Fin n) :
    L v r = ∑ col : Fin n, L (Pi.single col 1) r * v col := by
  have hv : v = ∑ col : Fin n, v col • (Pi.single col (1 : ℝ) : Fin n → ℝ) := by
    ext i; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hv]
  rw [map_sum]
  simp only [Finset.sum_apply, _root_.map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]

theorem neckField_insertedField_eq_matrix (hg : g.Good) (S : FiberSpaces g)
    {p : g.D.P} (hp : p ∈ g.D.Ω) (blendEarly : Bool) (ξ : S.X 0)
    (j : Fin g.D.N) (ha : p.1 j ≠ 0) {y : PlaneCoord} (hy : valid (p.1 j) (y 1))
    (r : Fin (Module.finrank ℝ I.V)) :
    g.neckField p (insertedField S p blendEarly ξ) j true y r =
      (∑ col, coeffSide g p blendEarly j true y r col * g.neckField 0 (S.fld 0 ξ) j true y col) +
      (∑ col, coeffSide g p blendEarly j false (seam (p.1 j) y) r col *
        g.neckField 0 (S.fld 0 ξ) j false (seam (p.1 j) y) col) +
      nodeCutoff g blendEarly (p.1 j) (y 1) * g.nodeFrame j (S.fld 0 ξ (g.c.pair 0 j 0)) r := by
  set a := p.1 j
  set S' := length a
  set θ := twist a
  have hap : p.1 j ≠ 0 := ha
  have hS : 4 < S' := ((hg.2.2.1.2 p hp).2.2 j).1 ha
  have hpt_self : ∀ x v, g.tube.pt x x v = v := fun x v => (hg.2.2.2.1.2.2.2.2.2.1 x).2.2.2 v
  have hexp0 : g.tube.exp (g.node j) 0 = g.node j := (hg.2.2.2.1.2.2.2.2.2.1 (g.node j)).2.1
  have hy_seam : valid a (seam a y 1) := seam_mem_valid ha hy
  have hend_seam : g.c.endPt p j true y = g.c.endPt p j false (seam a y) :=
    endPt_seam hg hp j ha true (valid_mem_wide hy)
  have hflat_seam : g.flat p j false (seam a y 1, seam a y 0) = g.flat p j true (y 1, y 0) :=
    flat_seam ha hS true (y 1, y 0)
  have hL : (∑ col, coeffSide g p blendEarly j true y r col * g.neckField 0 (S.fld 0 ξ) j true y col) =
      leftCutoff g blendEarly a (y 1) *
        (g.anchored p j true y
          (g.tube.pt (g.tube.exp (g.node j) (g.old j true (y 1, y 0)))
            (g.tube.exp (g.node j) (g.flat p j true (y 1, y 0)))
            (S.fld 0 ξ (g.c.endPt 0 j true y)))) r := by
    simp only [coeffSide, mul_assoc, ← Finset.mul_sum]
    rw [← linearMap_apply_eq_sum_single (transportSide g p j true y),
      transportSide_apply_neckField hg S hp ξ j ha true hy]
  have hR : (∑ col, coeffSide g p blendEarly j false (seam a y) r col *
        g.neckField 0 (S.fld 0 ξ) j false (seam a y) col) =
      leftCutoff g blendEarly a (6 * S' - y 1) *
        (g.anchored p j true y
          (g.tube.pt (g.tube.exp (g.node j) (g.old j false (seam a y 1, seam a y 0)))
            (g.tube.exp (g.node j) (g.flat p j true (y 1, y 0)))
            (S.fld 0 ξ (g.c.endPt 0 j false (seam a y))))) r := by
    simp only [coeffSide, mul_assoc, ← Finset.mul_sum]
    rw [← linearMap_apply_eq_sum_single (transportSide g p j false (seam a y)),
      transportSide_apply_neckField hg S hp ξ j ha false hy_seam, hflat_seam, seam_apply_one]
    unfold G.anchored
    rw [← hend_seam]
  have hup := ((hg.2.2.2.2.1.2.2 p hp).2.2.2 j).2 true y hy
  have hnode_anch : ∀ (_ : S' < y 1) (_ : y 1 ≤ 5 * S'),
      g.anchored p j true y (S.fld 0 ξ (g.c.pair 0 j 0)) =
        g.nodeFrame j (S.fld 0 ξ (g.c.pair 0 j 0)) := by
    intro hgt hle
    have hflat0 : g.flat p j true (y 1, y 0) = 0 := by
      unfold G.flat; simp only [hap, ↓reduceIte]
      exact pregluedBubbleMap_eq_center (q := (y 1, y 0)) hgt hle
    unfold G.anchored
    rw [hup.1, hflat0, hexp0, hpt_self]
  have ha_add : ∀ u v : I.V, g.anchored p j true y (u + v) =
      g.anchored p j true y u + g.anchored p j true y v := fun u v => by
    unfold G.anchored; simp [map_add]
  have ha_sub : ∀ u v : I.V, g.anchored p j true y (u - v) =
      g.anchored p j true y u - g.anchored p j true y v := fun u v => by
    unfold G.anchored; simp [map_sub]
  have ha_smul : ∀ (c : ℝ) (u : I.V), g.anchored p j true y (c • u) =
      c • g.anchored p j true y u := fun c u => by
    unfold G.anchored; simp [_root_.map_smul]
  rw [hL, hR]
  unfold G.neckField
  rw [insertedField_endPt hg S hp blendEarly ξ j true hy]
  unfold neckVal
  simp only [hap, ↓reduceIte]
  have hplane_seam : plane (6 * length (p.1 j) - y 1) (twist (p.1 j) - y 0) = seam a y := rfl
  have hseam_pair : (6 * length (p.1 j) - y 1, twist (p.1 j) - y 0) = (seam a y 1, seam a y 0) := rfl
  cases blendEarly
  · -- `blendEarly = false` (`glueBubble`)
    simp only [Bool.false_eq_true, ↓reduceIte, glueBubble, glueValues, leftCutoff, nodeCutoff,
      plane_eta, bubbleSeamPoint, bubbleSeam, Bool.not_true, hplane_seam, hseam_pair, hflat_seam,
      LinearEquiv.coe_toLinearMap, LinearEquiv.coe_coe, ContinuousLinearEquiv.coe_coe]
    by_cases h1 : y 1 ≤ 2 * S'
    · rw [if_pos h1]
      have hχ1 : g.blend.χ (4 * S' - y 1) = 1 := g.blend.one_of_one_le _ (by linarith)
      have hχ2 : g.blend.χ (4 * S' - (6 * S' - y 1)) = 0 := g.blend.zero_of_nonpos _ (by linarith)
      rw [hχ1, hχ2]; ring
    · by_cases h2 : 4 * S' ≤ y 1
      · rw [if_neg h1, if_pos h2]
        have hχ1 : g.blend.χ (4 * S' - y 1) = 0 := g.blend.zero_of_nonpos _ (by linarith)
        have hχ2 : g.blend.χ (4 * S' - (6 * S' - y 1)) = 1 := g.blend.one_of_one_le _ (by linarith)
        rw [hχ1, hχ2]; ring
      · rw [if_neg h1, if_neg h2, ha_add, ha_add, ha_smul, ha_smul, ha_sub, ha_sub,
          hnode_anch (by linarith) (by linarith)]
        simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        ring
  · -- `blendEarly = true` (`pregluedBubbleField`)
    simp only [↓reduceIte, pregluedBubbleField, leftCutoff, nodeCutoff,
      plane_eta, bubbleSeamPoint, bubbleSeam, Bool.not_true, hplane_seam, hseam_pair,
      LinearEquiv.coe_toLinearMap, LinearEquiv.coe_coe, ContinuousLinearEquiv.coe_coe]
    by_cases h1 : y 1 ≤ S' - 1
    · rw [if_pos h1]
      have hχL : g.blend.χ (y 1 - S') = 0 := g.blend.zero_of_nonpos _ (by linarith)
      have hχR : g.blend.χ (6 * S' - y 1 - S') = 1 := g.blend.one_of_one_le _ (by linarith)
      have hflat : g.flat p j true (y 1, y 0) = g.old j true (y 1, y 0) :=
        flat_eq_old_left (Or.inr h1)
      rw [hχL, hχR, hflat, hpt_self]; ring
    · by_cases h2 : y 1 ≤ S'
      · rw [if_neg h1, if_pos h2]
        have hχL : g.blend.χ (y 1 - S') = 0 := g.blend.zero_of_nonpos _ (by linarith)
        have hχR : g.blend.χ (6 * S' - y 1 - S') = 1 := g.blend.one_of_one_le _ (by linarith)
        rw [hχL, hχR]; ring
      · by_cases h3 : y 1 ≤ S' + 1
        · rw [if_neg h1, if_neg h2, if_pos h3]
          have hχR : g.blend.χ (6 * S' - y 1 - S') = 1 := g.blend.one_of_one_le _ (by linarith)
          rw [ha_add, ha_smul, ha_smul, hnode_anch (by linarith) (by linarith), hχR]
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
        · by_cases h4 : y 1 ≤ 5 * S' - 1
          · rw [if_neg h1, if_neg h2, if_neg h3, if_pos h4]
            have hχL : g.blend.χ (y 1 - S') = 1 := g.blend.one_of_one_le _ (by linarith)
            have hχR : g.blend.χ (6 * S' - y 1 - S') = 1 := g.blend.one_of_one_le _ (by linarith)
            rw [hnode_anch (by linarith) (by linarith), hχL, hχR]; ring
          · by_cases h5 : y 1 ≤ 5 * S'
            · rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_pos h5]
              have hχL : g.blend.χ (y 1 - S') = 1 := g.blend.one_of_one_le _ (by linarith)
              rw [ha_add, ha_smul, ha_smul, hnode_anch (by linarith) (by linarith), hχL]
              simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, seam_apply_one]
              rw [show 6 * length (p.1 j) - y 1 - length (p.1 j) = 5 * length (p.1 j) - y 1 by ring]
              ring
            · by_cases h6 : y 1 ≤ 5 * S' + 1
              · rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg h5, if_pos h6]
                have hχL : g.blend.χ (y 1 - S') = 1 := g.blend.one_of_one_le _ (by linarith)
                have hχR : g.blend.χ (6 * S' - y 1 - S') = 0 := g.blend.zero_of_nonpos _ (by linarith)
                rw [hχL, hχR]; ring
              · rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg h5, if_neg h6]
                have hχL : g.blend.χ (y 1 - S') = 1 := g.blend.one_of_one_le _ (by linarith)
                have hχR : g.blend.χ (6 * S' - y 1 - S') = 0 := g.blend.zero_of_nonpos _ (by linarith)
                have hflat : g.flat p j true (y 1, y 0) = g.old j false (seam a y 1, seam a y 0) := by
                  rw [← hflat_seam, flat_eq_old_left (Or.inr (by simp only [seam_apply_one]; linarith))]
                rw [hχL, hχR, hflat, hpt_self]; ring

/-! ### Congruence for `HasPieceNormSq` on a bubble neck -/

private theorem hasPieceNormSq_bubbleNeck_congr {ι : Type*} [Fintype ι]
    {S' : ℝ} {k : ℕ} {δ : ℝ} {c : ι → ℝ} {f₁ f₂ : PlaneCoord → ι → ℝ} {v : ℝ}
    (heq : ∀ y : PlaneCoord, 0 ≤ y 1 → y 1 ≤ 6 * S' → f₁ y = f₂ y)
    (h : HasPieceNormSq (PieceKind.bubbleNeck S').region 0 k δ c f₁ v) :
    HasPieceNormSq (PieceKind.bubbleNeck S').region 0 k δ c f₂ v := by
  rcases h with ⟨G, hG, hfin, hv⟩
  have hstrip : f₁ =ᵐ[volume.restrict (PieceKind.bubbleNeck S').region.strip] f₂ := by
    filter_upwards [ae_restrict_mem (PieceKind.bubbleNeck S').region.isOpen_strip.measurableSet] with y hy
    exact heq y hy.1.le hy.2.le
  have hG2 : HasCovJet (PieceKind.bubbleNeck S').region.strip 0 k f₂ G := fun w hw =>
    chartWeakCovWord_zero_congr_left hstrip (hG w hw)
  have hP_meas : MeasurableSet (PieceKind.bubbleNeck S').region.period := by
    have h1 : MeasurableSet {y : PlaneCoord | 0 ≤ y 0} :=
      measurableSet_le measurable_const (ContinuousLinearMap.measurable (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)))
    have h2 : MeasurableSet {y : PlaneCoord | y 0 < 1} :=
      measurableSet_lt (ContinuousLinearMap.measurable (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2))) measurable_const
    have h3 : MeasurableSet {y : PlaneCoord | 0 ≤ y 1} :=
      measurableSet_le measurable_const (ContinuousLinearMap.measurable (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)))
    have h4 : MeasurableSet {y : PlaneCoord | y 1 ≤ 6 * S'} :=
      measurableSet_le (ContinuousLinearMap.measurable (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2))) measurable_const
    exact h1.inter (h2.inter (h3.inter h4))
  have hjets : ∀ᵐ y ∂(volume.restrict (PieceKind.bubbleNeck S').region.period),
      (∑ l ∈ Finset.range (k + 1), (pieceJets c f₁ G y l) ^ 2) *
        Real.exp (2 * δ * (PieceKind.bubbleNeck S').region.distance y) =
      (∑ l ∈ Finset.range (k + 1), (pieceJets c f₂ G y l) ^ 2) *
        Real.exp (2 * δ * (PieceKind.bubbleNeck S').region.distance y) := by
    filter_upwards [ae_restrict_mem hP_meas] with y hy
    congr 1
    refine Finset.sum_congr rfl fun l _ => ?_
    cases l with
    | zero => simp [pieceJets, heq y hy.2.2.1 hy.2.2.2]
    | succ l => rfl
  refine ⟨G, hG2, hfin.congr hjets, ?_⟩
  rw [hv]
  congr 1
  unfold weightedIntegral
  exact integral_congr_ae hjets

/-! ### Main smoothed-node `CylSq` theorem -/

set_option maxHeartbeats 400000 in
theorem cylSq_insertedField_smoothed (hg : g.Good) {S : FiberSpaces g} (hS : S.Good)
    {p : g.D.P} (hp : p ∈ g.D.Ω) (blendEarly : Bool) (j : Fin g.D.N) (ha : p.1 j ≠ 0) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ ξ : S.X 0,
        ∃ b : ℝ, CylSq true g.D.k g.D.δ (p.1 j)
          (g.neckField p (insertedField S p blendEarly ξ) j)
          (g.nodeFrame j (insertedField S p blendEarly ξ (g.c.pair p j 0))) b ∧
          b ≤ C * ‖ξ‖ ^ 2 := by
  set a := p.1 j
  set S' := length a
  have hS_gt : 4 < S' := ((hg.2.2.1.2 p hp).2.2 j).1 ha
  have hS_pos : 0 < S' := by linarith
  have hk : 1 ≤ g.D.k := by linarith [hg.1.2.2.2.2.2.2.2.2.1]
  have hδ : 0 ≤ g.D.δ := hg.1.2.2.2.2.2.2.2.2.2.1.le
  have hSpaces0 : S.SpacesAt 0 := hS.2.self_of_nhds
  rcases hS.1 with ⟨C_sob, hC_sob_pos, hSob_ev⟩
  have hSob0 := hSob_ev.self_of_nhds
  -- Smooth matrix coefficients on `wide a`
  let A_L : PlaneCoord → Fin (Module.finrank ℝ I.V) → Fin (Module.finrank ℝ I.V) → ℝ :=
    coeffSide g p blendEarly j true
  let A_R : PlaneCoord → Fin (Module.finrank ℝ I.V) → Fin (Module.finrank ℝ I.V) → ℝ :=
    fun y => coeffSide g p blendEarly j false (seam a y)
  let ψ : ℝ → ℝ := nodeCutoff g blendEarly a
  have hAL : ∀ r col, ContDiffOn ℝ ∞ (fun y => A_L y r col) (wide a) :=
    fun r col => contDiffOn_coeffSide hg hp blendEarly j ha true r col
  have hAR : ∀ r col, ContDiffOn ℝ ∞ (fun y => A_R y r col) (wide a) :=
    fun r col => contDiffOn_coeffSide_seam hg hp blendEarly j ha false r col
  have hψ : ContDiff ℝ ∞ ψ := contDiff_nodeCutoff g blendEarly a
  obtain ⟨C_neck, hC_neck_nn, hNeck_bound⟩ :=
    hasPieceNormSq_bubbleNeck_bound hk hδ hS_pos hAL hAR hψ
  let d_I : ℝ := Fintype.card (Fin (Module.finrank ℝ I.V))
  let C_c : ℝ := d_I * (4 * C_sob + 1) ^ 2
  have hC_c_nn : 0 ≤ C_c := by positivity
  refine ⟨C_c + C_neck * (C_c + 1), by positivity, fun ξ => ?_⟩
  have hSrc0 : g.SourceSq 0 (S.fld 0 ξ) (S.coeff 0 ξ) (‖ξ‖ ^ 2) := hSpaces0.2.2.1 ξ
  rcases hSrc0 with ⟨_, a_core, b_neck, ha_core, hb_neck, hnorm0⟩
  have hCyl0 := hb_neck j
  have h0j : (0 : g.D.P).1 j = 0 := rfl
  rw [h0j] at hCyl0
  unfold CylSq at hCyl0
  simp only [↓reduceIte] at hCyl0
  rcases hCyl0 with ⟨s₁, s₂, ⟨hcont₁, _, _, hnorm₁⟩, ⟨hcont₂, hper₂, _, hnorm₂⟩, hbj_eq⟩
  have hs_sum_le : s₁ + s₂ ≤ ‖ξ‖ ^ 2 := by
    have ha_nn : 0 ≤ ∑ i, a_core i := Finset.sum_nonneg fun i _ => compactSq_nonneg (ha_core i)
    have hb_nn : ∀ j', 0 ≤ b_neck j' := fun j' => cylSq_zero_nonneg (hb_neck j')
    have hbj_le : b_neck j ≤ ∑ j', b_neck j' :=
      Finset.single_le_sum (fun j' _ => hb_nn j') (Finset.mem_univ j)
    have he_nn : 0 ≤ ‖S.coeff 0 ξ‖ ^ 2 := sq_nonneg _
    linarith
  let f : PlaneCoord → I.R := g.neckField p (insertedField S p blendEarly ξ) j true
  let f₁ : PlaneCoord → I.R := g.neckField 0 (S.fld 0 ξ) j true
  let f₂ : PlaneCoord → I.R := g.neckField 0 (S.fld 0 ξ) j false
  let c₀ : I.R := g.nodeFrame j (S.fld 0 ξ (g.c.pair 0 j 0))
  let f_mat : PlaneCoord → I.R := fun y r =>
    (∑ col, A_L y r col * f₁ y col) +
    (∑ col, A_R y r col * f₂ (seam a y) col) +
    ψ (y 1) * c₀ r
  have hf_eq : ∀ y : PlaneCoord, valid a (y 1) → f y = f_mat y := by
    intro y hy
    ext r
    exact neckField_insertedField_eq_matrix hg S hp blendEarly ξ j ha hy r
  -- Continuity of `f` on `{y | valid a (y 1)}`
  have hcont_f : ContinuousOn f {y | valid a (y 1)} := by
    have hsub_wide : {y : PlaneCoord | valid a (y 1)} ⊆ wide a := fun y hy => valid_mem_wide hy
    have hsub_0 : {y : PlaneCoord | valid a (y 1)} ⊆ {y : PlaneCoord | valid 0 (y 1)} :=
      fun y hy => ⟨hy.1, Or.inl rfl⟩
    have hseam_cont : Continuous (seam a) := by
      have heq : seam a = fun y => (EuclideanSpace.equiv (Fin 2) ℝ).symm
          (fun i => if i = 0 then twist a - y 0 else 6 * S' - y 1) := by
        ext y i; fin_cases i <;> simp [seam, plane, S']
      rw [heq]
      refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun i => ?_)
      fin_cases i
      · exact continuous_const.sub (ContinuousLinearMap.continuous (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)))
      · exact continuous_const.sub (ContinuousLinearMap.continuous (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)))
    have hcont_mat : ContinuousOn f_mat {y | valid a (y 1)} := by
      refine continuousOn_pi.mpr fun r => ?_
      have h1 : ContinuousOn (fun y => ∑ col, A_L y r col * f₁ y col) {y | valid a (y 1)} :=
        continuousOn_finset_sum _ fun col _ =>
          ((hAL r col).continuousOn.mono hsub_wide).mul
            ((continuous_apply col).comp_continuousOn (f := f₁) (hcont₁.mono hsub_0))
      have h2 : ContinuousOn (fun y => ∑ col, A_R y r col * f₂ (seam a y) col) {y | valid a (y 1)} :=
        continuousOn_finset_sum _ fun col _ =>
          ((hAR r col).continuousOn.mono hsub_wide).mul
            ((continuous_apply col).comp_continuousOn (f := fun y => f₂ (seam a y))
              (hcont₂.comp hseam_cont.continuousOn (fun y hy => ⟨(seam_mem_valid ha hy).1, Or.inl rfl⟩)))
      have h3 : ContinuousOn (fun y : PlaneCoord => ψ (y 1) * c₀ r) {y : PlaneCoord | valid a (y 1)} :=
        ((hψ.continuous.comp (ContinuousLinearMap.continuous (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)))).mul
          continuous_const).continuousOn
      exact (h1.add h2).add h3
    exact hcont_mat.congr fun y hy => hf_eq y hy
  -- Periodicity of `f` on `(PieceKind.bubbleNeck S').region`
  have hper_f : IsPeriodicIn (PieceKind.bubbleNeck S').region f := by
    filter_upwards [ae_restrict_mem (PieceKind.bubbleNeck S').region.isOpen_strip.measurableSet] with y hy
    have hy_val : valid a (y 1) := ⟨hy.1.le, Or.inr hy.2.le⟩
    have hend : g.c.endPt p j true (y + planeDir 0) = g.c.endPt p j true y := by
      simpa using endPt_add_int hg hp j true (valid_mem_wide hy_val) 1
    show g.neckField p (insertedField S p blendEarly ξ) j true (y + planeDir 0) =
      g.neckField p (insertedField S p blendEarly ξ) j true y
    unfold G.neckField G.anchored
    rw [hend]
  -- Constant mode `c = ∫ t in Ioc 0 1, f !₂[t, 3 * S']`
  let slice : ℝ → I.R := fun t => f !₂[t, 3 * S']
  have hslice_cont : Continuous slice := by
    have hline : Continuous (fun t : ℝ => (!₂[t, 3 * S'] : PlaneCoord)) := by
      have heq : (fun t : ℝ => (!₂[t, 3 * S'] : PlaneCoord)) =
          fun t => (EuclideanSpace.equiv (Fin 2) ℝ).symm (fun i => if i = 0 then t else 3 * S') := by
        ext t i; fin_cases i <;> simp
      rw [heq]
      exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp
        (continuous_pi fun i => by fin_cases i <;> [exact continuous_id; exact continuous_const])
    have hmaps : ∀ t : ℝ, (!₂[t, 3 * S'] : PlaneCoord) ∈ {y | valid a (y 1)} := fun t =>
      ⟨by simp; linarith, Or.inr (by simp; linarith)⟩
    exact hcont_f.comp_continuous hline hmaps
  have hslice_int : IntegrableOn slice (Set.Ioc 0 1) volume :=
    (hslice_cont.continuousOn.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  let c : I.R := ∫ t in Set.Ioc (0 : ℝ) 1, slice t
  have hIsConst : (PieceKind.bubbleNeck S').IsConstant f c := ⟨hS_pos, hslice_int, rfl⟩
  -- Pointwise bound on `slice t` at `s = 3 * S'` via `S.SobolevBound` at `p = 0`
  have hnorm_c : ‖c‖ ≤ (4 * C_sob + 1) * ‖ξ‖ := by
    rcases (hSob0 ξ).2.2 j with ⟨c', _, hc'_norm, hdecay⟩
    have hf_end_bound : ∀ (b : Bool) (y : PlaneCoord), valid 0 (y 1) →
        ‖g.neckField 0 (S.fld 0 ξ) j b y‖ ≤ 2 * C_sob * ‖ξ‖ := by
      intro b y hy0
      have h0 := hdecay b y hy0 0 (by linarith [hg.1.2.2.2.2.2.2.2.2.1])
      simp only [h0j, ↓reduceIte] at h0
      have hnorm0 : ‖iteratedFDeriv ℝ 0 (fun z => g.neckField 0 (S.fld 0 ξ) j b z - c') y‖ =
          ‖g.neckField 0 (S.fld 0 ξ) j b y - c'‖ := by
        rw [norm_iteratedFDeriv_zero]
      rw [hnorm0] at h0
      have hexp_le : Real.exp (-g.D.δ * PieceKind.bubbleEnd.region.distance y) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        have hdist : 0 ≤ PieceKind.bubbleEnd.region.distance y := by
          simp [PieceKind.region, CylinderRegion.distance, hy0.1]
        nlinarith
      have h1 : C_sob * Real.exp (-g.D.δ * PieceKind.bubbleEnd.region.distance y) ≤ C_sob := by
        nlinarith [hC_sob_pos]
      have hsub : ‖g.neckField 0 (S.fld 0 ξ) j b y - c'‖ ≤ C_sob * ‖ξ‖ :=
        le_trans h0 (mul_le_mul_of_nonneg_right h1 (norm_nonneg ξ))
      calc ‖g.neckField 0 (S.fld 0 ξ) j b y‖
          = ‖(g.neckField 0 (S.fld 0 ξ) j b y - c') + c'‖ := by rw [sub_add_cancel]
        _ ≤ ‖g.neckField 0 (S.fld 0 ξ) j b y - c'‖ + ‖c'‖ := norm_add_le _ _
        _ ≤ 2 * C_sob * ‖ξ‖ := by linarith
    have hc0_norm : ‖c₀‖ ≤ ‖ξ‖ := by
      have hc0_sq : frameNormSq c₀ ≤ s₁ := (hasPieceNormSq_const_le hnorm₁).1
      have h1 : frameNormSq c₀ ≤ ‖ξ‖ ^ 2 := by
        have hs2_nn := (hasPieceNormSq_const_le hnorm₂).2
        linarith
      rw [pi_norm_le_iff_of_nonneg (norm_nonneg ξ)]
      intro r
      have hr : (c₀ r) ^ 2 ≤ frameNormSq c₀ :=
        Finset.single_le_sum (fun i _ => sq_nonneg (c₀ i)) (Finset.mem_univ r)
      have hsq : |c₀ r| ^ 2 ≤ ‖ξ‖ ^ 2 := by rw [sq_abs]; linarith
      rw [Real.norm_eq_abs]
      nlinarith [abs_nonneg (c₀ r), norm_nonneg ξ]
    have hslice_bound : ∀ t : ℝ, ‖slice t‖ ≤ (4 * C_sob + 1) * ‖ξ‖ := by
      intro t
      set y : PlaneCoord := !₂[t, 3 * S']
      have hy_val : valid a (y 1) := ⟨by simp [y]; linarith, Or.inr (by simp [y]; linarith)⟩
      have hmat := hf_eq y hy_val
      have hup_node : g.u p (g.c.endPt p j true y) = g.node j := by
        have hup := ((hg.2.2.2.2.1.2.2 p hp).2.2.2 j).2 true y hy_val
        have hflat0 : g.flat p j true (y 1, y 0) = 0 := by
          unfold G.flat; simp only [show p.1 j ≠ 0 from ha, ↓reduceIte]
          exact pregluedBubbleMap_eq_center (q := (y 1, y 0)) (by simp [y]; linarith) (by simp [y]; linarith)
        rw [hup.1, hflat0, (hg.2.2.2.1.2.2.2.2.2.1 (g.node j)).2.1]
      have htr_id : ∀ (b : Bool) (z : PlaneCoord), 0 < z 1 →
          g.u p (g.c.endPt p j b z) = g.node j →
          transportSide g p j b z = LinearMap.id := by
        intro b z hz_pos huz
        have hp0 : (0 : g.D.P) ∈ g.D.Ω := hg.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        have hu0 := ((hg.2.2.2.2.1.2.2 0 hp0).2.2.2 j).2 b z ⟨hz_pos.le, Or.inl rfl⟩
        have hflat0 : g.flat 0 j b (z 1, z 0) = g.old j b (z 1, z 0) :=
          flat_eq_old_left (p := 0) (Or.inl rfl)
        have hsrc0 : (⟨g.node j, g.old j b (z 1, z 0)⟩ : I.TX) ∈ g.tube.source := by
          simpa [hflat0] using hu0.2.1
        have htgt0 : (g.node j, g.u 0 (g.c.endPt 0 j b z)) ∈ g.tube.target := by
          have := (hg.2.2.2.1.2.2.2.2.2.2.1 ⟨g.node j, g.old j b (z 1, z 0)⟩ hsrc0).1
          simpa [hu0.1, hflat0] using this
        have hpt_self : ∀ x v, g.tube.pt x x v = v := fun x v => (hg.2.2.2.1.2.2.2.2.2.1 x).2.2.2 v
        have hpt_inv : ∀ v, g.tube.pt (g.u 0 (g.c.endPt 0 j b z)) (g.node j)
            (g.tube.pt (g.node j) (g.u 0 (g.c.endPt 0 j b z)) v) = v :=
          fun v => ((hg.2.2.2.1.2.2.2.2.2.2.2 _ _ htgt0).2.2.2 v).1
        unfold transportSide
        rw [if_neg (not_le.mpr hz_pos), huz]
        ext v r
        simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearMap.id_apply,
          hpt_self, hpt_inv, LinearEquiv.apply_symm_apply]
      have hy1_eq : y 1 = 3 * S' := by simp [y]
      have hseam1_eq : seam a y 1 = 3 * S' := by simp [seam, plane, y]; ring
      have htrL : transportSide g p j true y = LinearMap.id :=
        htr_id true y (by rw [hy1_eq]; linarith) hup_node
      have htrR : transportSide g p j false (seam a y) = LinearMap.id := by
        refine htr_id false (seam a y) (by rw [hseam1_eq]; linarith) ?_
        have hseam_pt := endPt_seam hg hp j ha true (valid_mem_wide hy_val)
        simp only [Bool.not_true] at hseam_pt
        rw [← hseam_pt]
        exact hup_node
      have hsumL : ∀ r, (∑ col, A_L y r col * f₁ y col) = leftCutoff g blendEarly a (3 * S') * f₁ y r := by
        intro r
        simp only [A_L, coeffSide, hy1_eq, mul_assoc, ← Finset.mul_sum]
        rw [← linearMap_apply_eq_sum_single (transportSide g p j true y), htrL, LinearMap.id_apply]
      have hsumR : ∀ r, (∑ col, A_R y r col * f₂ (seam a y) col) =
          leftCutoff g blendEarly a (3 * S') * f₂ (seam a y) r := by
        intro r
        simp only [A_R, coeffSide, hseam1_eq, mul_assoc, ← Finset.mul_sum]
        rw [← linearMap_apply_eq_sum_single (transportSide g p j false (seam a y)), htrR, LinearMap.id_apply]
      cases blendEarly
      · have hslice_eq : slice t = f₁ y + f₂ (seam a y) - c₀ := by
          ext r
          change f y r = _
          rw [hmat]
          simp only [f_mat, hsumL, hsumR, ψ, hy1_eq, Pi.sub_apply, Pi.add_apply]
          have hφ : leftCutoff g false a (3 * S') = 1 := by
            unfold leftCutoff; simp only [Bool.false_eq_true, ↓reduceIte]
            exact g.blend.one_of_one_le _ (by linarith)
          have hψ_val : nodeCutoff g false a (3 * S') = -1 := by
            unfold nodeCutoff
            rw [show 6 * S' - 3 * S' = 3 * S' by ring, hφ]; ring
          rw [hφ, hψ_val]; ring
        rw [hslice_eq]
        have hf1_b := hf_end_bound true y ⟨by rw [hy1_eq]; linarith, Or.inl rfl⟩
        have hf2_b := hf_end_bound false (seam a y) ⟨by rw [hseam1_eq]; linarith, Or.inl rfl⟩
        calc ‖f₁ y + f₂ (seam a y) - c₀‖
            ≤ ‖f₁ y + f₂ (seam a y)‖ + ‖c₀‖ := norm_sub_le _ _
          _ ≤ (‖f₁ y‖ + ‖f₂ (seam a y)‖) + ‖c₀‖ := add_le_add_right (norm_add_le _ _) _
          _ ≤ (4 * C_sob + 1) * ‖ξ‖ := by linarith
      · have hslice_eq : slice t = c₀ := by
          ext r
          change f y r = _
          rw [hmat]
          simp only [f_mat, hsumL, hsumR, ψ, hy1_eq]
          have hφ : leftCutoff g true a (3 * S') = 0 := by
            unfold leftCutoff; simp only [↓reduceIte]
            rw [g.blend.one_of_one_le _ (by linarith), sub_self]
          have hψ_val : nodeCutoff g true a (3 * S') = 1 := by
            unfold nodeCutoff
            rw [show 6 * S' - 3 * S' = 3 * S' by ring, hφ]; ring
          rw [hφ, hψ_val]; ring
        rw [hslice_eq]
        nlinarith [norm_nonneg ξ]
    calc ‖c‖ = ‖∫ t in Set.Ioc (0 : ℝ) 1, slice t‖ := rfl
      _ ≤ ∫ t in Set.Ioc (0 : ℝ) 1, ‖slice t‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ _ in Set.Ioc (0 : ℝ) 1, (4 * C_sob + 1) * ‖ξ‖ := by
        refine setIntegral_mono_on hslice_int.norm
          (integrableOn_const.mpr (Or.inr measure_Ioc_lt_top)) measurableSet_Ioc fun t _ => ?_
        exact hslice_bound t
      _ = (4 * C_sob + 1) * ‖ξ‖ := by
        rw [setIntegral_const, smul_eq_mul, Real.volume_Ioc]
        norm_num
  have hframe_c : frameNormSq c ≤ C_c * ‖ξ‖ ^ 2 := by
    have hcomp : ∀ r, (c r) ^ 2 ≤ ((4 * C_sob + 1) * ‖ξ‖) ^ 2 := fun r => by
      have hr : |c r| ≤ ‖c‖ := by
        rw [← Real.norm_eq_abs]
        exact norm_le_pi_norm c r
      nlinarith [sq_abs (c r), abs_nonneg (c r), norm_nonneg c, norm_nonneg ξ]
    calc frameNormSq c = ∑ r, (c r) ^ 2 := rfl
      _ ≤ ∑ _ : Fin (Module.finrank ℝ I.V), ((4 * C_sob + 1) * ‖ξ‖) ^ 2 :=
        Finset.sum_le_sum fun r _ => hcomp r
      _ = d_I * ((4 * C_sob + 1) * ‖ξ‖) ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ = C_c * ‖ξ‖ ^ 2 := by simp only [C_c]; ring
  -- Apply `hasPieceNormSq_bubbleNeck_bound`
  obtain ⟨v, hv_mat, hv_le⟩ := hNeck_bound (c₀ := c₀) (c := c) hper₂ hnorm₁ hnorm₂
  have hv_f : HasPieceNormSq (PieceKind.bubbleNeck S').region 0 g.D.k g.D.δ c f v :=
    hasPieceNormSq_bubbleNeck_congr (fun y h1 h2 => (hf_eq y ⟨h1, Or.inr h2⟩).symm) hv_mat
  refine ⟨v, ?_, ?_⟩
  · unfold CylSq
    rw [if_neg ha]
    exact ⟨c, hcont_f, hper_f, hIsConst, hv_f⟩
  · calc v ≤ frameNormSq c + C_neck * (frameNormSq c + s₁ + s₂) := hv_le
      _ ≤ C_c * ‖ξ‖ ^ 2 + C_neck * (C_c * ‖ξ‖ ^ 2 + ‖ξ‖ ^ 2) := by nlinarith
      _ = (C_c + C_neck * (C_c + 1)) * ‖ξ‖ ^ 2 := by ring

end SmoothCoeff

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Insert

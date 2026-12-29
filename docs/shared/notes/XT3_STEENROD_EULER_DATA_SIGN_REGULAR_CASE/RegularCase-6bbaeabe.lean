import ImplicitAtlas.Impl.Full.HA.ShuffleLeibniz.Basic
import ImplicitAtlas.Impl.Full.HA.LocalCross.Basic
import ImplicitAtlas.Impl.Full.SA.SectionEuler.Coefficients
import ImplicitAtlas.Impl.Full.HA.PointHomology.Main

import ImplicitAtlas.Impl.Full.HA.PointHomotopy.Basic
import ImplicitAtlas.Impl.Full.VA.PartialOrientationStalk.Coh.Alg
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.VirtualClass.Support
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SmoothEuler.ThomClass.Local.Vanish.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SmoothEuler.ThomClass.Local.Class.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SmoothEuler.ThomClass.Sheaf.Limit.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Data.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.UniversalFunctional.VectorClass
import ImplicitAtlas.Impl.Full.FA.RegularMatrixCoefficient.Augmented.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Functional.ShrinkCore.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Data.Local
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.CanonicalOrientation.Chart.Product
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SmoothEuler.Euler.Basic
import ImplicitAtlas.Specs.Full.SA.SectionEulerSignReduction
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Data.Cup
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.CechPurity.NormalizedStalkVanishing.Proof
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.SheafImages.SheafEquivalence
import ImplicitAtlas.Impl.Full.VA.PartialOrientation.Rel.Basic

import ImplicitAtlas.Impl.Full.EQ.OrbitComparison.Naturality
import ImplicitAtlas.Impl.Full.XP.Completion.AbsoluteRelative.Basic
import ImplicitAtlas.Impl.Full.GA.StabilizerOrientation.Free
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.CechPurity.AlphaComparison.Proof

open CategoryTheory TopologicalSpace Opposite Bundle
open scoped Manifold ContDiff Topology TensorProduct
open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.SA

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Sign.RegularCase

set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 500000

private theorem compact_normal (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X] :
    NormalSpace X := inferInstance

private theorem compact_local (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X] :
    LocallyCompactSpace X := inferInstance

private theorem compact_finite {α : Type} (s : Finset α) : Finite ↥s := inferInstance

private theorem compact_index {α : Type} (s : Finset α) (p : ℕ) :
    Finite (Fin (p+1) → ↥s) := inferInstance

/-- A relative class with empty support vanishes by a refinement to the marked family. -/
theorem rel_zero {X R : Type} [TopologicalSpace X] [CommRing R]
    {F : HA.OpenModule R X} {A : Opens X} (hall : ∀ x : X, x ∈ A)
    {p : ℕ} (a : RelCechH F A p) : a = 0 := by
  obtain ⟨V, c, hc, rfl⟩ := Data.exists_relClass a
  let W : PairCover X A := {
    cover := ⟨↥V.sub, fun i => V.cover.set i.val, fun x => by
      obtain ⟨i, hi, hx⟩ := V.sub_covers x (hall x)
      exact ⟨⟨i, hi⟩, hx⟩⟩
    sub := Set.univ
    sub_le := fun i _ => V.sub_le _ i.property
    sub_covers := fun x hx => by
      obtain ⟨i, hi, h⟩ := V.sub_covers x hx
      exact ⟨⟨i, hi⟩, trivial, h⟩ }
  let m : PairCoverMap (ContinuousMap.id X) V W :=
    ⟨Subtype.val, fun _ _ h => h, fun i _ => i.property⟩
  have hz : m.pull (idCoeff F) p c = 0 :=
    funext fun t => (m.pull_cocycles (idCoeff F) p c hc).2 t (fun _ => trivial)
  rw [← Data.relClass_pull m c hc]
  refine congrArg Submodule.Quotient.mk (Subtype.ext ?_)
  exact (congrArg (relIn F A p W) hz).trans (map_zero _)

/-- Empty spaces have no orientation cohomology, including in negative degree. -/
theorem empty_orientation {X R : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [CommRing R] [IsEmpty X] (O : GA.OrientationSystem X R) (D : Set X) (q : ℤ) :
    Subsingleton (HA.compactCechH (VA.orientationComplex O D) q) := by
  have hs := ImplicitAtlas.Impl.Full.VA.PartialOrientation.Rel.vanishing_sheaf O D
  exact ImplicitAtlas.Full.XP.cech_norm_vanish R X (VA.orientationSections O D)
    (ImplicitAtlas.Full.XP.SheafImages.compact_shKOne _ hs)
    (ImplicitAtlas.Full.XP.SheafImages.compact_shKThree (VA.vanishingOpen O D))
    (fun x => isEmptyElim x) q

variable {B : Type} [TopologicalSpace B] {n r : ℕ}
    [ChartedSpace (VFC.Rn n) B] [IsManifold 𝓘(ℝ, VFC.Rn n) ∞ B]
    {E : B → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [TopologicalSpace (TotalSpace (VFC.Rn r) E)] [∀ x, TopologicalSpace (E x)]
    [FiberBundle (VFC.Rn r) E] [VectorBundle ℝ (VFC.Rn r) E]
    [ContMDiffVectorBundle ∞ (VFC.Rn r) E 𝓘(ℝ, VFC.Rn n)]
    {ι : Type} (s : VFC.Sec n r E)

/-- Regularity of the section implies regularity of the entire zero-obstruction chart. -/
theorem regular_zero_chart {k : ι → ℕ} (D : Thickening n r E k) (hs : VFC.regular s) :
    thickRegular s D ∅ = Set.univ := by
  refine Set.eq_univ_of_forall fun p => ?_
  have hp : p.val.2 = 0 := Subsingleton.elim _ _
  have hx : p.val.1 ∈ VFC.zeros s := by
    apply (thick_empty s D p.val.1).mp
    rw [← hp]
    exact p.property
  let f := fun u : VFC.Rn n =>
    let y := (chartAt (VFC.Rn n) p.val.1).symm u
    (trivializationAt (VFC.Rn r) E p.val.1 (TotalSpace.mk' (VFC.Rn r) y (s y))).2
  let x := chartAt (VFC.Rn n) p.val.1 p.val.1
  let L := ContinuousLinearMap.fst ℝ (VFC.Rn n) (Obs k ∅)
  have he (y : B) (e : Obs k ∅) : thickEq s D ∅ y e = s y := by
    rw [Subsingleton.elim e 0, thickEq_zero]
  rw [mem_thickRegular]
  unfold thickVertical
  simp only [he]
  change Function.Surjective (fderiv ℝ (f ∘ L) (x, p.val.2))
  intro w
  obtain ⟨u, hu⟩ := hs _ hx w
  change fderiv ℝ f x u = w at hu
  by_cases hd : DifferentiableAt ℝ f x
  · have h := hd.hasFDerivAt.comp (x, p.val.2) L.hasFDerivAt
    exact ⟨(u, 0), by rw [h.fderiv]; exact hu⟩
  · rw [fderiv_zero_of_not_differentiableAt hd] at hu
    exact ⟨0, (map_zero _).trans hu⟩

variable [T2Space B] [DecidableEq ι] [CompactSpace ↥(VFC.zeros s)] (A : SectionDataAtlas s ι)

/-- Pardon, (5.3.2) and Lemma 5.2.6. The empty finite subatlas is covering. -/
theorem empty_covers (hs : VFC.regular s) :
    GA.CoversBy A.toGA (↑(∅ : Finset ι) : Set ι) := by
  have hr : A.toGA.charts.reg ∅ = Set.univ :=
    regular_zero_chart s (toThickening A.datum) hs
  intro x
  refine ⟨∅, by simp, A.toGA.base x, ?_, (A.toGA.compatible.1 ∅ _ _).2 rfl⟩
  rw [hr]
  trivial

theorem zero_functional (R : Type) [CommRing R] (hz : VFC.zeros s = ∅)
    (O : GA.OrientationSystem ↥(VFC.zeros s) R)
    (v : HA.compactCechH (VA.orientationComplex O A.toGA.boundary) ((n : ℤ) - r) →ₗ[R] R) :
    v = 0 := by
  letI : IsEmpty ↥(VFC.zeros s) := ⟨fun x => (show x.val ∈ (∅ : Set B) from hz ▸ x.property).elim⟩
  letI := empty_orientation O A.toGA.boundary ((n : ℤ) - r)
  exact LinearMap.ext fun a => (congrArg v (Subsingleton.elim a 0)).trans (map_zero _)

/-- The whole Euler comparison in the empty case holds for every sign. -/
theorem empty_case (R : Type) [CommRing R] (hz : VFC.zeros s = ∅) (σ : ℤˣ) :
    VirtualEulerStatement R s A σ := by
  intro l O θ e hθ hframe he h v hv
  have hv0 := zero_functional s A R hz O v
  refine ⟨fun _ => hv0, ?_⟩
  intro p hp U hU τ hτ μ hμ ψ hψ Φ hΦ α c hc a a' ha hres
  have hc0 : c = 0 := by
    apply rel_zero
    rintro z ⟨x, _⟩
    exact (show x.val ∈ (∅ : Set B) from hz ▸ x.property).elim
  rw [hv0, hc0, map_zero, map_zero, smul_zero]
  rfl

open ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SmoothEuler.Euler
  (relPull_relPull)

section Chart

variable {R : Type} [CommRing R] {Z : Type} [TopologicalSpace Z]
    (e : Trivialization (VFC.Rn r) (TotalSpace.proj : TotalSpace (VFC.Rn r) E → B))
    [MemTrivializationAtlas e]

omit [T2Space B] [ChartedSpace (VFC.Rn n) B] [IsManifold 𝓘(ℝ, VFC.Rn n) ∞ B]
    [ContMDiffVectorBundle ∞ (VFC.Rn r) E 𝓘(ℝ, VFC.Rn n)] in
theorem trivial_pull_congr {D : Opens Z}
    (g g' : C(Z, TotalSpace (VFC.Rn r) E)) (h : g = g')
    (hg : ∀ z ∈ D, g z ∈ zeroComplement r)
    (hg' : ∀ z ∈ D, g' z ∈ zeroComplement r)
    (hb : ∀ z, (bundleProj r) (g z) ∈ e.baseSet)
    (hb' : ∀ z, (bundleProj r) (g' z) ∈ e.baseSet) (τ : ThomGroup R r E) :
    relPull g hg (trivializationCoeff R r e (bundleProj r) g hb) r τ =
      relPull g' hg' (trivializationCoeff R r e (bundleProj r) g' hb') r τ := by
  subst g'
  rfl

omit [IsManifold 𝓘(ℝ, VFC.Rn n) ∞ B] [ContMDiffVectorBundle ∞ (VFC.Rn r) E 𝓘(ℝ, VFC.Rn n)] in
/-- Local normalization of the Euler factor. Along any map into a trivializing
neighbourhood the Euler class is the pullback of the standard half-space class
by the fibre coordinates of the section, with the actual relative supports. -/
theorem eulerOn_trivial {U : Opens B} (hU : ∀ x : ↥(VFC.zeros s), x.val ∈ U)
    {D : Opens Z} (f : C(Z, U))
    (hf : ∀ z ∈ D, f z ∈ compactCompl (zerosCompact s U hU))
    (hb : ∀ z, (f z).val ∈ e.baseSet)
    (χ : C(Z, VFC.Rn r))
    (hχ : ∀ z, χ z = (e ((asBundleSection s).toMap r (f z).val)).2)
    (hp : ∀ z ∈ D, χ z ∈ punctured r)
    {τ : ThomGroup R r E} (hτ : IsThomClass R r τ) :
    relPull f (A := D) (A' := compactCompl (zerosCompact s U hU)) hf
        (trivializationCoeff R r e (openIncl U) f hb) r (eulerOn R s τ U hU) =
      relPull χ (A := D) (A' := punctured r) hp
        (locallyConstantPull (modelOrientation R r) χ) r (tautologicalClass R r) := by
  let V : Opens B := ⟨e.baseSet, e.open_baseSet⟩
  have hV : (V : Set B) ⊆ e.baseSet := Set.Subset.rfl
  let graph : C(Z, ↥V × VFC.Rn r) :=
    ⟨fun z => (⟨(f z).val, hb z⟩, χ z),
      (((openIncl U).comp f).continuous.subtype_mk _).prod_mk χ.continuous⟩
  have hgr : ∀ z ∈ D, graph z ∈ chartPunctured r V := hp
  let t := (asBundleSection s).toMap r
  let g := t.comp ((openIncl U).comp f)
  have hnon : ∀ z ∈ D, (openIncl U).comp f z ∈ (asBundleSection s).nonzeroOpen r :=
    fun z hz hz0 => hf z hz ⟨⟨(f z).val, hz0⟩, Subtype.ext rfl⟩
  have hg : ∀ z ∈ D, g z ∈ zeroComplement r := hnon
  have hg' : ∀ z ∈ D, (trivialChart r e V hV).comp graph z ∈ zeroComplement r :=
    fun z hz => trivialChart_maps r e V hV (graph z) (hgr z hz)
  have heq : g = (trivialChart r e V hV).comp graph := by
    ext1 z
    refine congrArg (TotalSpace.mk (f z).val) ?_
    change s (f z).val = e.symm (f z).val (χ z)
    rw [hχ]
    exact (e.symm_apply_apply_mk (hb z) (s (f z).val)).symm
  let pr : C(↥V × VFC.Rn r, VFC.Rn r) := ⟨Prod.snd, continuous_snd⟩
  have hpr : ∀ y ∈ chartPunctured r V, pr y ∈ punctured r := fun _ h => h
  have ht : ∀ x ∈ (asBundleSection s).nonzeroOpen r, t x ∈ zeroComplement r := fun _ h => h
  have hi : ∀ x ∈ compactCompl (zerosCompact s U hU),
      openIncl U x ∈ (asBundleSection s).nonzeroOpen r :=
    fun z hz hz0 => hz ⟨⟨z.val, hz0⟩, Subtype.ext rfl⟩
  have hr := congrArg
    (relPull graph (A := D) (A' := chartPunctured r V) hgr
      (locallyConstantPull (modelOrientation R r) graph) r) (hτ e V hV)
  rw [relPull_relPull (trivialChart r e V hV) _ _ graph hgr _ hg'
    (trivializationCoeff R r e (bundleProj r) ((trivialChart r e V hV).comp graph) hb)
    (fun _ _ => rfl)] at hr
  rw [relPull_relPull pr hpr _ graph hgr _ hp
    (locallyConstantPull (modelOrientation R r) (pr.comp graph)) (fun _ _ => rfl)] at hr
  have h₁ := relPull_relPull (openIncl U) hi
    (orientationPull R r (E := E) (ContinuousMap.id B) (openIncl U)) f hf
    (trivializationCoeff R r e (openIncl U) f hb) hnon
    (trivializationCoeff R r e (ContinuousMap.id B) ((openIncl U).comp f) hb)
    (fun _ _ => rfl) (eulerSupported R r τ (asBundleSection s))
  have h₂ := relPull_relPull t ht (orientationPull R r (E := E) (bundleProj r) t)
    ((openIncl U).comp f) hnon
    (trivializationCoeff R r e (ContinuousMap.id B) ((openIncl U).comp f) hb) hg
    (trivializationCoeff R r e (bundleProj r) g hb) (fun _ _ => rfl) τ
  exact h₁.trans (h₂.trans ((trivial_pull_congr e g _ heq hg hg' hb hb τ).trans hr))

end Chart

open ImplicitAtlas.Full.VA

section Point

variable (R : Type) [CommRing R] {κ : Type} [DecidableEq κ] [Fintype κ]
    (L : GA.Labels.{0,0} κ) (U : Opens B)

/-- The span of pairs of normalized local generators. The first coordinate is in
the obstruction line, the second in top compactly supported Čech cohomology.
No fundamental functional enters the definition. -/
def pointSpan (σ : ℤˣ) :=
  Submodule.span R {a : ((vectorMinus R L Finset.univ).homology 0) ×
      CompactH (baseOrientation R n (openIncl U)) n |
    ∃ x, IsVectorFundamental R L Finset.univ x ∧ a.1 = (σ : ℤ) • vectorTop R L x ∧
      ∃ (u : U), ∃ k, IsPointClass R n U u k ∧
        a.2 = toCompactH _ n ⟨{u}, isCompact_singleton⟩ k}

theorem trace_pointSpan (σ : ℤˣ)
    (tr : (vectorMinus R L Finset.univ).homology 0 →ₗ[R] R) (ht : IsObstructionTrace R L tr)
    (μ : CompactH (baseOrientation R n (openIncl U)) n →ₗ[R] R)
    (hμ : IsBaseFundamentalClass R n U μ)
    {a : ((vectorMinus R L Finset.univ).homology 0) × CompactH (baseOrientation R n (openIncl U)) n}
    (ha : a ∈ pointSpan (n := n) R L U σ) :
    tr a.1 = (σ : ℤ) • μ a.2 := by
  induction ha using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨x, hx, h₁, u, k, hk, h₂⟩ := ha
    rw [h₁, h₂, map_zsmul, ht x hx, hμ u k hk]
  | zero => rw [Prod.fst_zero, Prod.snd_zero, map_zero, map_zero, smul_zero]
  | add a b _ _ ha hb =>
    rw [Prod.fst_add, Prod.snd_add, map_add, map_add, ha, hb, smul_add]
  | smul r a _ ha =>
    rw [Prod.smul_fst, Prod.smul_snd, map_smul, map_smul, ha, smul_comm]

end Point

/-- A sufficient geometric subgoal for the nonempty case: a simultaneous point
decomposition, before applying either of the two traces. Only the empty subatlas
occurs. Neither the virtual functional nor a choice of base functional is an input. -/
def PointDecomposition (R : Type) [CommRing R] (σ : ℤˣ) : Prop :=
  ∀ (l : HA.RelativeShuffleLeibniz R) (O : GA.OrientationSystem ↥(VFC.zeros s) R)
    (θ : FibreComparison R s O) (e : GA.OrientationIdentification A.toGA R O),
    IsStalkComparison R s O θ → IsCanonicalSectionFrame R s A l O θ e →
    GA.CompatibleIdentification A.toGA R O e →
  ∀ (h : GA.UnitsAt A.toGA.lab R) (hv : GA.RestrictionValid A.toGA (↑(∅ : Finset ι) : Set ι)),
    let T := A.toGA.restrict (↑(∅ : Finset ι) : Set ι) hv
    let hT := unitsAt_restrict A.toGA (↑(∅ : Finset ι) : Set ι) hv R h
    let C := virtualRel T R hT
    let F := orientationComplex O A.toGA.boundary
    ∀ (u : GA.NormalProductLaws T R) (j : HA.KArrow (HA.degreeZero C) F)
      (q : (C.obj (fullSupport ↥(VFC.zeros s))).homology ((n : ℤ) - r) ≃ₗ[R]
        HA.compactCechH F ((n : ℤ) - r)),
      IsRelativeOrientationIdentification T R hT O u
        (restrictFrames A.toGA (↑(∅ : Finset ι) : Set ι) hv R O e) j →
      comparisonSquare C F j ((n : ℤ) - r) q →
    ∀ (p : ℕ) (hp : p + r = n) (U : Opens B) (hU : ∀ x : ↥(VFC.zeros s), x.val ∈ U)
      (τ : ThomGroup R r E), IsThomClass R r τ →
    ∀ ψ, IsComparisonHom R s O θ U hU ψ →
    ∀ Φ, HA.CompactCech.IsOpenCompactComparison O.openModule p Φ →
    ∀ (α : RelCechH (homOrientation R n r (E := E) (openIncl U)) ⊥ p)
      (c : RelCechH (baseOrientation R n (openIncl U)) (compactCompl (zerosCompact s U hU)) n),
      IsCupProduct (orientationPairing R n r (E := E) (openIncl U)) hp α
        (eulerOn R s τ U hU) c →
    ∀ (a : HA.compactCechH F (p : ℤ)) (a' : HA.compactCechH F ((n : ℤ) - r)),
      HEq a a' → IsRestriction R s A O U hU p ψ Φ α a →
      (virtualPushClass T R hT (q.symm a'), toCompactH _ n (zerosCompact s U hU) c) ∈
        pointSpan (n := n) R T.lab U σ

/-- Evaluate the empty-atlas formula on the paired generators. -/
theorem of_point_decomposition (R : Type) [CommRing R] (σ : ℤˣ) (hs : VFC.regular s)
    (hd : PointDecomposition s A R σ) : VirtualEulerStatement R s A σ := by
  intro l O θ e hθ hc he h v hv
  refine ⟨fun hnr => zero_functional s A R
    (VFC.zeros_eq_empty_of_regular_of_lt s hs hnr) O v, ?_⟩
  intro p hp U hU τ hτ μ hμ ψ hψ Φ hΦ α c hcup a a' ha hres
  obtain ⟨hv₀, u, j, q, tr, hj, hq, ht, rfl⟩ := hv.2.2 ∅ (empty_covers s A hs)
  have hm := hd l O θ e hθ hc he h hv₀ u j q hj hq p hp U hU τ hτ ψ hψ Φ hΦ
    α c hcup a a' ha hres
  exact trace_pointSpan R _ U σ tr ht μ hμ hm

/-- Uniform version of the reduction. Nonempty zero sets are the only ones
which can constrain the sign. -/
theorem regular_of_point_decomposition (sign : ℕ → ℕ → ℤˣ)
    (hd : ∀ (R : Type) [CommRing R] (B : Type) [TopologicalSpace B] [T2Space B]
      [MetrizableSpace B] (n r : ℕ)
      [ChartedSpace (VFC.Rn n) B] [IsManifold 𝓘(ℝ, VFC.Rn n) ∞ B]
      (E : B → Type) [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
      [TopologicalSpace (TotalSpace (VFC.Rn r) E)] [∀ x, TopologicalSpace (E x)]
      [FiberBundle (VFC.Rn r) E] [VectorBundle ℝ (VFC.Rn r) E]
      [ContMDiffVectorBundle ∞ (VFC.Rn r) E 𝓘(ℝ, VFC.Rn n)]
      (ι : Type) [DecidableEq ι] (s : VFC.Sec n r E)
      [CompactSpace ↥(VFC.zeros s)] (A : SectionDataAtlas s ι),
      VFC.regular s → (VFC.zeros s).Nonempty → r ≤ n → PointDecomposition s A R (sign n r)) :
    SectionSignRegularCase := by
  refine ⟨sign, ?_⟩
  intro R _ B _ _ _ n r _ _ E _ _ _ _ _ _ _ ι _ s _ A hs
  rcases Set.eq_empty_or_nonempty (VFC.zeros s) with hz | hz
  · exact empty_case s A R hz _
  have hle : r ≤ n := le_of_not_gt fun h =>
    hz.ne_empty (VFC.zeros_eq_empty_of_regular_of_lt s hs h)
  exact of_point_decomposition s A R _ hs (hd R B n r E ι s A hs hz hle)

open ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.CanonicalOrientation.Chart

include A in
omit [CompactSpace ↥(VFC.zeros s)] in
/-- At each zero, use the same factor order as the canonical orientation frames.
The projection off the zero-obstruction factor is an open embedding. -/
theorem normal_chart (hs : VFC.regular s) (x : ↥(VFC.zeros s)) :
    ∃ (M : Opens (VFC.Rn r × ↥(VFC.zeros s))) (_ : ((0 : VFC.Rn r), x) ∈ M)
      (ψ : C(M, B)), Topology.IsOpenEmbedding ψ ∧
      (∀ z : M, z.val.1 = 0 → ψ z = z.val.2.val) ∧
      (∀ z : M, ψ z ∈ (trivializationAt (VFC.Rn r) E x.val).baseSet ∧
        ψ z ∈ (chartAt (VFC.Rn n) x.val).source) ∧
      (∀ z : M, (trivializationAt (VFC.Rn r) E x.val
        ((asBundleSection s).toMap r (ψ z))).2 = z.val.1) := by
  let D := toThickening A.datum
  have hr := regular_zero_chart s D hs
  let Y := ↥(thickRegular s D ∅)
  let j : ↥(VFC.zeros s) ≃ₜ Y :=
    (sectionBase s D).trans (Homeomorph.Set.univ _).symm |>.trans
      (Homeomorph.setCongr hr.symm)
  let J := (Homeomorph.refl (VFC.Rn r)).prodCongr j
  have ho : IsOpen (thickRegular s D ∅) := hr.symm ▸ isOpen_univ
  obtain ⟨_, _, _, _, V, hv, g, hg, hg0, hgb, hge⟩ :=
    exists_product s D ∅ ho (j x) x.val rfl
  let M : Opens (VFC.Rn r × ↥(VFC.zeros s)) := ⟨J ⁻¹' V.1, V.2.preimage J.continuous⟩
  let k : C(M, V) := ⟨fun m => ⟨J m.val, m.property⟩,
    (J.continuous.comp continuous_subtype_val).subtype_mk _⟩
  let ψ : C(M, B) := ⟨fun m => (g (k m)).1, (g.continuous.comp k.continuous).fst⟩
  refine ⟨M, hv, ψ, ?_, ?_, fun m => hgb (k m), ?_⟩
  · have hi : Function.Injective ψ := by
      intro z z' h
      have hkk : k z = k z' := hg.injective (Prod.ext h (Subsingleton.elim _ _))
      exact Subtype.ext (J.injective (congrArg Subtype.val hkk))
    have hk : IsOpenMap k := by
      intro W hW
      have he : k '' W = Subtype.val ⁻¹' (J '' (Subtype.val '' W)) := by
        ext y
        constructor
        · rintro ⟨m, hm, rfl⟩
          exact ⟨_, ⟨m, hm, rfl⟩, rfl⟩
        · rintro ⟨_, ⟨m, hm, rfl⟩, he⟩
          exact ⟨m, hm, Subtype.ext he⟩
      rw [he]
      exact (J.isOpenMap _ (M.2.isOpenMap_subtype_val _ hW)).preimage continuous_subtype_val
    exact Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap
      ψ.continuous hi (isOpenMap_fst.comp (hg.isOpenMap.comp hk))
  · intro m hm
    exact congrArg Prod.fst (hg0 (k m) hm)
  · intro m
    have h := hge (k m)
    unfold fibreEq at h
    rw [obs_empty_eq (g (k m)).2, thickEq_zero] at h
    exact h

omit [IsManifold 𝓘(ℝ, VFC.Rn n) ∞ B] [ContMDiffVectorBundle ∞ (VFC.Rn r) E 𝓘(ℝ, VFC.Rn n)] in
/-- In the product chart restricted to an arbitrary prescribed neighbourhood
of the zero set, the supported Euler factor is pulled back by the first projection. -/
theorem eulerOn_product {R : Type} [CommRing R] (x : ↥(VFC.zeros s))
    {M : Opens (VFC.Rn r × ↥(VFC.zeros s))} (ψ : C(M, B))
    (hbase : ∀ z : M, ψ z ∈ (trivializationAt (VFC.Rn r) E x.val).baseSet)
    (hcoord : ∀ z : M, (trivializationAt (VFC.Rn r) E x.val
      ((asBundleSection s).toMap r (ψ z))).2 = z.val.1)
    {U : Opens B} (hU : ∀ z : ↥(VFC.zeros s), z.val ∈ U)
    {τ : ThomGroup R r E} (hτ : IsThomClass R r τ) :
    let P := preOpen ψ U
    let f : C(P, U) := ⟨fun z => ⟨ψ z.val, z.property⟩,
      (ψ.continuous.comp continuous_subtype_val).subtype_mk _⟩
    let route₁ : C(P, VFC.Rn r) :=
      ⟨fun z => z.val.val.1, (continuous_subtype_val.comp continuous_subtype_val).fst⟩
    let D := preOpen route₁ (punctured r)
    let e := trivializationAt (VFC.Rn r) E x.val
    ∃ h : ∀ z ∈ D, f z ∈ compactCompl (zerosCompact s U hU),
      relPull f (A := D) (A' := compactCompl (zerosCompact s U hU)) h
        (trivializationCoeff R r e (openIncl U) f (fun z => hbase z.val)) r (eulerOn R s τ U hU) =
      relPull route₁ (A := D) (A' := punctured r) (fun _ h => h)
        (locallyConstantPull (modelOrientation R r) route₁) r (tautologicalClass R r) := by
  intro P f route₁ D e
  have h : ∀ z ∈ D, f z ∈ compactCompl (zerosCompact s U hU) := by
    rintro z hz ⟨w, hw⟩
    have h0 : s (ψ z.val) = 0 := by
      change s (f z).val = 0
      rw [← hw]
      exact w.property
    apply hz
    change z.val.val.1 = 0
    rw [← hcoord]
    exact (e.continuousLinearEquivAt ℝ (ψ z.val) (hbase z.val)).map_eq_zero_iff.mpr h0
  exact ⟨h, eulerOn_trivial s e hU f h (fun z => hbase z.val) route₁
    (fun z => (hcoord z.val).symm) (fun _ h => h) hτ⟩

section CupPull

open ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SmoothEuler.Euler
  (relPull_relClass)

variable {X Y R : Type} [TopologicalSpace X] [TopologicalSpace Y] [CommRing R]
    {F G H : HA.OpenModule R X} {F' G' H' : HA.OpenModule R Y}
    {A : Opens X} {A' : Opens Y} (f : C(X,Y))

/-- Realize a relative pullback on any compatible pair cover, including one
without duplicated marked indices. -/
theorem pull_on_pair (hf : ∀ x ∈ A, f x ∈ A') (φ : F'.Hom (HA.directOpen f F))
    {p : ℕ} {V : PairCover Y A'} {W : PairCover X A}
    (m : PairCoverMap f V W) (c : HA.CechCochains F' V.cover p) (hc : c ∈ relCocycles F' V p) :
    relPull f hf φ p (relClass F' A' p V c hc) =
      relClass F A p W (m.pull φ p c) (m.pull_cocycles φ p c hc) := by
  classical
  let T := PairCover.comap f hf V
  let g : W.cover.ι → T.cover.ι := fun b => if h : b ∈ W.sub then
    Sum.inr ⟨m.toFun b, m.maps_sub b h⟩ else Sum.inl (m.toFun b)
  let k : PairCoverMap (ContinuousMap.id X) T W := {
    toFun := g
    le := by
      intro b x hx
      change x ∈ T.cover.set (g b)
      by_cases h : b ∈ W.sub
      · rw [show g b = Sum.inr ⟨m.toFun b, m.maps_sub b h⟩ from dif_pos h]
        exact ⟨m.le b hx, W.sub_le b h hx⟩
      · rw [show g b = Sum.inl (m.toFun b) from dif_neg h]
        exact m.le b hx
    maps_sub := by
      intro b h
      rw [show g b = Sum.inr ⟨m.toFun b, m.maps_sub b h⟩ from dif_pos h]
      exact ⟨_, rfl⟩ }
  let k₀ := PairCover.comapMap f hf V
  have he : (fun b => k₀.toFun (k.toFun b)) = m.toFun := by
    funext b
    change k₀.toFun (g b) = _
    by_cases h : b ∈ W.sub
    · rw [show g b = Sum.inr ⟨m.toFun b, m.maps_sub b h⟩ from dif_pos h]
      rfl
    · rw [show g b = Sum.inl (m.toFun b) from dif_neg h]
      rfl
  have hle : ∀ b, W.cover.set b ≤ preOpen f (V.cover.set (k₀.toFun (k.toFun b))) :=
    fun b x hx => k₀.le _ (k.le b hx)
  have hc' : k.pull (idCoeff F) p (k₀.pull φ p c) = m.pull φ p c := by
    refine Eq.trans ?_ (LinearMap.congr_fun (pairPull_index_congr f φ V.cover W.cover
      _ _ hle m.le he p) c)
    funext t
    exact F.res_res_apply _ _ _
  rw [relPull_relClass, ← Data.relClass_pull k]
  exact congrArg Submodule.Quotient.mk (Subtype.ext (congrArg (relIn F A p W) hc'))

/-- For an exact inverse image of the marked open, keep the old ordered
index set; in particular the two faces are pulled back in the same order. -/
def exactCover (V : PairCover Y A') (h : ∀ x, x ∈ A ↔ f x ∈ A') : PairCover X A where
  cover := V.cover.comap f
  sub := V.sub
  sub_le i hi x hx := (h x).mpr (V.sub_le i hi hx)
  sub_covers x hx := V.sub_covers (f x) ((h x).mp hx)

theorem cup_pull (h : ∀ x, x ∈ A ↔ f x ∈ A')
    (φ : F'.Hom (HA.directOpen f F)) (γ : G'.Hom (HA.directOpen f G))
    (η : H'.Hom (HA.directOpen f H))
    (pair : ∀ U : Opens X, F.obj U →ₗ[R] G.obj U →ₗ[R] H.obj U)
    (pair' : ∀ U : Opens Y, F'.obj U →ₗ[R] G'.obj U →ₗ[R] H'.obj U)
    (hnat : ∀ (V : Opens Y) (u : F'.obj V) (v : G'.obj V),
      (η.app (op V)).hom (pair' V u v) =
        pair (preOpen f V) ((φ.app (op V)).hom u) ((γ.app (op V)).hom v))
    {p q m : ℕ} {hm : p + q = m} {a : RelCechH F' ⊥ p} {b : RelCechH G' A' q}
    {c : RelCechH H' A' m} (hc : IsCupProduct pair' hm a b c) :
    IsCupProduct pair hm
      (relPull f (A := ⊥) (A' := ⊥) (fun _ h => h) φ p a)
      (relPull f (A := A) (A' := A') (fun x => (h x).mp) γ q b)
      (relPull f (A := A) (A' := A') (fun x => (h x).mp) η m c) := by
  obtain ⟨V, ord, a₀, ha, b₀, hb, c₀, hc₀, rfl, rfl, rfl, he⟩ := hc
  let W := exactCover f V h
  let k : PairCoverMap f V W := ⟨id, fun _ _ hx => hx, fun _ hx => hx⟩
  let k' : PairCoverMap f V.forget W.forget := ⟨id, fun _ _ hx => hx, fun _ hx => hx⟩
  refine ⟨W, ord, _, k'.pull_cocycles φ p a₀ ha, _, k.pull_cocycles γ q b₀ hb,
    _, k.pull_cocycles η m c₀ hc₀, pull_on_pair f _ φ k' a₀ ha,
    pull_on_pair f _ γ k b₀ hb, pull_on_pair f _ η k c₀ hc₀, ?_⟩
  intro t ht
  let P := HA.cechPatch V.cover t
  let Q := HA.cechPatch V.cover (t ∘ frontFace hm)
  let T := HA.cechPatch V.cover (t ∘ backFace hm)
  have hQ : P ≤ Q := fun _ hx i => hx (frontFace hm i)
  have hT : P ≤ T := fun _ hx i => hx (backFace hm i)
  have pull_val {D : HA.OpenModule R X} {D' : HA.OpenModule R Y}
      (δ : D'.Hom (HA.directOpen f D)) {n : ℕ} (d : HA.CechCochains D' V.cover n)
      (s : Fin (n+1) → V.cover.ι) :
      k.pull δ n d s = (δ.app (op (HA.cechPatch V.cover s))).hom (d s) := by
    exact D.res_self_apply _ _
  change k.pull η m c₀ t = pair (preOpen f P)
    ((F.res (preOpen f Q) (preOpen f P) (fun _ hx => hQ hx)).hom
      (k.pull φ p a₀ (t ∘ frontFace hm)))
    ((G.res (preOpen f T) (preOpen f P) (fun _ hx => hT hx)).hom
      (k.pull γ q b₀ (t ∘ backFace hm)))
  rw [pull_val, pull_val, pull_val, he t ht, hnat, coeff_res f φ, coeff_res f γ]

end CupPull

section Coeff

variable (R : Type) [CommRing R] (N K : ℕ)

abbrev modelHom := ModuleCat.of R (modelOrientation R K →ₗ[R] modelOrientation R N)

def modelPair {Z : Type} [TopologicalSpace Z] (U : Opens Z) :
    (locallyConstantOpen Z (modelHom R N K)).obj U →ₗ[R]
      (locallyConstantOpen Z (modelOrientation R K)).obj U →ₗ[R]
        (locallyConstantOpen Z (modelOrientation R N)).obj U :=
  show locallyConstantSections (modelHom R N K) U →ₗ[R]
    locallyConstantSections (modelOrientation R K) U →ₗ[R]
      locallyConstantSections (modelOrientation R N) U from
  LinearMap.mk₂ R
    (fun a b => ⟨fun z => a.1 z (b.1 z), by
      have ha : IsLocallyConstant a.1 := a.2
      have hb : IsLocallyConstant b.1 := b.2
      rw [IsLocallyConstant.iff_eventually_eq] at ha hb
      apply (IsLocallyConstant.iff_eventually_eq _).mpr
      intro z
      filter_upwards [ha z, hb z] with y hy hy'
      rw [hy, hy']⟩)
    (fun _ _ _ => rfl) (fun _ _ _ => rfl)
    (fun a b c => Subtype.ext (funext fun z => map_add (a.1 z) (b.1 z) (c.1 z)))
    (fun d a b => Subtype.ext (funext fun z => map_smul (a.1 z) d (b.1 z)))

variable {Z : Type} [TopologicalSpace Z] {U : Opens B}
    (f : C(Z, U))
    (e : Trivialization (VFC.Rn r) (TotalSpace.proj : TotalSpace (VFC.Rn r) E → B))
    [MemTrivializationAtlas e]
    (e' : Trivialization (VFC.Rn n)
      (TotalSpace.proj : TotalSpace (VFC.Rn n) (TangentFibre n B) → B))
    [MemTrivializationAtlas e']
    (he : ∀ z, (f z).val ∈ e.baseSet) (he' : ∀ z, (f z).val ∈ e'.baseSet)

/-- Trivialize the Hom local system by conjugation with the orientation isomorphisms. -/
def homCoeff : (homOrientation R n r (E := E) (openIncl U)).Hom
    (HA.directOpen f (locallyConstantOpen Z (modelHom R n r))) where
  app W := ModuleCat.ofHom
    { toFun := fun a => ⟨fun z =>
        (fibreTransport R n e' (f z.1).val (he' z.1)).hom.comp
          ((a.1 ⟨f z.1, z.2⟩).comp
            (Data.orientationEquiv R r (e.continuousLinearEquivAt ℝ _ (he z.1))).symm.toLinearMap), by
        apply (IsLocallyConstant.iff_eventually_eq _).mpr
        intro z₀
        obtain ⟨L, hL⟩ := a.2 e e' ⟨f z₀.1, z₀.2⟩ (he z₀.1) (he' z₀.1)
        have hc : Continuous fun z : preOpen f W.unop => (⟨f z.1, z.2⟩ : W.unop) :=
          (f.continuous.comp continuous_subtype_val).subtype_mk _
        have hval (z : preOpen f W.unop)
            (hz : ∀ w : vectorOrientation R r (E (f z.1).val),
              (fibreTransport R n e' (f z.1).val (he' z.1)).hom (a.1 ⟨f z.1, z.2⟩ w) =
                L ((fibreTransport R r e (f z.1).val (he z.1)).hom w)) :
            (fibreTransport R n e' (f z.1).val (he' z.1)).hom.comp
              ((a.1 ⟨f z.1, z.2⟩).comp
                (Data.orientationEquiv R r (e.continuousLinearEquivAt ℝ _ (he z.1))).symm.toLinearMap) =
              L := by
          apply LinearMap.ext
          intro v
          let T := Data.orientationEquiv R r (e.continuousLinearEquivAt ℝ _ (he z.1))
          exact (hz (T.symm v)).trans (congrArg L (T.apply_symm_apply v))
        filter_upwards [hc.continuousAt.eventually hL] with z hz
        exact (hval z (hz (he z.1) (he' z.1))).trans
          (hval z₀ (hL.self_of_nhds (he z₀.1) (he' z₀.1))).symm⟩
      map_add' := by
        intro a b
        apply Subtype.ext
        funext z
        apply LinearMap.ext
        intro v
        exact map_add (fibreTransport R n e' (f z.1).val (he' z.1)).hom _ _
      map_smul' := by
        intro d a
        apply Subtype.ext
        funext z
        apply LinearMap.ext
        intro v
        exact map_smul (fibreTransport R n e' (f z.1).val (he' z.1)).hom d _ }
  naturality _ _ _ := rfl

omit [ContMDiffVectorBundle ∞ (VFC.Rn r) E 𝓘(ℝ, VFC.Rn n)] in
/-- Local formula for the entire supported cup product in paired trivializations. -/
theorem local_cup (hU : ∀ z : ↥(VFC.zeros s), z.val ∈ U)
    {D : Opens Z} (hD : ∀ z, z ∈ D ↔ f z ∈ compactCompl (zerosCompact s U hU))
    (χ : C(Z, VFC.Rn r))
    (hχ : ∀ z, χ z = (e ((asBundleSection s).toMap r (f z).val)).2)
    (hp : ∀ z ∈ D, χ z ∈ punctured r)
    {τ : ThomGroup R r E} (hτ : IsThomClass R r τ)
    {p : ℕ} {hm : p + r = n}
    {α : RelCechH (homOrientation R n r (E := E) (openIncl U)) ⊥ p}
    {c : RelCechH (baseOrientation R n (openIncl U)) (compactCompl (zerosCompact s U hU)) n}
    (hc : IsCupProduct (orientationPairing R n r (E := E) (openIncl U)) hm α
      (eulerOn R s τ U hU) c) :
    IsCupProduct (modelPair R n r) hm
      (relPull f (A := ⊥) (A' := ⊥) (fun _ h => h) (homCoeff R f e e' he he') p α)
      (relPull χ (A := D) (A' := punctured r) hp
        (locallyConstantPull (modelOrientation R r) χ) r (tautologicalClass R r))
      (relPull f (A := D) (A' := compactCompl (zerosCompact s U hU)) (fun z => (hD z).mp)
        (trivializationCoeff R n e' (openIncl U) f he') n c) := by
  rw [← eulerOn_trivial s e hU f (fun z => (hD z).mp) he χ hχ hp hτ]
  refine cup_pull f hD _ _ _ _ _ ?_ hc
  intro W a b
  apply Subtype.ext
  funext z
  let T := Data.orientationEquiv R r (e.continuousLinearEquivAt ℝ _ (he z.1))
  exact congrArg (fibreTransport R n e' (f z.1).val (he' z.1)).hom
    (congrArg (a.1 ⟨f z.1, z.2⟩) (T.symm_apply_apply (b.1 ⟨f z.1, z.2⟩)).symm)

end Coeff

section Support

open ImplicitAtlas.Full.XP.CechOpenBasics

variable {X R : Type} [TopologicalSpace X] [CommRing R]
    {F G H : HA.OpenModule R X}
    (pair : ∀ U : Opens X, F.obj U →ₗ[R] G.obj U →ₗ[R] H.obj U)
    {p q m : ℕ} (hm : p + q = m)

/-- Order the marked vertices of the first support before the other vertices. -/
theorem marked_order {I : Type} (S : Set I) :
    ∃ (_ : LinearOrder I), ∀ i j : I, i ≤ j → j ∈ S → i ∈ S := by
  classical
  letI : LinearOrder I := IsWellOrder.linearOrder WellOrderingRel
  let k : I → ℕ := fun i => if i ∈ S then 0 else 1
  let f : I → ℕ ×ₗ I := fun i => toLex (k i, i)
  have hi : Function.Injective f := fun _ _ h => congrArg (fun a => (ofLex a).2) h
  refine ⟨LinearOrder.lift' f hi, ?_⟩
  intro i j hij hj
  have hle : k i ≤ k j := by
    change toLex (k i, i) ≤ toLex (k j, j) at hij
    exact (Prod.Lex.le_iff.mp hij).elim le_of_lt (fun h => le_of_eq h.1)
  by_contra h
  simp only [k, if_neg h, if_pos hj] at hle
  omega

/-- On a simplex in the union of the marked subfamilies, the front face
is marked for the first class or the back face is marked for the second. -/
theorem cup_union_vanish (V : HA.OpenCechCover X) [LinearOrder V.ι]
    {S T : Set V.ι} (hS : ∀ i j : V.ι, i ≤ j → j ∈ S → i ∈ S)
    (a : HA.CechCochains F V p) (b : HA.CechCochains G V q)
    (ha : a ∈ relVanishing F V S p) (hb : b ∈ relVanishing G V T q) :
    Data.cupAlt pair V hm a b ∈ relVanishing H V (S ∪ T) m := by
  intro t ht
  rw [Data.cupAlt_apply]
  split_ifs with hi
  · let z := t ∘ Tuple.sort t
    have hz : Monotone z := Tuple.monotone_sort t
    let k : Fin (m + 1) := ⟨p, by omega⟩
    have h0 : Data.cupRaw pair V hm a b z = 0 := by
      by_cases h : z k ∈ S
      · have h₁ : a (z ∘ frontFace hm) = 0 :=
          ha _ (fun i => hS _ _ (hz (show frontFace hm i ≤ k from
            Fin.le_def.mpr (by simp only [frontFace, k]; omega))) h)
        unfold Data.cupRaw pull
        rw [h₁, map_zero, map_zero, LinearMap.zero_apply]
      · have h₂ : b (z ∘ backFace hm) = 0 := by
          apply hb
          intro i
          have hu : z (backFace hm i) ∈ S ∪ T := ht _
          exact hu.resolve_left fun h' => h (hS _ _ (hz (show k ≤ backFace hm i from
            Fin.le_def.mpr (by simp only [backFace, k]; omega))) h')
        unfold Data.cupRaw pull
        rw [h₂, map_zero, map_zero]
    unfold pull
    rw [h0, map_zero, smul_zero]
  · rfl

/-- A cup representative whose support is contained in the intersection
of the two given supports. Forgetting the first support recovers an ordered
cup product in exactly the sense used by the locked statement. -/
theorem supported_cup {A D : Opens X}
    (hpair : ∀ (U W : Opens X) (h : W ≤ U) (x : F.obj U) (y : G.obj U),
      (H.res U W h).hom (pair U x y) = pair W ((F.res U W h).hom x) ((G.res U W h).hom y))
    (α : RelCechH F A p) (β : RelCechH G D q) :
    ∃ c : RelCechH H (A ⊔ D) m, IsCupProduct pair hm
      (relPull (ContinuousMap.id X) (A := ⊥) (A' := A) (fun _ h => h.elim) (idCoeff F) p α)
      β (relPull (ContinuousMap.id X) (A := D) (A' := A ⊔ D)
        (fun _ h => Or.inr h) (idCoeff H) m c) := by
  obtain ⟨V, a, ha, rfl⟩ := Data.exists_relClass α
  obtain ⟨W, b, hb, rfl⟩ := Data.exists_relClass β
  let P := Data.prodPair V.cover W
  let S : Set P.cover.ι := {i | i.1 ∈ V.sub}
  let Q : PairCover X (A ⊔ D) := {
    cover := P.cover
    sub := S ∪ P.sub
    sub_le := by
      intro i hi x hx
      rcases hi with h | h
      · exact Or.inl (V.sub_le i.1 h hx.1)
      · exact Or.inr (P.sub_le i h hx)
    sub_covers := by
      intro x hx
      rcases hx with h | h
      · obtain ⟨i, hi, hxi⟩ := V.sub_covers x h
        obtain ⟨j, hxj⟩ := W.cover.covers x
        exact ⟨(i, j), Or.inl hi, hxi, hxj⟩
      · obtain ⟨j, hj, hxj⟩ := P.sub_covers x h
        exact ⟨j, Or.inr hj, hxj⟩ }
  let u : PairCoverMap (ContinuousMap.id X) V P.forget := Data.prodPairFst V W
  let v := Data.prodPairSnd V.cover W
  let w : PairCoverMap (ContinuousMap.id X) Q P := ⟨id, fun _ _ h => h, fun _ h => Or.inr h⟩
  let a' := u.pull (idCoeff F) p a
  let b' := v.pull (idCoeff G) q b
  have h₁ := u.pull_cocycles (idCoeff F) p a ha
  have h₂ := v.pull_cocycles (idCoeff G) q b hb
  have hS : a' ∈ relVanishing F P.cover S p := by
    intro t ht
    have hz : a (u.toFun ∘ t) = 0 := ha.2 _ ht
    change (F.res _ _ _).hom (a (u.toFun ∘ t)) = 0
    rw [hz, map_zero]
  obtain ⟨ord, hord⟩ := marked_order S
  let c := Data.cupAlt pair P.cover hm a' b'
  have hc : c ∈ relCocycles H Q m :=
    ⟨⟨Data.cupAlt_mem pair P.cover hm a' b',
      Data.cupAlt_cocycle pair P.cover hm a' b' hpair h₁.1.2 h₂.1.2⟩,
      cup_union_vanish pair hm P.cover (T := P.sub) hord a' b' hS h₂.2⟩
  refine ⟨relClass H _ m Q c hc, P, ord, a', h₁, b', h₂, _, w.pull_cocycles (idCoeff H) m c hc,
    pull_on_pair _ _ _ u a ha, (Data.relClass_pull v b hb).symm, pull_on_pair _ _ _ w c hc, ?_⟩
  intro t ht
  have he : w.pull (idCoeff H) m c t = c t := H.res_self_apply _ _
  exact he.trans (Data.cupAlt_strictMono pair P.cover hm a' b' t ht)

end Support

section Vertex

open ImplicitAtlas.Impl.Full.FA.RegularMatrixCoefficient.Augmented
  (vertexIncl_injective vertexIncl_surjective)
open ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Functional

variable {X R : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [CommRing R]
    {κ : Type} [DecidableEq κ] [Fintype κ] {d : ℤ} (T : GA.Atlas X κ d)
    (hT : GA.UnitsAt T.lab R)

/-- The bar construction of the empty subatlas has exactly one vertex.
Its inclusion is an isomorphism on chains over every compact support. -/
theorem vertex_iso [IsEmpty κ] (K : KSet X) :
    IsIso (HA.vertexIncl (relDiagram T R hT K) ∅) := by
  let D := relDiagram T R hT K
  haveI : ∀ m, IsIso ((HA.vertexIncl D ∅).f m) := by
    intro m
    haveI : Mono ((HA.vertexIncl D ∅).f m) :=
      (ModuleCat.mono_iff_injective _).mpr (vertexIncl_injective D ∅ m)
    haveI : Epi ((HA.vertexIncl D ∅).f m) :=
      (ModuleCat.epi_iff_surjective _).mpr (vertexIncl_surjective D ∅
        (fun a => le_of_eq (Subsingleton.elim _ _))
        (fun a _ _ ha => False.elim (ha (Subsingleton.elim _ _))) m)
    exact isIso_of_mono_of_epi _
  exact HomologicalComplex.Hom.isIso_of_components (HA.vertexIncl D ∅)

/-- The degree translation and the unweighted push along the empty vertex commute
with the ambient virtual push. The weight is exactly one, even over general rings. -/
theorem push_vertex (x : ((partialRel T R ∅ ∅).obj (fullSupport X)).homology d) :
    virtualPushClass T R hT
        ((HomologicalComplex.homologyMap
          (HA.vertexIncl (relDiagram T R hT (fullSupport X)) ∅) d).hom x) =
      (HomologicalComplex.homologyMap (VA.partialPush T R ∅ ∅) 0).hom
        ((translateHomologyIso ((partialRel T R ∅ ∅).obj (fullSupport X)) d).inv.hom x) := by
  let f := HA.vertexIncl (relDiagram T R hT (fullSupport X)) ∅
  let P := (partialRel T R ∅ ∅).obj (fullSupport X)
  let Q := (virtualRel T R hT).obj (fullSupport X)
  have ht : (translateHomologyIso P d).inv ≫
        HomologicalComplex.homologyMap (Offset.translateMap d f) 0 =
      HomologicalComplex.homologyMap f d ≫ (translateHomologyIso Q d).inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
    exact Shc.translate_natural R f d
  have hp : Offset.translateMap d f ≫ VA.virtualPush T R hT = VA.partialPush T R ∅ ∅ := by
    unfold f
    rw [VA.virtualPush_vertex, transitionWeight_self, one_smul]
  have hcomp : HomologicalComplex.homologyMap f d ≫ (translateHomologyIso Q d).inv ≫
      HomologicalComplex.homologyMap (VA.virtualPush T R hT) 0 =
        (translateHomologyIso P d).inv ≫ HomologicalComplex.homologyMap (VA.partialPush T R ∅ ∅) 0 := by
    rw [← Category.assoc, ← ht, Category.assoc, ← HomologicalComplex.homologyMap_comp, hp]
  exact congrArg (fun g => g.hom x) hcomp

/-- In degree d every global class has a representative on the zero vertex.
The same class realizes both the Čech comparison and the obstruction push. -/
theorem vertex_representative [IsEmpty κ]
    {G : HA.KComplex R X} {j : HA.KArrow (HA.degreeZero (virtualRel T R hT)) G}
    {q : ((virtualRel T R hT).obj (fullSupport X)).homology d ≃ₗ[R] HA.compactCechH G d}
    (hq : comparisonSquare (virtualRel T R hT) G j d q) (a : HA.compactCechH G d) :
    ∃ (x : ((partialRel T R ∅ ∅).obj (fullSupport X)).homology d), ∃ w,
      HA.coefficient (HA.zeroArrow (virtualRel T R hT)) d w =
        HA.coefficient (HA.truncArrow (virtualRel T R hT)) d
          (HA.augment (virtualRel T R hT) d
            ((HomologicalComplex.homologyMap
              (HA.vertexIncl (relDiagram T R hT (fullSupport X)) ∅) d).hom x)) ∧
      HA.coefficient j d w = a ∧
      virtualPushClass T R hT (q.symm a) =
        (HomologicalComplex.homologyMap (VA.partialPush T R ∅ ∅) 0).hom
          ((translateHomologyIso ((partialRel T R ∅ ∅).obj (fullSupport X)) d).inv.hom x) := by
  let f := HA.vertexIncl (relDiagram T R hT (fullSupport X)) ∅
  haveI : IsIso f := vertex_iso T hT (fullSupport X)
  let x := (HomologicalComplex.homologyMap (inv f) d).hom (q.symm a)
  have he : (HomologicalComplex.homologyMap f d).hom x = q.symm a := by
    have h : HomologicalComplex.homologyMap (inv f) d ≫ HomologicalComplex.homologyMap f d =
        𝟙 _ := by rw [← HomologicalComplex.homologyMap_comp, IsIso.inv_hom_id,
          HomologicalComplex.homologyMap_id]
    exact congrArg (fun g => g.hom (q.symm a)) h
  obtain ⟨w, hw, hw'⟩ := hq ((HomologicalComplex.homologyMap f d).hom x)
  refine ⟨x, w, hw, hw'.trans ?_, ?_⟩
  · rw [he, q.apply_symm_apply]
  · exact (congrArg (virtualPushClass T R hT) he.symm).trans (push_vertex T hT x)

theorem mem_zero [IsEmpty κ] (hr : T.charts.reg ∅ = Set.univ) (x : X) :
    (0, 0, T.base x) ∈ deform T ∅ ∅ := by
  have h : T.base x ∈ T.charts.reg ∅ := by rw [hr]; trivial
  refine ⟨Finset.Subset.refl _, h, fun a => isEmptyElim a, fun a => isEmptyElim a,
    fun a => isEmptyElim a, ?_⟩
  dsimp only
  rw [Subsingleton.elim (VA.positiveIndex (0 : κ → ℝ)) ∅]
  exact ⟨T.base x, h, (T.compatible.1 ∅ _ _).2 rfl⟩

/-- The deformation space of an everywhere regular atlas with no indices is X.
Both extra coordinates are unique. -/
def zero_deformation [IsEmpty κ] (hr : T.charts.reg ∅ = Set.univ) :
    X ≃ₜ ↥(deform T ∅ ∅) where
  toFun x := ⟨(0, 0, T.base x), mem_zero T hr x⟩
  invFun p := T.base.symm p.val.2.2
  left_inv x := T.base.symm_apply_apply x
  right_inv _ := Subtype.ext (Prod.ext (Subsingleton.elim _ _)
    (Prod.ext (Subsingleton.elim _ _) (T.base.apply_symm_apply _)))
  continuous_toFun := (continuous_const.prod_mk (continuous_const.prod_mk
    T.base.continuous)).subtype_mk _
  continuous_invFun := T.base.symm.continuous.comp continuous_subtype_val.snd.snd

theorem zero_deformation_supp [IsEmpty κ] (hr : T.charts.reg ∅ = Set.univ)
    (K : KSet X) (x : X) :
    zero_deformation T hr x ∈ VA.supp T ∅ ∅ K ↔ x ∈ K.1 := by
  constructor
  · rintro ⟨_, y, hy, hxy⟩
    have h : T.base y = T.base x := (T.compatible.1 ∅ _ _).1 hxy
    exact (T.base.injective h) ▸ hy
  · intro hx
    exact ⟨rfl, x, hx, (T.compatible.1 ∅ _ _).2 rfl⟩

/-- In ordinary degrees, evaluation commutes with the obstruction projection. -/
theorem eval_push (v₀ : GA.ObsLine T.lab Finset.univ R) :
    twistedObstruction T R ∅ ∅ ≫ vectorEval R T.lab Finset.univ v₀ =
      evalChains T.lab Finset.univ _ (deformChainAct T R ∅ ∅ (fullSupport X)) v₀ ≫
        rawObstruction T R ∅ ∅ :=
  ImplicitAtlas.Impl.Full.VA.PartialOrientationStalk.DiagCont.fixedMap_evalChains
    T.lab Finset.univ _ _ _ _ (rawObstruction T R ∅ ∅) (obstruction_equivariant T R ∅ ∅) v₀

open ImplicitAtlas.Full.VA.Offset in
theorem offset_post (m : ℤ) {C D : ChainComplex (ModuleCat.{0} R) ℕ} (f : C ⟶ D) :
    Offset.map d m (𝟙 C) ≫ (HA.regradeFunctor R m).map f = Offset.map d m f := by
  apply HomologicalComplex.Hom.ext
  funext q
  change component d m (𝟙 C) q ≫ (HomologicalComplex.extendMap f (chainIndex m)).f q =
    component d m f q
  by_cases h : q ≤ m
  · unfold component
    rw [dif_pos h, dif_pos h, HomologicalComplex.extendMap_f f (chainIndex m) (targetEq m h)]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, HomologicalComplex.id_f, Category.id_comp]
  · exact (HA.regrade_isZero_of_lt R m q D (by omega)).eq_of_tgt _ _

/-- Unshift the singular cycle before pushing it. -/
def unshift (m : ℕ) (C : ChainComplex (ModuleCat.{0} R) ℕ) :
    ((HA.regradeFunctor R (d+m)).obj C).homology d →ₗ[R] C.homology m :=
  ((translateHomologyIso _ d).inv ≫
    HomologicalComplex.homologyMap (Offset.map d m (𝟙 C)) 0 ≫
    (C.extendHomologyIso (chainIndex m) (show (chainIndex (m : ℤ)).f m = 0 from
      sub_self _)).hom).hom

theorem unshift_push (x : ((partialRel T R ∅ ∅).obj (fullSupport X)).homology d) :
    (HomologicalComplex.homologyMap (VA.partialPush T R ∅ ∅) 0).hom
        ((translateHomologyIso ((partialRel T R ∅ ∅).obj (fullSupport X)) d).inv.hom x) =
      vectorTop R T.lab ((HomologicalComplex.homologyMap (twistedObstruction T R ∅ ∅)
        (GA.dimE T.lab Finset.univ)).hom
        (unshift (d := d) (GA.dimE T.lab Finset.univ) (twistedChains T R ∅ ∅ (fullSupport X)) x)) := by
  let C := twistedChains T R ∅ ∅ (fullSupport X)
  let D := vectorChains R T.lab Finset.univ
  let f : C ⟶ D := twistedObstruction T R ∅ ∅
  let m := GA.dimE T.lab Finset.univ
  have hn := HomologicalComplex.extendHomologyIso_hom_naturality f (chainIndex (m : ℤ))
    (vector_top_index T.lab)
  have he : HomologicalComplex.homologyMap (Offset.map d m f) 0 =
      HomologicalComplex.homologyMap (Offset.map d m (𝟙 C)) 0 ≫
      (C.extendHomologyIso (chainIndex m) (vector_top_index T.lab)).hom ≫
      HomologicalComplex.homologyMap f m ≫
      (D.extendHomologyIso (chainIndex m) (vector_top_index T.lab)).inv := by
    rw [← offset_post, HomologicalComplex.homologyMap_comp, ← Category.assoc
      (C.extendHomologyIso _ _).hom, ← hn, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    rfl
  exact congrArg (fun g => g.hom
    ((translateHomologyIso ((partialRel T R ∅ ∅).obj (fullSupport X)) d).inv.hom x)) he

variable (R) in
/-- The ordinary map of pairs from X to the deformation space. -/
def zero_pair [IsEmpty κ] (hr : T.charts.reg ∅ = Set.univ) (K : KSet X) :
    HA.singularPair R K.1ᶜ ≅ HA.singularPair R (VA.supp T ∅ ∅ K)ᶜ where
  hom := HA.pairMap R _ _ (toContinuousMap (zero_deformation T hr))
    (fun {x} hx h => hx ((zero_deformation_supp T hr K x).mp h))
  inv := HA.pairMap R _ _ (toContinuousMap (zero_deformation T hr).symm) (by
    intro y hy h
    apply hy
    simpa only [Homeomorph.apply_symm_apply] using
      (zero_deformation_supp T hr K ((zero_deformation T hr).symm y)).mpr h)
  hom_inv_id := by
    rw [HA.pairMap_comp, ← HA.pairMap_id R _ (fun _ h => h)]
    exact RelativePartial.pairCongr (fun x => (zero_deformation T hr).symm_apply_apply x)
  inv_hom_id := by
    rw [HA.pairMap_comp, ← HA.pairMap_id R _ (fun _ h => h)]
    exact RelativePartial.pairCongr (fun y => (zero_deformation T hr).apply_symm_apply y)

variable (R) in
/-- Relative-chain form of augmentation to the origin. -/
def to_origin : HA.singularPair R (fullSupport X).1ᶜ ⟶ vectorPair R T.lab Finset.univ :=
  HA.pairMap R _ _ (ContinuousMap.const X (0 : GA.E T.lab Finset.univ))
    (fun {x} hx => False.elim (hx (Set.mem_univ x)))

theorem zero_projection [IsEmpty κ] (hr : T.charts.reg ∅ = Set.univ) :
    (zero_pair R T hr (fullSupport X)).hom ≫ rawObstruction T R ∅ ∅ = to_origin R T := by
  dsimp only [zero_pair, rawObstruction]
  rw [HA.pairMap_comp]
  exact RelativePartial.pairCongr (fun _ => rfl)

variable (R) in
def evaluated [IsEmpty κ] (hr : T.charts.reg ∅ = Set.univ)
    (v₀ : GA.ObsLine T.lab Finset.univ R) :
    twistedChains T R ∅ ∅ (fullSupport X) ⟶ HA.singularPair R (fullSupport X).1ᶜ :=
  evalChains T.lab Finset.univ _ (deformChainAct T R ∅ ∅ (fullSupport X)) v₀ ≫
    (zero_pair R T hr (fullSupport X)).inv

theorem push_augmentation [IsEmpty κ] (hr : T.charts.reg ∅ = Set.univ)
    (v₀ : GA.ObsLine T.lab Finset.univ R) :
    twistedObstruction T R ∅ ∅ ≫ vectorEval R T.lab Finset.univ v₀ =
      evaluated R T hr v₀ ≫ to_origin R T := by
  rw [eval_push, evaluated, ← zero_projection T hr, Category.assoc, Iso.inv_hom_id_assoc]

/-- Characterize the normalized push by the ordinary augmentation after evaluation
on every vector in the orientation line. -/
theorem normalized_iff [IsEmpty κ] (hr : T.charts.reg ∅ = Set.univ)
    (x : (twistedChains T R ∅ ∅ (fullSupport X)).homology (GA.dimE T.lab Finset.univ)) :
    IsVectorFundamental R T.lab Finset.univ
      ((HomologicalComplex.homologyMap (twistedObstruction T R ∅ ∅)
        (GA.dimE T.lab Finset.univ)).hom x) ↔
    ∀ v₀ : GA.ObsLine T.lab Finset.univ R,
      (HomologicalComplex.homologyMap (evaluated R T hr v₀ ≫ to_origin R T)
        (GA.dimE T.lab Finset.univ)).hom x = v₀ := by
  unfold IsVectorFundamental
  apply forall_congr'
  intro v₀
  rw [← push_augmentation, HomologicalComplex.homologyMap_comp]
  rfl

include hT in
/-- The unique scalar detected by a normalized obstruction trace is the
augmentation of the ordinary cycle after evaluation on *each* orientation vector. -/
theorem augmentation_scalar [IsEmpty κ] (hr : T.charts.reg ∅ = Set.univ)
    (tr : (vectorMinus R T.lab Finset.univ).homology 0 →ₗ[R] R)
    (ht : IsObstructionTrace R T.lab tr)
    (x : (twistedChains T R ∅ ∅ (fullSupport X)).homology (GA.dimE T.lab Finset.univ))
    (v₀ : GA.ObsLine T.lab Finset.univ R) :
    (HomologicalComplex.homologyMap (evaluated R T hr v₀ ≫ to_origin R T)
      (GA.dimE T.lab Finset.univ)).hom x =
    tr (vectorTop R T.lab ((HomologicalComplex.homologyMap (twistedObstruction T R ∅ ∅)
      (GA.dimE T.lab Finset.univ)).hom x)) • v₀ := by
  obtain ⟨⟨E, hE, -⟩, hbij, -⟩ :=
    ImplicitAtlas.Impl.Full.XP.Completion.UniversalFunctional.vectorClass R κ T.lab Finset.univ hT
  obtain ⟨c, hc⟩ := (hbij E hE).2 ((HomologicalComplex.homologyMap (twistedObstruction T R ∅ ∅)
    (GA.dimE T.lab Finset.univ)).hom x)
  rw [← push_augmentation, HomologicalComplex.homologyMap_comp, ModuleCat.hom_comp,
    LinearMap.comp_apply, ← hc, vectorClass_smul_eval R T.lab Finset.univ hE, map_smul, map_smul,
    ht E hE, smul_eq_mul, mul_one]

/-- The same vertex representative describes both maps in (5.1.1). Its image
through (A.5.1) is the given class, and its ordinary augmentation gives the value
of the virtual functional. -/
theorem regular_formula [IsEmpty κ] (hr : T.charts.reg ∅ = Set.univ)
    {G : HA.KComplex R X} {j : HA.KArrow (HA.degreeZero (virtualRel T R hT)) G}
    {q : ((virtualRel T R hT).obj (fullSupport X)).homology d ≃ₗ[R] HA.compactCechH G d}
    (hq : comparisonSquare (virtualRel T R hT) G j d q) (a : HA.compactCechH G d)
    (tr : (vectorMinus R T.lab Finset.univ).homology 0 →ₗ[R] R)
    (ht : IsObstructionTrace R T.lab tr) :
    ∃ (x : ((partialRel T R ∅ ∅).obj (fullSupport X)).homology d), ∃ w,
      HA.coefficient (HA.zeroArrow (virtualRel T R hT)) d w =
        HA.coefficient (HA.truncArrow (virtualRel T R hT)) d
          (HA.augment (virtualRel T R hT) d
            ((HomologicalComplex.homologyMap
              (HA.vertexIncl (relDiagram T R hT (fullSupport X)) ∅) d).hom x)) ∧
      HA.coefficient j d w = a ∧
      ∀ v₀ : GA.ObsLine T.lab Finset.univ R,
        (HomologicalComplex.homologyMap (evaluated R T hr v₀ ≫ to_origin R T)
          (GA.dimE T.lab Finset.univ)).hom
          (unshift (d := d) (GA.dimE T.lab Finset.univ) (twistedChains T R ∅ ∅ (fullSupport X)) x) =
        evaluateCycle q (virtualPushClass T R hT) tr a • v₀ := by
  obtain ⟨x, w, hx, hw, hu⟩ := vertex_representative T hT hq a
  refine ⟨x, w, hx, hw, fun v₀ => ?_⟩
  change _ = tr (virtualPushClass T R hT (q.symm a)) • v₀
  rw [hu, unshift_push]
  exact augmentation_scalar T hT hr tr ht _ v₀

open ImplicitAtlas.Impl.Full.XP.Completion.UniversalFunctional.VectorClassImpl

omit [DecidableEq κ] in
/-- With empty index, evaluation on any basis vector is an isomorphism of
chain complexes: the acting group is trivial and the dual factor has rank one. -/
theorem fixed_eval_iso [IsEmpty κ] (L : GA.Labels.{0,0} κ)
    (C : ChainComplex (ModuleCat.{0} R) ℕ) (ρ : GA.Gamma L Finset.univ → (C ⟶ C))
    (h1 : ρ 1 = 𝟙 C) (b : R ≃ₗ[R] GA.ObsLine L Finset.univ R) :
    IsIso (fixedEval R L Finset.univ C ρ (b 1)) := by
  let φ := b.symm.toLinearMap
  have hφ : ∀ t : GA.ObsLine L Finset.univ R, φ t • b 1 = t := by
    intro t
    rw [← map_smul, smul_eq_mul, mul_one]
    exact b.apply_symm_apply t
  haveI : ∀ m, IsIso ((fixedEval R L Finset.univ C ρ (b 1)).f m) := by
    intro m
    let f := (fixedEval R L Finset.univ C ρ (b 1)).f m
    let val := fixedVal R L Finset.univ C ρ m
    have hval (x : (fixedChains R L Finset.univ C ρ).X m) :
        val x = (f.hom x) ⊗ₜ[R] φ := tensor_decomp R L Finset.univ (b 1) φ hφ _ _
    haveI : Mono f := (ModuleCat.mono_iff_injective _).mpr (by
      intro x y h
      apply fixedVal_injective R L Finset.univ C ρ m
      exact (hval x).trans ((congrArg (fun z => z ⊗ₜ[R] φ) h).trans (hval y).symm))
    haveI : Epi f := (ModuleCat.epi_iff_surjective _).mpr (by
      intro x
      have hm : (x ⊗ₜ[R] φ) ∈ LinearMap.range val := by
        unfold val
        rw [fixedVal_range]
        intro g
        rw [Subsingleton.elim g 1, diagonal_one R L _ C ρ h1]
        rfl
      obtain ⟨z, hz⟩ := hm
      refine ⟨z, ?_⟩
      change Twisted.contract R _ (b 1) (C.X m) (val z) = x
      rw [hz, Twisted.contract_tmul, show φ (b 1) = 1 from b.symm_apply_apply 1, one_smul])
    exact isIso_of_mono_of_epi f
  exact HomologicalComplex.Hom.isIso_of_components _

theorem evaluated_iso [IsEmpty κ] (hr : T.charts.reg ∅ = Set.univ)
    (b : R ≃ₗ[R] GA.ObsLine T.lab Finset.univ R) :
    IsIso (evaluated R T hr (b 1)) := by
  haveI := fixed_eval_iso T.lab _ (deformChainAct T R ∅ ∅ (fullSupport X))
    (deformChainAct_one T R ∅ ∅ (fullSupport X)) b
  change IsIso (fixedEval R T.lab Finset.univ _
    (deformChainAct T R ∅ ∅ (fullSupport X)) (b 1) ≫ (zero_pair R T hr (fullSupport X)).inv)
  infer_instance

variable (R) in
def from_origin [IsEmpty κ] (x : X) :
    vectorPair R T.lab Finset.univ ⟶ HA.singularPair R (fullSupport X).1ᶜ :=
  HA.pairMap R _ _ (ContinuousMap.const _ x)
    (fun {v} hv => False.elim (hv (Subsingleton.elim v 0)))

theorem from_to_origin [IsEmpty κ] (x : X) :
    from_origin R T x ≫ to_origin R T = 𝟙 _ := by
  unfold from_origin to_origin
  rw [HA.pairMap_comp, ← HA.pairMap_id R _ (fun _ h => h)]
  exact RelativePartial.pairCongr (fun _ => Subsingleton.elim _ _)

theorem simplex_point [IsEmpty κ] (σ : C(HA.stdSimplex 0, X)) (r₀ : R) :
    ∃ x : X, ∃ z : (vectorPair R T.lab Finset.univ).X 0,
      ((from_origin R T x).f 0).hom z =
        ((HA.singularPairProj R (fullSupport X).1ᶜ).f 0).hom
          (Finsupp.single σ r₀ : HA.singularChain R X 0) := by
  let v := (0 : GA.E T.lab Finset.univ)
  let τ := ContinuousMap.const (HA.stdSimplex 0) v
  let u : HA.stdSimplex 0 := ⟨fun _ => 1, by change ∑ _i : Fin 1, (1 : NNReal) = 1; simp⟩
  let x := σ u
  let f := ContinuousMap.const (GA.E T.lab Finset.univ) x
  have h : Set.MapsTo f {v}ᶜ (fullSupport X).1ᶜ :=
    fun {w} hw => False.elim (hw (Subsingleton.elim _ _))
  refine ⟨x, ((HA.singularPairProj R {v}ᶜ).f 0).hom
    (Finsupp.single τ r₀ : HA.singularChain R _ 0), ?_⟩
  have e : f.comp τ = σ := by
    ext a
    have ha : a = u := by
      apply Subtype.ext
      funext i
      have hsum : ∑ i : Fin 1, a.val i = 1 := a.property
      change Fin 1 at i
      have hi : i = 0 := Subsingleton.elim i 0
      rw [hi]
      simpa [u] using hsum
    exact congrArg σ ha.symm
  have eq := ConcreteCategory.congr_hom
    (congrArg (fun m => m.f 0) (HA.pairMap_proj R _ _ f h))
    (Finsupp.single τ r₀ : HA.singularChain R _ 0)
  have eq' : (((HA.singularFunctor R).map (X := TopCat.of (GA.E T.lab Finset.univ))
      (Y := TopCat.of X) f).f 0).hom (Finsupp.single τ r₀ : HA.singularChain R _ 0) =
      (Finsupp.single σ r₀ : HA.singularChain R X 0) := by
    rw [← e]
    unfold HA.singularFunctor
    show Finsupp.lmapDomain R R _ (Finsupp.single τ r₀) = _
    rw [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
    rfl
  exact eq.trans (congrArg (((HA.singularPairProj R (fullSupport X).1ᶜ).f 0).hom) eq')

theorem H0_points [IsEmpty κ] (b : R ≃ₗ[R] GA.ObsLine T.lab Finset.univ R)
    (z : (HA.singularPair R (fullSupport X).1ᶜ).homology (GA.dimE T.lab Finset.univ)) :
    z ∈ Submodule.span R (Set.range (fun x : X =>
      (HomologicalComplex.homologyMap (from_origin R T x)
        (GA.dimE T.lab Finset.univ)).hom (b 1))) := by
  suffices h : ∀ (m : ℕ) (_ : m = 0)
      (b : R ≃ₗ[R] (vectorPair R T.lab Finset.univ).homology m)
      (z : (HA.singularPair R (fullSupport X).1ᶜ).homology m),
      z ∈ Submodule.span R (Set.range (fun x : X =>
        (HomologicalComplex.homologyMap (from_origin R T x) m).hom (b 1))) from
    h _ (by simp [GA.dimE, show (Finset.univ : Finset κ) = ∅ from Subsingleton.elim _ _]) b z
  rintro _ rfl b z
  let C := HA.singularPair R (fullSupport X).1ᶜ
  let D := vectorPair R T.lab Finset.univ
  let f := ((HA.singularPairProj R (fullSupport X).1ᶜ).f 0).hom
  obtain ⟨y, rfl⟩ := exists_rep R C 0 z
  obtain ⟨w, hw⟩ := (ModuleCat.epi_iff_surjective ((HA.singularPairProj R
    (fullSupport X).1ᶜ).f 0)).mp inferInstance ((C.iCycles 0).hom y)
  change (C(HA.stdSimplex 0, X) →₀ R) at w
  change f w = (C.iCycles 0).hom y at hw
  have cycle₀ (D : ChainComplex (ModuleCat.{0} R) ℕ) (x : D.X 0) :
      ∃ z, (D.iCycles 0).hom z = x := by
    apply exists_cycle
    rw [D.shape _ _ (by simp [ComplexShape.down_Rel])]
    rfl
  induction w using Finsupp.induction_linear generalizing y with
  | h0 =>
    have hy : y = 0 := iCycles_inj R C 0 (by rw [← hw, map_zero, map_zero])
    rw [hy, map_zero]
    exact Submodule.zero_mem _
  | hadd a a' ha ha' =>
    obtain ⟨v, hv⟩ := cycle₀ C (f a)
    obtain ⟨v', hv'⟩ := cycle₀ C (f a')
    have hy : y = v + v' := iCycles_inj R C 0 (by rw [← hw, map_add, map_add, hv, hv'])
    rw [hy, map_add]
    exact Submodule.add_mem _ (ha v hv.symm) (ha' v' hv'.symm)
  | hsingle σ r₀ =>
    obtain ⟨x, t, ht⟩ := simplex_point T σ r₀
    obtain ⟨w, hw'⟩ := cycle₀ D t
    have hy : y = (HomologicalComplex.cyclesMap (from_origin R T x) 0).hom w := by
      apply iCycles_inj R C 0
      rw [← hw, map_cycle, hw', ht]
    obtain ⟨a, ha⟩ := b.surjective ((D.homologyπ 0).hom w)
    have he : (D.homologyπ 0).hom w = a • b 1 := by rw [← map_smul, smul_eq_mul, mul_one, ha]
    rw [hy, ← map_class, he, map_smul]
    exact Submodule.smul_mem _ a (Submodule.subset_span ⟨x, rfl⟩)

open ImplicitAtlas.Full.VA.Offset in
theorem offset_iso (d m : ℤ) (C : ChainComplex (ModuleCat.{0} R) ℕ) :
    IsIso (Offset.map d m (𝟙 C)) := by
  haveI : ∀ q, IsIso ((Offset.map d m (𝟙 C)).f q) := by
    intro q
    change IsIso (component d m (𝟙 C) q)
    by_cases h : q ≤ m
    · rw [component, dif_pos h, HomologicalComplex.id_f]
      infer_instance
    · have hs := HA.regrade_isZero_of_lt R (d+m) (d+q) C (by omega)
      have ht := HA.regrade_isZero_of_lt R m q C (by omega)
      rw [hs.eq_of_src (component d m (𝟙 C) q) (hs.iso ht).hom]
      infer_instance
  exact HomologicalComplex.Hom.isIso_of_components _

def unshiftEquiv (d : ℤ) (m : ℕ) (C : ChainComplex (ModuleCat.{0} R) ℕ) :
    ↥(((HA.regradeFunctor R (d+m)).obj C).homology d) ≃ₗ[R] C.homology m := by
  haveI := offset_iso d m C
  let e := (translateHomologyIso ((HA.regradeFunctor R (d+m)).obj C) d).symm ≪≫
    (HomologicalComplex.homologyFunctor _ _ 0).mapIso (asIso (Offset.map d m (𝟙 C))) ≪≫
      (C.extendHomologyIso (chainIndex m) (show (chainIndex (m : ℤ)).f m = 0 from sub_self _))
  exact e.toLinearEquiv

theorem unshift_equiv_apply (m : ℕ) (C : ChainComplex (ModuleCat.{0} R) ℕ)
    (x : ((HA.regradeFunctor R (d+m)).obj C).homology d) :
    unshiftEquiv d m C x = unshift (d := d) m C x := rfl

/-- The empty-atlas form of the duality map used in Lemma 5.2.6.
Choose a generator of the obstruction orientation line to express H₀. -/
def ordinary [IsEmpty κ] (hr : T.charts.reg ∅ = Set.univ)
    {G : HA.KComplex R X}
    (q : ((virtualRel T R hT).obj (fullSupport X)).homology d ≃ₗ[R] HA.compactCechH G d)
    (b : R ≃ₗ[R] GA.ObsLine T.lab Finset.univ R) :
    HA.compactCechH G d ≃ₗ[R]
      (HA.singularPair R (fullSupport X).1ᶜ).homology (GA.dimE T.lab Finset.univ) := by
  haveI := vertex_iso T hT (fullSupport X)
  haveI := evaluated_iso T hr b
  let f := HA.vertexIncl (relDiagram T R hT (fullSupport X)) ∅
  let V := (HomologicalComplex.homologyFunctor _ _ d).mapIso (asIso f)
  let E := (HomologicalComplex.homologyFunctor _ _ (GA.dimE T.lab Finset.univ)).mapIso
    (asIso (evaluated R T hr (b 1)))
  exact q.symm.trans (V.toLinearEquiv.symm.trans
    ((unshiftEquiv d _ (twistedChains T R ∅ ∅ (fullSupport X))).trans E.toLinearEquiv))

theorem ordinary_trace [IsEmpty κ] (hr : T.charts.reg ∅ = Set.univ)
    {G : HA.KComplex R X}
    (q : ((virtualRel T R hT).obj (fullSupport X)).homology d ≃ₗ[R] HA.compactCechH G d)
    (b : R ≃ₗ[R] GA.ObsLine T.lab Finset.univ R)
    (tr : (vectorMinus R T.lab Finset.univ).homology 0 →ₗ[R] R)
    (ht : IsObstructionTrace R T.lab tr) (a : HA.compactCechH G d) :
    (HomologicalComplex.homologyMap (to_origin R T) (GA.dimE T.lab Finset.univ)).hom
        (ordinary T hT hr q b a) =
      b (evaluateCycle q (virtualPushClass T R hT) tr a) := by
  haveI := vertex_iso T hT (fullSupport X)
  let f := HA.vertexIncl (relDiagram T R hT (fullSupport X)) ∅
  let V := (HomologicalComplex.homologyFunctor _ _ d).mapIso (asIso f)
  let x := V.toLinearEquiv.symm (q.symm a)
  have hx : (HomologicalComplex.homologyMap f d).hom x = q.symm a :=
    V.toLinearEquiv.apply_symm_apply _
  have h := augmentation_scalar T hT hr tr ht
    (unshift (d := d) _ (twistedChains T R ∅ ∅ (fullSupport X)) x) (b 1)
  rw [HomologicalComplex.homologyMap_comp, ← unshift_push, ← push_vertex] at h
  change _ = tr (virtualPushClass T R hT ((HomologicalComplex.homologyMap f d).hom x)) • b 1 at h
  rw [hx, ← map_smul, smul_eq_mul, mul_one] at h
  exact h

section Points

variable [IsEmpty κ] (hr : T.charts.reg ∅ = Set.univ)
    {G : HA.KComplex R X}
    (q : ((virtualRel T R hT).obj (fullSupport X)).homology d ≃ₗ[R] HA.compactCechH G d)
    (b : R ≃ₗ[R] GA.ObsLine T.lab Finset.univ R)

/-- Compact Čech class of the singular point generator via the comparison q. -/
def dualPoint (x : X) : HA.compactCechH G d :=
  (ordinary T hT hr q b).symm
    ((HomologicalComplex.homologyMap (from_origin R T x) (GA.dimE T.lab Finset.univ)).hom (b 1))

theorem dualPoint_value (tr : (vectorMinus R T.lab Finset.univ).homology 0 →ₗ[R] R)
    (ht : IsObstructionTrace R T.lab tr) (x : X) :
    evaluateCycle q (virtualPushClass T R hT) tr (dualPoint T hT hr q b x) = 1 := by
  apply b.injective
  rw [← ordinary_trace T hT hr q b tr ht, dualPoint, LinearEquiv.apply_symm_apply]
  have hm := HomologicalComplex.homologyMap_comp (from_origin R T x) (to_origin R T)
    (GA.dimE T.lab Finset.univ)
  rw [from_to_origin, HomologicalComplex.homologyMap_id] at hm
  exact congrArg (fun f => f.hom (b 1)) hm.symm

theorem dualPoint_span (a : HA.compactCechH G d) :
    a ∈ Submodule.span R (Set.range (dualPoint T hT hr q b)) := by
  let e := ordinary T hT hr q b
  let S := Submodule.span R (Set.range (dualPoint T hT hr q b))
  have h : Submodule.span R (Set.range (fun x : X =>
        (HomologicalComplex.homologyMap (from_origin R T x)
          (GA.dimE T.lab Finset.univ)).hom (b 1))) ≤ S.comap e.symm.toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨x, rfl⟩
    exact Submodule.subset_span (Set.mem_range_self x (f := dualPoint T hT hr q b))
  have he : e.symm (e a) ∈ S := h (H0_points T b (e a))
  rwa [LinearEquiv.symm_apply_apply] at he

end Points

end Vertex

/-- Pardon, Lemma 5.2.6 in the regular section setup. There is a spanning
family of classes indexed by the zero set on which the given functional is one.
They are the comparison images of the normalized singular point classes. -/
theorem section_points (hs : VFC.regular s) {R : Type} [CommRing R]
    {O : GA.OrientationSystem ↥(VFC.zeros s) R} {e : GA.ChartIdentification A.toGA R O}
    {h : GA.UnitsAt A.toGA.lab R}
    {v : HA.compactCechH (orientationComplex O A.toGA.boundary) ((n : ℤ) - r) →ₗ[R] R}
    (hv : IsVFCWith A.toGA R h O e v) :
    ∃ p : ↥(VFC.zeros s) → HA.compactCechH (orientationComplex O A.toGA.boundary) ((n : ℤ) - r),
      (∀ x, v (p x) = 1) ∧ ∀ a, a ∈ Submodule.span R (Set.range p) := by
  obtain ⟨h₀, u, j, q, tr, hj, hq, ht, rfl⟩ := hv.2.2 ∅ (empty_covers s A hs)
  let S := (↑(∅ : Finset ι) : Set ι)
  letI : IsEmpty ↥S := ⟨fun i => Finset.not_mem_empty _ i.property⟩
  let T := A.toGA.restrict S h₀
  let hT := unitsAt_restrict A.toGA S h₀ R h
  have hr : T.charts.reg ∅ = Set.univ := regular_zero_chart s (toThickening A.datum) hs
  obtain ⟨b⟩ := ImplicitAtlas.Full.GA.Impl.LineRank.obs_rank R T.lab Finset.univ
  exact ⟨dualPoint T hT hr q b, dualPoint_value T hT hr q b tr ht, dualPoint_span T hT hr q b⟩



section Orders

open ImplicitAtlas.Full.XP.CechOpenBasics

variable {X R : Type} [TopologicalSpace X] [CommRing R]
    {F G H : HA.OpenModule R X}
    (pair : ∀ U : Opens X, F.obj U →ₗ[R] G.obj U →ₗ[R] H.obj U)
    {p q m : ℕ} (hm : p + q = m)

variable (hpair : ∀ (U W : Opens X) (h : W ≤ U) (x : F.obj U) (y : G.obj U),
      (H.res U W h).hom (pair U x y) = pair W ((F.res U W h).hom x) ((G.res U W h).hom y))

theorem alt_ext {V : HA.OpenCechCover X} [LinearOrder V.ι]
    {c d : HA.CechCochains H V m} (hc : c ∈ HA.cechAlt H V m)
    (hd : d ∈ HA.cechAlt H V m) (he : ∀ t, StrictMono t → c t = d t) : c = d := by
  funext t
  by_cases ht : Function.Injective t
  · have hs : StrictMono (t ∘ Tuple.sort t) :=
      (Tuple.monotone_sort t).strictMono_of_injective (ht.comp (Tuple.sort t).injective)
    have h1 := hc.2 (Tuple.sort t) t
    rw [he _ hs, hd.2] at h1
    have h2 := congrArg (fun y => ((Equiv.Perm.sign (Tuple.sort t) : ℤˣ) : ℤ) • y) h1
    simp only [smul_smul, ← Units.val_mul, Int.units_mul_self, Units.val_one, one_smul] at h2
    exact h2.symm
  · rw [hc.1 t ht, hd.1 t ht]

variable {A : Opens X} (V : PairCover X A)
    (a : HA.CechCochains F V.cover p) (ha : a ∈ relCocycles F V.forget p)
    (b : HA.CechCochains G V.cover q) (hb : b ∈ relCocycles G V q)

include ha hb hpair in
theorem ordered_mem [LinearOrder V.cover.ι] :
    Data.cupAlt pair V.cover hm a b ∈ relCocycles H V m :=
  ⟨⟨Data.cupAlt_mem pair V.cover hm a b, Data.cupAlt_cocycle pair V.cover hm a b
    hpair ha.1.2 hb.1.2⟩, Data.cupAlt_vanishing pair V.cover hm a b V.sub hb.2⟩

def doubleCover : PairCover X A where
  cover := {
    ι := V.cover.ι ⊕ₗ V.cover.ι
    set := fun i => V.cover.set (Sum.elim id id (ofLex i))
    covers := fun x => by
      obtain ⟨i, hi⟩ := V.cover.covers x
      exact ⟨toLex (Sum.inl i), hi⟩ }
  sub := {i | Sum.elim id id (ofLex i) ∈ V.sub}
  sub_le := fun i hi => V.sub_le _ hi
  sub_covers := fun x hx => by
    obtain ⟨i, hi, hix⟩ := V.sub_covers x hx
    exact ⟨toLex (Sum.inl i), hi, hix⟩

def foldCover : PairCoverMap (ContinuousMap.id X) V (doubleCover V) :=
  ⟨fun i => Sum.elim id id (ofLex i), fun _ _ h => h, fun _ h => h⟩

def foldOpen : PairCoverMap (ContinuousMap.id X) V.forget (doubleCover V).forget :=
  ⟨(foldCover V).toFun, fun _ _ h => h, fun _ h => h⟩

theorem sum_orders {I J : Type} (l : LinearOrder I) (r : LinearOrder J) :
    ∃ (o : LinearOrder (I ⊕ₗ J)),
      @StrictMono I (I ⊕ₗ J) l.toPreorder o.toPreorder (fun i : I => toLex (Sum.inl i : I ⊕ J)) ∧
      @StrictMono J (I ⊕ₗ J) r.toPreorder o.toPreorder (fun i : J => toLex (Sum.inr i : I ⊕ J)) := by
  exact ⟨inferInstance, fun _ _ h => Sum.Lex.inl h, fun _ _ h => Sum.Lex.inr h⟩

def copyCover (side : Bool) : PairCoverMap (ContinuousMap.id X) (doubleCover V) V :=
  match side with
  | false => ⟨fun i => toLex (Sum.inl i), fun _ _ h => h, fun _ h => h⟩
  | true => ⟨fun i => toLex (Sum.inr i), fun _ _ h => h, fun _ h => h⟩

include ha hb hpair in
theorem copy_cup [LinearOrder V.cover.ι] [LinearOrder (doubleCover V).cover.ι] (side : Bool)
    (he : StrictMono (copyCover V side).toFun) :
    (copyCover V side).pull (idCoeff H) m
      (Data.cupAlt pair (doubleCover V).cover hm
        ((foldOpen V).pull (idCoeff F) p a) ((foldCover V).pull (idCoeff G) q b)) =
      Data.cupAlt pair V.cover hm a b := by
  have hc := ordered_mem pair hm hpair (doubleCover V) _
    ((foldOpen V).pull_cocycles (idCoeff F) p a ha) _
    ((foldCover V).pull_cocycles (idCoeff G) q b hb)
  refine alt_ext ((copyCover V side).pull_cocycles (idCoeff H) m _ hc).1.1
    (Data.cupAlt_mem pair V.cover hm a b) (fun t ht => ?_)
  rw [Data.cupAlt_strictMono pair V.cover hm a b t ht]
  let k := copyCover V side
  let a' := (foldOpen V).pull (idCoeff F) p a
  let b' := (foldCover V).pull (idCoeff G) q b
  have eq := Data.cupAlt_strictMono pair (doubleCover V).cover hm a' b'
    (k.toFun ∘ t) (he.comp ht)
  change (H.res (HA.cechPatch (doubleCover V).cover (k.toFun ∘ t)) (HA.cechPatch V.cover t) _).hom
    (Data.cupAlt pair (doubleCover V).cover hm a' b' (k.toFun ∘ t)) = _
  rw [eq]
  dsimp only [k, a', b', Data.cupRaw, pull]
  let P := HA.cechPatch V.cover t
  let Q := HA.cechPatch V.cover (t ∘ frontFace hm)
  let W := HA.cechPatch V.cover (t ∘ backFace hm)
  have hQ : P ≤ Q := fun _ hx i => hx (frontFace hm i)
  have hW : P ≤ W := fun _ hx i => hx (backFace hm i)
  cases side <;>
    change (H.res P P le_rfl).hom (pair P
      ((F.res Q P hQ).hom ((F.res Q Q le_rfl).hom (a (t ∘ frontFace hm))))
      ((G.res W P hW).hom ((G.res W W le_rfl).hom (b (t ∘ backFace hm))))) = _ <;>
    rw [H.res_self_apply, F.res_self_apply, G.res_self_apply]

def cupClass (l : LinearOrder V.cover.ι) : RelCechH H A m :=
  relClass H A m V _ (ordered_mem pair hm hpair V a ha b hb)

include ha hb hpair in
theorem cup_order (l r : LinearOrder V.cover.ι) :
    cupClass pair hm hpair V a ha b hb l = cupClass pair hm hpair V a ha b hb r := by
  obtain ⟨o, hl, hr⟩ := sum_orders l r
  letI : LinearOrder (doubleCover V).cover.ι := o
  let c := Data.cupAlt pair (doubleCover V).cover hm
        ((foldOpen V).pull (idCoeff F) p a) ((foldCover V).pull (idCoeff G) q b)
  have hc : c ∈ relCocycles H (doubleCover V) m := ordered_mem pair hm hpair (doubleCover V) _
    ((foldOpen V).pull_cocycles (idCoeff F) p a ha) _
    ((foldCover V).pull_cocycles (idCoeff G) q b hb)
  have e (s : LinearOrder V.cover.ι) (i : Bool) (h : StrictMono (copyCover V i).toFun) :
      cupClass pair hm hpair V a ha b hb s = relClass H A m (doubleCover V) c hc := by
    rw [← Data.relClass_pull (copyCover V i) c hc]
    exact congrArg Submodule.Quotient.mk
      (Subtype.ext (congrArg (relIn H A m V) (copy_cup pair hm hpair V a ha b hb i h).symm))
  exact (e l false hl).trans (e r true hr).symm

include ha hb in
theorem cupAlt_mono [LinearOrder V.cover.ι] (t : Fin (m+1) → V.cover.ι)
    (ht : Monotone t) :
    Data.cupAlt pair V.cover hm a b t = Data.cupRaw pair V.cover hm a b t := by
  by_cases hi : Function.Injective t
  · exact Data.cupAlt_strictMono pair V.cover hm a b _ (ht.strictMono_of_injective hi)
  rw [Data.cupAlt_apply, if_neg hi]
  unfold Data.cupRaw pull
  by_cases hf : Function.Injective (t ∘ frontFace hm)
  · have hg : ¬ Function.Injective (t ∘ backFace hm) := by
      intro hb'
      apply hi
      apply StrictMono.injective
      apply Fin.strictMono_iff_lt_succ.mpr
      intro i
      by_cases h : i.val < p
      · have hs := (ht.comp (show Monotone (frontFace hm) from fun _ _ h => h)).strictMono_of_injective hf
        let j : Fin p := ⟨i.val, h⟩
        exact hs (Fin.castSucc_lt_succ j)
      · have hl : Monotone (backFace hm) :=
          fun _ _ h => Nat.add_le_add_left h _
        have hs := (ht.comp hl).strictMono_of_injective hb'
        let j : Fin q := ⟨i.val - p, by omega⟩
        have k := hs (Fin.castSucc_lt_succ j)
        have e₁ : backFace hm j.castSucc = i.castSucc := Fin.ext (by simp [j, backFace]; omega)
        have e₂ : backFace hm j.succ = i.succ := Fin.ext (by simp [j, backFace]; omega)
        simp only [Function.comp_apply, e₁, e₂] at k
        exact k
    rw [hb.1.1.1 _ hg, map_zero, map_zero]
  · rw [ha.1.1.1 _ hf, map_zero, map_zero, LinearMap.zero_apply]

variable {W : PairCover X A} (f : PairCoverMap (ContinuousMap.id X) V W)

def forgetMap : PairCoverMap (ContinuousMap.id X) V.forget W.forget :=
  ⟨f.toFun, f.le, fun _ h => h⟩

include hpair ha hb in
theorem cup_refine_mono [LinearOrder V.cover.ι] [LinearOrder W.cover.ι] (hf : Monotone f.toFun) :
    f.pull (idCoeff H) m (Data.cupAlt pair V.cover hm a b) =
      Data.cupAlt pair W.cover hm ((forgetMap V f).pull (idCoeff F) p a)
        (f.pull (idCoeff G) q b) := by
  refine alt_ext (f.pull_cocycles (idCoeff H) m _ (ordered_mem pair hm hpair V a ha b hb)).1.1
    (Data.cupAlt_mem pair W.cover hm _ _) (fun t ht => ?_)
  rw [Data.cupAlt_strictMono pair W.cover hm _ _ _ ht]
  let P := HA.cechPatch V.cover (f.toFun ∘ t)
  let Q := HA.cechPatch W.cover t
  have h : Q ≤ P := fun _ hx i => f.le _ (hx i)
  change (H.res P Q h).hom (Data.cupAlt pair V.cover hm a b (f.toFun ∘ t)) = _
  rw [cupAlt_mono pair hm V a ha b hb _ (hf.comp ht.monotone)]
  unfold Data.cupRaw pull
  rw [hpair]
  exact congrArg₂ (fun x y => pair Q x y)
    ((F.res_res_apply _ _ _).trans (F.res_res_apply _ _ _).symm)
    ((G.res_res_apply _ _ _).trans (G.res_res_apply _ _ _).symm)

theorem order_refinement {I J : Type} [LinearOrder I] (u : J → I) :
    ∃ (s : LinearOrder J), @Monotone J I s.toPreorder _ u := by
  letI : LinearOrder J := IsWellOrder.linearOrder WellOrderingRel
  let g : J → I ×ₗ J := fun i => toLex (u i, i)
  refine ⟨LinearOrder.lift' g (fun _ _ h => congrArg (fun a => (ofLex a).2) h), ?_⟩
  intro i j h
  change toLex (u i, i) ≤ toLex (u j, j) at h
  exact (Prod.Lex.le_iff.mp h).elim le_of_lt (fun u => le_of_eq u.1)

include hpair ha hb in
theorem cup_refine (l : LinearOrder V.cover.ι) (r : LinearOrder W.cover.ι) :
    cupClass pair hm hpair V a ha b hb l =
      cupClass pair hm hpair W _ ((forgetMap V f).pull_cocycles (idCoeff F) p a ha)
        _ (f.pull_cocycles (idCoeff G) q b hb) r := by
  obtain ⟨s, hf⟩ := order_refinement f.toFun
  rw [cup_order pair hm hpair W _ _ _ _ r s]
  unfold cupClass
  rw [← Data.relClass_pull f]
  exact congrArg Submodule.Quotient.mk
    (Subtype.ext (congrArg (relIn H A m W) (cup_refine_mono pair hm hpair V a ha b hb f hf)))

end Orders

section Leibniz

open ImplicitAtlas.Full.HA ImplicitAtlas.Full.XP.CechOpenBasics Data

variable {X R : Type} [TopologicalSpace X] [CommRing R]
    {F G H : HA.OpenModule R X}
    (pair : ∀ U : Opens X, F.obj U →ₗ[R] G.obj U →ₗ[R] H.obj U)
    (V : HA.OpenCechCover X) {p q m : ℕ} (hm : p + q = m)
    (a : HA.CechCochains F V p) (b : HA.CechCochains G V q) [LinearOrder V.ι]
variable (hpair : ∀ (U W : Opens X) (h : W ≤ U) (x : F.obj U) (y : G.obj U),
  (H.res U W h).hom (pair U x y) = pair W ((F.res U W h).hom x) ((G.res U W h).hom y))
include hpair

/-- The face split from Data.cupD_strictMono with both coboundary terms
retained. In particular the meeting vertex contributes opposite signs. -/
theorem cup_leibniz (t : Fin (m+2) → V.ι) (ht : StrictMono t) :
    HA.cechD H V m (cupAlt pair V hm a b) t =
      cupAlt pair V (show p+1+q = m+1 by omega) (HA.cechD F V p a) b t +
      ((-1 : ℤ)^p) • cupAlt pair V (show p+(q+1) = m+1 by omega) a (HA.cechD G V q b) t := by
  rw [cupAlt_strictMono pair V _ (HA.cechD F V p a) b t ht,
    cupAlt_strictMono pair V _ a (HA.cechD G V q b) t ht]
  rw [cechD_apply]
  have hface : ∀ i : Fin (m+2), pull H V (cupAlt pair V hm a b) t i.succAbove =
      pair (HA.cechPatch V t) (pull F V a t (i.succAbove ∘ frontFace hm))
        (pull G V b t (i.succAbove ∘ backFace hm)) := by
    intro i
    have hi : StrictMono (t ∘ i.succAbove) := ht.comp (Fin.strictMono_succAbove i)
    have h0 := cupAlt_strictMono pair V hm a b _ hi
    unfold pull
    rw [h0]
    unfold cupRaw pull
    rw [hpair]
    refine congrArg₂ (fun x y => pair (HA.cechPatch V t) x y) ?_ ?_
    · exact F.res_res_apply _ _ _
    · exact G.res_res_apply _ _ _
  simp only [hface]
  subst hm
  have hn : (p+1) + (q+1) = p+q+2 := by omega
  let F' : Fin (p+2) → Fin (p+q+2) := fun k => ⟨k.val, by omega⟩
  let B'' : Fin (q+2) → Fin (p+q+2) := fun k => ⟨p + k.val, by omega⟩
  let F0 : Fin (p+1) → Fin (p+q+2) := fun k => ⟨k.val, by omega⟩
  let B' : Fin (q+1) → Fin (p+q+2) := fun k => ⟨p + 1 + k.val, by omega⟩
  have hlast : F' ∘ (Fin.last (p+1)).succAbove = F0 := by
    funext k
    apply Fin.ext
    simp only [Function.comp_apply, Fin.succAbove_last, F', F0, Fin.coe_castSucc]
  have hzero : B'' ∘ (0 : Fin (q+2)).succAbove = B' := by
    funext k
    apply Fin.ext
    simp only [Function.comp_apply, Fin.zero_succAbove, B'', B', Fin.val_succ]
    omega
  have da' : ∑ i : Fin (p+1), ((-1 : ℤ) ^ (i : ℕ)) • pull F V a t (F' ∘ i.castSucc.succAbove) =
      pull F V (HA.cechD F V p a) t F' - ((-1 : ℤ) ^ (p+1)) • pull F V a t F0 := by
    rw [eq_sub_iff_add_eq, res_cechD]
    conv_rhs => rw [Fin.sum_univ_castSucc, hlast]
    simp only [Fin.coe_castSucc, Fin.val_last]
  have db' : ∑ j : Fin (q+1), ((-1 : ℤ) ^ ((j : ℕ) + 1)) •
      pull G V b t (B'' ∘ j.succ.succAbove) =
      pull G V (HA.cechD G V q b) t B'' - pull G V b t B' := by
    rw [eq_sub_iff_add_eq, res_cechD]
    conv_rhs => rw [Fin.sum_univ_succ, hzero]
    simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_succ]
    exact add_comm _ _
  rw [← Fin.sum_congr' _ hn, Fin.sum_univ_add]
  have s1 : ∀ i : Fin (p+1),
      ((-1 : ℤ) ^ ((Fin.cast hn (Fin.castAdd (q+1) i) : Fin (p+q+2)) : ℕ)) •
        pair (HA.cechPatch V t)
          (pull F V a t ((Fin.cast hn (Fin.castAdd (q+1) i)).succAbove ∘ frontFace rfl))
          (pull G V b t ((Fin.cast hn (Fin.castAdd (q+1) i)).succAbove ∘ backFace rfl)) =
      (pair (HA.cechPatch V t)).flip (pull G V b t B')
        (((-1 : ℤ) ^ (i : ℕ)) • pull F V a t (F' ∘ i.castSucc.succAbove)) := by
    intro i
    have hv : ((Fin.cast hn (Fin.castAdd (q+1) i) : Fin (p+q+2)) : ℕ) = i.val := rfl
    have e1 : (Fin.cast hn (Fin.castAdd (q+1) i)).succAbove ∘ frontFace (rfl : p + q = p + q) =
        F' ∘ i.castSucc.succAbove := by
      funext k
      apply Fin.ext
      simp only [Function.comp_apply, succAbove_val, frontFace, F', hv, Fin.coe_castSucc]
    have e2 : (Fin.cast hn (Fin.castAdd (q+1) i)).succAbove ∘ backFace (rfl : p + q = p + q) =
        B' := by
      funext k
      apply Fin.ext
      simp only [Function.comp_apply, succAbove_val, backFace, B', hv]
      have := i.isLt
      split_ifs <;> omega
    rw [e1, e2, hv, map_zsmul, LinearMap.flip_apply]
  have s2 : ∀ j : Fin (q+1),
      ((-1 : ℤ) ^ ((Fin.cast hn (Fin.natAdd (p+1) j) : Fin (p+q+2)) : ℕ)) •
        pair (HA.cechPatch V t)
          (pull F V a t ((Fin.cast hn (Fin.natAdd (p+1) j)).succAbove ∘ frontFace rfl))
          (pull G V b t ((Fin.cast hn (Fin.natAdd (p+1) j)).succAbove ∘ backFace rfl)) =
      ((-1 : ℤ) ^ p) • pair (HA.cechPatch V t) (pull F V a t F0)
        (((-1 : ℤ) ^ ((j : ℕ) + 1)) • pull G V b t (B'' ∘ j.succ.succAbove)) := by
    intro j
    have hv : ((Fin.cast hn (Fin.natAdd (p+1) j) : Fin (p+q+2)) : ℕ) = p + 1 + j.val := rfl
    have e1 : (Fin.cast hn (Fin.natAdd (p+1) j)).succAbove ∘ frontFace (rfl : p + q = p + q) =
        F0 := by
      funext k
      apply Fin.ext
      simp only [Function.comp_apply, succAbove_val, frontFace, F0, hv]
      have := k.isLt
      split_ifs <;> omega
    have e2 : (Fin.cast hn (Fin.natAdd (p+1) j)).succAbove ∘ backFace (rfl : p + q = p + q) =
        B'' ∘ j.succ.succAbove := by
      funext k
      apply Fin.ext
      simp only [Function.comp_apply, succAbove_val, backFace, B'', hv, Fin.val_succ]
      split_ifs <;> omega
    rw [e1, e2, hv, map_zsmul, smul_smul, ← pow_add]
    congr 2
    omega
  rw [Finset.sum_congr rfl (fun i _ => s1 i), Finset.sum_congr rfl (fun j _ => s2 j),
    ← map_sum, da', ← Finset.smul_sum, ← map_sum, db']
  change _ = pair (HA.cechPatch V t) (pull F V (HA.cechD F V p a) t F') (pull G V b t B') +
    ((-1 : ℤ) ^ p) • pair (HA.cechPatch V t) (pull F V a t F0) (pull G V (HA.cechD G V q b) t B'')
  rw [map_sub, map_zsmul, map_sub, smul_sub, pow_succ, mul_neg_one, neg_smul]
  simp only [LinearMap.flip_apply]
  abel

end Leibniz

section CupExact

open ImplicitAtlas.Full.XP.CechOpenBasics Data
variable {X R : Type} [TopologicalSpace X] [CommRing R]
    {F G H : HA.OpenModule R X}
    (pair : ∀ U : Opens X, F.obj U →ₗ[R] G.obj U →ₗ[R] H.obj U)
    {p q m : ℕ} (hm : p + q = m)
    (hpair : ∀ (U W : Opens X) (h : W ≤ U) (x : F.obj U) (y : G.obj U),
      (H.res U W h).hom (pair U x y) = pair W ((F.res U W h).hom x) ((G.res U W h).hom y))
    {A : Opens X} (V : PairCover X A) [LinearOrder V.cover.ι]
    (a : HA.CechCochains F V.cover p) (b : HA.CechCochains G V.cover q)

include hpair in
theorem cup_exact_left (ha : a ∈ relCoboundaries F V.forget p)
    (hb : b ∈ relCocycles G V q) : cupAlt pair V.cover hm a b ∈ relCoboundaries H V m := by
  cases p with
  | zero =>
    have he : a = 0 := (Submodule.mem_bot R).mp ha
    rw [he, show cupAlt pair V.cover hm (0 : HA.CechCochains F V.cover 0) b = 0 by
      funext t; simp [cupAlt, cupRaw, pull]]
    exact zero_mem _
  | succ p =>
    obtain ⟨u, -, rfl⟩ := ha
    obtain ⟨k, hk, rfl⟩ : ∃ k, p+q = k ∧ m = k+1 := ⟨p+q, rfl, by omega⟩
    refine ⟨cupAlt pair V.cover hk u b, ⟨cupAlt_mem _ _ _ _ _, cupAlt_vanishing _ _ _ _ _ _ hb.2⟩, ?_⟩
    refine alt_ext (cechD_alt H V.cover (cupAlt_mem _ _ _ _ _)) (cupAlt_mem _ _ _ _ _) ?_
    intro t ht
    have hb' : HA.cechD G V.cover q b = 0 := hb.1.2
    rw [cup_leibniz pair V.cover hk u b hpair t ht, hb',
      cupAlt_strictMono pair V.cover _ u _ t ht]
    simp only [cupRaw, pull, Pi.zero_apply, map_zero, smul_zero, add_zero]
    rfl

include hpair in
theorem cup_exact_right (ha : a ∈ relCocycles F V.forget p)
    (hb : b ∈ relCoboundaries G V q) : cupAlt pair V.cover hm a b ∈ relCoboundaries H V m := by
  cases q with
  | zero =>
    have he : b = 0 := (Submodule.mem_bot R).mp hb
    rw [he, show cupAlt pair V.cover hm a (0 : HA.CechCochains G V.cover 0) = 0 by
      funext t; simp [cupAlt, cupRaw, pull]]
    exact zero_mem _
  | succ q =>
    obtain ⟨u, ⟨-, hu⟩, rfl⟩ := hb
    obtain ⟨k, hk, rfl⟩ : ∃ k, p+q = k ∧ m = k+1 := ⟨p+q, rfl, by omega⟩
    refine ⟨((-1 : ℤ)^p) • cupAlt pair V.cover hk a u,
      Submodule.smul_of_tower_mem _ _ ⟨cupAlt_mem _ _ _ _ _, cupAlt_vanishing _ _ _ _ _ _ hu⟩, ?_⟩
    rw [map_zsmul]
    refine alt_ext (Submodule.smul_of_tower_mem _ _ (cechD_alt H V.cover (cupAlt_mem _ _ _ _ _)))
      (cupAlt_mem _ _ _ _ _) ?_
    intro t ht
    have ha' : HA.cechD F V.cover p a = 0 := ha.1.2
    rw [Pi.smul_apply, cup_leibniz pair V.cover hk a u hpair t ht, ha',
      cupAlt_strictMono pair V.cover _ _ u t ht]
    simp only [cupRaw, pull, Pi.zero_apply, map_zero, LinearMap.zero_apply, zero_add, smul_smul,
      ← mul_pow, neg_mul_neg, mul_one, one_pow, one_smul]

end CupExact

section Descent
open scoped Classical DirectSum
variable {X R : Type} [TopologicalSpace X] [CommRing R]
    {F H : HA.OpenModule R X} {A B : Opens X} {p m : ℕ}

/-- Descend a family of cochain maps along the two kinds of relations in the
relative Čech direct sum: individual coboundaries and cover refinements. -/
theorem descend
    (f : ∀ V : PairCover X A, HA.CechCochains F V.cover p →ₗ[R] RelAmbient H B m)
    (hz : ∀ V a, a ∈ relCocycles F V p → f V a ∈ relZ H B m)
    (hb : ∀ V a, a ∈ relCoboundaries F V p → f V a ∈ relB H B m)
    (hn : ∀ V W (g : PairCoverMap (ContinuousMap.id X) V W) a (ha : a ∈ relCocycles F V p),
      (Submodule.Quotient.mk ⟨f W (g.pull (idCoeff F) p a),
        hz W _ (g.pull_cocycles (idCoeff F) p a ha)⟩ : RelCechH H B m) =
        Submodule.Quotient.mk ⟨f V a, hz V a ha⟩) :
    ∃ L : RelCechH F A p →ₗ[R] RelCechH H B m,
      ∀ V a (ha : a ∈ relCocycles F V p),
        L (relClass F A p V a ha) = Submodule.Quotient.mk ⟨f V a, hz V a ha⟩ := by
  let T : RelAmbient F A p →ₗ[R] RelAmbient H B m :=
    DirectSum.toModule R (PairCover X A) _ f
  have app (V : PairCover X A) (a : HA.CechCochains F V.cover p) :
      T (relIn F A p V a) = f V a := DirectSum.toModule_lof (R := R) _ _
  have h₁ : relZ F A p ≤ (relZ H B m).comap T := by
    refine iSup_le fun V => ?_
    rintro _ ⟨x, hx, rfl⟩
    rw [Submodule.mem_comap, app]
    exact hz V _ hx
  have h₂ : relB F A p ≤ (relB H B m).comap T := by
    refine sup_le (iSup_le fun V => ?_) (Submodule.span_le.mpr ?_)
    · rintro _ ⟨x, hx, rfl⟩
      rw [Submodule.mem_comap, app]
      exact hb V _ hx
    · rintro _ ⟨V, W, g, a, ha, rfl⟩
      rw [SetLike.mem_coe, Submodule.mem_comap, map_sub, app, app]
      exact (Submodule.Quotient.eq ((relB H B m).comap (relZ H B m).subtype)).mp (hn V W g a ha)
  refine ⟨HA.subQuotMap T (fun _ h => h₁ h) (fun _ h => h₂ h), ?_⟩
  intro V a ha
  exact congrArg Submodule.Quotient.mk (Subtype.ext (app V a))

end Descent

section Bilinear

open ImplicitAtlas.Full.XP.CechOpenBasics Data
open scoped Classical
variable {X R : Type} [TopologicalSpace X] [CommRing R]
    {F G H : HA.OpenModule R X}
    (pair : ∀ U : Opens X, F.obj U →ₗ[R] G.obj U →ₗ[R] H.obj U)
    {p q m : ℕ} (hm : p + q = m)
    (hpair : ∀ (U W : Opens X) (h : W ≤ U) (x : F.obj U) (y : G.obj U),
      (H.res U W h).hom (pair U x y) = pair W ((F.res U W h).hom x) ((G.res U W h).hom y))

def cupLinear (V : HA.OpenCechCover X) [LinearOrder V.ι] :
    HA.CechCochains F V p →ₗ[R] HA.CechCochains G V q →ₗ[R] HA.CechCochains H V m := by
  refine LinearMap.mk₂ R (fun a b => cupAlt pair V hm a b) ?_ ?_ ?_ ?_
  all_goals
    intros
    funext t
    dsimp only
    rw [cupAlt_apply]
    split_ifs with ht
    · simp only [cupAlt_apply, if_pos ht, cupRaw, pull, Pi.add_apply, Pi.smul_apply, map_add,
        map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_add, smul_comm (_ : ℤ) (_ : R)]
    · simp [cupAlt, ht]

variable {A : Opens X} (V : PairCover X ⊥) (W : PairCover X A)

def commonCup :
    HA.CechCochains F V.cover p →ₗ[R] HA.CechCochains G W.cover q →ₗ[R] RelAmbient H A m := by
  let P := prodPair V.cover W
  letI : LinearOrder P.cover.ι := IsWellOrder.linearOrder WellOrderingRel
  let L := cupLinear pair hm P.cover
  let p₁ := (prodPairFst V W).pull (idCoeff F) p
  let p₂ := (prodPairSnd V.cover W).pull (idCoeff G) q
  refine LinearMap.mk₂ R (fun a b => relIn H A m P (L (p₁ a) (p₂ b))) ?_ ?_ ?_ ?_
  all_goals intros; simp only [map_add, map_smul, LinearMap.smul_apply, LinearMap.add_apply]

variable (a : HA.CechCochains F V.cover p) (b : HA.CechCochains G W.cover q)

include hpair in
theorem common_mem (ha : a ∈ relCocycles F V p) (hb : b ∈ relCocycles G W q) :
    commonCup pair hm V W a b ∈ relZ H A m := by
  let P := prodPair V.cover W
  letI : LinearOrder P.cover.ι := IsWellOrder.linearOrder WellOrderingRel
  exact Submodule.mem_iSup_of_mem P ⟨_, ordered_mem pair hm hpair P _
    ((prodPairFst V W).pull_cocycles (idCoeff F) p a ha) _
    ((prodPairSnd V.cover W).pull_cocycles (idCoeff G) q b hb), rfl⟩

def commonClass (ha : a ∈ relCocycles F V p) (hb : b ∈ relCocycles G W q) : RelCechH H A m :=
  Submodule.Quotient.mk ⟨commonCup pair hm V W a b, common_mem pair hm hpair V W a b ha hb⟩

include hpair in
theorem common_eq (ha : a ∈ relCocycles F V p) (hb : b ∈ relCocycles G W q)
    {D : PairCover X A} (i : PairCoverMap (ContinuousMap.id X) V D.forget)
    (j : PairCoverMap (ContinuousMap.id X) W D) (l : LinearOrder D.cover.ι) :
    commonClass pair hm hpair V W a b ha hb =
      cupClass pair hm hpair D _ (i.pull_cocycles (idCoeff F) p a ha) _
        (j.pull_cocycles (idCoeff G) q b hb) l := by
  let P := prodPair V.cover W
  let k : PairCoverMap (ContinuousMap.id X) P D :=
    ⟨fun d => (i.toFun d, j.toFun d), fun d _ h => ⟨i.le d h, j.le d h⟩, j.maps_sub⟩
  let r : LinearOrder P.cover.ι := IsWellOrder.linearOrder WellOrderingRel
  let u := prodPairFst V W
  let v := prodPairSnd V.cover W
  refine (cup_refine pair hm hpair P _ (u.pull_cocycles (idCoeff F) p a ha)
    _ (v.pull_cocycles (idCoeff G) q b hb) k r l).trans ?_
  have h₁ : (forgetMap P k).pull (idCoeff F) p (u.pull (idCoeff F) p a) =
      i.pull (idCoeff F) p a := by
    funext t
    exact F.res_res_apply _ _ _
  have h₂ : k.pull (idCoeff G) q (v.pull (idCoeff G) q b) = j.pull (idCoeff G) q b := by
    funext t
    exact G.res_res_apply _ _ _
  exact congrArg Submodule.Quotient.mk (Subtype.ext (congrArg (relIn H A m D)
    (congrArg₂ (fun x y => cupAlt pair D.cover hm x y) h₁ h₂)))

include hpair in
theorem common_left (ha : a ∈ relCocycles F V p) (hb : b ∈ relCocycles G W q)
    {V' : PairCover X ⊥} (f : PairCoverMap (ContinuousMap.id X) V V') :
    commonClass pair hm hpair V' W (f.pull (idCoeff F) p a) b
      (f.pull_cocycles (idCoeff F) p a ha) hb = commonClass pair hm hpair V W a b ha hb := by
  let D := prodPair V'.cover W
  let i : PairCoverMap (ContinuousMap.id X) V D.forget :=
    ⟨fun k => f.toFun k.1, fun k _ h => f.le _ h.1, fun _ h => h.elim⟩
  let l : LinearOrder D.cover.ι := IsWellOrder.linearOrder WellOrderingRel
  refine Eq.trans ?_ (common_eq pair hm hpair V W a b ha hb i (prodPairSnd V'.cover W) l).symm
  have e : (prodPairFst V' W).pull (idCoeff F) p (f.pull (idCoeff F) p a) =
      i.pull (idCoeff F) p a := by
    funext t
    exact F.res_res_apply _ _ _
  exact congrArg Submodule.Quotient.mk (Subtype.ext (congrArg (relIn H A m D)
    (congrArg (fun x => cupAlt pair D.cover hm x
      ((prodPairSnd V'.cover W).pull (idCoeff G) q b)) e)))

include hpair in
theorem common_right (ha : a ∈ relCocycles F V p) (hb : b ∈ relCocycles G W q)
    {W' : PairCover X A} (f : PairCoverMap (ContinuousMap.id X) W W') :
    commonClass pair hm hpair V W' a (f.pull (idCoeff G) q b)
      ha (f.pull_cocycles (idCoeff G) q b hb) = commonClass pair hm hpair V W a b ha hb := by
  let D := prodPair V.cover W'
  let j : PairCoverMap (ContinuousMap.id X) W D :=
    ⟨fun k => f.toFun k.2, fun k _ h => f.le _ h.2, fun _ h => f.maps_sub _ h⟩
  let l : LinearOrder D.cover.ι := IsWellOrder.linearOrder WellOrderingRel
  refine Eq.trans ?_ (common_eq pair hm hpair V W a b ha hb (prodPairFst V W') j l).symm
  have e : (prodPairSnd V.cover W').pull (idCoeff G) q (f.pull (idCoeff G) q b) =
      j.pull (idCoeff G) q b := by
    funext t
    exact G.res_res_apply _ _ _
  exact congrArg Submodule.Quotient.mk (Subtype.ext (congrArg (relIn H A m D)
    (congrArg (fun y => cupAlt pair D.cover hm
      ((prodPairFst V W').pull (idCoeff F) p a) y) e)))

include hpair in
theorem linear_left (hb : b ∈ relCocycles G W q) :
    ∃ L : RelCechH F ⊥ p →ₗ[R] RelCechH H A m,
      ∀ (V : PairCover X ⊥) a (ha : a ∈ relCocycles F V p),
        L (relClass F ⊥ p V a ha) = commonClass pair hm hpair V W a b ha hb := by
  apply descend (fun V => (commonCup pair hm V W).flip b)
    (fun V a ha => common_mem pair hm hpair V W a b ha hb)
  · intro V a ha
    let P := prodPair V.cover W
    letI : LinearOrder P.cover.ι := IsWellOrder.linearOrder WellOrderingRel
    exact Submodule.mem_sup_left (Submodule.mem_iSup_of_mem P ⟨_, cup_exact_left pair hm hpair P _ _
      ((prodPairFst V W).pull_coboundaries (idCoeff F) p a ha)
      ((prodPairSnd V.cover W).pull_cocycles (idCoeff G) q b hb), rfl⟩)
  · intro V V' f a ha
    exact common_left pair hm hpair V W a b ha hb f

include hpair in
theorem linear_right (ha : a ∈ relCocycles F V p) (A : Opens X) :
    ∃ L : RelCechH G A q →ₗ[R] RelCechH H A m,
      ∀ (W : PairCover X A) b (hb : b ∈ relCocycles G W q),
        L (relClass G A q W b hb) = commonClass pair hm hpair V W a b ha hb := by
  apply descend (fun W => commonCup pair hm V W a)
    (fun W b hb => common_mem pair hm hpair V W a b ha hb)
  · intro W b hb
    let P := prodPair V.cover W
    letI : LinearOrder P.cover.ι := IsWellOrder.linearOrder WellOrderingRel
    exact Submodule.mem_sup_left (Submodule.mem_iSup_of_mem P ⟨_, cup_exact_right pair hm hpair P _ _
      ((prodPairFst V W).pull_cocycles (idCoeff F) p a ha)
      ((prodPairSnd V.cover W).pull_coboundaries (idCoeff G) q b hb), rfl⟩)
  · intro W W' f b hb
    exact common_right pair hm hpair V W a b ha hb f

include hpair in
theorem common_self (x : HA.CechCochains F W.cover p)
    (hx : x ∈ relCocycles F W.forget p) (hb : b ∈ relCocycles G W q)
    (l : LinearOrder W.cover.ι) :
    commonClass pair hm hpair W.forget W x b hx hb = cupClass pair hm hpair W x hx b hb l := by
  let a := x
  let i : PairCoverMap (ContinuousMap.id X) W.forget W.forget :=
    ⟨id, fun _ _ h => h, fun _ h => h⟩
  let j : PairCoverMap (ContinuousMap.id X) W W :=
    ⟨id, fun _ _ h => h, fun _ h => h⟩
  refine (common_eq pair hm hpair W.forget W a b hx hb i j l).trans ?_
  have e₁ : i.pull (idCoeff F) p a = a := funext fun _ => F.res_self_apply _ _
  have e₂ : j.pull (idCoeff G) q b = b := funext fun _ => G.res_self_apply _ _
  exact congrArg Submodule.Quotient.mk (Subtype.ext (congrArg (relIn H A m W)
    (congrArg₂ (fun x y => cupAlt pair W.cover hm x y) e₁ e₂)))

include hpair in
theorem cup_linear (β : RelCechH G A q) :
    ∃ L : RelCechH F ⊥ p →ₗ[R] RelCechH H A m, ∀ α c, IsCupProduct pair hm α β c ↔ L α = c := by
  obtain ⟨W, b, hb, rfl⟩ := exists_relClass β
  obtain ⟨L, hL⟩ := linear_left pair hm hpair W b hb
  have e (α c) (hc : IsCupProduct pair hm α (relClass G A q W b hb) c) : L α = c := by
    obtain ⟨U, ord, x, hx, y, hy, z, hz, rfl, h, rfl, hxy⟩ := hc
    obtain ⟨M, hM⟩ := linear_right pair hm hpair U.forget x hx A
    rw [hL, ← hM, h, hM]
    rw [common_self pair hm hpair U y x hx hy ord]
    have h₀ : cupAlt pair U.cover hm x y = z := by
      refine alt_ext (cupAlt_mem _ _ _ _ _) hz.1.1 ?_
      intro t ht
      rw [cupAlt_strictMono _ _ _ _ _ t ht]
      exact (hxy t ht).symm
    exact congrArg Submodule.Quotient.mk (Subtype.ext (congrArg (relIn H A m U) h₀))
  refine ⟨L, fun α c => ⟨e α c, ?_⟩⟩
  intro h
  obtain ⟨z, hz⟩ := exists_isCupProduct pair hm hpair α (relClass G A q W b hb)
  exact (show z = c from (e α z hz).symm.trans h) ▸ hz

end Bilinear

section SupportTrace
open ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SmoothEuler.Euler
  (toCompactH_relPull_id)

variable {X R : Type} [TopologicalSpace X] [T2Space X] [CommRing R]
    {F G H : HA.OpenModule R X}
    (pair : ∀ U : Opens X, F.obj U →ₗ[R] G.obj U →ₗ[R] H.obj U)
    {p q m : ℕ} (hm : p + q = m)
    (hpair : ∀ (U W : Opens X) (h : W ≤ U) (x : F.obj U) (y : G.obj U),
      (H.res U W h).hom (pair U x y) = pair W ((F.res U W h).hom x) ((G.res U W h).hom y))

include hpair in
omit [T2Space X] in
/-- A class vanishing near the support of the second factor has zero product,
for every ordered representative allowed by IsCupProduct. -/
theorem disjoint_cup {A D : Opens X} (h : ∀ x, x ∈ A ⊔ D)
    (a : RelCechH F A p) (b : RelCechH G D q) (c : RelCechH H D m)
    (hc : IsCupProduct pair hm (relPull (ContinuousMap.id X) (A := ⊥) (A' := A)
      (fun _ h => h.elim) (idCoeff F) p a) b c) : c = 0 := by
  obtain ⟨L, hL⟩ := cup_linear pair hm hpair b
  obtain ⟨z, hz⟩ := supported_cup pair hm hpair a b
  rw [← (hL _ _).mp hc, (hL _ _).mp hz, rel_zero h z, map_zero]

include hpair in
/-- The product with support K has a lift to every compact support J that is
the intersection of the two supports. Compactification agrees on the nose. -/
theorem shrink_cup {A : Opens X} (J K : KSet X)
    (h : A ⊔ compactCompl K = compactCompl J) (hJK : J.1 ⊆ K.1)
    (a : RelCechH F A p) (b : RelCechH G (compactCompl K) q)
    (c : RelCechH H (compactCompl K) m)
    (hc : IsCupProduct pair hm (relPull (ContinuousMap.id X) (A := ⊥) (A' := A)
      (fun _ h => h.elim) (idCoeff F) p a) b c) :
    ∃ z : RelCechH H (compactCompl J) m,
      c = relPull (ContinuousMap.id X) (A := compactCompl K) (A' := compactCompl J)
        (fun _ h hx => h (hJK hx)) (idCoeff H) m z ∧
        toCompactH H m K c = toCompactH H m J z := by
  obtain ⟨L, hL⟩ := cup_linear pair hm hpair b
  obtain ⟨z, hz⟩ := supported_cup pair hm hpair a b
  have he := ((hL _ _).mp hc).symm.trans ((hL _ _).mp hz)
  have haux (D : Opens X) (e : D = compactCompl J) (z : RelCechH H D m)
      (u : ∀ x ∈ compactCompl K, ContinuousMap.id X x ∈ D)
      (hu : c = relPull (ContinuousMap.id X) u (idCoeff H) m z) :
      ∃ z : RelCechH H (compactCompl J) m,
        c = relPull (ContinuousMap.id X) (A := compactCompl K) (A' := compactCompl J)
          (fun _ h hx => h (hJK hx)) (idCoeff H) m z ∧
          toCompactH H m K c = toCompactH H m J z := by
    subst D
    exact ⟨z, hu, (congrArg (toCompactH H m K) hu).trans (toCompactH_relPull_id hJK u z)⟩
  exact haux _ h z (fun _ h => Or.inr h) he

end SupportTrace

omit [ContMDiffVectorBundle ∞ (VFC.Rn r) E 𝓘(ℝ, VFC.Rn n)] in
/-- A test class supported transversally at a single zero gives a cup class
with singleton support in the ambient space, before taking any trace. -/
theorem euler_point_support {R : Type} [CommRing R] (U : Opens B)
    (hU : ∀ x : ↥(VFC.zeros s), x.val ∈ U) (x : ↥(VFC.zeros s))
    (D : Opens U) (hD : ∀ y : ↥(VFC.zeros s), zerosInto s U hU y ∈ D ↔ y ≠ x)
    (τ : ThomGroup R r E) {p : ℕ} (hp : p + r = n)
    (α : RelCechH (homOrientation R n r (E := E) (openIncl U)) D p)
    (c : RelCechH (baseOrientation R n (openIncl U)) (compactCompl (zerosCompact s U hU)) n)
    (hc : IsCupProduct (orientationPairing R n r (E := E) (openIncl U)) hp
      (relPull (ContinuousMap.id U) (A := ⊥) (A' := D) (fun _ h => h.elim)
        (idCoeff _) p α) (eulerOn R s τ U hU) c) :
    let J : KSet U := ⟨{zerosInto s U hU x}, isCompact_singleton⟩
    ∃ z : RelCechH (baseOrientation R n (openIncl U)) (compactCompl J) n,
      toCompactH _ n (zerosCompact s U hU) c = toCompactH _ n J z := by
  intro J
  have he : D ⊔ compactCompl (zerosCompact s U hU) = compactCompl J := by
    ext u
    constructor
    · rintro (hu | hu) (h : u = zerosInto s U hU x)
      · subst u
        exact (hD x).mp hu rfl
      · exact hu ⟨x, h.symm⟩
    · intro hu
      by_cases h : u ∈ (zerosCompact s U hU).1
      · obtain ⟨y, rfl⟩ := h
        exact Or.inl ((hD y).mpr (fun hy => hu (congrArg (zerosInto s U hU) hy)))
      · exact Or.inr h
  have hJ : J.1 ⊆ (zerosCompact s U hU).1 := Set.singleton_subset_iff.mpr ⟨x, rfl⟩
  obtain ⟨z, _, hz⟩ := shrink_cup _ hp (fun _ _ _ _ _ => rfl) J _ he hJ α _ c hc
  exact ⟨z, hz⟩

section Absolute
open scoped Classical DirectSum
open ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SmoothEuler.ThomClass.Sheaf.Limit
  (relClass_eq_zero_iff)

variable {X R : Type} [TopologicalSpace X] [CommRing R]
    (F : HA.OpenModule R X) (p : ℕ)

def markNone (V : HA.OpenCechCover X) : PairCover X ⊥ :=
  ⟨V, ∅, fun _ h => h.elim, fun _ h => h.elim⟩

theorem unmarked {V : HA.OpenCechCover X} (c : HA.CechCochains F V p) :
    c ∈ relVanishing F V ∅ p := fun _ h => (h 0).elim

theorem openClass_zero {V : HA.OpenCechCover X} (c : HA.CechCochains F V p)
    (hc : c ∈ HA.cechCocycles F V p)
    (hz : HA.CompactCech.openClass F V p c hc = 0) :
    ∃ (W : PairCover X ⊥) (f : PairCoverMap (ContinuousMap.id X) (markNone V) W),
      f.pull (idCoeff F) p c ∈ relCoboundaries F W p := by
  let T : HA.CechAmbient F p →ₗ[R] RelAmbient F ⊥ p :=
    DirectSum.toModule R (HA.OpenCechCover X) _ (fun U => relIn F ⊥ p (markNone U))
  have ht (U : HA.OpenCechCover X) (a : HA.CechCochains F U p) :
      T (openCechIn F p U a) = relIn F ⊥ p (markNone U) a := DirectSum.toModule_lof (R := R) _ _
  have hb : HA.cechRel Set.univ F p ≤ (relB F ⊥ p).comap T := by
    refine sup_le (iSup_le fun U => iSup_le fun _ => ?_) (Submodule.span_le.mpr ?_)
    · rintro _ ⟨a, ha, rfl⟩
      change T (openCechIn F p U a) ∈ relB F ⊥ p
      rw [ht]
      refine Submodule.mem_sup_left (Submodule.mem_iSup_of_mem (markNone U) ⟨a, ?_, rfl⟩)
      cases p with
      | zero => exact ha
      | succ p =>
        obtain ⟨x, hx, rfl⟩ := ha
        exact ⟨x, ⟨hx, unmarked F p x⟩, rfl⟩
    · rintro _ ⟨U, W, _, _, f, a, ha, rfl⟩
      let g : PairCoverMap (ContinuousMap.id X) (markNone U) (markNone W) :=
        ⟨f.toFun, fun i => f.le i, fun _ h => h.elim⟩
      change T (openCechIn F p W _ - openCechIn F p U a) ∈ relB F ⊥ p
      rw [map_sub, ht, ht]
      exact Submodule.mem_sup_right (Submodule.subset_span ⟨markNone U, markNone W, g,
        a, ⟨ha, unmarked F p a⟩, rfl⟩)
  apply (relClass_eq_zero_iff (markNone V) c ⟨hc, unmarked F p c⟩).mp
  unfold relClass
  rw [Submodule.Quotient.mk_eq_zero]
  change relIn F ⊥ p (markNone V) c ∈ relB F ⊥ p
  rw [← ht]
  apply hb
  exact (Submodule.Quotient.mk_eq_zero ((HA.cechRel Set.univ F p).comap (HA.cechZ Set.univ F p).subtype)).mp hz

open ImplicitAtlas.Full.XP.CechOpenBasics
open ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SmoothEuler.ThomClass.Sheaf.Limit
  (comp pull_comp)

/-- A zero class on a compact space becomes a coboundary on a finite refinement. -/
theorem finite_primitive [CompactSpace X] {V : HA.OpenCechCover X}
    (c : HA.CechCochains F V p) (hc : c ∈ HA.cechCocycles F V p)
    (hz : HA.CompactCech.openClass F V p c hc = 0) :
    ∃ (W : HA.OpenCechCover X) (_ : Finite W.ι)
      (f : PairCoverMap (ContinuousMap.id X) (markNone V) (markNone W)),
      f.pull (idCoeff F) p c ∈ relCoboundaries F (markNone W) p := by
  obtain ⟨U, f, hf⟩ := openClass_zero F p c hc hz
  obtain ⟨W, ⟨k⟩, hW⟩ := exists_finite U.cover
  let g : PairCoverMap (ContinuousMap.id X) U (markNone W) :=
    ⟨k.toFun, fun i => k.le i, fun _ h => h.elim⟩
  refine ⟨W, hW, comp f g, ?_⟩
  have h := g.pull_coboundaries (idCoeff F) p _ hf
  rw [pull_comp]
  exact h

theorem alpha_inj [CompactSpace X] [T2Space X] (hF : HA.OpenSheafCondition F)
    {Φ : HA.openCechH F p →ₗ[R]
      HA.CompactCech.compactCechH (HA.CompactCech.moduleKComplex (HA.alphaToCompact F)) (p : ℤ)}
    (hΦ : HA.CompactCech.IsOpenCompactComparison F p Φ) : Function.Injective Φ := by
  obtain ⟨Ψ, ⟨hΨ, hb⟩, -⟩ := (ImplicitAtlas.Full.XP.cech_alpha_comparison R X).2 F hF p
  have e : Φ = Ψ := by
    refine LinearMap.ext fun y => ?_
    obtain ⟨V, z, hz, rfl⟩ := Data.exists_openClass y
    obtain ⟨m, C, g, hg⟩ := ImplicitAtlas.Full.XP.CechAlpha.exists_data V
    have hc := ImplicitAtlas.Full.XP.CechAlpha.germCocycle (R := R) (X := X) F V p z hz C g hg
    rw [hΦ V z hz C g hg hc, hΨ V z hz C g hg hc]
  exact e.symm ▸ hb.1

end Absolute

section Primitive

open ImplicitAtlas.Full.XP.CechOpenBasics
variable {X Y R : Type} [TopologicalSpace X] [TopologicalSpace Y] [CompactSpace X] [CommRing R]
    {F : HA.OpenModule R X} {G : HA.OpenModule R Y} {p : ℕ}

theorem restriction_primitive (i : C(X, Y)) (ψ : G.Hom (HA.directOpen i F))
    (V : PairCover Y ⊥) (a : HA.CechCochains G V.cover p) (ha : a ∈ relCocycles G V p)
    (h : toOpenCechH F ⊥ p (relPull i (A := ⊥) (A' := ⊥) (fun _ h => h) ψ p
      (relClass G ⊥ p V a ha)) = 0) :
    ∃ (W : HA.OpenCechCover X) (_ : Finite W.ι) (f : PairCoverMap i V (markNone W)),
      f.pull ψ p a ∈ relCoboundaries F (markNone W) p := by
  let U := PairCover.comap i (A := ⊥) (A' := ⊥) (fun _ h => h) V
  let g : PairCoverMap i V U := PairCover.comapMap i (fun _ h => h) V
  rw [Data.relPull_relClass, Data.toOpenCechH_relClass] at h
  obtain ⟨W, hW, f, hf⟩ := finite_primitive F p (g.pull ψ p a)
    (g.pull_cocycles ψ p a ha).1 h
  let k : PairCoverMap i V (markNone W) :=
    ⟨g.toFun ∘ f.toFun, fun z _ hx => g.le _ (f.le z hx), fun _ h => h.elim⟩
  have he : f.pull (idCoeff F) p (g.pull ψ p a) = k.pull ψ p a := by
    funext t
    exact F.res_res_apply _ _ _
  exact ⟨W, hW, k, he ▸ hf⟩

end Primitive

section Extension
open ImplicitAtlas.Full.XP.CechOpenBasics Data
open scoped Classical
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 900000

variable (R : Type) [CommRing R] {B : Type} [TopologicalSpace B] [T2Space B] {n r : ℕ}
  [ChartedSpace (VFC.Rn n) B] [IsManifold 𝓘(ℝ, VFC.Rn n) ∞ B]
  {E : B → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace (VFC.Rn r) E)] [∀ x, TopologicalSpace (E x)]
  [FiberBundle (VFC.Rn r) E] [VectorBundle ℝ (VFC.Rn r) E]
  [ContMDiffVectorBundle ∞ (VFC.Rn r) E 𝓘(ℝ, VFC.Rn n)]
  (s : VFC.Sec n r E) [CompactSpace ↥(VFC.zeros s)]
  (O : GA.OrientationSystem ↥(VFC.zeros s) R) (θ : FibreComparison R s O)

def patch {I : Type} (G : I → Opens B) {k : ℕ} (t : Fin k → I) : Opens B :=
  ⟨{x | ∀ i, x ∈ G (t i)}, by
    simp only [Set.setOf_forall]
    exact isOpen_iInter_of_finite (fun i => (G (t i)).2)⟩

set_option maxHeartbeats 5200000 in
/-- Adapt the finite shrinking of Data.exists_extension to an alternating
primitive, which need not be closed. Keep both the compact subsets of X
and the neighbourhoods where the lifted coefficients alternate. -/
theorem lift_alt [MetrizableSpace B] (hθ : IsStalkComparison R s O θ) (p : ℕ)
    (V : HA.OpenCechCover ↥(VFC.zeros s)) [Finite V.ι]
    (z : HA.CechCochains O.openModule V p) (hz : z ∈ HA.cechAlt O.openModule V p) :
    ∃ (J : Type) (_ : Finite J) (j : J → V.ι) (K : J → Set ↥(VFC.zeros s))
      (G : J → Opens B)
      (β : ∀ t : Fin (p+1) → J,
        homFamilies R n r (E := E) (ContinuousMap.id B) (patch G t)),
      (∀ i, IsCompact (K i)) ∧ (∀ x, ∃ i, x ∈ K i) ∧
      (∀ i x, x ∈ K i → x ∈ V.set (j i) ∧ x.val ∈ G i) ∧
      (∀ (t : Fin (p+1) → J) (x : B) (hx : ∀ a, x ∈ G (t a)), ¬ Function.Injective t → (β t).1 ⟨x, hx⟩ = 0) ∧
      (∀ (t : Fin (p+1) → J) (x : B) (hx : ∀ a, x ∈ G (t a)) (σ : Equiv.Perm (Fin (p+1))),
        (β (t ∘ σ)).1 ⟨x, fun a => hx (σ a)⟩ =
        ((Equiv.Perm.sign σ : ℤˣ) : ℤ) • (β t).1 ⟨x, hx⟩) ∧
      ∀ (t : Fin (p+1) → J) (x : ↥(VFC.zeros s)) (_hx : ∀ a, x ∈ K (t a)),
        ∃ (hx' : x ∈ HA.cechPatch V (j ∘ t)) (hx'' : x.val ∈ patch G t),
          (β t).1 ⟨x.val, hx''⟩ =
          θ x (HA.openGerm O.openModule _ x hx' (z (j ∘ t))) := by
  -- shrink the cover of `X`
  letI : LocallyCompactSpace ↥(VFC.zeros s) := compact_local _
  letI : NormalSpace ↥(VFC.zeros s) := compact_normal _
  obtain ⟨v, hv, hvo, hvcl⟩ := exists_iUnion_eq_closure_subset
    (u := fun i => (V.set i : Set ↥(VFC.zeros s))) (fun i => (V.set i).2)
    (fun _ => Set.toFinite _) (by
      refine Set.eq_univ_of_forall fun x => ?_
      obtain ⟨i, hi⟩ := V.covers x
      exact Set.mem_iUnion.mpr ⟨i, hi⟩)
  have hix : ∀ x : ↥(VFC.zeros s), ∃ i, x ∈ v i := fun x =>
    Set.mem_iUnion.mp (hv ▸ Set.mem_univ x)
  choose ix hix using hix
  -- local extensions of the values of `z`
  have loc : ∀ (x : ↥(VFC.zeros s)) (t : Fin (p+1) → V.ι),
      ∃ (W : Opens B) (_ : x.val ∈ W)
        (β : homFamilies R n r (E := E) (ContinuousMap.id B) W),
        x ∈ HA.cechPatch V t → ∀ (y : ↥(VFC.zeros s)) (hy : y.val ∈ W),
          ∃ hy' : y ∈ HA.cechPatch V t,
            θ y (HA.openGerm O.openModule (HA.cechPatch V t) y hy' (z t)) = β.1 ⟨y.val, hy⟩ := by
    intro x t
    by_cases hx : x ∈ HA.cechPatch V t
    · obtain ⟨W, hW, β, hβ⟩ := local_ext R s O θ hθ x _ hx (z t)
      exact ⟨W, hW, β, fun _ => hβ⟩
    · exact ⟨⊤, trivial, 0, fun h => absurd h hx⟩
  choose Wx hWx β hβ using loc
  -- compact neighbourhoods adapted to the shrunk cover
  let Ox : ↥(VFC.zeros s) → Set ↥(VFC.zeros s) := fun x =>
    (⋂ t : Fin (p+1) → V.ι, Subtype.val ⁻¹' (Wx x t : Set B)) ∩ v (ix x) ∩
      ⋂ i : V.ι, (if x ∈ closure (v i) then (V.set i : Set ↥(VFC.zeros s))
        else (closure (v i))ᶜ)
  have hOo : ∀ x, IsOpen (Ox x) := by
    intro x
    refine ((isOpen_iInter_of_finite fun t => ?_).inter (hvo _)).inter
      (isOpen_iInter_of_finite fun i => ?_)
    · exact (Wx x t).2.preimage continuous_subtype_val
    · split_ifs
      · exact (V.set i).2
      · exact isClosed_closure.isOpen_compl
  have hOx : ∀ x, x ∈ Ox x := by
    intro x
    refine ⟨⟨Set.mem_iInter.mpr fun t => hWx x t, hix x⟩, Set.mem_iInter.mpr fun i => ?_⟩
    split_ifs with h
    · exact hvcl i h
    · exact h
  have hK : ∀ x, ∃ K : Set ↥(VFC.zeros s), IsCompact K ∧ x ∈ interior K ∧ K ⊆ Ox x :=
    fun x => exists_compact_subset (hOo x) (hOx x)
  choose K hKc hxK hKO using hK
  obtain ⟨F, hF⟩ := isCompact_univ.elim_finite_subcover (fun x => interior (K x))
    (fun _ => isOpen_interior) (fun x _ => Set.mem_iUnion.mpr ⟨x, hxK x⟩)
  let i : F → V.ι := fun j => ix j.1
  let C : F → Set B := fun j => Subtype.val '' K j.1
  have hCc : ∀ j, IsCompact (C j) := fun j => (hKc j.1).image continuous_subtype_val
  have hCK : ∀ j (y : ↥(VFC.zeros s)), y.val ∈ C j → y ∈ K j.1 := by
    rintro j y ⟨y', hy', e⟩
    rwa [Subtype.ext e] at hy'
  -- common domains and the chosen extensions
  let D : ∀ {m : ℕ}, (Fin m → F) → Opens B := fun t =>
    ⟨⋂ a, ⋂ σ : Fin (p+1) → V.ι, (Wx (t a).1 σ : Set B),
      isOpen_iInter_of_finite fun _ => isOpen_iInter_of_finite fun _ => (Wx _ _).2⟩
  have hD : ∀ {m : ℕ} (t : Fin m → F) (b : B), b ∈ D t → ∀ a σ, b ∈ Wx (t a).1 σ :=
    fun t b hb a σ => Set.mem_iInter.mp (Set.mem_iInter.mp hb a) σ
  let βt : (t : Fin (p+1) → F) → (b : B) →
      (vectorOrientation R r (E b) →ₗ[R] vectorOrientation R n (TangentFibre n B b)) :=
    fun t b => if h : b ∈ Wx (t 0).1 (i ∘ t) then (β (t 0).1 (i ∘ t)).1 ⟨b, h⟩ else 0
  have hβD : ∀ {m : ℕ} (t : Fin m → F) (t' : Fin (p+1) → F) (a : Fin m), t' 0 = t a →
      ∃ ξ : homFamilies R n r (E := E) (ContinuousMap.id B) (D t),
        ∀ (b : B) (hb : b ∈ D t), ξ.1 ⟨b, hb⟩ = βt t' b := by
    intro m t t' a h
    have hle : D t ≤ Wx (t' 0).1 (i ∘ t') := by
      intro b hb
      rw [h]
      exact hD t b hb a _
    refine ⟨((homOrientation R n r (E := E) (ContinuousMap.id B)).res _ (D t) hle).hom
      (β (t' 0).1 (i ∘ t')), fun b hb => ?_⟩
    have hb' : b ∈ Wx (t' 0).1 (i ∘ t') := hle hb
    show _ = βt t' b
    simp only [βt, dif_pos hb']
    rfl
  let Cne : ∀ {m : ℕ}, (Fin m → F) → Prop := fun t => ∃ b, ∀ a, b ∈ C (t a)
  have hCX : ∀ {m : ℕ} (t : Fin (m+1) → F) (b : B), (∀ a, b ∈ C (t a)) →
      ∃ y : ↥(VFC.zeros s), y.val = b ∧ ∀ a, y ∈ K (t a).1 := by
    intro m t b hb
    obtain ⟨y, _, e⟩ := hb 0
    exact ⟨y, e, fun a => hCK _ _ (e.symm ▸ hb a)⟩
  have hfirst : ∀ (t : Fin (p+1) → F), Cne t → (t 0).1 ∈ HA.cechPatch V (i ∘ t) := by
    rintro t ⟨b, hb⟩ a
    obtain ⟨y, _, hy⟩ := hCX t b hb
    have h1 : y ∈ closure (v (i (t a))) := subset_closure (hKO _ (hy a)).1.2
    have h2 := Set.mem_iInter.mp (hKO _ (hy 0)).2 (i (t a))
    split_ifs at h2 with h
    · exact hvcl _ h
    · exact absurd h1 h2
  have hCD : ∀ {m : ℕ} (t : Fin (m+1) → F) (b : B), (∀ a, b ∈ C (t a)) → b ∈ D t := by
    intro m t b hb
    obtain ⟨y, rfl, hy⟩ := hCX t b hb
    exact Set.mem_iInter.mpr fun a => Set.mem_iInter.mpr fun σ =>
      Set.mem_iInter.mp (hKO _ (hy a)).1.1 σ
  have hval : ∀ (t : Fin (p+1) → F), Cne t → ∀ (y : ↥(VFC.zeros s))
      (_ : y.val ∈ Wx (t 0).1 (i ∘ t)), ∃ hy : y ∈ HA.cechPatch V (i ∘ t),
        βt t y.val = θ y (HA.openGerm O.openModule (HA.cechPatch V (i ∘ t)) y hy
          (z (i ∘ t))) := by
    intro t ht y hy
    obtain ⟨hy', h⟩ := hβ (t 0).1 (i ∘ t) (hfirst t ht) y hy
    refine ⟨hy', ?_⟩
    simp only [βt, dif_pos hy]
    exact h.symm
  have hpatch : ∀ {m : ℕ} (t : Fin m → F) (y : ↥(VFC.zeros s)), (∀ a, y ∈ K (t a).1) →
      y ∈ HA.cechPatch V (i ∘ t) :=
    fun t y hy a => hvcl _ (subset_closure (hKO _ (hy a)).1.2)
  -- the conditions to be propagated from the compacta to neighbourhoods
  letI cneDec : ∀ t : Fin (p+1) → F, Decidable (Cne t) := fun _ => Classical.propDecidable _
  let A : (Fin (p+1) → F) → Set B := fun t => if Cne t then
    {b | b ∈ D t ∧ (∀ σ : Equiv.Perm (Fin (p+1)),
      βt (t ∘ σ) b = ((Equiv.Perm.sign σ : ℤˣ) : ℤ) • βt t b) ∧
      (¬ Function.Injective t → βt t b = 0)} else ∅
  have hAo : ∀ t, IsOpen (A t) := by
    intro t
    by_cases ht : Cne t
    swap
    · simp only [A, if_neg ht]; exact isOpen_empty
    simp only [A, if_pos ht]
    obtain ⟨ξ₀, h₀⟩ := hβD t t 0 rfl
    have h1 : ∀ σ : Equiv.Perm (Fin (p+1)), IsOpen {b : B | b ∈ D t ∧
        βt (t ∘ σ) b = ((Equiv.Perm.sign σ : ℤˣ) : ℤ) • βt t b} := by
      intro σ
      obtain ⟨ξ, h⟩ := hβD t (t ∘ σ) (σ 0) rfl
      have e : {b : B | b ∈ D t ∧
          βt (t ∘ σ) b = ((Equiv.Perm.sign σ : ℤˣ) : ℤ) • βt t b} =
          {b : B | ∃ hb : b ∈ D t,
            (ξ - ((Equiv.Perm.sign σ : ℤˣ) : ℤ) • ξ₀).1 ⟨b, hb⟩ = 0} := by
        ext b
        have key : ∀ hb : b ∈ D t,
            (ξ - ((Equiv.Perm.sign σ : ℤˣ) : ℤ) • ξ₀).1 ⟨b, hb⟩ =
              βt (t ∘ σ) b - ((Equiv.Perm.sign σ : ℤˣ) : ℤ) • βt t b := by
          intro hb
          show ξ.1 ⟨b, hb⟩ - ((Equiv.Perm.sign σ : ℤˣ) : ℤ) • ξ₀.1 ⟨b, hb⟩ = _
          rw [h b hb, h₀ b hb]
        constructor
        · rintro ⟨hb, he⟩
          exact ⟨hb, by rw [key hb, he, sub_self]⟩
        · rintro ⟨hb, he⟩
          rw [key hb, sub_eq_zero] at he
          exact ⟨hb, he⟩
      rw [e]
      exact isOpen_zeros R r n (D t) _
    have h2 : IsOpen {b : B | b ∈ D t ∧ (¬ Function.Injective t → βt t b = 0)} := by
      by_cases hi : Function.Injective t
      · have e : {b : B | b ∈ D t ∧ (¬ Function.Injective t → βt t b = 0)} =
            (D t : Set B) := by
          ext b
          exact ⟨fun hb => hb.1, fun hb => ⟨hb, fun h => absurd hi h⟩⟩
        rw [e]
        exact (D t).2
      · have e : {b : B | b ∈ D t ∧ (¬ Function.Injective t → βt t b = 0)} =
            {b : B | ∃ hb : b ∈ D t, ξ₀.1 ⟨b, hb⟩ = 0} := by
          ext b
          constructor
          · rintro ⟨hb, he⟩
            exact ⟨hb, (h₀ b hb).trans (he hi)⟩
          · rintro ⟨hb, he⟩
            exact ⟨hb, fun _ => (h₀ b hb).symm.trans he⟩
        rw [e]
        exact isOpen_zeros R r n (D t) _
    have e : {b : B | b ∈ D t ∧ (∀ σ : Equiv.Perm (Fin (p+1)),
        βt (t ∘ σ) b = ((Equiv.Perm.sign σ : ℤˣ) : ℤ) • βt t b) ∧
        (¬ Function.Injective t → βt t b = 0)} =
        (⋂ σ : Equiv.Perm (Fin (p+1)), {b : B | b ∈ D t ∧
          βt (t ∘ σ) b = ((Equiv.Perm.sign σ : ℤˣ) : ℤ) • βt t b}) ∩
        {b : B | b ∈ D t ∧ (¬ Function.Injective t → βt t b = 0)} := by
      ext b
      constructor
      · rintro ⟨hb, hs, hi⟩
        exact ⟨Set.mem_iInter.mpr fun σ => ⟨hb, hs σ⟩, hb, hi⟩
      · rintro ⟨hs, hb, hi⟩
        exact ⟨hb, fun σ => (Set.mem_iInter.mp hs σ).2, hi⟩
    rw [e]
    exact (isOpen_iInter_of_finite h1).inter h2
  have hCA : ∀ (t : Fin (p+1) → F) (b : B), (∀ a, b ∈ C (t a)) → b ∈ A t := by
    intro t b hb
    have ht : Cne t := ⟨b, hb⟩
    have hbD := hCD t b hb
    obtain ⟨y, rfl, hy⟩ := hCX t b hb
    have hyp := hpatch t y hy
    have hv0 : βt t y.val = θ y (HA.openGerm O.openModule (HA.cechPatch V (i ∘ t)) y hyp
        (z (i ∘ t))) := (hval t ht y (hD t _ hbD 0 _)).choose_spec
    simp only [A, if_pos ht]
    refine ⟨hbD, fun σ => ?_, fun hni => ?_⟩
    · have htσ : Cne (t ∘ σ) := ⟨y.val, fun a => hb (σ a)⟩
      have hyσ := hpatch (t ∘ σ) y (fun a => hy (σ a))
      have hv1 : βt (t ∘ σ) y.val = θ y (HA.openGerm O.openModule
          (HA.cechPatch V (i ∘ (t ∘ σ))) y hyσ (z (i ∘ (t ∘ σ)))) :=
        (hval (t ∘ σ) htσ y (hD t _ hbD (σ 0) _)).choose_spec
      have hz2 : (O.openModule.res (HA.cechPatch V ((i ∘ t) ∘ σ)) (HA.cechPatch V (i ∘ t))
          (HA.cechPatch_le_comp V (i ∘ t) σ)).hom (z ((i ∘ t) ∘ σ)) =
          ((Equiv.Perm.sign σ : ℤˣ) : ℤ) • z (i ∘ t) := hz.2 σ (i ∘ t)
      have hz3 := congrArg (HA.openGerm O.openModule (HA.cechPatch V (i ∘ t)) y hyp) hz2
      rw [HA.openGerm_res, map_zsmul] at hz3
      rw [hv1, hv0, ← map_zsmul]
      exact congrArg (θ y) hz3
    · have hni' : ¬ Function.Injective (i ∘ t) := fun h => hni h.of_comp
      rw [hv0, hz.1 _ hni', map_zero, map_zero]
  letI : Finite (Fin (p+1) → F) := compact_index F p
  let S : (Fin (p+1) → F) → Finset F := fun t => Finset.univ.image t
  obtain ⟨G, hGo, hCG, hG⟩ := exists_shrink C hCc S
    (fun t => Finset.univ_nonempty.image t) A hAo
    (fun t x hx => hCA t x (fun k => hx _ (Finset.mem_image_of_mem t (Finset.mem_univ k))))
  let U : F → Opens B := fun j => ⟨G j, hGo j⟩
  have hA (t : Fin (p+1) → F) (x : B) (hx : x ∈ patch U t) :
      Cne t ∧ x ∈ D t ∧ (∀ σ : Equiv.Perm (Fin (p+1)),
        βt (t ∘ σ) x = ((Equiv.Perm.sign σ : ℤˣ) : ℤ) • βt t x) ∧
        (¬ Function.Injective t → βt t x = 0) := by
    have h := hG t x (fun j hj => by
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hj
      exact hx a)
    by_cases ht : Cne t
    · exact ⟨ht, by simpa only [A, if_pos ht] using h⟩
    · simp only [A, if_neg ht] at h
      exact h.elim
  have lifts (t : Fin (p+1) → F) :
      ∃ ξ : homFamilies R n r (E := E) (ContinuousMap.id B) (patch U t),
        ∀ x (hx : x ∈ patch U t), ξ.1 ⟨x, hx⟩ = βt t x := by
    obtain ⟨ξ, hξ⟩ := hβD t t 0 rfl
    have e : patch U t ≤ D t := fun x hx => (hA t x hx).2.1
    exact ⟨((homOrientation R n r (E := E) (ContinuousMap.id B)).res _ _ e).hom ξ,
      fun x hx => hξ x (e hx)⟩
  choose ξ hξ using lifts
  have hUG (j : F) (x : ↥(VFC.zeros s)) (hx : x ∈ K j.1) : x.val ∈ U j :=
    hCG j ⟨x, hx, rfl⟩
  refine ⟨F, compact_finite F, i, fun j => K j.1, U, ξ, fun j => hKc j.1, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.mp (hF (Set.mem_univ x))
    exact ⟨⟨y, hy⟩, interior_subset hxy⟩
  · exact fun j x hx => ⟨hvcl _ (subset_closure (hKO _ hx).1.2), hUG j x hx⟩
  · intro t x hx hn
    rw [hξ]
    exact (hA t x hx).2.2.2 hn
  · intro t x hx σ
    rw [hξ, hξ]
    exact (hA t x hx).2.2.1 σ
  · intro t x hx
    have h : x.val ∈ patch U t := fun a => hUG _ _ (hx a)
    obtain ⟨hne, hd, -⟩ := hA t x.val h
    refine ⟨hpatch t x hx, h, (hξ t _ _).trans ?_⟩
    exact (hval t hne x (hD t _ hd 0 _)).choose_spec

omit [T2Space B]
  [ContMDiffVectorBundle ∞ (VFC.Rn r) E 𝓘(ℝ, VFC.Rn n)] in
theorem hom_zero_open (U : Opens B) (W : Opens U)
    (ξ : homFamilies R n r (E := E) (openIncl U) W) :
    IsOpen {b : U | ∃ h : b ∈ W, ξ.1 ⟨b, h⟩ = 0} := by
  rw [isOpen_iff_mem_nhds]
  rintro b₀ ⟨h₀, hz⟩
  let e := trivializationAt (VFC.Rn r) E b₀.val
  let e' := trivializationAt (VFC.Rn n) (TangentFibre n B) b₀.val
  have he : b₀.val ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt (VFC.Rn r) E b₀.val
  have he' : b₀.val ∈ e'.baseSet :=
    FiberBundle.mem_baseSet_trivializationAt (VFC.Rn n) (TangentFibre n B) b₀.val
  obtain ⟨f, hf⟩ := ξ.2 e e' ⟨b₀, h₀⟩ he he'
  have hf0 : f = 0 := by
    refine LinearMap.ext fun v => ?_
    have h := hf.self_of_nhds he he'
      ((orientationEquiv R r (e.continuousLinearEquivAt ℝ b₀.val he)).symm v)
    rw [hz, LinearMap.zero_apply, map_zero] at h
    have h' : (fibreTransport R r e b₀.val he).hom
        ((orientationEquiv R r (e.continuousLinearEquivAt ℝ b₀.val he)).symm v) = v :=
      (orientationEquiv R r (e.continuousLinearEquivAt ℝ b₀.val he)).apply_symm_apply v
    exact (h.trans (congrArg f h')).symm
  have hv : Continuous (fun z : W => z.1.1) := continuous_subtype_val.comp continuous_subtype_val
  have m1 : ∀ᶠ z : W in 𝓝 ⟨b₀, h₀⟩, z.1.1 ∈ e.baseSet :=
    (e.open_baseSet.preimage hv).mem_nhds he
  have m2 : ∀ᶠ z : W in 𝓝 ⟨b₀, h₀⟩, z.1.1 ∈ e'.baseSet :=
    (e'.open_baseSet.preimage hv).mem_nhds he'
  rw [← W.2.isOpenEmbedding_subtypeVal.map_nhds_eq ⟨b₀, h₀⟩, Filter.mem_map]
  filter_upwards [hf, m1, m2] with z hz1 hz2 hz3
  refine ⟨z.2, ?_⟩
  refine LinearMap.ext fun w => ?_
  have h := hz1 hz2 hz3 w
  rw [hf0, LinearMap.zero_apply] at h
  exact (orientationEquiv R n (e'.continuousLinearEquivAt ℝ z.1.1 hz3)).injective
    (h.trans (map_zero _).symm)


end Extension

section Expand

open scoped Classical

variable {Y J : Type} [TopologicalSpace Y] (V : PairCover Y ⊥) (L : J → Opens Y)

def expand : PairCover Y ⊥ := markNone
  ⟨J ⊕ V.cover.ι, Sum.elim L V.cover.set, fun y => by
    obtain ⟨i, hi⟩ := V.cover.covers y
    exact ⟨Sum.inr i, hi⟩⟩

def expandMap (j : J → V.cover.ι) (h : ∀ t, L t ≤ V.cover.set (j t)) :
    PairCoverMap (ContinuousMap.id Y) V (expand V L) :=
  ⟨Sum.elim j id, by rintro (t | t) <;> [exact h t; exact le_rfl], fun _ h => h.elim⟩

variable {R : Type} [CommRing R] (M : HA.OpenModule R Y) (p : ℕ)

def extendByZero (u : ∀ t : Fin (p+1) → J,
      M.obj (HA.cechPatch (expand V L).cover (Sum.inl ∘ t))) :
    HA.CechCochains M (expand V L).cover p :=
  fun t => if h : ∃ s, (Sum.inl ∘ s : Fin (p+1) → J ⊕ V.cover.ι) = t then
    Eq.rec (motive := fun w _ => ↥(M.obj (HA.cechPatch (expand V L).cover w))) (u h.choose) h.choose_spec else 0

theorem extendByZero_inl (u : ∀ t : Fin (p+1) → J,
      M.obj (HA.cechPatch (expand V L).cover (Sum.inl ∘ t))) (t : Fin (p+1) → J) :
    extendByZero V L M p u (Sum.inl ∘ t) = u t := by
  have h : ∃ s, (Sum.inl ∘ s : Fin (p+1) → J ⊕ V.cover.ι) = Sum.inl ∘ t := ⟨t,rfl⟩
  have e : h.choose = t := funext fun k => Sum.inl.inj (congrFun h.choose_spec k)
  unfold extendByZero
  rw [dif_pos h]
  have he : HEq (u h.choose) (u t) := by rw [e]
  have cast_heq {t t' : Fin (p+1) → (expand V L).cover.ι} (d : t = t')
      (a : M.obj (HA.cechPatch (expand V L).cover t)) :
      HEq (Eq.rec (motive := fun w _ => ↥(M.obj (HA.cechPatch (expand V L).cover w))) a d) a := by
    cases d
    rfl
  exact eq_of_heq (HEq.trans (cast_heq h.choose_spec (u h.choose)) he)

theorem extendByZero_alt (u : ∀ t : Fin (p+1) → J,
      M.obj (HA.cechPatch (expand V L).cover (Sum.inl ∘ t)))
    (hd : ∀ t, ¬ Function.Injective t → u t = 0)
    (hs : ∀ (σ : Equiv.Perm (Fin (p+1))) t,
      (M.res _ _ (HA.cechPatch_le_comp (expand V L).cover (Sum.inl ∘ t) σ)).hom
        (u (t ∘ σ)) = ((Equiv.Perm.sign σ : ℤˣ) : ℤ) • u t) :
    extendByZero V L M p u ∈ HA.cechAlt M (expand V L).cover p := by
  constructor
  · intro t h
    by_cases he : ∃ s, (Sum.inl ∘ s : Fin (p+1) → J ⊕ V.cover.ι) = t
    · obtain ⟨s, rfl⟩ := he
      rw [extendByZero_inl, hd s (fun hi => h (Sum.inl_injective.comp hi))]
    · exact dif_neg he
  · intro σ t
    by_cases he : ∃ s, (Sum.inl ∘ s : Fin (p+1) → J ⊕ V.cover.ι) = t
    · obtain ⟨s, rfl⟩ := he
      change (M.res _ _ (HA.cechPatch_le_comp (expand V L).cover (Sum.inl ∘ s) σ)).hom
        (extendByZero V L M p u (Sum.inl ∘ (s ∘ σ))) = _
      rw [extendByZero_inl, extendByZero_inl]
      exact hs σ s
    · have he' : ¬ ∃ s, (Sum.inl ∘ s : Fin (p+1) → J ⊕ V.cover.ι) = t ∘ σ := by
        rintro ⟨s, hs⟩
        exact he ⟨s ∘ σ.symm, by rw [← Function.comp_assoc, hs]; ext i; simp⟩
      unfold extendByZero
      rw [dif_neg he, dif_neg he', map_zero, smul_zero]

end Expand

section Away
open ImplicitAtlas.Full.XP.CechOpenBasics Data
open scoped Classical
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 900000

variable (R : Type) [CommRing R] {B : Type} [TopologicalSpace B] [T2Space B] {n r : ℕ}
  [ChartedSpace (VFC.Rn n) B] [IsManifold 𝓘(ℝ, VFC.Rn n) ∞ B]
  {E : B → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace (VFC.Rn r) E)] [∀ x, TopologicalSpace (E x)]
  [FiberBundle (VFC.Rn r) E] [VectorBundle ℝ (VFC.Rn r) E]
  [ContMDiffVectorBundle ∞ (VFC.Rn r) E 𝓘(ℝ, VFC.Rn n)]
  (s : VFC.Sec n r E) [CompactSpace ↥(VFC.zeros s)]
  (O : GA.OrientationSystem ↥(VFC.zeros s) R) (θ : FibreComparison R s O)

omit [T2Space B] [CompactSpace ↥(VFC.zeros s)] [ContMDiffVectorBundle ∞ (VFC.Rn r) E 𝓘(ℝ, VFC.Rn n)] in
/-- If a representative vanishes on all intersections of a compact cover
of X, then it lifts to cohomology relative to a neighbourhood of X. -/
theorem away_of_compact [MetrizableSpace B] (U : Opens B)
    (hU : ∀ x : ↥(VFC.zeros s), x.val ∈ U)
    {p : ℕ} (V : PairCover U ⊥)
    (a : HA.CechCochains (homOrientation R n r (E := E) (openIncl U)) V.cover p)
    (ha : a ∈ relCocycles (homOrientation R n r (E := E) (openIncl U)) V p)
    {J : Type} [Finite J] (j : J → V.cover.ι) (K : J → Set ↥(VFC.zeros s))
    (hK : ∀ i, IsCompact (K i)) (hc : ∀ x, ∃ i, x ∈ K i)
    (hle : ∀ i x, x ∈ K i → zerosInto s U hU x ∈ V.cover.set (j i))
    (hz : ∀ (t : Fin (p+1) → J) (x : ↥(VFC.zeros s)) (hx : ∀ i, x ∈ K (t i)),
      (a (j ∘ t)).1 ⟨zerosInto s U hU x, fun i => hle _ _ (hx i)⟩ = 0) :
    ∃ (D : Opens U) (_ : ∀ x, zerosInto s U hU x ∈ D)
      (y : RelCechH (homOrientation R n r (E := E) (openIncl U)) D p),
      relPull (ContinuousMap.id U) (A := ⊥) (A' := D) (fun _ h => h.elim)
        (idCoeff _) p y = relClass _ ⊥ p V a ha := by
  let M := homOrientation R n r (E := E) (openIncl U)
  let C : J → Set U := fun i => (zerosInto s U hU) '' K i
  let S : (Fin (p+1) → J) → Finset J := fun t => Finset.univ.image t
  let N : (Fin (p+1) → J) → Set U := fun t =>
    {u | ∃ hu : u ∈ HA.cechPatch V.cover (j ∘ t), (a (j ∘ t)).1 ⟨u, hu⟩ = 0}
  have hN : ∀ t, IsOpen (N t) := fun t => hom_zero_open R U _ _
  have hC : ∀ i, IsCompact (C i) := fun i => (hK i).image (zerosInto s U hU).continuous
  have hCN : ∀ t u, (∀ i ∈ S t, u ∈ C i) → u ∈ N t := by
    intro t u h
    have hx : ∀ i, u ∈ C (t i) := fun i => h _ (Finset.mem_image_of_mem t (Finset.mem_univ i))
    obtain ⟨x, _, rfl⟩ := hx 0
    have hxt : ∀ i, x ∈ K (t i) := by
      intro i
      obtain ⟨x', h', e⟩ := hx i
      exact (show x' = x from Subtype.ext (congrArg (fun u : U => u.val) e)) ▸ h'
    exact ⟨_, hz t x hxt⟩
  haveI : MetrizableSpace ↥U := Topology.IsEmbedding.subtypeVal.metrizableSpace
  obtain ⟨G, ho, hCG, hG⟩ := exists_shrink C hC S
    (fun t => Finset.univ_nonempty.image t) N hN hCN
  let L : J → Opens U := fun i => ⟨G i, ho i⟩ ⊓ V.cover.set (j i)
  let D : Opens U := ⨆ i, L i
  let P := expand V L
  let Q : PairCover U D := {
    cover := P.cover
    sub := Set.range Sum.inl
    sub_le := by rintro _ ⟨i, rfl⟩; exact le_iSup L i
    sub_covers := fun u h => by
      obtain ⟨i, hi⟩ := Opens.mem_iSup.mp h
      exact ⟨Sum.inl i, ⟨i, rfl⟩, hi⟩ }
  let m := expandMap V L j (fun _ => inf_le_right)
  have hp := m.pull_cocycles (idCoeff M) p a ha
  have hq : m.pull (idCoeff M) p a ∈ relCocycles M Q p := by
    refine ⟨hp.1, ?_⟩
    intro t ht
    choose w hw using ht
    have he : t = Sum.inl ∘ w := funext fun i => (hw i).symm
    subst t
    refine Subtype.ext (funext fun u => ?_)
    have hn : u.val ∈ N w := hG w u.val (fun i hi => by
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hi
      exact (u.property k).1)
    exact hn.choose_spec
  have hD : ∀ x, zerosInto s U hU x ∈ D := by
    intro x
    obtain ⟨i, hi⟩ := hc x
    exact Opens.mem_iSup.mpr ⟨i, hCG i ⟨x, hi, rfl⟩, hle i x hi⟩
  refine ⟨D, hD, relClass M D p Q _ hq, ?_⟩
  let k : PairCoverMap (ContinuousMap.id U) Q P := ⟨id, fun _ _ h => h, fun _ h => h.elim⟩
  rw [pull_on_pair _ _ _ k, ← Data.relClass_pull m]
  exact congrArg Submodule.Quotient.mk (Subtype.ext (congrArg (relIn M ⊥ p P)
    (funext fun _ => M.res_self_apply _ _)))

end Away

section Resolve
open ImplicitAtlas.Full.XP.CechOpenBasics Data
open scoped Classical
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 900000

variable (R : Type) [CommRing R] {B : Type} [TopologicalSpace B] [T2Space B] {n r : ℕ}
  [ChartedSpace (VFC.Rn n) B] [IsManifold 𝓘(ℝ, VFC.Rn n) ∞ B]
  {E : B → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace (VFC.Rn r) E)] [∀ x, TopologicalSpace (E x)]
  [FiberBundle (VFC.Rn r) E] [VectorBundle ℝ (VFC.Rn r) E]
  [ContMDiffVectorBundle ∞ (VFC.Rn r) E 𝓘(ℝ, VFC.Rn n)]
  (s : VFC.Sec n r E) [CompactSpace ↥(VFC.zeros s)]
  (O : GA.OrientationSystem ↥(VFC.zeros s) R) (θ : FibreComparison R s O)


variable (U : Opens B) (hU : ∀ x : ↥(VFC.zeros s), x.val ∈ U)
    (ψ : (homOrientation R n r (E := E) (openIncl U)).Hom
       (HA.directOpen (zerosInto s U hU) O.openModule))
    (hψ : IsComparisonHom R s O θ U hU ψ)
    {p : ℕ} (V : PairCover U ⊥) (W : HA.OpenCechCover ↥(VFC.zeros s))
    (f : PairCoverMap (zerosInto s U hU) V (markNone W))

include hψ in
omit [T2Space B] [ContMDiffVectorBundle ∞ (VFC.Rn r) E 𝓘(ℝ, VFC.Rn n)] [CompactSpace ↥(VFC.zeros s)] in
theorem primitive_value (a : HA.CechCochains (homOrientation R n r (E := E) (openIncl U)) V.cover p)
    (t : Fin (p+1) → W.ι) (x : ↥(VFC.zeros s)) (hx : x ∈ HA.cechPatch W t) :
    θ x (HA.openGerm O.openModule _ x hx ((f.pull ψ p a) t)) =
      (a (f.toFun ∘ t)).1 ⟨zerosInto s U hU x, fun k => f.le _ (hx k)⟩ := by
  have he : HA.cechPatch W t ≤ preOpen (zerosInto s U hU) (HA.cechPatch V.cover (f.toFun ∘ t)) :=
    fun _ h k => f.le _ (h k)
  change θ x (HA.openGerm O.openModule _ x hx ((O.openModule.res _ _ he).hom
    ((ψ.app (op _)).hom (a (f.toFun ∘ t))))) = _
  rw [HA.openGerm_res]
  exact hψ _ _ _ _

omit [T2Space B] [ContMDiffVectorBundle ∞ (VFC.Rn r) E 𝓘(ℝ, VFC.Rn n)] in
def hom_pull_incl (D : Opens U) (Z : Opens B) (h : ∀ u ∈ D, (u : U).val ∈ Z)
    (β : homFamilies R n r (E := E) (ContinuousMap.id B) Z) :
    homFamilies R n r (E := E) (openIncl U) D := by
  refine ⟨fun u => β.1 ⟨u.1.1, h u.1 u.2⟩, ?_⟩
  intro e _ e' _ u₀ h₁ h₂
  let φ : C(D, Z) := ⟨fun u => ⟨u.1.1, h u.1 u.2⟩,
    (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩
  obtain ⟨g, hg⟩ := β.2 e e' (φ u₀) h₁ h₂
  exact ⟨g, φ.continuous.continuousAt.eventually hg⟩

include hψ in
theorem lift_primitive [MetrizableSpace B] [Finite W.ι] (hθ : IsStalkComparison R s O θ)
    (a : HA.CechCochains (homOrientation R n r (E := E) (openIncl U)) V.cover (p+1))
    (ha : a ∈ relCocycles (homOrientation R n r (E := E) (openIncl U)) V (p+1))
    (b : HA.CechCochains O.openModule W p) (hb : b ∈ HA.cechAlt O.openModule W p)
    (hd : HA.cechD O.openModule W p b = f.pull ψ (p+1) a) :
    ∃ (D : Opens U) (_ : ∀ x, zerosInto s U hU x ∈ D)
      (y : RelCechH (homOrientation R n r (E := E) (openIncl U)) D (p+1)),
      relPull (ContinuousMap.id U) (A := ⊥) (A' := D) (fun _ h => h.elim)
        (idCoeff _) (p+1) y = relClass _ ⊥ (p+1) V a ha := by
  obtain ⟨J, hJ, j, K, G, β, hK, hcov, hle, hdeg, halt, hval⟩ :=
    lift_alt R s O θ hθ p W b hb
  let M := homOrientation R n r (E := E) (openIncl U)
  let L : J → Opens U := fun i => preOpen (openIncl U) (G i) ⊓ V.cover.set (f.toFun (j i))
  let Q := expand V L
  let m := expandMap V L (f.toFun ∘ j) (fun _ => inf_le_right)
  have hL (i : J) (x : ↥(VFC.zeros s)) (hx : x ∈ K i) : zerosInto s U hU x ∈ L i :=
    ⟨(hle i _ hx).2, f.le _ (hle i _ hx).1⟩
  let u : ∀ t : Fin (p+1) → J, M.obj (HA.cechPatch Q.cover (Sum.inl ∘ t)) :=
    fun t => hom_pull_incl R U _ (patch G t) (fun _ h k => (h k).1) (β t)
  let z := extendByZero V L M p u
  have hz : z ∈ HA.cechAlt M Q.cover p := by
    apply extendByZero_alt
    · intro t ht
      exact Subtype.ext (funext (fun x => hdeg t x.1.1 (fun i => (x.2 i).1) ht))
    · intro σ t
      exact Subtype.ext (funext (fun x => halt t x.1.1 (fun i => (x.2 i).1) σ))
  let a' := m.pull (idCoeff M) (p+1) a
  let c := a' - HA.cechD M Q.cover p z
  have hc : c ∈ relCocycles M Q (p+1) := by
    refine sub_mem (m.pull_cocycles (idCoeff M) (p+1) a ha) ?_
    exact ⟨⟨cechD_alt M Q.cover hz, cechD_cechD M Q.cover p z⟩, unmarked M _ _⟩
  have he : relClass M ⊥ (p+1) Q c hc = relClass M ⊥ (p+1) V a ha := by
    rw [← Data.relClass_pull m]
    refine (Submodule.Quotient.eq _).mpr ?_
    change relIn M ⊥ (p+1) Q (a' - HA.cechD M Q.cover p z) - relIn M ⊥ (p+1) Q a' ∈ relB M ⊥ (p+1)
    rw [map_sub, sub_right_comm, sub_self, zero_sub]
    exact neg_mem (Submodule.mem_sup_left (Submodule.mem_iSup_of_mem Q
      ⟨_, ⟨z, ⟨hz, unmarked M _ z⟩, rfl⟩, rfl⟩))
  rw [← he]
  refine away_of_compact R s U hU Q c hc Sum.inl K hK hcov hL ?_
  intro t x hx
  have hxt : x ∈ HA.cechPatch W (j ∘ t) := fun k => (hle _ x (hx k)).1
  let y : HA.cechPatch Q.cover (Sum.inl ∘ t) :=
    ⟨zerosInto s U hU x, fun k => hL _ _ (hx k)⟩
  have hterm (k : Fin (p+2)) :
      (pull M Q.cover z (Sum.inl ∘ t) k.succAbove).1 y =
      θ x (HA.openGerm O.openModule _ x hxt (pull O.openModule W b (j ∘ t) k.succAbove)) := by
    have hβ := hval (t ∘ k.succAbove) x (fun l => hx _)
    obtain ⟨hx', hx'', hβ⟩ := hβ
    unfold pull
    change ((M.res _ _ (HA.cechPatch_le_comp Q.cover (Sum.inl ∘ t) k.succAbove)).hom
      (extendByZero V L M p u (Sum.inl ∘ (t ∘ k.succAbove)))).1 y = _
    rw [extendByZero_inl, HA.openGerm_res]
    exact hβ
  change (a' (Sum.inl ∘ t)).1 y - (HA.cechD M Q.cover p z (Sum.inl ∘ t)).1 y = 0
  apply sub_eq_zero.mpr
  have ha₀ : (a' (Sum.inl ∘ t)).1 y =
      θ x (HA.openGerm O.openModule _ x hxt ((f.pull ψ (p+1) a) (j ∘ t))) :=
    (primitive_value R s O θ U hU ψ hψ V W f a _ _ hxt).symm
  rw [ha₀, ← hd, cechD_apply, cechD_apply, map_sum, map_sum,
    AddSubmonoidClass.coe_finset_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_zsmul, map_zsmul, ← hterm]
  rfl

include hψ in
theorem restriction_away [MetrizableSpace B] (hθ : IsStalkComparison R s O θ)
    (α : RelCechH (homOrientation R n r (E := E) (openIncl U)) ⊥ p)
    (hz : toOpenCechH O.openModule ⊥ p
      (relPull (zerosInto s U hU) (A := ⊥) (A' := ⊥) (fun _ h => h) ψ p α) = 0) :
    ∃ (D : Opens U) (_ : ∀ x, zerosInto s U hU x ∈ D)
      (y : RelCechH (homOrientation R n r (E := E) (openIncl U)) D p),
      relPull (ContinuousMap.id U) (A := ⊥) (A' := D) (fun _ h => h.elim)
        (idCoeff _) p y = α := by
  obtain ⟨P, a, ha, rfl⟩ := Data.exists_relClass α
  obtain ⟨H, hH, g, hg⟩ := restriction_primitive (zerosInto s U hU) ψ P a ha hz
  cases p with
  | zero =>
    have h0 : g.pull ψ 0 a = 0 := (Submodule.mem_bot R).mp hg
    letI : NormalSpace ↥(VFC.zeros s) := compact_normal _
    obtain ⟨v, hv, _, hvcl⟩ := exists_iUnion_eq_closure_subset
      (u := fun i => (H.set i : Set ↥(VFC.zeros s))) (fun i => (H.set i).2)
      (fun _ => Set.toFinite _) (by
        refine Set.eq_univ_of_forall fun x => ?_
        obtain ⟨i, hi⟩ := H.covers x
        exact Set.mem_iUnion.mpr ⟨i, hi⟩)
    refine away_of_compact R s U hU P a ha (J := H.ι) g.toFun (fun i => closure (v i))
      (fun i => isClosed_closure.isCompact) ?_ (fun i x h => g.le i (hvcl i h)) ?_
    · intro x
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (show x ∈ ⋃ i, v i from hv ▸ Set.mem_univ x)
      exact ⟨i, subset_closure hi⟩
    · intro t x hx
      have h := primitive_value R s O θ U hU ψ hψ P H g a t x (fun i => hvcl _ (hx i))
      rw [h0, Pi.zero_apply, map_zero, map_zero] at h
      exact h.symm
  | succ p =>
    obtain ⟨z, ⟨hz, -⟩, hd⟩ := hg
    exact lift_primitive R s O θ U hU ψ hψ P H g hθ a ha z hz hd

include hψ in
theorem euler_ker {ι : Type} [DecidableEq ι] [MetrizableSpace B] (hθ : IsStalkComparison R s O θ)
    (A : SectionDataAtlas s ι) (τ : ThomGroup R r E) (hp : p+r = n)
    (Φ : HA.openCechH O.openModule p →ₗ[R]
      HA.CompactCech.compactCechH (HA.CompactCech.moduleKComplex
        (HA.alphaToCompact O.openModule)) (p : ℤ))
    (hΦ : HA.CompactCech.IsOpenCompactComparison O.openModule p Φ)
    (α : RelCechH (homOrientation R n r (E := E) (openIncl U)) ⊥ p)
    (hα : IsRestriction R s A O U hU p ψ Φ α 0)
    (c : RelCechH (baseOrientation R n (openIncl U)) (compactCompl (zerosCompact s U hU)) n)
    (hc : IsCupProduct (orientationPairing R n r (E := E) (openIncl U)) hp α
      (eulerOn R s τ U hU) c) : c = 0 := by
  unfold IsRestriction at hα
  rw [map_zero] at hα
  have hz := alpha_inj O.openModule p O.sheaf hΦ (hα.symm.trans (map_zero Φ).symm)
  obtain ⟨D, hD, y, rfl⟩ := restriction_away R s O θ U hU ψ hψ hθ α hz
  refine disjoint_cup _ hp (fun _ _ _ _ _ => rfl) ?_ y _ c hc
  intro x
  by_cases h : x ∈ (zerosCompact s U hU).1
  · obtain ⟨z, rfl⟩ := h
    exact Or.inl (hD z)
  exact Or.inr h

include hψ in
theorem euler_eq {ι : Type} [DecidableEq ι] [MetrizableSpace B]
    (hθ : IsStalkComparison R s O θ) (A : SectionDataAtlas s ι)
    (τ : ThomGroup R r E) (hp : p+r = n)
    (Φ : HA.openCechH O.openModule p →ₗ[R]
      HA.CompactCech.compactCechH (HA.CompactCech.moduleKComplex
        (HA.alphaToCompact O.openModule)) (p : ℤ))
    (hΦ : HA.CompactCech.IsOpenCompactComparison O.openModule p Φ)
    (α α' : RelCechH (homOrientation R n r (E := E) (openIncl U)) ⊥ p)
    (a : HA.compactCechH (VA.orientationComplex O A.toGA.boundary) (p : ℤ))
    (hα : IsRestriction R s A O U hU p ψ Φ α a)
    (hα' : IsRestriction R s A O U hU p ψ Φ α' a)
    (c c' : RelCechH (baseOrientation R n (openIncl U)) (compactCompl (zerosCompact s U hU)) n)
    (hc : IsCupProduct (orientationPairing R n r (E := E) (openIncl U)) hp α
      (eulerOn R s τ U hU) c)
    (hc' : IsCupProduct (orientationPairing R n r (E := E) (openIncl U)) hp α'
      (eulerOn R s τ U hU) c') : c = c' := by
  obtain ⟨L, hL⟩ := cup_linear (orientationPairing R n r (E := E) (openIncl U))
    hp (fun _ _ _ _ _ => rfl) (eulerOn R s τ U hU)
  apply sub_eq_zero.mp
  refine euler_ker R s O θ U hU ψ hψ hθ A τ hp Φ hΦ (α - α') ?_ _ ?_
  · unfold IsRestriction at hα hα' ⊢
    rw [map_zero, map_sub, map_sub, map_sub, ← hα, ← hα', sub_self]
  · rw [hL, map_sub, (hL _ _).mp hc, (hL _ _).mp hc']

end Resolve

section Excision
open ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SmoothEuler.ThomClass.Sheaf.Assembly
open ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SmoothEuler.ThomClass.Local.Vanish
  (excision)
variable {X R : Type} [TopologicalSpace X] [MetrizableSpace X] [CommRing R]

/-- Excision in the direction needed to construct a supported class on an ambient
neighbourhood from one defined close to the zero set. Use dimension shifting with
the same Godement sequence as in the local Thom class construction. -/
theorem excision_surj (A W : Opens X) (hcov : ∀ x, x ∈ A ∨ x ∈ W) (p : ℕ) :
    ∀ F : HA.OpenModule R X, HA.OpenSheafCondition F → Function.Surjective (rg F A p W) := by
  haveI : MetrizableSpace ↥W := Topology.IsEmbedding.subtypeVal.metrizableSpace
  induction p with
  | zero =>
    intro F hF x
    obtain ⟨σ, rfl⟩ := gam_surj A W hF x
    have eq : gres F A (inf_le_left : W ⊓ A ≤ W) σ =
        gres F A (inf_le_right : W ⊓ A ≤ A) 0 := by
      rw [map_zero]
      exact Subtype.ext σ.2
    obtain ⟨s, hs, -⟩ := gam_glue2 hF A W A σ 0 eq
    have h : (⊤ : Opens X) ≤ W ⊔ A := fun x _ => (hcov x).symm
    refine ⟨h0 (gres F A h s), ?_⟩
    rw [rg_h0, gres_gres]
    exact congrArg (gam F A W) hs
  | succ p ih =>
    intro F hF x
    let S := godement F hF
    obtain ⟨z, hz⟩ := (S.res W).conn_surj (A := preOpen (opensVal W) A) x
    obtain ⟨w, hw⟩ := ih S.Q S.shQ z
    obtain ⟨y, hy⟩ := S.conn_total (A := A) w
    refine ⟨y, ?_⟩
    have h := conn_rg S W hy
    rw [hw] at h
    exact (S.res W).conn_unique h hz

theorem excision_bijective (A W : Opens X) (hcov : ∀ x, x ∈ A ∨ x ∈ W) (p : ℕ)
    (F : HA.OpenModule R X) (hF : HA.OpenSheafCondition F) :
    Function.Bijective (relPull (opensVal W) (A := preOpen (opensVal W) A) (A' := A)
      (fun _ h => h) (gcoeff F W) p) :=
  ⟨by
    intro a b he
    change rg F A p W a = rg F A p W b at he
    apply sub_eq_zero.mp
    exact excision A W hcov p F hF (a-b) (by rw [map_sub, he, sub_self]),
    excision_surj A W hcov p F hF⟩

end Excision

section Nested
set_option maxHeartbeats 900000

open ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SmoothEuler.ThomClass.Sheaf.Assembly
open ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SmoothEuler.ThomClass.Local.Class
  (relPull_leftInverse)
open ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SmoothEuler.Euler
  (relPull_relPull)
variable (R : Type) [CommRing R] {B : Type} [TopologicalSpace B] (r : ℕ)
    {E : B → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [TopologicalSpace (TotalSpace (VFC.Rn r) E)] [∀ x, TopologicalSpace (E x)]
    [FiberBundle (VFC.Rn r) E] [VectorBundle ℝ (VFC.Rn r) E]
    {U V : Opens B} (h : V ≤ U)

def nestedIncl : C(V, U) := ⟨fun x => ⟨x.val, h x.property⟩, continuous_subtype_val.subtype_mk _⟩

def inner : C(V, preOpen (openIncl U) V) :=
  ⟨fun x => ⟨nestedIncl h x, x.property⟩, (nestedIncl h).continuous.subtype_mk _⟩

def inside : C(V, U) := (opensVal (preOpen (openIncl U) V)).comp (inner h)

def outer (U V : Opens B) : C(preOpen (openIncl U) V, V) :=
  ⟨fun x => ⟨x.val.val, x.property⟩,
    (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩

def innerCoeff : (resOpen (orientationAlong R r (E := E) (openIncl U)) (preOpen (openIncl U) V)).Hom
    (HA.directOpen (inner h) (orientationAlong R r (E := E) ((openIncl U).comp (inside h)))) where
  app D := ModuleCat.ofHom {
    toFun := fun σ => ⟨fun z => σ.1 ⟨inside h z.1, val_mem_img (w := inner h z.1) z.2⟩, by
      intro e _ z₀ hz₀
      let f : C(preOpen (inner h) D.unop, img (preOpen (openIncl U) V) D.unop) :=
        ⟨fun z => ⟨inside h z.1, val_mem_img (w := inner h z.1) z.2⟩,
          ((inside h).continuous.comp continuous_subtype_val).subtype_mk _⟩
      obtain ⟨v, hv⟩ := σ.2 e (f z₀) hz₀
      exact ⟨v, f.continuous.continuousAt.eventually hv⟩⟩
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  naturality _ _ _ := rfl

def outerCoeff : (orientationAlong R r (E := E) ((openIncl U).comp (inside h))).Hom
    (HA.directOpen (outer U V) (resOpen (orientationAlong R r (E := E) (openIncl U))
      (preOpen (openIncl U) V))) where
  app D := ModuleCat.ofHom {
    toFun := fun σ => ⟨fun z => σ.1 ⟨⟨z.1.1, (mem_img.mp z.2).1⟩, (mem_img.mp z.2).2⟩, by
      intro e _ z₀ hz₀
      let f : C(img (preOpen (openIncl U) V) (preOpen (outer U V) D.unop), D.unop) :=
        ⟨fun z => ⟨⟨z.1.1, (mem_img.mp z.2).1⟩, (mem_img.mp z.2).2⟩,
          ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _).subtype_mk _⟩
      obtain ⟨v, hv⟩ := σ.2 e (f z₀) hz₀
      exact ⟨v, f.continuous.continuousAt.eventually hv⟩⟩
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  naturality _ _ _ := rfl

private theorem bijective_of_parts {C D H : Type 1} (f : C → D) (g : D → H) (j : C → H)
    (hf : Function.Bijective f) (hg : Function.Bijective g)
    (he : ∀ x, j x = g (f x)) : Function.Bijective j := by
  rw [show j = g ∘ f from funext he]
  exact hg.comp hf

private theorem bijective_pull_comp {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] {K : HA.OpenModule R Y} {G : HA.OpenModule R X}
    {F : HA.OpenModule R Z} {A : Opens X} {A' : Opens Y} {A0 : Opens Z}
    (p : ℕ) (g : C(X, Y)) (hg : ∀ x ∈ A, g x ∈ A')
    (ψ : K.Hom (HA.directOpen g G)) (f : C(Z, X)) (hf : ∀ x ∈ A0, f x ∈ A)
    (φ : G.Hom (HA.directOpen f F)) (h : ∀ x ∈ A0, g.comp f x ∈ A')
    (χ : K.Hom (HA.directOpen (g.comp f) F))
    (hχ : ∀ (O : Opens Y) (s : K.obj O),
      (χ.app (op O)).hom s = (φ.app (op (preOpen g O))).hom ((ψ.app (op O)).hom s))
    (h₀ : Function.Bijective (relPull g hg ψ p)) (h₁ : Function.Bijective (relPull f hf φ p)) :
    Function.Bijective (relPull (g.comp f) h χ p) :=
  bijective_of_parts (relPull g hg ψ p) (relPull f hf φ p) (relPull (g.comp f) h χ p) h₀ h₁
    (fun x => (relPull_relPull g hg ψ f hf φ h χ hχ x).symm)

theorem inner_bijective (D : Opens U) (D' : Opens V)
    (hd : ∀ x : V, x ∈ D' ↔ inside h x ∈ D) (p : ℕ) :
    Function.Bijective (relPull (inner h) (A := D')
      (A' := preOpen (opensVal (preOpen (openIncl U) V)) D)
      (fun x => (hd x).mp) (innerCoeff R r (E := E) h) p) := by
  let W := preOpen (openIncl U) V
  let i := inner h
  let j := outer U V
  let D₀ := preOpen (opensVal W) D
  have hi : ∀ x ∈ D', i x ∈ D₀ := fun x hx => (hd x).mp hx
  have hj : ∀ x ∈ D₀, j x ∈ D' := fun x hx => (hd (j x)).mpr hx
  let l := relPull i hi (innerCoeff R r (E := E) h) p
  let k := relPull j hj (outerCoeff R r (E := E) h) p
  have h₁ : Function.LeftInverse k l := relPull_leftInverse i j hi hj (fun _ => rfl)
    (innerCoeff R r (E := E) h) (outerCoeff R r (E := E) h) (fun _ _ => rfl)
  have h₂ : Function.RightInverse k l := relPull_leftInverse j i hj hi (fun _ => rfl)
    (outerCoeff R r (E := E) h) (innerCoeff R r (E := E) h) (fun _ _ => rfl)
  exact ⟨h₁.injective, h₂.surjective⟩

/-- Excision for the actual orientation pullback used in SectionEuler,
with the smaller domain indexed by an open set of the original base. -/
theorem orientation_exc [MetrizableSpace B] (D : Opens U) (D' : Opens V)
    (hd : ∀ x : V, x ∈ D' ↔ inside h x ∈ D)
    (hw : ∀ x : U, x ∈ D ∨ x.val ∈ V) (p : ℕ) :
    Function.Bijective (relPull (inside h) (A := D') (A' := D) (fun x => (hd x).mp)
      (orientationPull R r (E := E) (openIncl U) (inside h)) p) := by
  haveI : MetrizableSpace ↥U := Topology.IsEmbedding.subtypeVal.metrizableSpace
  let W := preOpen (openIncl U) V
  let F := orientationAlong R r (E := E) (openIncl U)
  have hL := excision_bijective D W hw p F (orientationAlong_isSheaf R r (openIncl U))
  let i := inner h
  let D₀ := preOpen (opensVal W) D
  have hi : ∀ x ∈ D', i x ∈ D₀ := fun x hx => (hd x).mp hx
  exact bijective_pull_comp R (K := F) (G := resOpen F W)
    (F := orientationAlong R r (E := E) ((openIncl U).comp (inside h))) (A := D₀) (A' := D) (A0 := D')
    p (opensVal W) (fun _ h => h) (gcoeff F W) i hi (innerCoeff R r (E := E) h)
    (fun x => (hd x).mp) (orientationPull R r (E := E) (openIncl U) (inside h))
    (fun _ _ => rfl) hL (inner_bijective R r (E := E) h D D' hd p)

end Nested

section Natural
open ImplicitAtlas.Full.XP.CechOpenBasics Data
open scoped Classical
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 900000

variable (R : Type) [CommRing R] {B : Type} [TopologicalSpace B] [T2Space B] {n r : ℕ}
  [ChartedSpace (VFC.Rn n) B] [IsManifold 𝓘(ℝ, VFC.Rn n) ∞ B]
  {E : B → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace (VFC.Rn r) E)] [∀ x, TopologicalSpace (E x)]
  [FiberBundle (VFC.Rn r) E] [VectorBundle ℝ (VFC.Rn r) E]
  [ContMDiffVectorBundle ∞ (VFC.Rn r) E 𝓘(ℝ, VFC.Rn n)]
  (s : VFC.Sec n r E) [CompactSpace ↥(VFC.zeros s)]
  (O : GA.OrientationSystem ↥(VFC.zeros s) R) (θ : FibreComparison R s O)

open ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SmoothEuler.Euler
  (relPull_relPull)

variable {U V : Opens B} (h : V ≤ U)
    (hU : ∀ x : ↥(VFC.zeros s), x.val ∈ U)
    (hV : ∀ x : ↥(VFC.zeros s), x.val ∈ V)

def hom_inside :
    (homOrientation R n r (E := E) (openIncl U)).Hom
      (HA.directOpen (inside h) (homOrientation R n r (E := E) (openIncl V))) where
  app Z := ModuleCat.ofHom {
    toFun := fun σ => ⟨fun z => σ.1 ⟨inside h z.1, z.2⟩, by
      intro e _ e' _ z₀ h₁ h₂
      let f : C(preOpen (inside h) Z.unop, Z.unop) :=
        ⟨fun z => ⟨inside h z.1, z.2⟩, ((inside h).continuous.comp continuous_subtype_val).subtype_mk _⟩
      obtain ⟨v, hv⟩ := σ.2 e e' (f z₀) h₁ h₂
      exact ⟨v, f.continuous.continuousAt.eventually hv⟩⟩
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  naturality _ _ _ := rfl

variable {p : ℕ}

def test_inside := relPull (inside h) (A := ⊥) (A' := ⊥) (fun _ h => h)
  (hom_inside R (n := n) (r := r) (E := E) h) p

theorem restriction_inside {ι : Type} [DecidableEq ι] (A : SectionDataAtlas s ι)
    {ψ ψ'} (hψ : IsComparisonHom R s O θ U hU ψ)
    (hψ' : IsComparisonHom R s O θ V hV ψ')
    {Φ : HA.openCechH O.openModule p →ₗ[R]
      HA.CompactCech.compactCechH (HA.CompactCech.moduleKComplex
        (HA.alphaToCompact O.openModule)) (p : ℤ)}
    {α : RelCechH (homOrientation R n r (E := E) (openIncl U)) ⊥ p}
    {a : HA.compactCechH (VA.orientationComplex O A.toGA.boundary) (p : ℤ)}
    (hα : IsRestriction R s A O U hU p ψ Φ α a) :
    IsRestriction R s A O V hV p ψ' Φ (test_inside R (n := n) (r := r) (E := E) h α) a := by
  unfold IsRestriction test_inside
  refine hα.trans (congrArg Φ (congrArg (toOpenCechH O.openModule ⊥ p) ?_))
  symm
  refine relPull_relPull (inside h) (A := ⊥) (A' := ⊥) (fun _ h => h)
    (hom_inside R (n := n) (r := r) (E := E) h) (zerosInto s V hV)
    (A0 := ⊥) (fun _ h => h) ψ' (fun _ h => h) ψ ?_ α
  intro W z
  apply (HA.Impl.GermFamily.germFamilyMap_bijective O.sheaf
    (preOpen (zerosInto s U hU) W)).1
  refine Subtype.ext (funext fun x => (θ x.1).injective ?_)
  exact (hψ W z x.1 x.2).trans
    (hψ' (preOpen (inside h) W)
      (((hom_inside R (n := n) (r := r) (E := E) h).app (op W)).hom z) x.1 x.2).symm

omit [IsManifold 𝓘(ℝ, VFC.Rn n) ∞ B] [ContMDiffVectorBundle ∞ (VFC.Rn r) E 𝓘(ℝ, VFC.Rn n)] [∀ x, Module ℝ (E x)] [VectorBundle ℝ (VFC.Rn r) E] in
theorem exact_zero_preimage (x : V) :
    x ∈ compactCompl (zerosCompact s V hV) ↔ inside h x ∈ compactCompl (zerosCompact s U hU) := by
  constructor
  · rintro hx ⟨y, e⟩
    exact hx ⟨y, Subtype.ext (congrArg (fun u : U => u.val) e)⟩
  · rintro hx ⟨y, rfl⟩
    exact hx ⟨y, rfl⟩

omit [IsManifold 𝓘(ℝ, VFC.Rn n) ∞ B] [ContMDiffVectorBundle ∞ (VFC.Rn r) E 𝓘(ℝ, VFC.Rn n)] in
theorem euler_inside (τ : ThomGroup R r E) :
    relPull (inside h) (A := compactCompl (zerosCompact s V hV))
      (A' := compactCompl (zerosCompact s U hU))
      (fun x => (exact_zero_preimage s h hU hV x).mp)
      (orientationPull R r (E := E) (openIncl U) (inside h)) r (eulerOn R s τ U hU) =
    eulerOn R s τ V hV := by
  unfold eulerOn
  exact relPull_relPull (openIncl U) _ (orientationPull R r (E := E) (ContinuousMap.id B)
    (openIncl U)) (inside h) _ (orientationPull R r (E := E) (openIncl U) (inside h)) _
    (orientationPull R r (E := E) (ContinuousMap.id B) (openIncl V)) (fun _ _ => rfl) _

def base_inside :
    RelCechH (baseOrientation R n (openIncl U)) (compactCompl (zerosCompact s U hU)) n →ₗ[R]
    RelCechH (baseOrientation R n (openIncl V)) (compactCompl (zerosCompact s V hV)) n :=
  relPull (inside h) (A := compactCompl (zerosCompact s V hV))
    (A' := compactCompl (zerosCompact s U hU)) (fun x => (exact_zero_preimage s h hU hV x).mp)
    (orientationPull R n (E := TangentFibre n B) (openIncl U) (inside h)) n

omit [ContMDiffVectorBundle ∞ (VFC.Rn r) E 𝓘(ℝ, VFC.Rn n)] [∀ x, Module ℝ (E x)] [VectorBundle ℝ (VFC.Rn r) E] in
theorem base_inside_bijective [MetrizableSpace B] : Function.Bijective (base_inside R s h hU hV) := by
  refine orientation_exc R n h _ _ (exact_zero_preimage s h hU hV) ?_ n
  intro x
  by_cases hx : x ∈ (zerosCompact s U hU).1
  · obtain ⟨y, rfl⟩ := hx
    exact Or.inr (hV y)
  exact Or.inl hx

omit [ContMDiffVectorBundle ∞ (VFC.Rn r) E 𝓘(ℝ, VFC.Rn n)] in
theorem cup_inside (τ : ThomGroup R r E) (hp : p+r = n)
    {α : RelCechH (homOrientation R n r (E := E) (openIncl U)) ⊥ p}
    {c : RelCechH (baseOrientation R n (openIncl U)) (compactCompl (zerosCompact s U hU)) n}
    (hc : IsCupProduct (orientationPairing R n r (E := E) (openIncl U)) hp α
      (eulerOn R s τ U hU) c) :
    IsCupProduct (orientationPairing R n r (E := E) (openIncl V)) hp
      (test_inside R (n := n) (r := r) (E := E) h α)
      (eulerOn R s τ V hV) (base_inside R s h hU hV c) := by
  rw [← euler_inside R s h hU hV τ]
  exact cup_pull (inside h) (exact_zero_preimage s h hU hV)
    (hom_inside R (n := n) (r := r) (E := E) h) (orientationPull R r (E := E) (openIncl U) (inside h))
    (orientationPull R n (E := TangentFibre n B) (openIncl U) (inside h))
    (orientationPairing R n r (E := E) (openIncl V)) _ (fun _ _ _ => rfl) hc

end Natural

section Graph
open ImplicitAtlas.Full.XP.CechOpenBasics Data
open scoped Classical
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 900000

variable (R : Type) [CommRing R] {B : Type} [TopologicalSpace B] [T2Space B] {n r : ℕ}
  [ChartedSpace (VFC.Rn n) B] [IsManifold 𝓘(ℝ, VFC.Rn n) ∞ B]
  {E : B → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace (VFC.Rn r) E)] [∀ x, TopologicalSpace (E x)]
  [FiberBundle (VFC.Rn r) E] [VectorBundle ℝ (VFC.Rn r) E]
  [ContMDiffVectorBundle ∞ (VFC.Rn r) E 𝓘(ℝ, VFC.Rn n)]
  (s : VFC.Sec n r E) [CompactSpace ↥(VFC.zeros s)]
  (O : GA.OrientationSystem ↥(VFC.zeros s) R) (θ : FibreComparison R s O)


variable {ι : Type} [DecidableEq ι] (A : SectionDataAtlas s ι)
    {p : ℕ} (hp : p + r = n)
    (Φ : HA.openCechH O.openModule p →ₗ[R] HA.CompactCech.compactCechH
      (HA.CompactCech.moduleKComplex (HA.alphaToCompact O.openModule)) (p : ℤ))
    (τ : ThomGroup R r E) (U : Opens B) (hU : ∀ x : ↥(VFC.zeros s), x.val ∈ U)

/-- The graph of the Gysin map described by extending the test to some smaller
neighbourhood. No trace or choice of normalized point class is involved. -/
def eulerGraph (a : HA.compactCechH (VA.orientationComplex O A.toGA.boundary) (p : ℤ))
    (c : RelCechH (baseOrientation R n (openIncl U)) (compactCompl (zerosCompact s U hU)) n) : Prop :=
  ∃ (V : Opens B) (h : V ≤ U) (hV : ∀ x : ↥(VFC.zeros s), x.val ∈ V)
    (ψ : (homOrientation R n r (E := E) (openIncl V)).Hom
       (HA.directOpen (zerosInto s V hV) O.openModule))
    (α : RelCechH (homOrientation R n r (E := E) (openIncl V)) ⊥ p),
    IsComparisonHom R s O θ V hV ψ ∧ IsRestriction R s A O V hV p ψ Φ α a ∧
    IsCupProduct (orientationPairing R n r (E := E) (openIncl V)) hp α
      (eulerOn R s τ V hV) (base_inside R s h hU hV c)

variable (hθ : IsStalkComparison R s O θ)
    (hΦ : HA.CompactCech.IsOpenCompactComparison O.openModule p Φ)

include hθ hΦ in
theorem graph_total [MetrizableSpace B]
    (a : HA.compactCechH (VA.orientationComplex O A.toGA.boundary) (p : ℤ)) :
    ∃ c, eulerGraph R s O θ A hp Φ τ U hU a c := by
  have hd := Data.proved R B n r E ι s A O θ hθ p hp
  obtain ⟨W, hW, hw⟩ := hd.2.2 Φ hΦ a
  obtain ⟨ψ, hψ⟩ := (hd.1 W hW).1
  obtain ⟨α, hα⟩ := hw ψ hψ
  let V := W ⊓ U
  have hV : ∀ x : ↥(VFC.zeros s), x.val ∈ V := fun x => ⟨hW x, hU x⟩
  obtain ⟨φ, hφ⟩ := (hd.1 V hV).1
  have hy := restriction_inside R s O θ (show V ≤ W from inf_le_left)
    hW hV A hψ hφ hα
  obtain ⟨z, hz⟩ := (hd.1 V hV).2 τ
    (test_inside R (n := n) (r := r) (E := E) (show V ≤ W from inf_le_left) α) hp
  obtain ⟨c, he⟩ := (base_inside_bijective R s (show V ≤ U from inf_le_right) hU hV).2 z
  exact ⟨c, V, inf_le_right, hV, φ, _, hφ, hy, he.symm ▸ hz⟩


open ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SmoothEuler.Euler
  (relPull_relPull)

omit [ContMDiffVectorBundle ∞ (VFC.Rn r) E 𝓘(ℝ, VFC.Rn n)] [∀ x, Module ℝ (E x)] [VectorBundle ℝ (VFC.Rn r) E] in
theorem base_inside_comp {V W : Opens B} (i : V ≤ U) (j : W ≤ V)
    (hV : ∀ x : ↥(VFC.zeros s), x.val ∈ V) (hW : ∀ x : ↥(VFC.zeros s), x.val ∈ W)
    (c : RelCechH (baseOrientation R n (openIncl U)) (compactCompl (zerosCompact s U hU)) n) :
    base_inside R s j hV hW (base_inside R s i hU hV c) =
    base_inside R s (j.trans i) hU hW c := by
  exact relPull_relPull (inside i) (fun x => (exact_zero_preimage s i hU hV x).mp)
    (orientationPull R n (E := TangentFibre n B) (openIncl U) (inside i))
    (inside j) (fun x => (exact_zero_preimage s j hV hW x).mp)
    (orientationPull R n (E := TangentFibre n B) (openIncl V) (inside j))
    (fun x => (exact_zero_preimage s (j.trans i) hU hW x).mp)
    (orientationPull R n (E := TangentFibre n B) (openIncl U) (inside (j.trans i)))
    (fun _ _ => rfl) c

omit [ContMDiffVectorBundle ∞ (VFC.Rn r) E 𝓘(ℝ, VFC.Rn n)] [∀ x, Module ℝ (E x)] [VectorBundle ℝ (VFC.Rn r) E] in
theorem base_inside_id [MetrizableSpace B]
    (c : RelCechH (baseOrientation R n (openIncl U)) (compactCompl (zerosCompact s U hU)) n) :
    base_inside R s le_rfl hU hU c = c :=
  (base_inside_bijective R s le_rfl hU hU).1
    (base_inside_comp R s U hU le_rfl le_rfl hU hU c)

theorem graph_here [MetrizableSpace B]
    {ψ} (hψ : IsComparisonHom R s O θ U hU ψ)
    {α : RelCechH (homOrientation R n r (E := E) (openIncl U)) ⊥ p}
    {a : HA.compactCechH (VA.orientationComplex O A.toGA.boundary) (p : ℤ)}
    {c : RelCechH (baseOrientation R n (openIncl U)) (compactCompl (zerosCompact s U hU)) n}
    (hα : IsRestriction R s A O U hU p ψ Φ α a)
    (hc : IsCupProduct (orientationPairing R n r (E := E) (openIncl U)) hp α
      (eulerOn R s τ U hU) c) : eulerGraph R s O θ A hp Φ τ U hU a c :=
  ⟨U, le_rfl, hU, ψ, α, hψ, hα, by rw [base_inside_id R s U hU c]; exact hc⟩


variable {a b : HA.compactCechH (VA.orientationComplex O A.toGA.boundary) (p : ℤ)}
    {c d : RelCechH (baseOrientation R n (openIncl U)) (compactCompl (zerosCompact s U hU)) n}

omit [ContMDiffVectorBundle ∞ (VFC.Rn r) E 𝓘(ℝ, VFC.Rn n)] in
theorem cup_inside_chain {V W : Opens B} (i : V ≤ U) (j : W ≤ V)
    (hV : ∀ x : ↥(VFC.zeros s), x.val ∈ V) (hW : ∀ x : ↥(VFC.zeros s), x.val ∈ W)
    (α : RelCechH (homOrientation R n r (E := E) (openIncl V)) ⊥ p)
    (x : RelCechH (baseOrientation R n (openIncl U)) (compactCompl (zerosCompact s U hU)) n)
    (hc : IsCupProduct (orientationPairing R n r (E := E) (openIncl V)) hp α
        (eulerOn R s τ V hV) (base_inside R s i hU hV x)) :
    IsCupProduct (orientationPairing R n r (E := E) (openIncl W)) hp
      (test_inside R (n := n) (r := r) (E := E) j α)
      (eulerOn R s τ W hW) (base_inside R s (j.trans i) hU hW x) := by
  have H := cup_inside R s j hV hW τ hp (α := α) (c := base_inside R s i hU hV x) hc
  rw [base_inside_comp R s U hU i j hV hW x] at H
  exact H

include hθ in
theorem graph_together [MetrizableSpace B]
    (ha : eulerGraph R s O θ A hp Φ τ U hU a c) (hb : eulerGraph R s O θ A hp Φ τ U hU b d) :
    ∃ (V : Opens B) (i : V ≤ U) (hV : ∀ x : ↥(VFC.zeros s), x.val ∈ V)
      (ψ : (homOrientation R n r (E := E) (openIncl V)).Hom
        (HA.directOpen (zerosInto s V hV) O.openModule))
      (α β : RelCechH (homOrientation R n r (E := E) (openIncl V)) ⊥ p),
      IsComparisonHom R s O θ V hV ψ ∧ IsRestriction R s A O V hV p ψ Φ α a ∧
      IsRestriction R s A O V hV p ψ Φ β b ∧
      IsCupProduct (orientationPairing R n r (E := E) (openIncl V)) hp α
        (eulerOn R s τ V hV) (base_inside R s i hU hV c) ∧
      IsCupProduct (orientationPairing R n r (E := E) (openIncl V)) hp β
        (eulerOn R s τ V hV) (base_inside R s i hU hV d) := by
  obtain ⟨W, i, hW, ψ, α, hψ, hα, hc⟩ := ha
  obtain ⟨Z, j, hZ, φ, β, hφ, hβ, hd⟩ := hb
  let V := W ⊓ Z
  have hV : ∀ x : ↥(VFC.zeros s), x.val ∈ V := fun x => ⟨hW x, hZ x⟩
  have l : V ≤ W := inf_le_left
  have k : V ≤ Z := inf_le_right
  obtain ⟨χ, hχ⟩ := ((Data.proved R B n r E ι s A O θ hθ p hp).1 V hV).1
  exact ⟨V, l.trans i, hV, χ,
    test_inside R (n := n) (r := r) (E := E) l α,
    test_inside R (n := n) (r := r) (E := E) k β, hχ,
    restriction_inside R s O θ l hW hV A hψ hχ hα,
    restriction_inside R s O θ k hZ hV A hφ hχ hβ,
    cup_inside_chain R s hp τ U hU i l hW hV α c hc,
    cup_inside_chain R s hp τ U hU j k hZ hV β d hd⟩


include hθ hΦ in
theorem graph_unique [MetrizableSpace B]
    (ha : eulerGraph R s O θ A hp Φ τ U hU a c) (hb : eulerGraph R s O θ A hp Φ τ U hU a d) :
    c = d := by
  obtain ⟨V, i, hV, ψ, α, β, hψ, hα, hβ, hc, hd⟩ :=
    graph_together R s O θ A hp Φ τ U hU hθ ha hb
  exact (base_inside_bijective R s i hU hV).1
    (euler_eq R s O θ V hV ψ hψ hθ A τ hp Φ hΦ α β a hα hβ _ _ hc hd)

include hθ in
theorem graph_add [MetrizableSpace B]
    (ha : eulerGraph R s O θ A hp Φ τ U hU a c) (hb : eulerGraph R s O θ A hp Φ τ U hU b d) :
    eulerGraph R s O θ A hp Φ τ U hU (a+b) (c+d) := by
  obtain ⟨V, i, hV, ψ, α, β, hψ, hα, hβ, hc, hd⟩ :=
    graph_together R s O θ A hp Φ τ U hU hθ ha hb
  refine ⟨V, i, hV, ψ, α + β, hψ, ?_, ?_⟩
  · unfold IsRestriction at hα hβ ⊢
    rw [map_add, map_add, map_add, map_add, hα, hβ]
  · obtain ⟨L, hL⟩ := cup_linear (orientationPairing R n r (E := E) (openIncl V))
      hp (fun _ _ _ _ _ => rfl) (eulerOn R s τ V hV)
    exact (hL _ _).mpr ((map_add L α β).trans ((congrArg₂ (· + ·)
      ((hL _ _).mp hc) ((hL _ _).mp hd)).trans (map_add (base_inside R s i hU hV) c d).symm))

theorem graph_smul (z : R) (ha : eulerGraph R s O θ A hp Φ τ U hU a c) :
    eulerGraph R s O θ A hp Φ τ U hU (z • a) (z • c) := by
  obtain ⟨V, i, hV, ψ, α, hψ, hα, hc⟩ := ha
  refine ⟨V, i, hV, ψ, z • α, hψ, ?_, ?_⟩
  · unfold IsRestriction at hα ⊢
    rw [map_smul, map_smul, map_smul, map_smul, hα]
  · obtain ⟨L, hL⟩ := cup_linear (orientationPairing R n r (E := E) (openIncl V))
      hp (fun _ _ _ _ _ => rfl) (eulerOn R s τ V hV)
    exact (hL _ _).mpr ((map_smul L z α).trans ((congrArg (z • ·)
      ((hL _ _).mp hc)).trans (map_smul (base_inside R s i hU hV) z c).symm))

include hθ hΦ in
theorem exists_gysin [MetrizableSpace B] :
    ∃ g : HA.compactCechH (VA.orientationComplex O A.toGA.boundary) (p : ℤ) →ₗ[R]
      RelCechH (baseOrientation R n (openIncl U)) (compactCompl (zerosCompact s U hU)) n,
      ∀ a c, eulerGraph R s O θ A hp Φ τ U hU a c ↔ g a = c := by
  choose g hg using graph_total R s O θ A hp Φ τ U hU hθ hΦ
  let G : HA.compactCechH (VA.orientationComplex O A.toGA.boundary) (p : ℤ) →ₗ[R]
      RelCechH (baseOrientation R n (openIncl U)) (compactCompl (zerosCompact s U hU)) n :=
    { toFun := g
      map_add' := fun x y => graph_unique R s O θ A hp Φ τ U hU hθ hΦ (hg _)
        (graph_add R s O θ A hp Φ τ U hU hθ (hg x) (hg y))
      map_smul' := fun z x => graph_unique R s O θ A hp Φ τ U hU hθ hΦ (hg _)
        (graph_smul R s O θ A hp Φ τ U hU z (hg x)) }
  exact ⟨G, fun x y => ⟨graph_unique R s O θ A hp Φ τ U hU hθ hΦ (hg x),
    fun e => e ▸ (show eulerGraph R s O θ A hp Φ τ U hU x (G x) from hg x)⟩⟩

end Graph


section EvaluatePoint
open ImplicitAtlas.Full.VA
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 900000

/-- Compare two linear functionals on a spanning family, allowing a change
between the arithmetic and geometric presentations of the degree. -/
theorem eval_points {R X : Type} [CommRing R] (F : ℤ → Type*)
    [∀ d, AddCommGroup (F d)] [∀ d, Module R (F d)]
    {p d : ℤ} (e : p = d) (v : F d →ₗ[R] R) (w : F p →ₗ[R] R) (σ : ℤ)
    (f : X → F d) (hv : ∀ x, v (f x) = 1)
    (hs : ∀ a, a ∈ Submodule.span R (Set.range f))
    (hw : ∀ x (a : F p), HEq a (f x) → σ • w a = 1)
    (a : F p) (a' : F d) (ha : HEq a a') : v a' = σ • w a := by
  subst p
  obtain rfl := eq_of_heq ha
  clear ha
  induction hs a using Submodule.span_induction with
  | mem a h =>
    obtain ⟨x, rfl⟩ := h
    exact (hv x).trans (hw x _ HEq.rfl).symm
  | zero => rw [map_zero, map_zero, smul_zero]
  | add x y _ _ hx hy => rw [map_add, map_add, hx, hy, smul_add]
  | smul t x _ hx => rw [map_smul, map_smul, hx, smul_comm]


/-- Remaining local normalization: for a class dual to a single singular
point, the relative Euler pairing maps to the corresponding compact point
generator, with a sign independent of both the section and the coefficient ring.
This formulation refers neither to a virtual trace nor to a base trace. -/
def PointNormalization (R : Type) [CommRing R] (σ : ℤˣ) : Prop :=
  ∀ (l : HA.RelativeShuffleLeibniz R) (O : GA.OrientationSystem ↥(VFC.zeros s) R)
    (θ : FibreComparison R s O) (e : GA.OrientationIdentification A.toGA R O),
    IsStalkComparison R s O θ → IsCanonicalSectionFrame R s A l O θ e →
    GA.CompatibleIdentification A.toGA R O e →
  ∀ (h : GA.UnitsAt A.toGA.lab R) (hv : GA.RestrictionValid A.toGA (↑(∅ : Finset ι) : Set ι)),
    letI : IsEmpty ↥(↑(∅ : Finset ι) : Set ι) := ⟨fun i => Finset.not_mem_empty _ i.property⟩
    let T := A.toGA.restrict (↑(∅ : Finset ι) : Set ι) hv
    let hT := unitsAt_restrict A.toGA (↑(∅ : Finset ι) : Set ι) hv R h
    let C := virtualRel T R hT
    let F := orientationComplex O A.toGA.boundary
    ∀ (u : GA.NormalProductLaws T R) (j : HA.KArrow (HA.degreeZero C) F)
      (q : (C.obj (fullSupport ↥(VFC.zeros s))).homology ((n : ℤ) - r) ≃ₗ[R]
        HA.compactCechH F ((n : ℤ) - r)),
      IsRelativeOrientationIdentification T R hT O u
        (restrictFrames A.toGA (↑(∅ : Finset ι) : Set ι) hv R O e) j →
      comparisonSquare C F j ((n : ℤ) - r) q →
    ∀ (p : ℕ) (hp : p + r = n) (U : Opens B) (hU : ∀ x : ↥(VFC.zeros s), x.val ∈ U)
      (τ : ThomGroup R r E), IsThomClass R r τ →
    ∀ Φ, HA.CompactCech.IsOpenCompactComparison O.openModule p Φ →
    ∀ (hr : T.charts.reg ∅ = Set.univ) (b : R ≃ₗ[R] GA.ObsLine T.lab Finset.univ R)
      (x : ↥(VFC.zeros s)) (a : HA.compactCechH F (p : ℤ)), HEq a (dualPoint T hT hr q b x) →
    ∀ c, eulerGraph R s O θ A hp Φ τ U hU a c →
      ∃ k, IsPointClass R n U (zerosInto s U hU x) k ∧
        (σ : ℤ) • toCompactH _ n (zerosCompact s U hU) c =
          toCompactH _ n ⟨{zerosInto s U hU x}, isCompact_singleton⟩ k


theorem of_point_normalization [MetrizableSpace B] (R : Type) [CommRing R] (σ : ℤˣ)
    (hs : VFC.regular s) (hn : PointNormalization s A R σ) :
    VirtualEulerStatement R s A σ := by
  intro l O θ e hθ hc he h v hv
  refine ⟨fun hnr => zero_functional s A R
    (VFC.zeros_eq_empty_of_regular_of_lt s hs hnr) O v, ?_⟩
  intro p hp U hU τ hτ μ hμ ψ hψ Φ hΦ α c hcup a a' ha hres
  obtain ⟨hv₀, u, j, q, tr, hj, hq, ht, rfl⟩ := hv.2.2 ∅ (empty_covers s A hs)
  let S := (↑(∅ : Finset ι) : Set ι)
  letI : IsEmpty ↥S := ⟨fun i => Finset.not_mem_empty _ i.property⟩
  let T := A.toGA.restrict S hv₀
  let hT := unitsAt_restrict A.toGA S hv₀ R h
  have hr : T.charts.reg ∅ = Set.univ := regular_zero_chart s (toThickening A.datum) hs
  obtain ⟨b⟩ := ImplicitAtlas.Full.GA.Impl.LineRank.obs_rank R T.lab Finset.univ
  obtain ⟨g, hg⟩ := exists_gysin R s O θ A hp Φ τ U hU hθ hΦ
  have hgc := (hg a c).mp (graph_here R s O θ A hp Φ τ U hU hψ hres hcup)
  rw [← hgc]
  let w := μ.comp ((toCompactH (baseOrientation R n (openIncl U)) n (zerosCompact s U hU)).comp g)
  refine eval_points (R := R) (fun d => HA.compactCechH (orientationComplex O A.toGA.boundary) d)
    (show (p : ℤ) = (n : ℤ) - r by omega) _ w (σ : ℤ) (dualPoint T hT hr q b)
    (dualPoint_value T hT hr q b tr ht) (dualPoint_span T hT hr q b) ?_ a a' ha
  intro x y hy
  obtain ⟨k, hk, heq⟩ := hn l O θ e hθ hc he h hv₀ u j q hj hq p hp U hU τ hτ Φ hΦ
    hr b x y hy (g y) ((hg _ _).mpr rfl)
  have hμe := congrArg μ heq
  rw [map_zsmul, hμ _ _ hk] at hμe
  exact hμe

theorem regular_of_point_normalization (sign : ℕ → ℕ → ℤˣ)
    (hd : ∀ (R : Type) [CommRing R] (B : Type) [TopologicalSpace B] [T2Space B]
      [MetrizableSpace B] (n r : ℕ)
      [ChartedSpace (VFC.Rn n) B] [IsManifold 𝓘(ℝ, VFC.Rn n) ∞ B]
      (E : B → Type) [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
      [TopologicalSpace (TotalSpace (VFC.Rn r) E)] [∀ x, TopologicalSpace (E x)]
      [FiberBundle (VFC.Rn r) E] [VectorBundle ℝ (VFC.Rn r) E]
      [ContMDiffVectorBundle ∞ (VFC.Rn r) E 𝓘(ℝ, VFC.Rn n)]
      (ι : Type) [DecidableEq ι] (s : VFC.Sec n r E)
      [CompactSpace ↥(VFC.zeros s)] (A : SectionDataAtlas s ι),
      VFC.regular s → (VFC.zeros s).Nonempty → r ≤ n → PointNormalization s A R (sign n r)) :
    SectionSignRegularCase := by
  refine ⟨sign, ?_⟩
  intro R _ B _ _ _ n r _ _ E _ _ _ _ _ _ _ ι _ s _ A hs
  rcases Set.eq_empty_or_nonempty (VFC.zeros s) with hz | hz
  · exact empty_case s A R hz _
  have hle : r ≤ n := le_of_not_gt fun h =>
    hz.ne_empty (VFC.zeros_eq_empty_of_regular_of_lt s hs h)
  exact of_point_normalization s A R _ hs (hd R B n r E ι s A hs hz hle)


end EvaluatePoint

section HalfSpaceSplit

abbrev FaceLabel (n : ℕ) := Option (Fin n × Bool)

def labelRank (k : Fin (n+1)) : FaceLabel n → Fin (n+1)
  | none => k
  | some (i, _) => k.succAbove i

def positiveLabel : FaceLabel n → Prop
  | none => True
  | some (_, b) => b = true

theorem rank_none (k : Fin (n+1)) (t : Fin (n+1) → FaceLabel n)
    (ht : ∀ i, labelRank k (t i) = i) : t k = none := by
  have h := ht k
  cases e : t k with
  | none => rfl
  | some v =>
    rw [e] at h
    exact (Fin.succAbove_ne k v.1 h).elim

theorem rank_some (k : Fin (n+1)) (t : Fin (n+1) → FaceLabel n)
    (ht : ∀ i, labelRank k (t i) = i) (i : Fin n) :
    ∃ b, t (k.succAbove i) = some (i,b) := by
  have h := ht (k.succAbove i)
  cases e : t (k.succAbove i) with
  | none =>
    rw [e] at h
    exact (Fin.succAbove_ne k i h.symm).elim
  | some v =>
    rw [e] at h
    have h' : v.1 = i := Fin.succAbove_right_injective (p := k) h
    exact ⟨v.2, congrArg some (Prod.ext h' rfl)⟩

open scoped Classical in
theorem rank_det (k : Fin (n+1)) (t : Fin (n+1) → FaceLabel n)
    (ht : ∀ i, labelRank k (t i) = i) :
    (halfSpaceMatrix n t).det = if ∀ i, positiveLabel (t i) then (-1 : ℤ)^k.val else 0 := by
  split
  next hall =>
    have e : (halfSpaceMatrix n t).submatrix Fin.succ k.succAbove = 1 := by
      ext i j
      obtain ⟨b, h⟩ := rank_some k t ht j
      have hb := hall (k.succAbove j)
      rw [h] at hb
      change b = true at hb
      change (if t (k.succAbove j) = some (i,true) then (1 : ℤ) else 0) = _
      rw [h, hb, Matrix.one_apply]
      simp [eq_comm]
    rw [Matrix.det_succ_row_zero, Finset.sum_eq_single k]
    · have hk : halfSpaceMatrix n t 0 k = 1 := if_pos (rank_none k t ht)
      rw [e, Matrix.det_one, hk, mul_one, mul_one]
    · intro i _ hi
      have hz : halfSpaceMatrix n t 0 i = 0 := by
        refine if_neg ?_
        intro hi'
        have h := ht i
        rw [hi'] at h
        exact hi h.symm
      rw [hz, mul_zero, zero_mul]
    · simp
  next h =>
    push_neg at h
    obtain ⟨i, hi⟩ := h
    cases e : t i with
    | none => rw [e] at hi; exact (hi trivial).elim
    | some v =>
      refine Matrix.det_eq_zero_of_row_eq_zero v.1.succ fun j => ?_
      refine if_neg ?_
      intro hj
      have h₁ := ht i
      have h₂ := ht j
      rw [e] at h₁
      rw [hj] at h₂
      have hij : i = j := h₁.symm.trans h₂
      rw [hij,hj] at hi
      exact hi rfl


variable {p q : ℕ}

def leftLabel (p q : ℕ) : FaceLabel (p+q) → FaceLabel p
  | none => none
  | some (i,b) => if h : i.val < p then some (⟨i.val,h⟩,b) else none

def rightLabel (p q : ℕ) : FaceLabel (p+q) → FaceLabel q
  | none => none
  | some (i,b) => if h : i.val < p then none else some (⟨i.val-p,by omega⟩,b)

def middle (p q : ℕ) : Fin (p+q+1) := ⟨p, by omega⟩

theorem rank_val (k : Fin (n+1)) (i : Fin n) (b : Bool) :
    (labelRank k (some (i,b))).val = if i.val < k.val then i.val else i.val+1 := by
  change (if i.val < k.val then i.castSucc else i.succ).val = _
  split <;> rfl

theorem rank_left (t : Fin (p+q+1) → FaceLabel (p+q))
    (ht : ∀ i, labelRank (middle p q) (t i) = i) (i : Fin (p+1)) :
    labelRank (Fin.last p) (leftLabel p q (t (frontFace (show p+q=p+q from rfl) i))) = i := by
  have h := ht (frontFace (show p+q=p+q from rfl) i)
  cases e : t (frontFace (show p+q=p+q from rfl) i) with
  | none =>
    rw [e] at h
    have hh := congrArg Fin.val h
    exact Fin.ext hh
  | some v =>
    rw [e] at h
    apply Fin.ext
    have hh := congrArg Fin.val h
    rw [rank_val] at hh
    change (if v.1.val < p then v.1.val else v.1.val + 1) = i.val at hh
    simp only [leftLabel]
    split
    · rw [rank_val]
      simp only [Fin.val_last]
      split_ifs at *
      omega
    · change p = i.val
      split_ifs at hh
      omega

theorem rank_right (t : Fin (p+q+1) → FaceLabel (p+q))
    (ht : ∀ i, labelRank (middle p q) (t i) = i) (i : Fin (q+1)) :
    labelRank 0 (rightLabel p q (t (backFace (show p+q=p+q from rfl) i))) = i := by
  have h := ht (backFace (show p+q=p+q from rfl) i)
  cases e : t (backFace (show p+q=p+q from rfl) i) with
  | none =>
    rw [e] at h
    apply Fin.ext
    have hh := congrArg Fin.val h
    change p = p + i.val at hh
    exact (Nat.add_left_cancel (show p + 0 = p + i.val by simpa using hh))
  | some v =>
    rw [e] at h
    apply Fin.ext
    have hh := congrArg Fin.val h
    rw [rank_val] at hh
    change (if v.1.val < p then v.1.val else v.1.val + 1) = p + i.val at hh
    simp only [rightLabel]
    split
    · change 0 = i.val
      split_ifs at hh
      omega
    · rw [rank_val]
      simp only [Fin.val_zero, Nat.not_lt_zero, if_false]
      split_ifs at hh
      omega


theorem split_det (t : Fin (p+q+1) → FaceLabel (p+q))
    (ht : ∀ i, labelRank (middle p q) (t i) = i) :
    (halfSpaceMatrix (p+q) t).det =
      (halfSpaceMatrix p (leftLabel p q ∘ t ∘ frontFace (show p+q=p+q from rfl))).det *
      (halfSpaceMatrix q (rightLabel p q ∘ t ∘ backFace (show p+q=p+q from rfl))).det := by
  classical
  have hL : ∀ i, labelRank (Fin.last p)
      ((leftLabel p q ∘ t ∘ frontFace (show p+q=p+q from rfl)) i) = i := rank_left t ht
  have hR : ∀ i, labelRank 0
      ((rightLabel p q ∘ t ∘ backFace (show p+q=p+q from rfl)) i) = i := rank_right t ht
  rw [rank_det _ _ ht, rank_det _ _ hL, rank_det _ _ hR]
  by_cases h : ∀ i, positiveLabel (t i)
  · rw [if_pos h, if_pos, if_pos]
    · simp [middle]
    · intro i
      simp only [Function.comp_apply]
      specialize h (backFace (show p+q=p+q from rfl) i)
      cases e : t (backFace (show p+q=p+q from rfl) i) with
      | none => trivial
      | some v =>
        rw [e] at h
        simp only [rightLabel]
        split <;> [trivial; exact h]
    · intro i
      simp only [Function.comp_apply]
      specialize h (frontFace (show p+q=p+q from rfl) i)
      cases e : t (frontFace (show p+q=p+q from rfl) i) with
      | none => trivial
      | some v =>
        rw [e] at h
        simp only [leftLabel]
        split <;> [exact h; trivial]
  rw [if_neg h]
  push_neg at h
  obtain ⟨i, hi⟩ := h
  have hh := ht i
  cases e : t i with
  | none =>
    rw [e] at hi
    exact (hi trivial).elim
  | some v =>
    rw [e] at hi hh
    have hr := congrArg Fin.val hh
    rw [rank_val] at hr
    change (if v.1.val < p then v.1.val else v.1.val + 1) = i.val at hr
    by_cases hv : v.1.val < p
    · rw [if_neg, zero_mul]
      intro h
      have he : i.val ≤ p := by split_ifs at hr; omega
      let j : Fin (p+1) := ⟨i.val, by omega⟩
      specialize h j
      change positiveLabel (leftLabel p q (t i)) at h
      rw [e] at h
      simp only [leftLabel, dif_pos hv] at h
      exact hi h
    · have hz : ¬ ∀ i, positiveLabel
          ((rightLabel p q ∘ t ∘ backFace (show p+q=p+q from rfl)) i) := by
        intro h
        have he : p ≤ i.val := by split_ifs at hr; omega
        let j : Fin (q+1) := ⟨i.val-p, by omega⟩
        specialize h j
        have hj : backFace (show p+q=p+q from rfl) j = i :=
          Fin.ext (Nat.add_sub_of_le he)
        simp only [Function.comp_apply, hj, e, rightLabel, dif_neg hv] at h
        exact hi h
      rw [if_neg hz, mul_zero]


def labelBool : FaceLabel n → Bool
  | none => false
  | some (_,b) => b

def labelCode (k : Fin (n+1)) (x : FaceLabel n) : ℕ :=
  2*(labelRank k x).val + if labelBool x then 1 else 0

private theorem bit_le {a b : ℕ} {u v : Bool}
    (h : 2*a + (if u then 1 else 0) ≤ 2*b + (if v then 1 else 0)) : a ≤ b := by
  apply le_of_not_gt
  intro hba
  have hl := Nat.mul_le_mul_left 2 (show b+1 ≤ a from hba)
  rw [Nat.mul_succ] at hl
  have hv : (if v then 1 else 0 : ℕ) ≤ 1 := by
    split
    · exact le_refl _
    · exact Nat.zero_le _
  exact (Nat.not_succ_le_self (2*b+1)) (hl.trans
    ((Nat.le_add_right _ _).trans (h.trans (Nat.add_le_add_left hv _))))

theorem labelCode_injective (k : Fin (n+1)) : Function.Injective (labelCode k) := by
  intro x y e
  have he : labelRank k x = labelRank k y := by
    apply Fin.ext
    exact le_antisymm (bit_le e.le) (bit_le e.ge)
  have hb : labelBool x = labelBool y := by
    unfold labelCode at e
    rw [he] at e
    cases hx : labelBool x <;> cases hy : labelBool y <;> simp_all
  cases x with
  | none =>
    cases y with
    | none => rfl
    | some v => exact (Fin.succAbove_ne k v.1 he.symm).elim
  | some u =>
    cases y with
    | none => exact (Fin.succAbove_ne k u.1 he).elim
    | some v =>
      refine congrArg some (Prod.ext ?_ hb)
      exact Fin.succAbove_right_injective (p := k) he

def labelOrder (k : Fin (n+1)) : LinearOrder (FaceLabel n) :=
  LinearOrder.lift' _ (labelCode_injective k)

theorem label_rank_order (k : Fin (n+1)) (t : Fin (n+1) → FaceLabel n)
    (ht : StrictMono (fun i => labelCode k (t i)))
    (hopp : ∀ i j a, t i = some (a,false) → t j = some (a,true) → False) :
    ∀ i, labelRank k (t i) = i := by
  have h : StrictMono (fun i => labelRank k (t i)) := by
    intro i j hij
    have he := ht hij
    change labelCode k (t i) < labelCode k (t j) at he
    unfold labelCode at he
    have hle : labelRank k (t i) ≤ labelRank k (t j) := by
      exact bit_le he.le
    refine lt_of_le_of_ne hle ?_
    intro h
    change labelRank k (t i) = labelRank k (t j) at h
    rw [h] at he
    have hb : labelBool (t i) = false ∧ labelBool (t j) = true := by
      cases hi : labelBool (t i) <;> cases hj : labelBool (t j) <;> simp_all
    obtain ⟨a, ha⟩ : ∃ a, t j = some (a,true) := by
      cases e : t j with
      | none => simp [e, labelBool] at hb
      | some v =>
        rw [e] at hb
        exact ⟨v.1, congrArg some (Prod.ext rfl hb.2)⟩
    rw [ha] at h
    cases e : t i with
    | none =>
      rw [e] at h
      exact Fin.succAbove_ne k a h.symm
    | some v =>
      rw [e] at h hb
      have h' : v.1 = a := Fin.succAbove_right_injective (p := k) h
      exact hopp i j a (e.trans (congrArg some (Prod.ext h' hb.1))) ha
  have hl := h.id_le
  have hr : StrictMono (fun i : Fin (n+1) => (labelRank k (t i.rev)).rev) :=
    fun _ _ hij => Fin.rev_lt_rev.mpr (h (Fin.rev_lt_rev.mpr hij))
  intro i
  have h₁ := hl i
  have h₂ := hr.id_le i.rev
  change i ≤ labelRank k (t i) at h₁
  change i.rev ≤ (labelRank k (t i.rev.rev)).rev at h₂
  rw [Fin.rev_rev, Fin.rev_le_rev] at h₂
  exact le_antisymm h₂ h₁


theorem patch_det (p q : ℕ) (t : Fin (p+q+1) → FaceLabel (p+q))
    (ht : StrictMono (fun i => labelCode (middle p q) (t i)))
    (x : HA.cechPatch (halfSpaceCover (p+q)).cover t) :
    (halfSpaceMatrix (p+q) t).det =
      (halfSpaceMatrix p (leftLabel p q ∘ t ∘ frontFace (show p+q=p+q from rfl))).det *
      (halfSpaceMatrix q (rightLabel p q ∘ t ∘ backFace (show p+q=p+q from rfl))).det := by
  apply split_det
  refine label_rank_order _ _ ht ?_
  intro i j a hi hj
  have h₁ : x.val ∈ (halfSpaceCover (p+q)).cover.set (t i) := x.2 i
  have h₂ : x.val ∈ (halfSpaceCover (p+q)).cover.set (t j) := x.2 j
  rw [hi] at h₁
  rw [hj] at h₂
  exact lt_asymm (show x.val a < 0 from h₁) (show 0 < x.val a from h₂)

theorem ordered_model_pair {R : Type} [CommRing R] (p q : ℕ)
    (a : modelOrientation R q →ₗ[R] modelOrientation R (p+q)) (b : modelOrientation R q)
    (t : Fin (p+q+1) → FaceLabel (p+q))
    (ht : StrictMono (fun i => labelCode (middle p q) (t i)))
    (x : HA.cechPatch (halfSpaceCover (p+q)).cover t) :
    (halfSpaceCochain R (p+q) (a b) t).1 x =
    ((halfSpaceMatrix p (leftLabel p q ∘ t ∘ frontFace (show p+q=p+q from rfl))).det • a)
      ((halfSpaceMatrix q (rightLabel p q ∘ t ∘ backFace (show p+q=p+q from rfl))).det • b) := by
  change (halfSpaceMatrix (p+q) t).det • a b = _
  rw [patch_det p q t ht x, LinearMap.smul_apply, map_zsmul, mul_smul]

variable (R : Type) [CommRing R] (p q : ℕ)

def firstHalf (a : modelHom R (p+q) q) :
    HA.CechCochains (locallyConstantOpen (VFC.Rn (p+q)) (modelHom R (p+q) q))
      (halfSpaceCover (p+q)).cover p :=
  fun t => ⟨fun _ => (halfSpaceMatrix p (leftLabel p q ∘ t)).det • a, IsLocallyConstant.const _⟩

def secondHalf (b : modelOrientation R q) :
    HA.CechCochains (locallyConstantOpen (VFC.Rn (p+q)) (modelOrientation R q))
      (halfSpaceCover (p+q)).cover q :=
  fun t => ⟨fun _ => (halfSpaceMatrix q (rightLabel p q ∘ t)).det • b, IsLocallyConstant.const _⟩

/-- Exact ordered-product calculation on the split Euclidean model,
including the two cases of an empty coordinate block. -/
theorem split_cup (a : modelOrientation R q →ₗ[R] modelOrientation R (p+q))
    (b : modelOrientation R q) :
    letI : LinearOrder (halfSpaceCover (p+q)).cover.ι := labelOrder (middle p q)
    Data.cupAlt (modelPair R (p+q) q) (halfSpaceCover (p+q)).cover
      (show p+q=p+q from rfl) (firstHalf R p q a) (secondHalf R p q b) =
    halfSpaceCochain R (p+q) (a b) := by
  letI : LinearOrder (halfSpaceCover (p+q)).cover.ι := labelOrder (middle p q)
  refine alt_ext (Data.cupAlt_mem _ _ _ _ _) (halfSpaceCochain_mem R (p+q) (a b)).1.1 ?_
  intro t ht
  rw [Data.cupAlt_strictMono _ _ _ _ _ t ht]
  exact Subtype.ext (funext fun x => (ordered_model_pair p q a b t ht x).symm)

end HalfSpaceSplit

end ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Sign.RegularCase
end

open CategoryTheory
open ImplicitAtlas (CompactCover KSet)
open ImplicitAtlas.Full ImplicitAtlas.Full.HA.CompactCech
open ImplicitAtlas.Full.XP.CechAlpha (hcl hcl_boundary homologyMap_hcl hcl_surj)

noncomputable section
namespace ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Sign.RegularCase

section Staircase
set_option maxHeartbeats 850000

variable {R : Type} [CommRing R]
    {K L M : CochainComplex (ModuleCat.{0} R) ℤ} (d : ℤ)

theorem map_cocycle (f : K ⟶ L) (a : LinearMap.ker (K.d d (d+1)).hom) :
    (f.f d).hom a.val ∈ LinearMap.ker (L.d d (d+1)).hom := by
  change (L.d d (d+1)).hom ((f.f d).hom a.val) = 0
  rw [← ModuleCat.comp_apply, f.comm, ModuleCat.comp_apply]
  exact (congrArg (f.f (d+1)).hom (show (K.d d (d+1)).hom a.val = 0 from a.property)).trans
    (map_zero _)

theorem staircase_eq (f : K ⟶ M) (g : L ⟶ M)
    (a : LinearMap.ker (K.d d (d+1)).hom) (w : LinearMap.ker (L.d d (d+1)).hom)
    (b : M.X (d-1)) (hb : (M.d (d-1) d).hom b = (f.f d).hom a.val - (g.f d).hom w.val) :
    (HomologicalComplex.homologyMap f d).hom (hcl K d a) =
      (HomologicalComplex.homologyMap g d).hom (hcl L d w) := by
  rw [homologyMap_hcl f d a (map_cocycle d f a), homologyMap_hcl g d w (map_cocycle d g w)]
  apply sub_eq_zero.mp
  rw [← map_sub]
  exact hcl_boundary M (d-1) d _ b hb

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    {ι : Type} [DecidableEq ι] [Fintype ι] [IsEmpty ι] {v : ℤ}
    (T : GA.Atlas X ι v) (hT : GA.UnitsAt T.lab R)

theorem empty_index_comparison : HA.comparison (VA.virtualRel T R hT) := by
  have ho : GA.LocallyOrientable T := by
    apply GA.locallyOrientableOver_of_subsingleton
    intro I
    exact ⟨fun g h => funext fun i => (isEmptyElim i.val : False).elim⟩
  exact (ImplicitAtlas.Impl.Full.XP.Completion.AbsoluteRelative.proved
    X ι v T R hT ho).2.2.2

variable {F G : HA.KComplex R X} (j : HA.KArrow (HA.degreeZero F) G)
    (q : (F.obj ⟨Set.univ, isCompact_univ⟩).homology d ≃ₗ[R] HA.compactCechH G d)
    (hq : VA.comparisonSquare F G j d q)

/- Give a finite-cover witness for the actual comparison square by exhibiting
a coboundary in the truncated compact double complex. -/
include hq in
theorem staircase_compare (hp : HA.comparison F) {m : ℕ} (C : CompactCover X m)
    (a : LinearMap.ker ((F.obj ⟨Set.univ, isCompact_univ⟩).d d (d+1)).hom)
    (w : LinearMap.ker ((HA.CompactCech.compactTotal C (HA.degreeZero F)).d d (d+1)).hom)
    (b : (HA.CompactCech.compactTotal C (HA.CompactCech.truncKComplex F)).X (d-1))
    (hb : ((HA.CompactCech.compactTotal C (HA.CompactCech.truncKComplex F)).d (d-1) d).hom b =
      ((HA.CompactCech.cechAugmentation C F ≫ HA.CompactCech.cechCoeffMap C (HA.truncArrow F)).f d).hom a.val -
        ((HA.CompactCech.cechCoeffMap C (HA.zeroArrow F)).f d).hom w.val) :
    q (hcl _ d a) =
      (HA.CompactCech.refinementRelations G d).mkQ (HA.CompactCech.coverIn G d C
        ((HomologicalComplex.homologyMap (HA.CompactCech.cechCoeffMap C j) d).hom (hcl _ d w))) := by
  obtain ⟨z,hz,he⟩ := hq (hcl _ d a)
  rw [← he, ← HA.CompactCech.cechHMap_in j C]
  apply congrArg (HA.CompactCech.coefficient j d)
  apply (hp d).2.2.1
  erw [hz, HA.CompactCech.cechAugmentH_cover F C d, HA.CompactCech.cechHMap_in, HA.CompactCech.cechHMap_in]
  have eq := staircase_eq d (HA.CompactCech.cechAugmentation C F ≫ HA.CompactCech.cechCoeffMap C (HA.truncArrow F))
    (HA.CompactCech.cechCoeffMap C (HA.zeroArrow F)) a w b hb
  rw [HomologicalComplex.homologyMap_comp, ModuleCat.comp_apply] at eq
  rw [eq]
  rfl

theorem staircase_germs {p : ℕ} {J : HA.OpenModule R X}
    (j : HA.KArrow (HA.degreeZero F) G)
    (q : (F.obj ⟨Set.univ, isCompact_univ⟩).homology (p : ℤ) ≃ₗ[R] HA.compactCechH G (p : ℤ))
    (hq : VA.comparisonSquare F G j (p : ℤ) q)
    (i : HA.KArrow G (HA.CompactCech.moduleKComplex (HA.alphaToCompact J)))
    (Φ : HA.openCechH J p →ₗ[R] HA.compactCechH
      (HA.CompactCech.moduleKComplex (HA.alphaToCompact J)) (p : ℤ))
    (hΦ : HA.CompactCech.IsOpenCompactComparison J p Φ)
    (hp : HA.comparison F) {m : ℕ} (C : CompactCover X m)
    (a : LinearMap.ker ((F.obj ⟨Set.univ, isCompact_univ⟩).d (p : ℤ) (p+1)).hom)
    (w : LinearMap.ker ((HA.CompactCech.compactTotal C (HA.degreeZero F)).d (p : ℤ) (p+1)).hom)
    (b : (HA.CompactCech.compactTotal C (HA.CompactCech.truncKComplex F)).X ((p : ℤ)-1))
    (hb : ((HA.CompactCech.compactTotal C (HA.CompactCech.truncKComplex F)).d ((p : ℤ)-1) p).hom b =
      ((HA.CompactCech.cechAugmentation C F ≫ HA.CompactCech.cechCoeffMap C (HA.truncArrow F)).f p).hom a.val -
        ((HA.CompactCech.cechCoeffMap C (HA.zeroArrow F)).f p).hom w.val)
    (V : HA.OpenCechCover X) (z : HA.CechCochains J V p) (hz : z ∈ HA.cechCocycles J V p)
    (g : Fin m → V.ι) (hg : ∀ i, (C.piece i).1 ⊆ (V.set (g i) : Set X))
    (he : ((HA.CompactCech.cechCoeffMap C j ≫ HA.CompactCech.cechCoeffMap C i).f p).hom w.val =
      HA.CompactCech.topChain (HA.alphaToCompact J) C p (HA.CompactCech.germFamily J V C g hg p z)) :
    HA.CompactCech.coefficient i (p : ℤ) (q (hcl _ _ a)) = Φ (HA.CompactCech.openClass J V p z hz) := by
  let f := HA.CompactCech.cechCoeffMap C j ≫ HA.CompactCech.cechCoeffMap C i
  have h := map_cocycle (p : ℤ) f w
  have h₀ := h
  unfold f at h₀
  rw [he] at h₀
  rw [staircase_compare _ j q hq hp C a w b hb, HA.CompactCech.cechHMap_in, hΦ V z hz C g hg h₀]
  rw [← ModuleCat.comp_apply, ← HomologicalComplex.homologyMap_comp,
    homologyMap_hcl f _ w h, ImplicitAtlas.Full.XP.CechAlpha.cocycleClass_eq]
  exact congrArg (fun x => (HA.CompactCech.refinementRelations _ _).mkQ
    (HA.CompactCech.coverIn _ _ C (hcl _ _ x))) (Subtype.ext he)

open NormConeSeq

theorem boundary_after_refinement {m : ℕ} (C : CompactCover X m)
    (u v : (HA.CompactCech.compactTotal C F).homology d)
    (h : (HA.CompactCech.refinementRelations F d).mkQ (HA.CompactCech.coverIn F d C u) =
      (HA.CompactCech.refinementRelations F d).mkQ (HA.CompactCech.coverIn F d C v)) :
    ∃ (m' : ℕ) (D : CompactCover X m') (f : Fin m' → Fin m) (hf : C.Refines D f),
      HomologicalComplex.homologyMap (HA.CompactCech.cechRefine C D f hf F) d u =
      HomologicalComplex.homologyMap (HA.CompactCech.cechRefine C D f hf F) d v := by
  let a : CoverIndex X := ⟨m,C⟩
  have he : (coverSys F d).ι a (u-v) = 0 := by
    rw [map_sub, sub_eq_zero]
    apply (eqvH F d).symm.injective
    rw [eqvH_symm_ι, eqvH_symm_ι]
    exact h
  obtain ⟨b, f, h0⟩ := (coverSys F d).zero_exact a (u-v) he
  rw [map_sub, sub_eq_zero] at h0
  exact ⟨b.1, b.2, f.1, f.2, h0⟩

theorem finite_lift (hp : HA.comparison F)
    (a : (F.obj ⟨Set.univ, isCompact_univ⟩).homology d) :
    ∃ (m : ℕ) (C : CompactCover X m) (w : (HA.CompactCech.compactTotal C (zeroKComplex F)).homology d),
      HomologicalComplex.homologyMap (HA.CompactCech.cechAugmentation C F ≫ HA.CompactCech.cechCoeffMap C
        (HA.truncArrow F)) d a =
      HomologicalComplex.homologyMap (HA.CompactCech.cechCoeffMap C (HA.zeroArrow F)) d w := by
  obtain ⟨z, hz⟩ := (hp d).2.2.2
    (HA.CompactCech.coefficient (HA.truncArrow F) d (HA.CompactCech.augment F d a))
  let L := zeroKComplex F
  obtain ⟨i, u, hu⟩ := (coverSys L d).exists_rep (eqvH L d z)
  have he : z = (HA.CompactCech.refinementRelations L d).mkQ (HA.CompactCech.coverIn L d i.2 u) := by
    rw [← eqvH_symm_ι L d i u, ← hu, LinearEquiv.symm_apply_apply]
  erw [he, HA.CompactCech.cechHMap_in, HA.CompactCech.cechAugmentH_cover F i.2 d, HA.CompactCech.cechHMap_in] at hz
  obtain ⟨m, C, f, hf, e⟩ := boundary_after_refinement d i.2 _ _ hz
  refine ⟨m, C, HomologicalComplex.homologyMap (HA.CompactCech.cechRefine i.2 C f hf L) d u, ?_⟩
  rw [HA.CompactCech.CechCoeffAux.homologyMap_coeff_refine, HA.CompactCech.CechCoeffAux.homologyMap_coeff_refine,
    ← ModuleCat.comp_apply (HomologicalComplex.homologyMap (HA.CompactCech.cechAugmentation i.2 F) d),
    ← HomologicalComplex.homologyMap_comp, HA.CompactCech.cechAugmentation_refine] at e
  rw [HomologicalComplex.homologyMap_comp, ModuleCat.comp_apply]
  exact e.symm

theorem finite_staircase (hp : HA.comparison F)
    (a : LinearMap.ker ((F.obj ⟨Set.univ, isCompact_univ⟩).d d (d+1)).hom) :
    ∃ (m : ℕ) (C : CompactCover X m)
      (w : LinearMap.ker ((HA.CompactCech.compactTotal C (zeroKComplex F)).d d (d+1)).hom)
      (b : (HA.CompactCech.compactTotal C (HA.CompactCech.truncKComplex F)).X (d-1)),
      ((HA.CompactCech.compactTotal C (HA.CompactCech.truncKComplex F)).d (d-1) d).hom b =
        ((HA.CompactCech.cechAugmentation C F ≫ HA.CompactCech.cechCoeffMap C (HA.truncArrow F)).f d).hom a.val -
        ((HA.CompactCech.cechCoeffMap C (HA.zeroArrow F)).f d).hom w.val := by
  obtain ⟨m, C, u, hu⟩ := finite_lift d hp (hcl _ d a)
  obtain ⟨w,rfl⟩ := hcl_surj _ _ u
  let f := HA.CompactCech.cechAugmentation C F ≫ HA.CompactCech.cechCoeffMap C (HA.truncArrow F)
  let g := HA.CompactCech.cechCoeffMap C (HA.zeroArrow F)
  erw [homologyMap_hcl f d a (map_cocycle d f a), homologyMap_hcl g d w (map_cocycle d g w)]
    at hu
  have he := sub_eq_zero.mpr hu
  rw [← map_sub] at he
  exact ⟨m, C, w, ImplicitAtlas.Full.XP.CechAlpha.boundary_of_hcl _ (d-1) d (by omega) _ he⟩


/-- For the empty index atlas and an arbitrary cycle, including a singular point
generator, display an actual top-row representative and a finite-cover
coboundary witnessing its comparison with the augmentation. -/
theorem finite_representative
    (j : HA.KArrow (HA.degreeZero (VA.virtualRel T R hT)) G)
    (q : ((VA.virtualRel T R hT).obj ⟨Set.univ, isCompact_univ⟩).homology d ≃ₗ[R]
      HA.compactCechH G d) (hq : VA.comparisonSquare (VA.virtualRel T R hT) G j d q)
    (z : ((VA.virtualRel T R hT).obj ⟨Set.univ, isCompact_univ⟩).homology d) :
    let F := VA.virtualRel T R hT
    ∃ (m : ℕ) (C : CompactCover X m)
      (a : LinearMap.ker ((F.obj ⟨Set.univ, isCompact_univ⟩).d d (d+1)).hom)
      (w : LinearMap.ker ((HA.CompactCech.compactTotal C (HA.degreeZero F)).d d (d+1)).hom)
      (b : (HA.CompactCech.compactTotal C (HA.CompactCech.truncKComplex F)).X (d-1)),
      hcl _ d a = z ∧
      ((HA.CompactCech.compactTotal C (HA.CompactCech.truncKComplex F)).d (d-1) d).hom b =
        ((HA.CompactCech.cechAugmentation C F ≫ HA.CompactCech.cechCoeffMap C (HA.truncArrow F)).f d).hom a.val -
        ((HA.CompactCech.cechCoeffMap C (HA.zeroArrow F)).f d).hom w.val ∧
      q z = (HA.CompactCech.refinementRelations G d).mkQ (HA.CompactCech.coverIn G d C
        ((HomologicalComplex.homologyMap (HA.CompactCech.cechCoeffMap C j) d).hom (hcl _ d w))) := by
  intro F
  have hp := empty_index_comparison (R := R) T hT
  obtain ⟨a, rfl⟩ := hcl_surj _ _ z
  obtain ⟨m, C, w, b, hb⟩ := finite_staircase d hp a
  exact ⟨m,C,a,w,b,rfl,hb,staircase_compare d j q hq hp C a w b hb⟩


open ImplicitAtlas.Full.XP.CechAlpha (top_surj delta top_inj d_top' wit_exists cov)

theorem realize_germs {p m : ℕ} (C : CompactCover X m) {J : HA.OpenModule R X}
    (y : LinearMap.ker ((HA.CompactCech.compactTotal C (HA.CompactCech.moduleKComplex (HA.alphaToCompact J))).d
      (p : ℤ) (p+1)).hom) :
    ∃ (W : Fin m → TopologicalSpace.Opens X) (hW : ∀ i, (C.piece i).1 ⊆ (W i : Set X))
      (z : HA.cechCocycles J (cov C W hW) p),
      y.val = HA.CompactCech.topChain (HA.alphaToCompact J) C p
        (HA.CompactCech.germFamily J (cov C W hW) C id hW p z.1) := by
  obtain ⟨x, hx⟩ := top_surj J C p y.val
  have hx0 : delta J C p x = 0 := by
    apply top_inj J C (p+1)
    rw [map_zero, ← d_top', hx]
    exact y.property
  obtain ⟨_, W, hW, z, he, _⟩ := wit_exists J C x hx0
  rw [← he] at hx
  exact ⟨W,hW,z,hx.symm⟩

theorem comparison_germs {p m : ℕ} (C : CompactCover X m) {J : HA.OpenModule R X}
    (j : HA.KArrow (HA.degreeZero F) G)
    (i : HA.KArrow G (HA.CompactCech.moduleKComplex (HA.alphaToCompact J)))
    (w : LinearMap.ker ((HA.CompactCech.compactTotal C (HA.degreeZero F)).d (p : ℤ) (p+1)).hom) :
    ∃ (W : Fin m → TopologicalSpace.Opens X) (hW : ∀ k, (C.piece k).1 ⊆ (W k : Set X))
      (z : HA.cechCocycles J (cov C W hW) p),
      ((HA.CompactCech.cechCoeffMap C j ≫ HA.CompactCech.cechCoeffMap C i).f p).hom w.val =
      HA.CompactCech.topChain (HA.alphaToCompact J) C p
        (HA.CompactCech.germFamily J (cov C W hW) C id hW p z.1) := by
  let f := HA.CompactCech.cechCoeffMap C j ≫ HA.CompactCech.cechCoeffMap C i
  exact realize_germs (J := J) (p := p) C ⟨_, map_cocycle _ f w⟩


theorem realize_comparison {p : ℕ} {J : HA.OpenModule R X}
    (j : HA.KArrow (HA.degreeZero (VA.virtualRel T R hT)) G)
    (i : HA.KArrow G (HA.CompactCech.moduleKComplex (HA.alphaToCompact J)))
    (q : ((VA.virtualRel T R hT).obj ⟨Set.univ, isCompact_univ⟩).homology (p : ℤ) ≃ₗ[R]
      HA.compactCechH G (p : ℤ))
    (hq : VA.comparisonSquare (VA.virtualRel T R hT) G j (p : ℤ) q)
    (u : ((VA.virtualRel T R hT).obj ⟨Set.univ, isCompact_univ⟩).homology (p : ℤ)) :
    let F := VA.virtualRel T R hT
    ∃ (m : ℕ) (C : CompactCover X m)
      (a : LinearMap.ker ((F.obj ⟨Set.univ, isCompact_univ⟩).d (p : ℤ) (p+1)).hom)
      (w : LinearMap.ker ((HA.CompactCech.compactTotal C (HA.degreeZero F)).d (p : ℤ) (p+1)).hom)
      (b : (HA.CompactCech.compactTotal C (HA.CompactCech.truncKComplex F)).X ((p : ℤ)-1))
      (W : Fin m → TopologicalSpace.Opens X) (hW : ∀ k, (C.piece k).1 ⊆ (W k : Set X))
      (z : HA.cechCocycles J (cov C W hW) p),
      hcl _ (p : ℤ) a = u ∧
      ((HA.CompactCech.compactTotal C (HA.CompactCech.truncKComplex F)).d ((p : ℤ)-1) p).hom b =
        ((HA.CompactCech.cechAugmentation C F ≫ HA.CompactCech.cechCoeffMap C (HA.truncArrow F)).f p).hom a.val -
        ((HA.CompactCech.cechCoeffMap C (HA.zeroArrow F)).f p).hom w.val ∧
      ((HA.CompactCech.cechCoeffMap C j ≫ HA.CompactCech.cechCoeffMap C i).f p).hom w.val =
        HA.CompactCech.topChain (HA.alphaToCompact J) C p
          (HA.CompactCech.germFamily J (cov C W hW) C id hW p z.1) ∧
      ∀ Φ, HA.CompactCech.IsOpenCompactComparison J p Φ →
        HA.CompactCech.coefficient i (p : ℤ) (q u) = Φ (HA.CompactCech.openClass J (cov C W hW) p z.1 z.2) := by
  intro F
  obtain ⟨m,C,a,w,b,ha,hb,_⟩ := finite_representative (p : ℤ) T hT j q hq u
  obtain ⟨W,hW,z,hz⟩ := comparison_germs C j i w
  refine ⟨m,C,a,w,b,W,hW,z,ha,hb,hz,?_⟩
  intro Φ hΦ
  rw [← ha]
  exact staircase_germs j q hq i Φ hΦ (empty_index_comparison T hT) C a w b hb
    (cov C W hW) z.1 z.2 id hW hz


open ImplicitAtlas.Full.XP.CechAlpha (liftSub iCycles_liftSub)

def singleCycle {Y : ModuleCat.{0} R} (x : Y) :
    LinearMap.ker (((CochainComplex.singleFunctor (ModuleCat.{0} R) 0).obj Y).d 0 (0+1)).hom :=
  ⟨(HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 Y).inv x, by
    rw [LinearMap.mem_ker]
    rfl⟩

omit [CompactSpace X] [T2Space X] in
theorem truncated_zero_projection (F : HA.KComplex R X) (K : KSet X)
    (z : (F.obj K).homology 0) :
    (HomologicalComplex.homologyMap ((HA.zeroArrow F).app K) 0).hom
      (hcl _ 0 (singleCycle z)) =
    (HomologicalComplex.homologyMap ((HA.truncArrow F).app K) 0).hom z := by
  obtain ⟨a, rfl⟩ := hcl_surj (F.obj K) 0 z
  let u := (HA.zeroArrow F).app K
  let v := (HA.truncArrow F).app K
  let t := singleCycle (hcl (F.obj K) 0 a)
  refine (homologyMap_hcl u 0 t (map_cocycle _ u t)).trans ?_
  refine Eq.trans ?_ (homologyMap_hcl v 0 a (map_cocycle _ v a)).symm
  refine congrArg (hcl _ 0) (Subtype.ext ?_)
  have h := congrArg (fun f => f.hom (liftSub (F.obj K) 0 a))
    (HA.CompactCech.degreeZeroInclusion_cycles F K)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, iCycles_liftSub] at h
  exact h

omit [CompactSpace X] [T2Space X] in
theorem zero_section {H : HA.CompactModule R X}
    (j : HA.KArrow (HA.degreeZero F) (HA.CompactCech.moduleKComplex H)) (K : KSet X)
    (z : (F.obj K).homology 0) :
    (HomologicalComplex.homologyMap (j.app K) 0).hom (hcl _ 0 (singleCycle z)) =
    hcl _ 0 (singleCycle ((VA.zerothMap j K).hom z)) := by
  refine (homologyMap_hcl _ _ _ (map_cocycle _ (j.app K) (singleCycle z))).trans ?_
  refine congrArg (hcl _ 0) (Subtype.ext ?_)
  change (j.app K).f 0 ((HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 ((F.obj K).homology 0)).inv z) =
    (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (H.obj K)).inv ((VA.zerothMap j K) z)
  rw [← ModuleCat.comp_apply, VA.zerothMap,
    Category.assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id, ModuleCat.comp_apply]
  rfl

/-- In degree zero the finite staircase collapses. The given comparison is the
augmentation of the compact section computed by the chart identification. -/
theorem compare_zero {H : HA.CompactModule R X}
    (j : HA.KArrow (HA.degreeZero F) (HA.CompactCech.moduleKComplex H))
    (q : (F.obj ⟨Set.univ, isCompact_univ⟩).homology 0 ≃ₗ[R]
      HA.compactCechH (HA.CompactCech.moduleKComplex H) 0)
    (hq : VA.comparisonSquare F (HA.CompactCech.moduleKComplex H) j 0 q)
    (hp : HA.comparison F) (z : (F.obj ⟨Set.univ, isCompact_univ⟩).homology 0) :
    q z = HA.CompactCech.augment (HA.CompactCech.moduleKComplex H) 0
      (hcl _ 0 (singleCycle ((VA.zerothMap j ⟨Set.univ, isCompact_univ⟩).hom z))) := by
  let K : KSet X := ⟨Set.univ, isCompact_univ⟩
  obtain ⟨w, hw, he⟩ := hq z
  have h : w = HA.CompactCech.augment (HA.degreeZero F) 0 (hcl _ 0 (singleCycle z)) := by
    apply (hp 0).2.2.1
    erw [hw, ImplicitAtlas.Full.EQ.augment_natural, ImplicitAtlas.Full.EQ.augment_natural,
      truncated_zero_projection F K]
  rw [← he, h, ImplicitAtlas.Full.EQ.augment_natural]
  exact congrArg (HA.CompactCech.augment (HA.CompactCech.moduleKComplex H) 0) (zero_section j K z)


/-- The compact-to-open comparison for each normalized singular point,
with the same finite cover and a chain witness for the truncated comparison. -/
theorem realize_dualPoint {p : ℕ} {J : HA.OpenModule R X}
    (T₀ : GA.Atlas X ι (p : ℤ)) (h₀ : GA.UnitsAt T₀.lab R)
    (j : HA.KArrow (HA.degreeZero (VA.virtualRel T₀ R h₀)) G)
    (i : HA.KArrow G (HA.CompactCech.moduleKComplex (HA.alphaToCompact J)))
    (q : ((VA.virtualRel T₀ R h₀).obj ⟨Set.univ, isCompact_univ⟩).homology (p : ℤ) ≃ₗ[R]
      HA.compactCechH G (p : ℤ))
    (hq : VA.comparisonSquare (VA.virtualRel T₀ R h₀) G j (p : ℤ) q)
    (hr : T₀.charts.reg ∅ = Set.univ) (β : R ≃ₗ[R] GA.ObsLine T₀.lab Finset.univ R)
    (x : X) :
    let y := dualPoint T₀ h₀ hr q β x
    let u := q.symm y
    let F := VA.virtualRel T₀ R h₀
    ∃ (m : ℕ) (C : CompactCover X m)
      (a : LinearMap.ker ((F.obj ⟨Set.univ, isCompact_univ⟩).d (p : ℤ) (p+1)).hom)
      (w : LinearMap.ker ((HA.CompactCech.compactTotal C (HA.degreeZero F)).d (p : ℤ) (p+1)).hom)
      (b : (HA.CompactCech.compactTotal C (HA.CompactCech.truncKComplex F)).X ((p : ℤ)-1))
      (W : Fin m → TopologicalSpace.Opens X) (hW : ∀ k, (C.piece k).1 ⊆ (W k : Set X))
      (z : HA.cechCocycles J (cov C W hW) p),
      hcl _ (p : ℤ) a = u ∧
      ((HA.CompactCech.compactTotal C (HA.CompactCech.truncKComplex F)).d ((p : ℤ)-1) p).hom b =
        ((HA.CompactCech.cechAugmentation C F ≫ HA.CompactCech.cechCoeffMap C (HA.truncArrow F)).f p).hom a.val -
        ((HA.CompactCech.cechCoeffMap C (HA.zeroArrow F)).f p).hom w.val ∧
      ((HA.CompactCech.cechCoeffMap C j ≫ HA.CompactCech.cechCoeffMap C i).f p).hom w.val =
        HA.CompactCech.topChain (HA.alphaToCompact J) C p
          (HA.CompactCech.germFamily J (cov C W hW) C id hW p z.1) ∧
      ∀ Φ, HA.CompactCech.IsOpenCompactComparison J p Φ →
        HA.CompactCech.coefficient i (p : ℤ) y = Φ (HA.CompactCech.openClass J (cov C W hW) p z.1 z.2) := by
  intro y u F
  obtain ⟨m,C,a,w,b,W,hW,z,ha,hb,hz,hcmp⟩ := realize_comparison T₀ h₀ j i q hq u
  refine ⟨m,C,a,w,b,W,hW,z,ha,hb,hz,?_⟩
  intro Φ hΦ
  have e := hcmp Φ hΦ
  rw [show q u = y from q.apply_symm_apply y] at e
  exact e

end Staircase

end ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Sign.RegularCase
end

open CategoryTheory ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.VA
open scoped TensorProduct
noncomputable section
namespace ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Sign.RegularCase
set_option maxHeartbeats 1200000

section SliceVertex

open ImplicitAtlas.Full.VA
variable {X R : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [CommRing R]
    {κ : Type} [DecidableEq κ] [Fintype κ] [IsEmpty κ] {d : ℤ} (T : GA.Atlas X κ d)
    (hT : GA.UnitsAt T.lab R)

def sliceBack : C(↥(deform T ∅ ∅), SliceSpace T ∅) :=
  ⟨fun m => (⟨m.val.2.2,m.property.2.1⟩,0),
    (continuous_subtype_val.snd.snd.subtype_mk _).prod_mk continuous_const⟩

theorem slice_back (x : ↥(deform T ∅ ∅)) :
    sliceMap T ∅ (sliceBack T x) = x := by
  refine Subtype.ext (Prod.ext ?_ (Prod.ext ?_ rfl))
  · exact Subsingleton.elim _ _
  · exact Subsingleton.elim _ _

theorem back_slice (x : SliceSpace T ∅) :
    sliceBack T (sliceMap T ∅ x) = x :=
  Prod.ext rfl (Subsingleton.elim _ _)

variable (R) in
theorem slice_raw_iso (K : KSet X) : IsIso (sliceRawMap T R ∅ K) := by
  let g := HA.pairMap R (VA.supp T ∅ ∅ K)ᶜ (sliceSupport T ∅ K)ᶜ (sliceBack T) (by
    intro x hx he
    exact hx (by simpa only [sliceSupport, Set.mem_preimage, slice_back] using he))
  refine ⟨g, ?_, ?_⟩
  · unfold g sliceRawMap
    rw [HA.pairMap_comp, ← HA.pairMap_id R _ (fun _ h => h)]
    exact RelativePartial.pairCongr (back_slice T)
  · unfold g sliceRawMap
    rw [HA.pairMap_comp, ← HA.pairMap_id R _ (fun _ h => h)]
    exact RelativePartial.pairCongr (slice_back T)

omit [IsEmpty κ] [Fintype κ] [DecidableEq κ] in
theorem fixed_of_iso (L : GA.Labels.{0,0} κ) (I : Finset κ)
    (C D : ChainComplex (ModuleCat.{0} R) ℕ)
    (ρ : GA.Gamma L I → (C ⟶ C)) (σ : GA.Gamma L I → (D ⟶ D))
    (f : C ⟶ D) (h : ∀ g, ρ g ≫ f = f ≫ σ g) [IsIso f] :
    IsIso (fixedMap R L I C ρ D σ f h) := by
  have hi (g) : σ g ≫ inv f = inv f ≫ ρ g := by
    rw [IsIso.eq_inv_comp, ← Category.assoc, ← h g, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
  have he (u : C ⟶ C) (hu : ∀ g, ρ g ≫ u = u ≫ ρ g) (e : u = 𝟙 C) :
      fixedMap R L I C ρ C ρ u hu = 𝟙 _ := by
    subst u
    exact fixedMap_id R L I C ρ
  have he' (u : D ⟶ D) (hu : ∀ g, σ g ≫ u = u ≫ σ g) (e : u = 𝟙 D) :
      fixedMap R L I D σ D σ u hu = 𝟙 _ := by
    subst u
    exact fixedMap_id R L I D σ
  refine ⟨fixedMap R L I D σ C ρ (inv f) hi, ?_, ?_⟩
  · rw [fixedMap_comp]
    exact he _ _ (IsIso.hom_inv_id f)
  · rw [fixedMap_comp]
    exact he' _ _ (IsIso.inv_hom_id f)

variable (R) in
theorem slice_iso (K : KSet X) : IsIso (sliceChainMap T R ∅ K) := by
  haveI := slice_raw_iso R T K
  exact fixed_of_iso T.lab Finset.univ _ _ (sliceChainAct T R ∅ K)
    (deformChainAct T R ∅ ∅ K) (sliceRawMap T R ∅ K) (sliceRawMap_equivariant T R ∅ K)

theorem vertex_slice_iso (K : KSet X) (N : ℕ)
    (hN : (chainIndex (chainShift T)).f N = 0) :
    IsIso (HomologicalComplex.homologyMap (sliceChainMap T R ∅ K) N ≫
      relVertexClass T R hT ∅ K N hN) := by
  haveI := slice_iso R T K
  haveI := vertex_iso T hT K
  unfold relVertexClass
  infer_instance


abbrev sliceN := GA.regDim T ∅ + GA.dimE T.lab (Finset.univ \ ∅)

omit [IsEmpty κ] in
theorem sliceN_index (hd : 0 ≤ d) : (chainIndex (chainShift T)).f (sliceN T) = 0 := by
  change d + (GA.dimE T.lab Finset.univ : ℤ) - (sliceN T : ℤ) = 0
  have h0 : GA.dimE T.lab ∅ = 0 := by simp [GA.dimE]
  simp only [sliceN, GA.regDim, Finset.sdiff_empty, h0, Nat.cast_zero, add_zero, Nat.cast_add,
    Int.toNat_of_nonneg hd, sub_self]

def sliceToZero (K : KSet X) (hd : 0 ≤ d) :
    (sliceChains T R ∅ K).homology (sliceN T) ≅ ((virtualRel T R hT).obj K).homology 0 :=
  letI := vertex_slice_iso T hT K (sliceN T) (sliceN_index T hd)
  asIso (HomologicalComplex.homologyMap (sliceChainMap T R ∅ K) (sliceN T) ≫
    relVertexClass T R hT ∅ K (sliceN T) (sliceN_index T hd))

/-- Compute the orientation coefficient at every compact support directly
from the unique slice representative of the given virtual zeroth class. -/
theorem slice_value (O : GA.OrientationSystem X R) (u : GA.NormalProductLaws T R)
    (e : GA.OrientationIdentification T R O)
    (j : HA.KArrow (HA.degreeZero (virtualRel T R hT)) (orientationComplex O T.boundary))
    (hj : IsRelativeOrientationIdentification T R hT O u e j)
    (hd : 0 ≤ d) (K : KSet X) (x : X) (hx : x ∈ K.1) (y : T.Regular ∅)
    (p : GA.Foot T.transitions ∅ ∅ y.val (T.base x)) (hy : y.val ∉ T.charts.bd ∅)
    (z : ((virtualRel T R hT).obj K).homology 0)
    (w : GA.ObsLine T.lab ∅ R) (v : GA.ObsLine T.lab (Finset.univ \ ∅) R) :
    HomologicalComplex.homologyMap
        (evalChains T.lab Finset.univ _ (sliceChainAct T R ∅ K) (obsCross T R u ∅ w v) ≫
          toPoint (sliceSupport T ∅ K) (y, 0) (slice_point_mem T ∅ K x hx y p))
        (sliceN T) ((sliceToZero T hT K hd).inv z) =
      HA.pointCross R u.leibniz y (0 : GA.E T.lab (Finset.univ \ ∅))
        (GA.regDim T ∅) (GA.dimE T.lab (Finset.univ \ ∅))
        ((eqToHom (GA.chartLine_of_not_bd T ∅ y hy R)).hom
          (e ∅ x y p (valueAt O T.boundary K x hx (zerothMap j K z)) w) ⊗ₜ[R] v) := by
  let f := sliceToZero T hT K hd
  have hz : relVertexClass T R hT ∅ K _ (sliceN_index T hd)
      (HomologicalComplex.homologyMap (sliceChainMap T R ∅ K) _ (f.inv z)) = z :=
    congrArg (fun g => g.hom z) f.inv_hom_id
  have h := hj.2 ∅ K x hx y p hy (sliceN_index T hd) (f.inv z) w v
  rw [hz] at h
  exact h

end SliceVertex


section CoeffAt
open ImplicitAtlas.Full.VA ImplicitAtlas.Full.HA.CompactCech
open Opposite
variable {X R : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [CommRing R]
    {F : HA.KComplex R X} {H J : HA.CompactModule R X}
    (j : HA.KArrow (HA.degreeZero F) (moduleKComplex H))
    (i : H.Hom J)

omit [CompactSpace X] [T2Space X] in
theorem read_single (K : KSet X) (q : ℤ) (hq : q = 0)
    (a : ((HA.degreeZero F).obj K).X q) :
    (HomologicalComplex.singleObjXIsoOfEq (ComplexShape.up ℤ) 0 (J.obj K) q hq).hom
      (((moduleKArrow i).app K).f q ((j.app K).f q a)) =
    (i.app (op K)) (zerothMap j K
      ((HomologicalComplex.singleObjXIsoOfEq (ComplexShape.up ℤ) 0 ((F.obj K).homology 0) q hq).hom a)) := by
  subst q
  change (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (J.obj K)).hom
      (((CochainComplex.singleFunctor (ModuleCat.{0} R) 0).map (i.app (op K))).f 0
        ((j.app K).f 0 a)) =
    (i.app (op K)) (zerothMap j K
      ((HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 ((F.obj K).homology 0)).hom a))
  have he : ((CochainComplex.singleFunctor (ModuleCat.{0} R) 0).map (i.app (op K))).f 0 =
      (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (H.obj K)).hom ≫
      i.app (op K) ≫ (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (J.obj K)).inv :=
    HomologicalComplex.single_map_f_self _ _ _
  rw [he, zerothMap]
  simp only [ModuleCat.comp_apply, ImplicitAtlas.Full.XP.CechAlpha.hom_inv_apply,
    ImplicitAtlas.Full.XP.CechAlpha.inv_hom_apply]
  exact ImplicitAtlas.Full.XP.CechAlpha.hom_inv_apply
    (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (J.obj K)) _

def coeffAt {m : ℕ} (C : CompactCover X m) {p : ℕ}
    (w : (compactTotal C (HA.degreeZero F)).X (p : ℤ))
    (S : {S : Finset (Fin m) // S.card = p + 1}) : (F.obj (C.overlap S.val)).homology 0 :=
  (HomologicalComplex.singleObjXIsoOfEq (ComplexShape.up ℤ) 0
    ((F.obj (C.overlap S.val)).homology 0) ((p : ℤ) - p) (sub_self _)).hom (w p S)

theorem coeffAt_top {m : ℕ} (C : CompactCover X m) {p : ℕ}
    (w : (compactTotal C (HA.degreeZero F)).X (p : ℤ))
    (z : ∀ S : {S : Finset (Fin m) // S.card = p + 1}, ↥(J.obj (C.overlap S.val)))
    (hw : ((HA.CompactCech.cechCoeffMap C j ≫ HA.CompactCech.cechCoeffMap C (moduleKArrow i)).f p).hom w =
        topChain J C p z)
    (S : {S : Finset (Fin m) // S.card = p + 1}) :
    (i.app (op (C.overlap S.val))) (zerothMap j _ (coeffAt C w S)) = z S := by
  have h := congrFun (congrFun hw p) S
  simp only [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply,
    HA.CompactCech.cechCoeffMap_apply, topChain, dif_pos] at h
  rw [coeffAt, ← read_single, h]
  exact ImplicitAtlas.Full.XP.CechAlpha.hom_inv_apply
    (HomologicalComplex.singleObjXIsoOfEq (ComplexShape.up ℤ) 0
      (J.obj (C.overlap S.val)) ((p : ℤ) - p) (sub_self _)) (z S)

end CoeffAt


section OpenAt
open ImplicitAtlas.Full.VA ImplicitAtlas.Full.HA.CompactCech
open Opposite

variable {X R : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [CommRing R]
    {F : HA.KComplex R X} (O : GA.OrientationSystem X R) (B : Set X)
    (j : HA.KArrow (HA.degreeZero F) (orientationComplex O B))

omit [CompactSpace X] [T2Space X] in
theorem value_around {K : KSet X} (x : X) (hx : x ∈ K.1)
    (V : TopologicalSpace.Opens X) (hV : K.1 ⊆ V.1)
    (a : (orientationSections O B).obj K) (b : O.openModule.obj V)
    (he : (HA.alphaToCompactMap (vanishingIncl O B)).app (op K) a =
      HA.aroundι O.openModule V K hV b) :
    valueAt O B K x hx a = HA.openGerm O.openModule V x (hV hx) b := by
  let L : KSet X := ⟨{x}, isCompact_singleton⟩
  have hL : L ≤ K := Set.singleton_subset_iff.mpr hx
  let i := HA.alphaToCompactMap (vanishingIncl O B)
  have h : (orientationSections O B).res K L hL ≫ i.app (op L) =
      i.app (op K) ≫ (HA.alphaToCompact O.openModule).res K L hL :=
    i.naturality (homOfLE hL).op
  change ((orientationSections O B).res K L hL ≫ i.app (op L)) a = _
  erw [h, ModuleCat.comp_apply, he,
    ← ModuleCat.comp_apply, HA.aroundι_res]
  rfl

theorem value_germ {m : ℕ} (C : CompactCover X m) {p : ℕ}
    (w : (compactTotal C (HA.degreeZero F)).X (p : ℤ))
    (V : HA.OpenCechCover X) (g : Fin m → V.ι)
    (hg : ∀ i, (C.piece i).1 ⊆ (V.set (g i) : Set X))
    (z : HA.CechCochains O.openModule V p)
    (hw : ((HA.CompactCech.cechCoeffMap C j ≫ HA.CompactCech.cechCoeffMap C (moduleKArrow
            (HA.alphaToCompactMap (vanishingIncl O B)))).f p).hom w =
        topChain (HA.alphaToCompact O.openModule) C p (germFamily O.openModule V C g hg p z))
    (S : {S : Finset (Fin m) // S.card = p + 1}) (x : X) (hx : x ∈ (C.overlap S.val).1) :
    let a := g ∘ S.val.orderEmbOfFin S.property
    valueAt O B (C.overlap S.val) x hx (zerothMap j _ (coeffAt C w S)) =
      HA.openGerm O.openModule (HA.cechPatch V a) x
        (fun k => hg _ (hx _ (Finset.orderEmbOfFin_mem S.val S.property k))) (z a) := by
  intro a
  exact value_around O B x hx (HA.cechPatch V a)
    (fun _ ha k => hg _ (ha _ (Finset.orderEmbOfFin_mem S.val S.property k))) _ _
    (coeffAt_top j (HA.alphaToCompactMap (vanishingIncl O B)) C w _ hw S)

end OpenAt


section SliceOpen
open ImplicitAtlas.Full.VA ImplicitAtlas.Full.HA.CompactCech
variable {X R : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [CommRing R]
    {κ : Type} [DecidableEq κ] [Fintype κ] [IsEmpty κ] {d : ℤ} (T : GA.Atlas X κ d)
    (hT : GA.UnitsAt T.lab R)

/-- On each overlap the slice representative of a comparison cochain
is determined by the germs of its open realization via the actual frames. -/
theorem slice_germ (O : GA.OrientationSystem X R) (u : GA.NormalProductLaws T R)
    (e : GA.OrientationIdentification T R O)
    (j : HA.KArrow (HA.degreeZero (virtualRel T R hT)) (orientationComplex O T.boundary))
    (hj : IsRelativeOrientationIdentification T R hT O u e j)
    (hd : 0 ≤ d) {m : ℕ} (C : CompactCover X m) {p : ℕ}
    (w : (compactTotal C (HA.degreeZero (virtualRel T R hT))).X (p : ℤ))
    (V : HA.OpenCechCover X) (g : Fin m → V.ι)
    (hg : ∀ i, (C.piece i).1 ⊆ (V.set (g i) : Set X))
    (z : HA.CechCochains O.openModule V p)
    (hw : ((HA.CompactCech.cechCoeffMap C j ≫ HA.CompactCech.cechCoeffMap C (moduleKArrow
            (HA.alphaToCompactMap (vanishingIncl O T.boundary)))).f p).hom w =
        topChain (HA.alphaToCompact O.openModule) C p (germFamily O.openModule V C g hg p z))
    (S : {S : Finset (Fin m) // S.card = p + 1}) (x : X) (hx : x ∈ (C.overlap S.val).1)
    (y : T.Regular ∅) (hyx : GA.Foot T.transitions ∅ ∅ y.val (T.base x))
    (hy : y.val ∉ T.charts.bd ∅)
    (t : GA.ObsLine T.lab ∅ R) (v : GA.ObsLine T.lab (Finset.univ \ ∅) R) :
    let K := C.overlap S.val
    let a := g ∘ S.val.orderEmbOfFin S.property
    let η := HA.openGerm O.openModule (HA.cechPatch V a) x
      (fun k => hg _ (hx _ (Finset.orderEmbOfFin_mem S.val S.property k))) (z a)
    HomologicalComplex.homologyMap
        (evalChains T.lab Finset.univ _ (sliceChainAct T R ∅ K) (obsCross T R u ∅ t v) ≫
          toPoint (sliceSupport T ∅ K) (y, 0) (slice_point_mem T ∅ K x hx y hyx))
        (sliceN T) ((sliceToZero T hT K hd).inv (coeffAt C w S)) =
      HA.pointCross R u.leibniz y (0 : GA.E T.lab (Finset.univ \ ∅))
        (GA.regDim T ∅) (GA.dimE T.lab (Finset.univ \ ∅))
        ((eqToHom (GA.chartLine_of_not_bd T ∅ y hy R)).hom
          (e ∅ x y hyx η t) ⊗ₜ[R] v) := by
  intro K a η
  have h := slice_value T hT O u e j hj hd K x hx y hyx hy (coeffAt C w S) t v
  have he : valueAt O T.boundary K x hx (zerothMap j K (coeffAt C w S)) = η :=
    value_germ O T.boundary j C w V g hg z hw S x hx
  rw [he] at h
  exact h

end SliceOpen

end ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Sign.RegularCase
end

open CategoryTheory ImplicitAtlas.Full ImplicitAtlas.Full.SA
open ImplicitAtlas.Full.HA.SmallChains ImplicitAtlas.Full.HA.PointHomology

noncomputable section
namespace ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Sign.RegularCase
set_option maxHeartbeats 1000000

section StairFaces

variable {p k : ℕ}

/-- Intersections in the core of the compact cover. Label zero is the
nonpositive orthant, and label j+1 the closed positive j-th half-space. -/
def stepSupport (p k : ℕ) : Set (VFC.Rn p) :=
  {x | (∀ i, x i ≤ 0) ∧ (∀ i : Fin p, i.val < k → 0 ≤ x i)}

theorem stepSupport_top (p : ℕ) : stepSupport p p = {0} := by
  ext x
  constructor
  · intro h
    exact show x = 0 from PiLp.ext fun i => le_antisymm (h.1 i) (h.2 i i.isLt)
  · rintro (rfl : x = 0)
    exact ⟨fun _ => le_rfl,fun _ _ => le_rfl⟩

def stepAxis (i : Fin (p+1)) : VFC.Rn p →ₗ[ℝ] ℝ :=
  Fin.cases 0 (fun j => (EuclideanSpace.proj (𝕜 := ℝ) j).toLinearMap) i

def stepSep (i : Fin (p+1)) : VFC.Rn p →ₗ[ℝ] ℝ :=
  (∑ j : Fin p, (EuclideanSpace.proj (𝕜 := ℝ) j).toLinearMap) - ((p : ℝ)+1) • stepAxis i

theorem stepSep_apply (i : Fin (p+1)) (x : VFC.Rn p) :
    stepSep i x = (∑ j, x j) - ((p : ℝ)+1) * stepAxis i x := by
  simp [stepSep, LinearMap.sum_apply]

theorem stepSep_vertex (i j : Fin (p+1)) (h : j ≠ i) : stepSep i (standardVertices p j) = 1 := by
  rw [stepSep_apply]
  cases j using Fin.cases with
  | zero =>
    cases i using Fin.cases with
    | zero => exact (h rfl).elim
    | succ i =>
      have hj (a : Fin p) : standardVertices p 0 a = -1 := by
        change EuclideanSpace.proj a (standardVertices p 0) = (-1 : ℝ)
        simp only [standardVertices, Fin.cons_zero, map_neg, map_sum, PiLp.proj_apply,
          EuclideanSpace.single_apply, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true]
      change (∑ a : Fin p, standardVertices p 0 a) - ((p : ℝ)+1) * standardVertices p 0 i = 1
      simp only [hj, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
  | succ j =>
    have hj (a : Fin p) : standardVertices p j.succ a = if a = j then 1 else 0 := by
      simp [standardVertices, EuclideanSpace.single_apply, eq_comm]
    cases i using Fin.cases with
    | zero => simp [hj, stepAxis]
    | succ i =>
      have hne : i ≠ j := fun e => h (congrArg Fin.succ e.symm)
      change (∑ a : Fin p, standardVertices p j.succ a) -
        ((p : ℝ)+1) * standardVertices p j.succ i = 1
      simp [hj, hne]

theorem stepSep_nonpos {i : Fin (p+1)} (hi : i.val ≤ k)
    {x : VFC.Rn p} (hx : x ∈ stepSupport p k) : stepSep i x ≤ 0 := by
  rw [stepSep_apply]
  refine sub_nonpos.mpr (le_trans (Finset.sum_nonpos (fun j _ => hx.1 j))
    (mul_nonneg (by positivity) ?_))
  cases i using Fin.cases with
  | zero => exact le_rfl
  | succ j => exact hx.2 j hi

theorem missing_face (t : Fin (k+1) → Fin (p+1)) (i : Fin (p+1)) (hi : ∀ a, t a ≠ i) :
    ∀ x ∈ Set.range (affE (fun a => standardVertices p (t a))), stepSep i x = 1 := by
  rintro _ ⟨u,rfl⟩
  rw [affE_apply, map_sum]
  simp only [map_smul, stepSep_vertex i _ (hi _), smul_eq_mul, mul_one]
  rw [← NNReal.coe_sum, show ∑ a : Fin (k+1), u.val a = 1 from u.property, NNReal.coe_one]

def stepVertices (h : k ≤ p) (i : Fin (k+1)) : VFC.Rn p :=
  standardVertices p (Fin.castLE (Nat.succ_le_succ h) i)

theorem stepVertices_full (p : ℕ) : stepVertices (le_refl p) = standardVertices p := by
  funext i
  exact congrArg (standardVertices p) (Fin.ext rfl)

/-- All faces except the last one miss this support, including the first
face opposite the distinguished vertex. -/
theorem step_face_miss (h : k+1 ≤ p) (i : Fin (k+1)) :
    Set.range ((affE (stepVertices h)).comp (coface k i.castSucc)) ⊆
      (stepSupport p k)ᶜ := by
  rw [affE_comp_coface]
  let e := Fin.castLE (Nat.succ_le_succ h)
  have hi (j : Fin (k+1)) : e (i.castSucc.succAbove j) ≠ e i.castSucc :=
    fun eq => Fin.succAbove_ne i.castSucc j (Fin.ext (congrArg (fun b : Fin (p+1) => b.val) eq))
  intro x hx hs
  have hp := missing_face (fun j => e (i.castSucc.succAbove j)) (e i.castSucc) hi x hx
  exact (not_lt_of_ge (stepSep_nonpos (i := e i.castSucc)
    (show i.val ≤ k from Nat.le_of_lt_succ i.isLt) hs)) (hp.symm ▸ zero_lt_one)

/-- The only face remaining is the previous prefix simplex. -/
theorem step_face_last (h : k+1 ≤ p) :
    (affE (stepVertices h)).comp (coface k (Fin.last (k+1))) =
      affE (stepVertices (Nat.le_of_succ_le h)) := by
  rw [affE_comp_coface]
  apply congrArg affE
  funext i
  rw [Fin.succAbove_last]
  exact congrArg (standardVertices p) (Fin.ext rfl)


theorem step_extra_miss (h : k ≤ p) (j : Fin p) (hj : k ≤ j.val) :
    Set.range (affE (stepVertices h)) ⊆ {x | x ∈ stepSupport p 0 ∧ 0 ≤ x j}ᶜ := by
  let e := Fin.castLE (Nat.succ_le_succ h)
  have hne (a : Fin (k+1)) : e a ≠ j.succ := by
    intro ha
    have he : a.val = j.val+1 := congrArg Fin.val ha
    omega
  rintro x hx ⟨hx₀,hxj⟩
  have h1 := missing_face e j.succ hne x hx
  rw [stepSep_apply] at h1
  have h2 : stepAxis j.succ x = x j := rfl
  have h3 : (∑ i, x i) ≤ 0 := Finset.sum_nonpos (fun i _ => hx₀.1 i)
  rw [h2] at h1
  have h4 : 0 ≤ ((p : ℝ)+1) * x j := mul_nonneg (by positivity) hxj
  linarith

/-- The projection of the boundary to the prescribed relative group is
exactly the last face, with its usual simplicial sign. -/
theorem step_boundary (R : Type) [CommRing R] (h : k+1 ≤ p) :
    let C := HA.singularPair R (stepSupport p k)ᶜ
    let P := HA.singularPairProj R (stepSupport p k)ᶜ
    (C.d (k+1) k).hom (((P.f (k+1)).hom (single R (affE (stepVertices h)) 1))) =
      (-1 : R)^(k+1) • (P.f k).hom
        (single R (affE (stepVertices (Nat.le_of_succ_le h))) 1) := by
  intro C P
  have e (t : HA.singularChain R (VFC.Rn p) (k+1)) :
      (C.d (k+1) k).hom ((P.f (k+1)).hom t) = (P.f k).hom (bd R k t) :=
    ConcreteCategory.congr_hom (P.comm (k+1) k) t
  rw [e, bd_single, Fin.sum_univ_castSucc, map_add, map_sum, Finset.sum_eq_zero, zero_add,
    map_smul, step_face_last]
  · rfl
  · intro i _
    have hz : (P.f k).hom (single R ((affE (stepVertices h)).comp (coface k i.castSucc)) 1) = 0 :=
      (proj_eq_zero_iff R _ _ _).mpr (single_mem R _ (step_face_miss h i) 1)
    rw [map_smul, hz, smul_zero]

/-- On the top intersection this is the very simplex chosen for the
model orientation, including degree zero. -/
theorem step_standard (R : Type) [CommRing R] (p : ℕ) :
    let C := HA.singularPair R ({0}ᶜ : Set (VFC.Rn p))
    let P := HA.singularPairProj R ({0}ᶜ : Set (VFC.Rn p))
    ∃ a : C.cycles p, (C.iCycles p).hom a =
        (P.f p).hom (single R (affE (stepVertices (le_refl p))) 1) ∧
      (C.homologyπ p).hom a = HA.relCast R (vectorOrientation_eq R p (VFC.Rn p))
        (standardGenerator R p) := by
  intro C P
  rw [stepVertices_full]
  refine ⟨Classical.choose (exists_standardCycle R p),
    (Classical.choose_spec (exists_standardCycle R p)).1, ?_⟩
  unfold standardGenerator
  rfl'

end StairFaces

section StairSign

/-- The coefficient of the top simplex in a staircase with vertical
differential (-1)^k d in column k and the usual simplicial boundary. -/
def stairSign (k : ℕ) : ℤˣ := (-1)^(k*(k+1)/2)

theorem stairSign_zero : stairSign 0 = 1 := rfl

theorem stairSign_succ (k : ℕ) :
    stairSign (k+1) = (-1)^(k+1) * stairSign k := by
  have h : (k+1)*(k+1+1)/2 = k+1 + k*(k+1)/2 := by
    rw [show (k+1)*(k+1+1) = (k+1)*2 + k*(k+1) by ring]
    rw [mul_comm (k+1) 2, Nat.mul_add_div (by decide : 2 > 0)]
  unfold stairSign
  rw [h, pow_add]

/-- The cochain one degree below the comparison carries coefficient
minus the sign in its column. The last boundary face has index k+1. -/
theorem stairSign_vertical (k : ℕ) :
    (-1 : ℤˣ)^k * (-1 : ℤˣ)^(k+1) * (-stairSign k) = stairSign k := by
  rw [pow_succ, ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul,
    neg_one_mul, neg_neg]

theorem stairSign_cancel (k : ℕ) :
    ((-1 : ℤˣ)^(k+1) * (-stairSign k) : ℤˣ).val +
      ((-1 : ℤˣ)^(k+1) * (-1 : ℤˣ)^(k+1+1) * (-stairSign (k+1)) : ℤˣ).val = (0 : ℤ) := by
  rw [stairSign_vertical, mul_neg, ← stairSign_succ]
  simp

end StairSign

section StairBox
open ImplicitAtlas (KSet CompactCover)

variable {p k : ℕ}

def stairBox (p : ℕ) (a : ℝ) : Set (VFC.Rn p) := {x | ∀ i, x i ∈ Set.Icc (-a) a}

def stairInterior (p : ℕ) (a : ℝ) : Set (VFC.Rn p) := {x | ∀ i, x i ∈ Set.Ioo (-a) a}

theorem stairBox_compact (p : ℕ) (a : ℝ) : IsCompact (stairBox p a) := by
  let f : (Fin p → ℝ) → VFC.Rn p := (EuclideanSpace.equiv (Fin p) ℝ).symm
  have hf : Continuous f := by
    exact (EuclideanSpace.equiv (Fin p) ℝ).symm.continuous
  have he : stairBox p a = f '' Set.Icc (fun _ => -a) (fun _ => a) := by
    ext x
    exact ⟨fun hx => ⟨fun i => x i, ⟨fun i => (hx i).1, fun i => (hx i).2⟩, rfl⟩,
      by rintro ⟨u, hu, rfl⟩; exact fun i => ⟨hu.1 i, hu.2 i⟩⟩
  rw [he]
  exact isCompact_Icc.image hf

theorem stairInterior_open (p : ℕ) (a : ℝ) : IsOpen (stairInterior p a) := by
  rw [show stairInterior p a = ⋂ i : Fin p,
       (EuclideanSpace.proj (𝕜 := ℝ) i) ⁻¹' Set.Ioo (-a) a by ext; simp [stairInterior]]
  exact isOpen_iInter_of_finite (fun i => isOpen_Ioo.preimage
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous)

theorem step_range_box (h : k ≤ p) :
    Set.range (affE (stepVertices h)) ⊆ stairBox p 1 := by
  have hv (j : Fin (p+1)) (i : Fin p) : standardVertices p j i ∈ Set.Icc (-1 : ℝ) 1 := by
    cases j using Fin.cases with
    | zero =>
      change EuclideanSpace.proj i (standardVertices p 0) ∈ Set.Icc (-1 : ℝ) 1
      simp only [standardVertices, Fin.cons_zero, map_neg, map_sum, PiLp.proj_apply,
        EuclideanSpace.single_apply, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true]
      norm_num
    | succ j =>
      by_cases e : i = j
      · simp [standardVertices, e, EuclideanSpace.single_apply]
      · simp [standardVertices, e, Ne.symm e, EuclideanSpace.single_apply]
  intro x hx i
  have hc : Convex ℝ ((EuclideanSpace.proj (𝕜 := ℝ) i) ⁻¹' Set.Icc (-1 : ℝ) 1) :=
    (convex_Icc (-1 : ℝ) 1).linear_preimage (EuclideanSpace.proj (𝕜 := ℝ) i).toLinearMap
  exact affE_range_subset _ hc (fun j => hv (Fin.castLE (Nat.succ_le_succ h) j) i) hx

variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    (f : C(VFC.Rn p, X)) (hf : Topology.IsOpenEmbedding f)

/-- Labels 0 through p come first. Then the negative collars and the exterior. -/
abbrev StairLabel (p : ℕ) := Fin (p+1) ⊕ Option (Fin p)

def centralPiece (i : Fin (p+1)) : Set (VFC.Rn p) :=
  Fin.cases (stairBox p 2 ∩ stepSupport p 0)
    (fun j => stairBox p 3 ∩ {x | 0 ≤ x j}) i

theorem centralPiece_compact (i : Fin (p+1)) : IsCompact (centralPiece i) := by
  cases i using Fin.cases with
  | zero =>
    have he : stepSupport p 0 = ⋂ j : Fin p, {x : VFC.Rn p | x j ≤ 0} := by
      ext
      simp [stepSupport]
    change IsCompact (stairBox p 2 ∩ stepSupport p 0)
    rw [he]
    exact (stairBox_compact _ _).inter_right (isClosed_iInter fun j =>
      isClosed_le (EuclideanSpace.proj (𝕜 := ℝ) j).continuous continuous_const)
  | succ i =>
    exact (stairBox_compact _ _).inter_right
      (isClosed_le continuous_const (EuclideanSpace.proj (𝕜 := ℝ) i).continuous)

include hf in
def stairPiece : StairLabel p → KSet X
  | .inl a => ⟨f '' centralPiece a, (centralPiece_compact a).image f.continuous⟩
  | .inr (.some i) => ⟨f '' (stairBox p 3 ∩ {x | x i ≤ -2}),
      ((stairBox_compact p 3).inter_right
        (isClosed_le (EuclideanSpace.proj (𝕜 := ℝ) i).continuous continuous_const)).image
          f.continuous⟩
  | .inr .none => ⟨(f '' stairInterior p 3)ᶜ,
      (hf.isOpenMap _ (stairInterior_open p 3)).isClosed_compl.isCompact⟩

omit [T2Space X] in
include hf in
theorem stair_covering (x : X) : ∃ i, x ∈ (stairPiece f hf i).1 := by
  by_cases he : x ∈ f '' stairInterior p 3
  · obtain ⟨y,hy,rfl⟩ := he
    have hy' : y ∈ stairBox p 3 := fun i => ⟨(hy i).1.le, (hy i).2.le⟩
    by_cases hp : ∃ i, 0 ≤ y i
    · obtain ⟨i,hi⟩ := hp
      exact ⟨.inl i.succ, y, ⟨hy',hi⟩, rfl⟩
    push_neg at hp
    by_cases hn : ∃ i, y i ≤ -2
    · obtain ⟨i,hi⟩ := hn
      exact ⟨.inr (.some i), y, ⟨hy',hi⟩, rfl⟩
    push_neg at hn
    exact ⟨.inl 0, y, ⟨fun i => ⟨(hn i).le, le_trans (hp i).le (by norm_num)⟩,
      fun i => (hp i).le, fun i hi => (Nat.not_lt_zero _ hi).elim⟩, rfl⟩
  · exact ⟨.inr .none, he⟩

include hf in
def stairCover : CompactCover X ((p+1)+(p+1)) where
  piece i := stairPiece f hf ((Equiv.sumCongr (Equiv.refl _) (finSuccEquiv p)).toFun
    (finSumFinEquiv.symm i))
  cover x := by
    obtain ⟨i,hi⟩ := stair_covering f hf x
    let e : Fin ((p+1)+(p+1)) ≃ StairLabel p :=
      finSumFinEquiv.symm.trans (Equiv.sumCongr (Equiv.refl _) (finSuccEquiv p))
    refine ⟨e.symm i, ?_⟩
    change x ∈ (stairPiece f hf (e (e.symm i))).1
    rwa [e.apply_symm_apply]

omit [T2Space X] in
include hf in
theorem stair_outer_avoids (h : k ≤ p) (i : Option (Fin p)) :
    Set.range (f.comp (affE (stepVertices h))) ⊆ (stairPiece f hf (.inr i)).1ᶜ := by
  rintro x ⟨u,rfl⟩ hi
  have hu := step_range_box h (Set.mem_range_self u)
  cases i with
  | none =>
    apply hi
    refine ⟨_, ?_, rfl⟩
    intro j
    exact ⟨lt_of_lt_of_le (by norm_num) (hu j).1, lt_of_le_of_lt (hu j).2 (by norm_num)⟩
  | some i =>
    obtain ⟨y,⟨_,hy⟩,he⟩ := hi
    have e : y = affE (stepVertices h) u := hf.injective he
    subst y
    exact (not_lt_of_ge hy) (lt_of_lt_of_le (by norm_num) (hu i).1)

omit [T2Space X] in
include hf in
theorem stair_outer_zero :
    Disjoint (stairPiece f hf (.inl 0)).1 (stairPiece f hf (.inr .none)).1 := by
  apply Set.disjoint_left.mpr
  rintro x ⟨u,⟨hu,_⟩,rfl⟩ he
  apply he
  refine ⟨_, ?_, rfl⟩
  intro i
  exact ⟨lt_of_lt_of_le (by norm_num) (hu i).1, lt_of_le_of_lt (hu i).2 (by norm_num)⟩

omit [T2Space X] in
include hf in
theorem stair_top_point :
    {x : X | ∀ a : Fin (p+1), x ∈ (stairPiece f hf (.inl a)).1} = {f 0} := by
  ext x
  constructor
  · intro hx
    obtain ⟨y, ⟨_,hy⟩, rfl⟩ := hx 0
    have h : y ∈ stepSupport p p := by
      refine ⟨hy.1, ?_⟩
      intro i _
      obtain ⟨z,⟨_,hz⟩,he⟩ := hx i.succ
      exact hf.injective he ▸ hz
    rw [stepSupport_top] at h
    exact congrArg f (show y = 0 from h)
  · rintro (rfl : x = f 0) a
    cases a using Fin.cases with
    | zero =>
      exact ⟨0, ⟨by simp [stairBox], by simp [stepSupport]⟩, rfl⟩
    | succ i => exact ⟨0,⟨by simp [stairBox],by simp⟩,rfl⟩


def stairIdx (p : ℕ) : Fin (p+1) → Fin ((p+1)+(p+1)) :=
  fun i => finSumFinEquiv (.inl i)

def stairFaces (p k : ℕ) : Finset (Fin ((p+1)+(p+1))) :=
  (Finset.univ.filter (fun i : Fin (p+1) => i.val ≤ k)).image (stairIdx p)

theorem stairIdx_mono (p : ℕ) : StrictMono (stairIdx p) :=
  fun _ _ h => h

theorem stairFaces_card (h : k ≤ p) : (stairFaces p k).card = k+1 := by
  have he : Finset.univ.filter (fun i : Fin (p+1) => i.val ≤ k) =
      Finset.Iic (⟨k, Nat.lt_succ_of_le h⟩ : Fin (p+1)) := by
    ext
    simp [Fin.le_def]
  rw [stairFaces, Finset.card_image_of_injective _ (stairIdx_mono _).injective, he,
    Fin.card_Iic]

omit [T2Space X] in
include hf in
theorem stair_idx_piece (i : Fin (p+1)) :
    (stairCover f hf).piece (stairIdx p i) = stairPiece f hf (.inl i) := by
  change stairPiece f hf ((Equiv.sumCongr (Equiv.refl _) (finSuccEquiv p))
    (finSumFinEquiv.symm (finSumFinEquiv (.inl i)))) = _
  rw [Equiv.symm_apply_apply]
  rfl

include hf in
theorem stair_overlap (k : ℕ) :
    ((stairCover f hf).overlap (stairFaces p k)).1 =
      f '' (stairBox p 2 ∩ stepSupport p k) := by
  ext x
  constructor
  · intro hx
    have ha (i : Fin (p+1)) (hi : i.val ≤ k) : x ∈ (stairPiece f hf (.inl i)).1 := by
      rw [← stair_idx_piece]
      exact hx _ (Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩,rfl⟩)
    obtain ⟨y,⟨hb,hy⟩,rfl⟩ := ha 0 (Nat.zero_le _)
    refine ⟨y,⟨hb,hy.1,?_⟩,rfl⟩
    intro i hi
    obtain ⟨z,⟨_,hz⟩,he⟩ := ha i.succ hi
    exact hf.injective he ▸ hz
  · rintro ⟨y,⟨hb,hy⟩,rfl⟩ a ha
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp ha
    rw [stair_idx_piece]
    cases i using Fin.cases with
    | zero => exact ⟨y,⟨hb,hy.1, fun _ h => (Nat.not_lt_zero _ h).elim⟩, rfl⟩
    | succ i =>
      refine ⟨y,⟨?_,hy.2 i (Finset.mem_filter.mp hi).2⟩,rfl⟩
      intro j
      exact ⟨le_trans (by norm_num) (hb j).1, le_trans (hb j).2 (by norm_num)⟩

end StairBox

section StairGeometry
open ImplicitAtlas (KSet CompactCover)
variable {p k : ℕ} {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    (f : C(VFC.Rn p, X)) (hf : Topology.IsOpenEmbedding f)

theorem stairIdx_mem (i : Fin (p+1)) :
    stairIdx p i ∈ stairFaces p k ↔ i.val ≤ k := by
  constructor
  · intro h
    obtain ⟨a,ha,e⟩ := Finset.mem_image.mp h
    exact (stairIdx_mono p).injective e ▸ (Finset.mem_filter.mp ha).2
  · intro hi
    exact Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩,rfl⟩

def stairNext (h : k < p) := stairIdx p ⟨k+1, Nat.succ_lt_succ h⟩

theorem stairNext_gt (h : k < p) : ∀ i ∈ stairFaces p k, i < stairNext h := by
  intro i hi
  obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hi
  exact stairIdx_mono p (show a < (⟨k+1,Nat.succ_lt_succ h⟩ : Fin (p+1)) from
    Nat.lt_succ_of_le (Finset.mem_filter.mp ha).2)

theorem stairNext_insert (h : k < p) :
    stairFaces p (k+1) = insert (stairNext h) (stairFaces p k) := by
  ext i
  rw [Finset.mem_insert]
  constructor
  · intro hi
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hi
    rcases (Finset.mem_filter.mp ha).2.lt_or_eq with e | e
    · exact .inr ((stairIdx_mem _).mpr (Nat.le_of_lt_succ e))
    · exact .inl (congrArg (stairIdx p) (Fin.ext e))
  · rintro (rfl|hi)
    · exact (stairIdx_mem _).mpr le_rfl
    · obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hi
      exact (stairIdx_mem _).mpr (Nat.le.step (Finset.mem_filter.mp ha).2)

include hf in
theorem stair_miss_extra (h : k < p)
    (b : Fin ((p+1)+(p+1))) (hb : b ∉ stairFaces p k) (hba : b ≠ stairNext h) :
    Set.range (f.comp (affE (stepVertices h))) ⊆
      ((stairCover f hf).overlap (insert b (stairFaces p k))).1ᶜ := by
  rintro _ ⟨u,rfl⟩ hw
  have hpiece := hw b (Finset.mem_insert_self _ _)
  have hx : f (affE (stepVertices h) u) ∈ ((stairCover f hf).overlap (stairFaces p k)).1 :=
    fun a ha => hw a (Finset.mem_insert_of_mem ha)
  rw [stair_overlap] at hx
  obtain ⟨y,⟨_,hy⟩,he⟩ := hx
  have hy' := hf.injective he
  subst y
  obtain ⟨v,rfl⟩ := finSumFinEquiv.surjective b
  cases v with
  | inr i =>
    change f (affE (stepVertices h) u) ∈
      (stairPiece f hf ((Equiv.sumCongr (Equiv.refl _) (finSuccEquiv p))
        (finSumFinEquiv.symm (finSumFinEquiv (.inr i))))).1 at hpiece
    rw [Equiv.symm_apply_apply] at hpiece
    exact stair_outer_avoids f hf h (finSuccEquiv p i) (Set.mem_range_self u) hpiece
  | inl a =>
    have hne : ¬a.val ≤ k := fun ha => hb ((stairIdx_mem _).mpr ha)
    have hn : a.val ≠ k+1 := fun ha => hba (congrArg (stairIdx p) (Fin.ext ha))
    cases a using Fin.cases with
    | zero => exact hne (Nat.zero_le _)
    | succ j =>
      have hj : k+1 ≤ j.val := by
        change ¬j.val+1 ≤ k at hne
        change j.val+1 ≠ k+1 at hn
        omega
      change f (affE (stepVertices h) u) ∈ ((stairCover f hf).piece (stairIdx p j.succ)).1 at hpiece
      rw [stair_idx_piece] at hpiece
      obtain ⟨z,⟨_,hz⟩,hez⟩ := hpiece
      have hez' := hf.injective hez
      subst z
      exact step_extra_miss h j hj (Set.mem_range_self u)
        ⟨⟨hy.1,fun _ hi => (Nat.not_lt_zero _ hi).elim⟩,hz⟩

include hf in
theorem stair_pair_map (k : ℕ) : Set.MapsTo f (stepSupport p k)ᶜ
    ((stairCover f hf).overlap (stairFaces p k)).1ᶜ := by
  intro x hx hy
  rw [stair_overlap] at hy
  obtain ⟨y,⟨_,hs⟩,he⟩ := hy
  exact hx (hf.injective he ▸ hs)

end StairGeometry

section StepPair
variable {R : Type} [CommRing R] {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {p k : ℕ}

def pairSimplex (R : Type) [CommRing R] (K : Set X) (u : C(Pt k, X)) :
    (HA.singularPair R Kᶜ).X k :=
  ((HA.singularPairProj R Kᶜ).f k).hom (single R u 1)

theorem pairSimplex_miss (K : Set X) (u : C(Pt k, X)) (hu : Set.range u ⊆ Kᶜ) :
    pairSimplex R K u = 0 := by
  let u' : C(Pt k, ↥(Kᶜ : Set X)) := ⟨fun x => ⟨u x, hu ⟨x,rfl⟩⟩,u.continuous.subtype_mk _⟩
  let i : C(↥(Kᶜ : Set X), X) := ⟨Subtype.val,continuous_subtype_val⟩
  have h : single R u 1 ∈ LinearMap.ker ((HA.singularPairProj R Kᶜ).f k).hom' := by
    rw [HA.singularPairProj_ker_eq_range]
    refine ⟨single R u' 1, ?_⟩
    change push R k i (single R u' 1) = single R u 1
    rw [push_single]
    rfl
  exact h

theorem pairSimplex_map (K : Set X) (L : Set Y) (g : C(X,Y)) (hg : Set.MapsTo g Kᶜ Lᶜ)
    (u : C(Pt k, X)) :
    ((HA.pairMap R Kᶜ Lᶜ g hg).f k).hom (pairSimplex R K u) =
      pairSimplex R L (g.comp u) := by
  have h : ((HA.pairMap R Kᶜ Lᶜ g hg).f k).hom (pairSimplex R K u) =
      ((HA.singularPairProj R Lᶜ).f k).hom (push R k g (single R u 1)) :=
    ConcreteCategory.congr_hom
      (congrArg (fun r => r.f k) (HA.pairMap_proj R Kᶜ Lᶜ g hg)) (single R u 1)
  rw [h,push_single]
  rfl

variable [T2Space X] [CompactSpace X]
    (f : C(VFC.Rn p, X)) (hf : Topology.IsOpenEmbedding f)

include hf in
theorem stair_boundary (h : k < p) :
    let K := ((stairCover f hf).overlap (stairFaces p k)).1
    ((HA.singularPair R Kᶜ).d (k+1) k).hom
        (pairSimplex R K (f.comp (affE (stepVertices (k := k+1) h)))) =
      (-1 : R)^(k+1) • pairSimplex R K
        (f.comp (affE (stepVertices (Nat.le_of_lt h)))) := by
  intro K
  let g := HA.pairMap R (stepSupport p k)ᶜ Kᶜ f (stair_pair_map f hf k)
  have hb := congrArg (g.f k).hom (step_boundary R h)
  have he (a) : ((HA.singularPair R Kᶜ).d (k+1) k).hom ((g.f (k+1)).hom a) =
      (g.f k).hom (((HA.singularPair R (stepSupport p k)ᶜ).d (k+1) k).hom a) :=
    ConcreteCategory.congr_hom (g.comm (k+1) k) a
  rw [← pairSimplex_map _ _ _ (stair_pair_map f hf k),
    ← pairSimplex_map _ _ _ (stair_pair_map f hf k)]
  erw [he, hb, map_smul]
  rfl

include hf in
theorem stair_miss_proj (h : k < p)
    (b : Fin ((p+1)+(p+1))) (hb : b ∉ stairFaces p k) (hba : b ≠ stairNext h) :
    pairSimplex R ((stairCover f hf).overlap (insert b (stairFaces p k))).1
      (f.comp (affE (stepVertices (k := k+1) h))) = 0 :=
  pairSimplex_miss _ _ (stair_miss_extra f hf h b hb hba)

end StepPair
end ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Sign.RegularCase
end

open CategoryTheory
open ImplicitAtlas (KSet CompactCover)
open ImplicitAtlas.Full ImplicitAtlas.Full.HA.CompactCech
noncomputable section
namespace ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Sign.RegularCase
set_option maxHeartbeats 1000000

section Sparse

variable {R X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] [CommRing R]
    {m : ℕ} (C : CompactCover X m) (F : HA.KComplex R X)

abbrev wholeK (X : Type) [TopologicalSpace X] [CompactSpace X] : KSet X :=
  ⟨Set.univ, isCompact_univ⟩

def colRes (S : Finset (Fin m)) (i : ℤ) (z : (F.obj (wholeK X)).X i) :
    (F.obj (C.overlap S)).X i :=
  ((F.res (wholeK X) (C.overlap S) (Set.subset_univ _)).f i).hom z

def sparse (k : ℕ) (S : Finset (Fin m)) (i : ℤ) (z : (F.obj (wholeK X)).X i) :
    HA.CompactCech.CechColumn C F k i :=
  fun T => if T.val = S then colRes C F T.val i z else 0

theorem sparse_face (k : ℕ) (S : Finset (Fin m)) (i : ℤ) (z : (F.obj (wholeK X)).X i)
    (T : {T : Finset (Fin m) // T.card = k+2}) :
    HA.CompactCech.cechHorizontal C F k i (sparse C F k S i z) T =
      ∑ a : ↥T.val, if T.val.erase a.val = S then
        ((-1 : R)^(T.val.filter (fun b => b < a.val)).card) • colRes C F T.val i z
      else 0 := by
  unfold HA.CompactCech.cechHorizontal
  simp only [LinearMap.coe_mk, AddHom.coe_mk]
  refine Finset.sum_congr rfl fun a _ => ?_
  unfold sparse
  dsimp only
  split_ifs
  · unfold colRes HA.CompactCech.compactFaceRes
    rw [show ((F.res (C.overlap (T.val.erase a.val)) (C.overlap T.val)
          (C.overlap_antitone (Finset.erase_subset _ _))).f i)
        (((F.res (wholeK X) (C.overlap (T.val.erase a.val)) (Set.subset_univ _)).f i).hom z) =
        ((F.res (wholeK X) (C.overlap T.val) (Set.subset_univ _)).f i).hom z from
        HA.CompactCech.CechRefineAux.res_res F _ _ i z]
    rfl
  · rw [map_zero,smul_zero]

theorem sparse_horizontal (k : ℕ) (S : Finset (Fin m)) (hs : S.card = k+1)
    (a : Fin m) (ha : ∀ j ∈ S, j < a) (i : ℤ) (z : (F.obj (wholeK X)).X i)
    (hmiss : ∀ b ∉ S, b ≠ a → colRes C F (insert b S) i z = 0) :
    HA.CompactCech.cechHorizontal C F k i (sparse C F k S i z) =
      (-1 : R)^(k+1) • sparse C F (k+1) (insert a S) i z := by
  funext T
  rw [sparse_face]
  have hna : a ∉ S := fun h => lt_irrefl _ (ha _ h)
  by_cases h : T.val = insert a S
  · let a' : ↥T.val := ⟨a, h.symm ▸ Finset.mem_insert_self _ _⟩
    rw [Finset.sum_eq_single a']
    · have he : T.val.erase a'.val = S := by
        change T.val.erase a = S
        rw [h, Finset.erase_insert hna]
      have hf : T.val.filter (fun b => b < a'.val) = S := by
        change T.val.filter (fun b => b < a) = S
        ext b
        rw [h, Finset.mem_filter, Finset.mem_insert]
        exact ⟨fun hb => hb.1.resolve_left (ne_of_lt hb.2), fun hb => ⟨.inr hb, ha _ hb⟩⟩
      rw [if_pos he, hf, hs, Pi.smul_apply, sparse, if_pos h]
    · intro b _ hba
      apply if_neg
      intro he
      have hm : a ∈ T.val.erase b.val :=
        Finset.mem_erase.mpr ⟨fun e => hba (Subtype.ext e.symm), a'.property⟩
      exact hna (he ▸ hm)
    · intro he
      exact (he (Finset.mem_univ _)).elim
  · rw [Pi.smul_apply, sparse, if_neg h, smul_zero]
    refine Finset.sum_eq_zero fun b _ => ?_
    split_ifs with he
    · have hb : b.val ∉ S := he ▸ Finset.not_mem_erase _ _
      have ht : insert b.val S = T.val := by
        rw [← he, Finset.insert_erase b.property]
      have hz := hmiss b.val hb (fun e => h (ht.symm.trans (by rw [e])))
      rw [ht] at hz
      rw [hz, smul_zero]
    · rfl

theorem sparse_vertical (k : ℕ) (S : Finset (Fin m)) (i j : ℤ)
    (z : (F.obj (wholeK X)).X i) :
    (fun T => (F.obj (C.overlap T.val)).d i j (sparse C F k S i z T)) =
      sparse C F k S j ((F.obj (wholeK X)).d i j z) := by
  funext T
  unfold sparse
  split_ifs
  · exact HA.CompactCech.CechRefineAux.res_comm F _ _ _ i j z
  · exact map_zero _

theorem sparse_local (k : ℕ) (S : Finset (Fin m)) (i : ℤ)
    (z y : (F.obj (wholeK X)).X i) (r : R)
    (he : colRes C F S i z = r • colRes C F S i y) :
    sparse C F k S i z = r • sparse C F k S i y := by
  funext T
  rw [Pi.smul_apply]
  unfold sparse
  split_ifs with h
  · subst S
    exact he
  · exact (smul_zero _).symm


def signedCol (p : ℕ) (q : ℤ) (B : HA.CompactCech.CechGraded C F q) : HA.CompactCech.CechGraded C F q :=
  fun k => if k < p then (-((stairSign k).val : R)) • B k else 0

def selectCol (k : ℕ) (q : ℤ) (A : HA.CompactCech.CechGraded C F q) : HA.CompactCech.CechGraded C F q :=
  fun l => if l = k then A l else 0

theorem column_smul (k : ℕ) {i j : ℤ} (e : i = j) (x : HA.CompactCech.CechColumn C F k i) (r : R) :
    cast (congrArg (HA.CompactCech.CechColumn C F k) e) (r • x) =
      r • cast (congrArg (HA.CompactCech.CechColumn C F k) e) x := by
  subst j
  rfl

theorem column_zero (k : ℕ) {i j : ℤ} (e : i = j) :
    cast (congrArg (HA.CompactCech.CechColumn C F k) e) 0 = 0 := by
  subst j
  rfl

def stepH (q : ℤ) (k : ℕ) (B : HA.CompactCech.CechGraded C F q) : HA.CompactCech.CechColumn C F (k+1) (q+1-(k+1:ℕ)) :=
  cast (congrArg (HA.CompactCech.CechColumn C F (k+1)) (show q-k = q+1-((k+1 : ℕ):ℤ) by omega))
    (HA.CompactCech.cechHorizontal C F k (q-k) (B k))

def stepV (q : ℤ) (k : ℕ) (B : HA.CompactCech.CechGraded C F q) : HA.CompactCech.CechColumn C F k (q+1-k) :=
  fun T => (F.obj (C.overlap T.val)).d (q-k) (q+1-k) (B k T)

theorem stepH_signed (q : ℤ) (p k : ℕ) (B : HA.CompactCech.CechGraded C F q) :
    stepH C F q k (signedCol C F p q B) =
      if k < p then (-((stairSign k).val : R)) • stepH C F q k B else 0 := by
  unfold stepH signedCol
  split_ifs
  · rw [map_smul, column_smul C F _ (show q-k = q+1-((k+1:ℕ):ℤ) by omega)]
  · rw [map_zero, column_zero C F _ (show q-k = q+1-((k+1:ℕ):ℤ) by omega)]

theorem stepV_signed (q : ℤ) (p k : ℕ) (B : HA.CompactCech.CechGraded C F q) :
    stepV C F q k (signedCol C F p q B) =
      if k < p then (-((stairSign k).val : R)) • stepV C F q k B else 0 := by
  unfold stepV signedCol
  split_ifs
  · funext T
    simp only [Pi.smul_apply, map_smul]
  · funext T
    simp only [Pi.zero_apply, map_zero]

theorem stepH_elim (q : ℤ) (p k : ℕ) (B : HA.CompactCech.CechGraded C F q) (A : HA.CompactCech.CechGraded C F (q+1))
    (h : k < p → stepH C F q k B = (-1 : R)^(k+1) • A (k+1)) :
    stepH C F q k (signedCol C F p q B) =
      if k < p then -(((stairSign (k+1)).val : R) • A (k+1)) else 0 := by
  rw [stepH_signed]
  split_ifs with hk
  · rw [h hk, stairSign_succ, smul_smul, neg_mul, mul_comm, neg_smul]
    simp
  · rfl

theorem stepV_elim (q : ℤ) (p k : ℕ) (B : HA.CompactCech.CechGraded C F q) (A : HA.CompactCech.CechGraded C F (q+1))
    (h : k < p → stepV C F q k B = (-1 : R)^(k+1) • A k) :
    (-1 : R)^k • stepV C F q k (signedCol C F p q B) =
      if k < p then ((stairSign k).val : R) • A k else 0 := by
  rw [stepV_signed]
  split_ifs with hk
  · rw [h hk, smul_smul, smul_smul]
    have e : (-1 : R)^k * (-((stairSign k).val : R) * (-1 : R)^(k+1)) =
        ((stairSign k).val : R) := by
      rw [mul_comm (-((stairSign k).val : R)), ← mul_assoc, pow_succ,
        ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul, neg_one_mul, neg_neg]
    rw [mul_assoc, e]
  · exact smul_zero _

/-- Collapse all columns at once. The boundary at column 0 and the
zeroth-cycle representative at column p are the only terms left. -/
theorem sparse_total (q : ℤ) (p : ℕ) (B : HA.CompactCech.CechGraded C F q) (A : HA.CompactCech.CechGraded C F (q+1))
    (hH : ∀ k < p, stepH C F q k B = (-1 : R)^(k+1) • A (k+1))
    (hV : ∀ k < p, stepV C F q k B = (-1 : R)^(k+1) • A k) :
    ((HA.CompactCech.compactTotal C F).d q (q+1)).hom (signedCol C F p q B) =
      selectCol C F 0 (q+1) A - ((stairSign p).val : R) • selectCol C F p (q+1) A := by
  rw [HA.CompactCech.cechTotal_d]
  change HA.CompactCech.cechD C F q (signedCol C F p q B) =
    (selectCol C F 0 (q+1) A - ((stairSign p).val : R) • selectCol C F p (q+1) A :
      HA.CompactCech.CechGraded C F (q+1))
  funext k
  rw [Pi.sub_apply, Pi.smul_apply]
  cases k with
  | zero =>
    have he : HA.CompactCech.cechD C F q (signedCol C F p q B) 0 =
        (-1 : R)^0 • stepV C F q 0 (signedCol C F p q B) := by
      rw [pow_zero,one_smul]
      exact funext (HA.CompactCech.cechD_zero C F q _)
    rw [he, stepV_elim C F q p 0 B A (hV 0)]
    cases p <;> simp [selectCol, stairSign_zero]
  | succ k =>
    have he : HA.CompactCech.cechD C F q (signedCol C F p q B) (k+1) =
        stepH C F q k (signedCol C F p q B) +
        (-1 : R)^(k+1) • stepV C F q (k+1) (signedCol C F p q B) :=
      HA.CompactCech.cechD_succ C F q _ k
    rw [he, stepH_elim C F q p k B A (hH k), stepV_elim C F q p (k+1) B A (hV _)]
    rcases lt_trichotomy (k+1) p with h | h | h
    · simp [selectCol, h, lt_trans (Nat.lt_succ_self k) h, h.ne]
    · subst p
      simp [selectCol]
    · simp [selectCol, h.ne', not_lt.mpr (Nat.le_of_lt_succ h), not_lt.mpr h.le]

end Sparse

section StairAssembly

variable {R X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] [CommRing R]
    {m : ℕ} (C : CompactCover X m) (F : HA.KComplex R X)

def relocate {i j : ℤ} (e : i = j) (z : (F.obj (wholeK X)).X i) :
    (F.obj (wholeK X)).X j := by
  subst j
  exact z

theorem relocate_sparse {i j : ℤ} (e : i = j) (z : (F.obj (wholeK X)).X i)
    (k : ℕ) (S : Finset (Fin m)) :
    cast (congrArg (HA.CompactCech.CechColumn C F k) e) (sparse C F k S i z) =
      sparse C F k S j (relocate F e z) := by
  subst j
  rfl

omit [T2Space X] in
theorem relocate_return {i j : ℤ} (e : i = j) (z : (F.obj (wholeK X)).X i) :
    relocate F e.symm (relocate F e z) = z := by
  subst j
  rfl

def nextPiece (q : ℤ) (z : ∀ k : ℕ, (F.obj (wholeK X)).X (q+1-k))
    (k : ℕ) : (F.obj (wholeK X)).X (q-k) :=
  relocate F (by omega) (z (k+1))

def stepColumns (q : ℤ) (S : ℕ → Finset (Fin m)) (z : ∀ k : ℕ, (F.obj (wholeK X)).X (q-k)) :
    HA.CompactCech.CechGraded C F q := fun k => sparse C F k (S k) (q-k) (z k)

theorem stepColumns_h (q : ℤ) (S : ℕ → Finset (Fin m)) (z : ∀ k : ℕ, (F.obj (wholeK X)).X (q+1-k))
    (k : ℕ) (hs : (S k).card = k+1)
    (a : Fin m) (ha : ∀ j ∈ S k, j < a) (he : S (k+1) = insert a (S k))
    (hmiss : ∀ b ∉ S k, b ≠ a → colRes C F (insert b (S k)) (q-k) (nextPiece F q z k) = 0) :
    stepH C F q k (stepColumns C F q S (nextPiece F q z)) =
      (-1 : R)^(k+1) • stepColumns C F (q+1) S z (k+1) := by
  unfold stepH stepColumns
  rw [sparse_horizontal C F k (S k) hs a ha _ _ hmiss, column_smul C F _ (show q-k = q+1-((k+1:ℕ):ℤ) by omega), relocate_sparse C F (show q-k = q+1-((k+1:ℕ):ℤ) by omega), ← he]
  unfold nextPiece
  rw [relocate_return]

theorem stepColumns_v (q : ℤ) (S : ℕ → Finset (Fin m)) (z : ∀ k : ℕ, (F.obj (wholeK X)).X (q+1-k))
    (k : ℕ)
    (h : colRes C F (S k) (q+1-k) ((F.obj (wholeK X)).d (q-k) (q+1-k) (nextPiece F q z k)) =
      (-1 : R)^(k+1) • colRes C F (S k) (q+1-k) (z k)) :
    stepV C F q k (stepColumns C F q S (nextPiece F q z)) =
      (-1 : R)^(k+1) • stepColumns C F (q+1) S z k := by
  unfold stepV stepColumns
  rw [sparse_vertical]
  exact sparse_local C F _ _ _ _ _ _ h

theorem stepColumns_total (q : ℤ) (p : ℕ) (S : ℕ → Finset (Fin m))
    (z : ∀ k : ℕ, (F.obj (wholeK X)).X (q+1-k))
    (hgeom : ∀ k < p, (S k).card = k+1 ∧ ∃ a : Fin m, (∀ j ∈ S k, j < a) ∧
      S (k+1) = insert a (S k) ∧
      ∀ b ∉ S k, b ≠ a → colRes C F (insert b (S k)) (q-k) (nextPiece F q z k) = 0)
    (hbd : ∀ k < p,
      colRes C F (S k) (q+1-k) ((F.obj (wholeK X)).d (q-k) (q+1-k) (nextPiece F q z k)) =
        (-1 : R)^(k+1) • colRes C F (S k) (q+1-k) (z k)) :
    let A := stepColumns C F (q+1) S z
    let B := stepColumns C F q S (nextPiece F q z)
    ((HA.CompactCech.compactTotal C F).d q (q+1)).hom (signedCol C F p q B) =
      selectCol C F 0 (q+1) A - ((stairSign p).val : R) • selectCol C F p (q+1) A := by
  intro A B
  apply sparse_total
  · intro k hk
    obtain ⟨hs,a,ha,he,hmiss⟩ := hgeom k hk
    exact stepColumns_h C F q S z k hs a ha he hmiss
  · exact fun k hk => stepColumns_v C F q S z k (hbd k hk)

end StairAssembly

section RegradeStep

open ImplicitAtlas (KSet CompactCover chainIndex)
variable (q : ℤ) {R X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] [CommRing R]
    {k p m : ℕ}

omit [CompactSpace X] [T2Space X] in
def degLift (R : Type) [CommRing R] (K : KSet X) (k : ℕ) {i : ℤ}
    (e : (chainIndex (q+1)).f k = i) :
    (HA.singularPair R K.1ᶜ).X k ⟶ ((HA.supportKComplex R (q+1) X).obj K).X i :=
  ((HA.singularPair R K.1ᶜ).extendXIso (chainIndex (q+1)) e).inv

omit [CompactSpace X] [T2Space X] in
theorem degLift_natural (K L : KSet X) (h : L.1 ⊆ K.1) {i : ℤ}
    (e : (chainIndex (q+1)).f k = i) (u : C(Pt k,X)) :
    (((HA.supportKComplex R (q+1) X).res K L h).f i).hom
      ((degLift q R K k e).hom (pairSimplex R K.1 u)) =
        (degLift q R L k e).hom (pairSimplex R L.1 u) := by
  let g := HA.pairMap R K.1ᶜ L.1ᶜ (ContinuousMap.id X) (fun x hx hl => hx (h hl))
  have hn : degLift q R K k e ≫ (HomologicalComplex.extendMap g (chainIndex (q+1))).f i =
      g.f k ≫ degLift q R L k e := by
    unfold degLift
    rw [HomologicalComplex.extendMap_f g (chainIndex (q+1)) e, Iso.inv_hom_id_assoc]
  have hm : (g.f k).hom (pairSimplex R K.1 u) = pairSimplex R L.1 u :=
    pairSimplex_map K.1 L.1 (ContinuousMap.id X) _ u
  exact (ConcreteCategory.congr_hom hn (pairSimplex R K.1 u)).trans (congrArg _ hm)

omit [CompactSpace X] [T2Space X] in
theorem degLift_d (K : KSet X) {i j : ℤ}
    (e : (chainIndex (q+1)).f (k+1) = i) (e' : (chainIndex (q+1)).f k = j)
    (z : (HA.singularPair R K.1ᶜ).X (k+1)) :
    (((HA.supportKComplex R (q+1) X).obj K).d i j).hom ((degLift q R K (k+1) e).hom z) =
      (degLift q R K k e').hom (((HA.singularPair R K.1ᶜ).d (k+1) k).hom z) := by
  have hn : degLift q R K (k+1) e ≫
      ((HA.singularPair R K.1ᶜ).extend (chainIndex (q+1))).d i j =
        (HA.singularPair R K.1ᶜ).d (k+1) k ≫ degLift q R K k e' := by
    unfold degLift
    rw [HomologicalComplex.extend_d_eq _ _ e e', Iso.inv_hom_id_assoc]
  exact ConcreteCategory.congr_hom hn z

omit [T2Space X] in
theorem degLift_relocate {i : ℤ} (e : (chainIndex (q+1)).f k = i)
    (z : (HA.singularPair R (wholeK X).1ᶜ).X k) :
    relocate (HA.supportKComplex R (q+1) X) e
      ((degLift q R (wholeK X) k rfl).hom z) = (degLift q R (wholeK X) k e).hom z := by
  subst i
  rfl

variable (R) (f : C(VFC.Rn p, X)) (hf : Topology.IsOpenEmbedding f)

def stairGlobal (k : ℕ) :
    ((HA.supportKComplex R (q+1) X).obj (wholeK X)).X (q+1-k) :=
  if h : k ≤ p then
    (degLift q R (wholeK X) k rfl).hom
      (pairSimplex R (wholeK X).1 (f.comp (affE (stepVertices h))))
  else 0

omit [T2Space X] in
theorem stairGlobal_next (h : k < p) (e : (chainIndex (q+1)).f (k+1) = q-k) :
    nextPiece (HA.supportKComplex R (q+1) X) q (stairGlobal q R f) k =
      (degLift q R (wholeK X) (k+1) e).hom
        (pairSimplex R (wholeK X).1 (f.comp (affE (stepVertices (k := k+1) h)))) := by
  unfold nextPiece stairGlobal
  rw [dif_pos (show k+1 ≤ p from h)]
  exact degLift_relocate q e _

include hf in
theorem stairGlobal_h (h : k < p)
    (b : Fin ((p+1)+(p+1))) (hb : b ∉ stairFaces p k) (hba : b ≠ stairNext h) :
    colRes (stairCover f hf) (HA.supportKComplex R (q+1) X)
      (insert b (stairFaces p k)) (q-k)
        (nextPiece (HA.supportKComplex R (q+1) X) q (stairGlobal q R f) k) = 0 := by
  have e : (chainIndex (q+1)).f (k+1) = q-k := by
    change q+1 - ((k+1 : ℕ) : ℤ) = q-k
    omega
  rw [stairGlobal_next q R f h e, colRes, degLift_natural, stair_miss_proj f hf h b hb hba,
    map_zero]

include hf in
theorem stairGlobal_v (h : k < p) :
    let F := HA.supportKComplex R (q+1) X
    let C := stairCover f hf
    colRes C F (stairFaces p k) (q+1-k) ((F.obj (wholeK X)).d (q-k) (q+1-k)
      (nextPiece F q (stairGlobal q R f) k)) =
        (-1 : R)^(k+1) • colRes C F (stairFaces p k) (q+1-k) (stairGlobal q R f k) := by
  intro F C
  have e : (chainIndex (q+1)).f (k+1) = q-k := by
    change q+1 - ((k+1 : ℕ) : ℤ) = q-k
    omega
  unfold colRes
  erw [← HA.CompactCech.CechRefineAux.res_comm, stairGlobal_next q R f h e]
  unfold stairGlobal
  erw [dif_pos (Nat.le_of_lt h), degLift_natural, degLift_natural, degLift_d q _ e rfl,
    stair_boundary f hf h, map_smul]
  rfl

include hf in
theorem stairGlobal_total :
    let F := HA.supportKComplex R (q+1) X
    let C := stairCover f hf
    let z := stairGlobal q R f
    let A := stepColumns C F (q+1) (stairFaces p) z
    let B := stepColumns C F q (stairFaces p) (nextPiece F q z)
    ((HA.CompactCech.compactTotal C F).d q (q+1)).hom (signedCol C F p q B) =
      selectCol C F 0 (q+1) A - ((stairSign p).val : R) • selectCol C F p (q+1) A := by
  intro F C z A B
  refine stepColumns_total C F q p (stairFaces p) z ?_ ?_
  · intro k hk
    exact ⟨stairFaces_card (Nat.le_of_lt hk),stairNext hk,stairNext_gt hk,stairNext_insert hk,
      stairGlobal_h q R f hf hk⟩
  · exact fun k hk => stairGlobal_v q R f hf hk

end RegradeStep


section FirstStep
open ImplicitAtlas (KSet CompactCover chainIndex)
variable (q : ℤ) {R X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] [CommRing R]
    {k p m : ℕ}

theorem selected_augmentation (C : CompactCover X m) (F : HA.KComplex R X)
    (i : ℤ) (S : ℕ → Finset (Fin m)) (z : ∀ k : ℕ, (F.obj (wholeK X)).X (i-k))
    (h : ∀ T : {T : Finset (Fin m) // T.card = 1}, T.val ≠ S 0 →
      colRes C F T.val (i-(0:ℕ)) (z 0) = 0) :
    selectCol C F 0 i (stepColumns C F i S z) =
      (HA.CompactCech.cechAugmentation C F).f i
        (relocate F (show i-((0:ℕ):ℤ) = i by simp) (z 0)) := by
  funext k
  cases k with
  | zero =>
    rw [HA.CompactCech.cechAugmentation_zero]
    have helper {j : ℤ} (e : i = j) (u : (F.obj (wholeK X)).X j) :
        cast (congrArg (HA.CompactCech.CechColumn C F 0) e) (show HA.CompactCech.CechColumn C F 0 i from fun T =>
          (F.res (wholeK X) (C.overlap T.val) (Set.subset_univ _)).f i
            (relocate F e.symm u)) = (fun T : {T : Finset (Fin m) // T.card = 0+1} => colRes C F T.val j u) := by
      subst j
      rfl
    erw [helper (show i = i-((0:ℕ):ℤ) by simp) (z 0)]
    simp only [selectCol, if_true, stepColumns]
    funext T
    unfold sparse
    split_ifs with ht
    · rfl
    · exact (h T ht).symm
  | succ k =>
    rw [HA.CompactCech.cechAugmentation_succ]
    simp [selectCol]

variable (R) (f : C(VFC.Rn p, X)) (hf : Topology.IsOpenEmbedding f)

theorem vertex_first (j : Fin p) : standardVertices p 0 j = -1 := by
  change EuclideanSpace.proj j (standardVertices p 0) = (-1 : ℝ)
  simp only [standardVertices, Fin.cons_zero, map_neg, map_sum, PiLp.proj_apply,
    EuclideanSpace.single_apply, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true]

omit [T2Space X] in
include hf in
theorem omit_vertex_zero (a : Fin ((p+1)+(p+1))) (ha : a ≠ stairIdx p 0) :
    Set.range (f.comp (affE (stepVertices (Nat.zero_le p)))) ⊆
      ((stairCover f hf).piece a).1ᶜ := by
  obtain ⟨s,rfl⟩ := finSumFinEquiv.surjective a
  cases s with
  | inr i =>
    change _ ⊆ (stairPiece f hf ((Equiv.sumCongr (Equiv.refl _) (finSuccEquiv p))
        (finSumFinEquiv.symm (finSumFinEquiv (.inr i))))).1ᶜ
    rw [Equiv.symm_apply_apply]
    exact stair_outer_avoids f hf (Nat.zero_le p) (finSuccEquiv p i)
  | inl a =>
    cases a using Fin.cases with
    | zero => exact (ha rfl).elim
    | succ j =>
      change _ ⊆ ((stairCover f hf).piece (stairIdx p j.succ)).1ᶜ
      rw [stair_idx_piece, affE_zero]
      rintro _ ⟨u,rfl⟩ ⟨y,⟨_,hy⟩,he⟩
      have hv : y = standardVertices p 0 := hf.injective he
      have hz : 0 ≤ y j := hy
      rw [hv,vertex_first] at hz
      norm_num at hz

include hf in
theorem stair_augmentation :
    let C := stairCover f hf
    let F := HA.supportKComplex R (q+1) X
    let z := stairGlobal q R f
    selectCol C F 0 (q+1) (stepColumns C F (q+1) (stairFaces p) z) =
      (HA.CompactCech.cechAugmentation C F).f (q+1)
        (relocate F (show q+1-((0:ℕ):ℤ) = q+1 by simp) (z 0)) := by
  intro C F z
  refine selected_augmentation C F _ (stairFaces p) z ?_
  intro T ht
  obtain ⟨a,ha⟩ := Finset.card_eq_one.mp T.property
  have hne : a ≠ stairIdx p 0 := by
    intro he
    apply ht
    rw [ha, he]
    exact (Finset.eq_singleton_iff_unique_mem.mpr
      ⟨(stairIdx_mem _).mpr le_rfl, by
        intro i hi
        obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hi
        exact congrArg (stairIdx p) (Fin.ext (Nat.eq_zero_of_le_zero
          (Finset.mem_filter.mp hj).2))⟩).symm
  have hm : Set.range (f.comp (affE (stepVertices (Nat.zero_le p)))) ⊆
      (C.overlap T.val).1ᶜ :=
    fun _ hx hy => omit_vertex_zero f hf a hne hx (hy a (ha.symm ▸ Finset.mem_singleton_self a))
  unfold colRes z F stairGlobal
  erw [dif_pos (Nat.zero_le _), degLift_natural q (wholeK X) (C.overlap T.val) _ (k := 0) rfl, pairSimplex_miss _ _ hm, map_zero]

end FirstStep

section SingularStaircase
open ImplicitAtlas (KSet CompactCover chainIndex)
variable (q : ℤ) (R : Type) [CommRing R] {X : Type} [TopologicalSpace X] [CompactSpace X]
    [T2Space X] {p : ℕ} (f : C(VFC.Rn p, X)) (hf : Topology.IsOpenEmbedding f)

def stairPoint :
    ((HA.supportKComplex R (q+1) X).obj (wholeK X)).X (q+1) :=
  relocate (HA.supportKComplex R (q+1) X)
    (show q+1-((0:ℕ):ℤ) = q+1 by simp) (stairGlobal q R f 0)

omit [T2Space X] in
theorem stairPoint_cycle :
    (((HA.supportKComplex R (q+1) X).obj (wholeK X)).d (q+1) (q+1+1)).hom
      (stairPoint q R f) = 0 := by
  have h := HA.regrade_isZero_of_lt R (q+1) (q+1+1)
    (HA.singularPair R (wholeK X).1ᶜ) (by omega)
  exact ConcreteCategory.congr_hom (h.eq_of_tgt
    (((HA.supportKComplex R (q+1) X).obj (wholeK X)).d (q+1) (q+1+1)) 0) (stairPoint q R f)

include hf in
def stairFinal :
    (HA.CompactCech.compactTotal (stairCover f hf) (HA.supportKComplex R (q+1) X)).X (q+1) :=
  let C := stairCover f hf
  let F := HA.supportKComplex R (q+1) X
  ((stairSign p).val : R) • selectCol C F p (q+1)
    (stepColumns C F (q+1) (stairFaces p) (stairGlobal q R f))

include hf in
theorem singular_staircase :
    let F := HA.supportKComplex R (q+1) X
    let C := stairCover f hf
    ∃ b : (HA.CompactCech.compactTotal C F).X q,
      ((HA.CompactCech.compactTotal C F).d q (q+1)).hom b =
        ((HA.CompactCech.cechAugmentation C F).f (q+1)).hom (stairPoint q R f) - stairFinal q R f hf := by
  intro F C
  refine ⟨signedCol C F p q
    (stepColumns C F q (stairFaces p) (nextPiece F q (stairGlobal q R f))), ?_⟩
  have e := stairGlobal_total q R f hf
  dsimp only at e
  rw [stair_augmentation q R f hf] at e
  exact e

include hf in
theorem stairFinal_cycle :
    let F := HA.supportKComplex R (q+1) X
    let C := stairCover f hf
    ((HA.CompactCech.compactTotal C F).d (q+1) (q+1+1)).hom (stairFinal q R f hf) = 0 := by
  intro F C
  obtain ⟨b,hb⟩ := singular_staircase q R f hf
  have e := congrArg ((HA.CompactCech.compactTotal C F).d (q+1) (q+1+1)).hom hb
  have h : ((HA.CompactCech.compactTotal C F).d (q+1) (q+1+1)).hom
      (((HA.CompactCech.cechAugmentation C F).f (q+1)).hom (stairPoint q R f)) = 0 := by
    rw [← ModuleCat.comp_apply, HomologicalComplex.Hom.comm, ModuleCat.comp_apply,
      stairPoint_cycle, map_zero]
  have h0 : ((HA.CompactCech.compactTotal C F).d (q+1) (q+1+1)).hom
      (((HA.CompactCech.compactTotal C F).d q (q+1)).hom b) = 0 := by
    rw [← ModuleCat.comp_apply, HomologicalComplex.d_comp_d]
    rfl
  erw [h0, map_sub, h, zero_sub] at e
  exact neg_eq_zero.mp e.symm

end SingularStaircase

section Diagonal
open ImplicitAtlas (KSet CompactCover)
open ImplicitAtlas.Full.HA.CompactCech
variable {R X : Type} [CommRing R] [TopologicalSpace X] (F : HA.KComplex R X)

theorem row_injective (K : KSet X) (i : ℤ) :
    Function.Injective (((HA.zeroArrow F).app K).f i).hom := by
  by_cases hi : i = 0
  · subst i
    let C := F.obj K
    let T := C.truncGE 0
    let e := HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (C.homology 0)
    have hj : (ComplexShape.embeddingUpIntGE 0).f 0 = 0 := by
      rw [ComplexShape.embeddingUpIntGE_f, zero_add, Nat.cast_zero]
    haveI : QuasiIsoAt (C.πTruncGE 0) 0 :=
      HomologicalComplex.quasiIsoAt_πTruncGE C (ComplexShape.embeddingUpIntGE 0) hj
    have hmono : Function.Injective (HomologicalComplex.homologyMap (C.πTruncGE 0) 0).hom :=
      (ModuleCat.mono_iff_injective _).mp inferInstance
    have hπ := (ModuleCat.epi_iff_surjective (C.homologyπ 0)).mp inferInstance
    intro x y h
    obtain ⟨a, ha⟩ := hπ (e.hom x)
    obtain ⟨b, hb⟩ := hπ (e.hom y)
    have haux (u : C.cycles 0) (v : ((HA.CompactCech.zeroKComplex F).obj K).X 0)
        (hu : C.homologyπ 0 u = e.hom v) :
        T.iCycles 0 (HomologicalComplex.cyclesMap (C.πTruncGE 0) 0 u) =
          (((HA.zeroArrow F).app K).f 0).hom v := by
      have h1 : T.iCycles 0 (HomologicalComplex.cyclesMap (C.πTruncGE 0) 0 u) =
          (C.πTruncGE 0).f 0 (C.iCycles 0 u) :=
        ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i (C.πTruncGE 0) 0) u
      have h2 : (C.πTruncGE 0).f 0 (C.iCycles 0 u) =
          (((HA.zeroArrow F).app K).f 0).hom (e.inv (C.homologyπ 0 u)) :=
        (ConcreteCategory.congr_hom (HA.CompactCech.degreeZeroInclusion_cycles F K) u).symm
      rw [h1, h2, hu, ← ModuleCat.comp_apply, e.hom_inv_id]
      rfl
    have hab : HomologicalComplex.cyclesMap (C.πTruncGE 0) 0 a =
        HomologicalComplex.cyclesMap (C.πTruncGE 0) 0 b :=
      (ModuleCat.mono_iff_injective (T.iCycles 0)).mp inferInstance
        ((haux a x ha).trans (h.trans (haux b y hb).symm))
    have hnat (u : C.cycles 0) :
        (HomologicalComplex.homologyMap (C.πTruncGE 0) 0).hom (C.homologyπ 0 u) =
          T.homologyπ 0 (HomologicalComplex.cyclesMap (C.πTruncGE 0) 0 u) :=
      ConcreteCategory.congr_hom (HomologicalComplex.homologyπ_naturality (C.πTruncGE 0) 0) u
    apply (ModuleCat.mono_iff_injective e.hom).mp inferInstance
    rw [← ha, ← hb]
    apply hmono
    rw [hnat,hnat,hab]
  · have h := (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0
      ((F.obj K).homology 0) i hi).eq_of_src (𝟙 _) 0
    have h0 (x : ((HA.CompactCech.zeroKComplex F).obj K).X i) : x = 0 := ConcreteCategory.congr_hom h x
    exact fun x y _ => (h0 x).trans (h0 y).symm

theorem row_exists (K : KSet X) (i : ℤ) (y : (F.obj K).X i)
    (hy : (F.obj K).d i (i+1) y = 0) (hi : i ≠ 0 → y = 0) :
    ∃ x : ((HA.CompactCech.zeroKComplex F).obj K).X i,
      (((HA.zeroArrow F).app K).f i).hom x = (((HA.truncArrow F).app K).f i).hom y := by
  by_cases he : i = 0
  · subst i
    let C := F.obj K
    let u := C.liftCycles (ModuleCat.ofHom (LinearMap.toSpanSingleton R _ y)) (0+1)
      (CochainComplex.next ℤ 0) (by
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro r
        have hz : (C.d 0 1).hom y = 0 := hy
        simp [hz])
    let e := HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (C.homology 0)
    have h : C.iCycles 0 (u.hom 1) = y := by
      change (u ≫ C.iCycles 0).hom 1 = y
      simp [u]
    refine ⟨e.inv (C.homologyπ 0 (u.hom 1)), ?_⟩
    have h' : (((HA.zeroArrow F).app K).f 0).hom (e.inv (C.homologyπ 0 (u.hom 1))) =
        (((HA.truncArrow F).app K).f 0).hom (C.iCycles 0 (u.hom 1)) :=
      ConcreteCategory.congr_hom (HA.CompactCech.degreeZeroInclusion_cycles F K) (u.hom 1)
    rw [h', h]
  · refine ⟨0, ?_⟩
    rw [hi he, map_zero, map_zero]


variable [CompactSpace X] [T2Space X] {m : ℕ} (C : CompactCover X m)

theorem row_total_injective (i : ℤ) :
    Function.Injective ((HA.CompactCech.cechCoeffMap C (HA.zeroArrow F)).f i).hom := by
  intro x y h
  funext k T
  apply row_injective F (C.overlap T.val) (i-k)
  exact congrFun (congrFun h k) T

theorem vertex_cycle_of_diagonal (q : ℤ) (y : HA.CompactCech.CechGraded C F q)
    (hy : ((HA.CompactCech.compactTotal C F).d q (q+1)).hom y = 0)
    (hs : ∀ k : ℕ, q-k ≠ 0 → y k = 0)
    (k : ℕ) (T : {T : Finset (Fin m) // T.card = k+1}) :
    (F.obj (C.overlap T.val)).d (q-k) (q-k+1) (y k T) = 0 := by
  rw [HA.CompactCech.cechTotal_d] at hy
  change HA.CompactCech.cechD C F q y = 0 at hy
  by_cases he : q-k = 0
  · rw [show q-k+1 = q+1-k by abel]
    cases k with
    | zero =>
      have e := congrFun (congrFun hy 0) T
      rw [HA.CompactCech.cechD_zero] at e
      exact e
    | succ k =>
      have e := congrFun hy (k+1)
      rw [HA.CompactCech.cechD_succ, hs k (by omega), map_zero,
        column_zero C F (k+1) (show q-k = q+1-((k+1:ℕ):ℤ) by omega), zero_add] at e
      have h := congrArg (fun w : HA.CompactCech.CechColumn C F (k+1) (q+1-(k+1:ℕ)) =>
        (-1 : R)^(k+1) • w T) e
      simp only [smul_smul, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_smul,
        Pi.zero_apply, smul_zero] at h
      exact h
  · rw [hs k he, Pi.zero_apply, map_zero]

/-- A closed total cochain supported in the internal-degree-zero row
has a unique representative over the zeroth homology presheaf with
the same image in the good truncation. -/
theorem diagonal_lift (q : ℤ) (y : HA.CompactCech.CechGraded C F q)
    (hy : ((HA.CompactCech.compactTotal C F).d q (q+1)).hom y = 0)
    (hs : ∀ k : ℕ, q-k ≠ 0 → y k = 0) :
    ∃! w : LinearMap.ker ((HA.CompactCech.compactTotal C (HA.CompactCech.zeroKComplex F)).d q (q+1)).hom,
      ((HA.CompactCech.cechCoeffMap C (HA.zeroArrow F)).f q).hom w.val =
        ((HA.CompactCech.cechCoeffMap C (HA.truncArrow F)).f q).hom y := by
  have aux (k : ℕ) (T : {T : Finset (Fin m) // T.card = k+1}) :
      ∃ x : ((HA.CompactCech.zeroKComplex F).obj (C.overlap T.val)).X (q-k),
        (((HA.zeroArrow F).app (C.overlap T.val)).f (q-k)).hom x =
          (((HA.truncArrow F).app (C.overlap T.val)).f (q-k)).hom (y k T) :=
    row_exists F _ _ (y k T) (vertex_cycle_of_diagonal F C q y hy hs k T)
      (fun h => congrFun (hs k h) T)
  choose w hw using aux
  let f := HA.CompactCech.cechCoeffMap C (HA.zeroArrow F)
  let g := HA.CompactCech.cechCoeffMap C (HA.truncArrow F)
  have he : (f.f q).hom w = (g.f q).hom y := funext fun k => funext (hw k)
  have h0 : w ∈ LinearMap.ker ((HA.CompactCech.compactTotal C (HA.CompactCech.zeroKComplex F)).d q (q+1)).hom := by
    rw [LinearMap.mem_ker]
    apply row_total_injective F C (q+1)
    change (f.f (q+1)).hom (((HA.CompactCech.compactTotal C (HA.CompactCech.zeroKComplex F)).d q (q+1)).hom w) =
      (f.f (q+1)).hom 0
    rw [map_zero, ← ModuleCat.comp_apply, ← f.comm, ModuleCat.comp_apply, he,
      ← ModuleCat.comp_apply, g.comm, ModuleCat.comp_apply, hy, map_zero]
  refine ⟨⟨w,h0⟩,he,?_⟩
  intro w' h'
  exact Subtype.ext (row_total_injective F C q (h'.trans he.symm))

end Diagonal

section Carry
open ImplicitAtlas (KSet CompactCover)
open ImplicitAtlas.Full.HA.CompactCech
variable {R X : Type} [CommRing R] [TopologicalSpace X] [CompactSpace X] [T2Space X]
    {m : ℕ} (C : CompactCover X m) {F G : HA.KComplex R X} (u : HA.KArrow F G)

theorem diagonal_carry (q : ℤ) (y : HA.CompactCech.CechGraded C F q)
    (hy : ((HA.CompactCech.compactTotal C F).d q (q+1)).hom y = 0)
    (hs : ∀ k : ℕ, q-k ≠ 0 → y k = 0) :
    ∃! w : LinearMap.ker ((HA.CompactCech.compactTotal C (HA.CompactCech.zeroKComplex G)).d q (q+1)).hom,
      ((HA.CompactCech.cechCoeffMap C (HA.zeroArrow G)).f q).hom w.val =
        ((HA.CompactCech.cechCoeffMap C (HA.truncArrow G)).f q).hom (((HA.CompactCech.cechCoeffMap C u).f q).hom y) := by
  apply diagonal_lift
  · rw [← ModuleCat.comp_apply, HomologicalComplex.Hom.comm, ModuleCat.comp_apply, hy, map_zero]
  · intro k hk
    funext T
    change (u.app (C.overlap T.val)).f (q-k) (y k T) = 0
    rw [hs k hk, Pi.zero_apply, map_zero]

theorem carry_staircase (q : ℤ)
    (a : (F.obj (wholeK X)).X (q+1)) (y : (HA.CompactCech.compactTotal C F).X (q+1))
    (hy : ((HA.CompactCech.compactTotal C F).d (q+1) (q+1+1)).hom y = 0)
    (hs : ∀ k : ℕ, q+1-k ≠ 0 → y k = 0)
    (b : (HA.CompactCech.compactTotal C F).X q)
    (hb : ((HA.CompactCech.compactTotal C F).d q (q+1)).hom b =
      ((HA.CompactCech.cechAugmentation C F).f (q+1)).hom a - (y : (HA.CompactCech.compactTotal C F).X (q+1)))
    (hn : HA.CompactCech.cechAugmentation C F ≫ HA.CompactCech.cechCoeffMap C u =
      u.app (wholeK X) ≫ HA.CompactCech.cechAugmentation C G) :
    ∃ (w : LinearMap.ker ((HA.CompactCech.compactTotal C (HA.CompactCech.zeroKComplex G)).d (q+1) (q+1+1)).hom)
      (c : (HA.CompactCech.compactTotal C (HA.CompactCech.truncKComplex G)).X q),
      ((HA.CompactCech.compactTotal C (HA.CompactCech.truncKComplex G)).d q (q+1)).hom c =
        ((HA.CompactCech.cechAugmentation C G ≫ HA.CompactCech.cechCoeffMap C (HA.truncArrow G)).f (q+1)).hom
          (((u.app (wholeK X)).f (q+1)).hom a) -
        ((HA.CompactCech.cechCoeffMap C (HA.zeroArrow G)).f (q+1)).hom w.val ∧
      ((HA.CompactCech.cechCoeffMap C (HA.zeroArrow G)).f (q+1)).hom w.val =
        ((HA.CompactCech.cechCoeffMap C (HA.truncArrow G)).f (q+1)).hom (((HA.CompactCech.cechCoeffMap C u).f (q+1)).hom y) := by
  obtain ⟨w,hw,_⟩ := diagonal_carry C u (q+1) y hy hs
  let t := HA.CompactCech.cechCoeffMap C (HA.truncArrow G)
  let r := HA.CompactCech.cechCoeffMap C u
  refine ⟨w,(t.f q).hom ((r.f q).hom b),?_,hw⟩
  have e : (r.f (q+1)).hom (((HA.CompactCech.cechAugmentation C F).f (q+1)).hom a) =
      ((HA.CompactCech.cechAugmentation C G).f (q+1)).hom (((u.app (wholeK X)).f (q+1)).hom a) :=
    ConcreteCategory.congr_hom (congrArg (fun f => f.f (q+1)) hn) a
  have hrt := ConcreteCategory.congr_hom ((r ≫ t).comm q (q+1)) b
  have ht : ((HA.CompactCech.compactTotal C (HA.CompactCech.truncKComplex G)).d q (q+1)).hom
      ((t.f q).hom ((r.f q).hom b)) =
      (t.f (q+1)).hom ((r.f (q+1)).hom (((HA.CompactCech.compactTotal C F).d q (q+1)).hom b)) := hrt
  rw [ht,hb,map_sub,map_sub,e,hw]
  rfl

end Carry

section StaircaseTransfer
open ImplicitAtlas (KSet CompactCover)
open ImplicitAtlas.Full.HA.CompactCech
variable (q : ℤ) {R X : Type} [CommRing R] [TopologicalSpace X] [CompactSpace X] [T2Space X]
    {p : ℕ} (f : C(VFC.Rn p, X)) (hf : Topology.IsOpenEmbedding f)
    {G : HA.KComplex R X} (u : HA.KArrow (HA.supportKComplex R (q+1) X) G)

include hf in
theorem stairFinal_diagonal (he : q+1 = p) (k : ℕ) (hk : q+1-k ≠ 0) :
    stairFinal q R f hf k = 0 := by
  have hne : k ≠ p := fun e => hk (by rw [he,e,sub_self])
  unfold stairFinal
  change (((stairSign p).val : R) • selectCol (stairCover f hf) (HA.supportKComplex R (q+1) X) p (q+1)
    (stepColumns (stairCover f hf) (HA.supportKComplex R (q+1) X) (q+1) (stairFaces p) (stairGlobal q R f)) :
      HA.CompactCech.CechGraded (stairCover f hf) (HA.supportKComplex R (q+1) X) (q+1)) k = 0
  rw [Pi.smul_apply, selectCol, if_neg hne, smul_zero]

include hf in
theorem transfer_staircase (he : q+1 = p)
    (hn : HA.CompactCech.cechAugmentation (stairCover f hf) (HA.supportKComplex R (q+1) X) ≫
      HA.CompactCech.cechCoeffMap (stairCover f hf) u =
        u.app (wholeK X) ≫ HA.CompactCech.cechAugmentation (stairCover f hf) G) :
    let C := stairCover f hf
    let a := ((u.app (wholeK X)).f (q+1)).hom (stairPoint q R f)
    ∃ (w : LinearMap.ker ((HA.CompactCech.compactTotal C (HA.CompactCech.zeroKComplex G)).d (q+1) (q+1+1)).hom)
      (c : (HA.CompactCech.compactTotal C (HA.CompactCech.truncKComplex G)).X q),
      ((HA.CompactCech.compactTotal C (HA.CompactCech.truncKComplex G)).d q (q+1)).hom c =
        ((HA.CompactCech.cechAugmentation C G ≫ HA.CompactCech.cechCoeffMap C (HA.truncArrow G)).f (q+1)).hom a -
        ((HA.CompactCech.cechCoeffMap C (HA.zeroArrow G)).f (q+1)).hom w.val ∧
      ((HA.CompactCech.cechCoeffMap C (HA.zeroArrow G)).f (q+1)).hom w.val =
        ((HA.CompactCech.cechCoeffMap C (HA.truncArrow G)).f (q+1)).hom
          (((HA.CompactCech.cechCoeffMap C u).f (q+1)).hom (stairFinal q R f hf)) := by
  obtain ⟨b,hb⟩ := singular_staircase q R f hf
  exact carry_staircase (stairCover f hf) u q (stairPoint q R f)
    (stairFinal q R f hf) (stairFinal_cycle q R f hf)
    (stairFinal_diagonal q f hf he) b hb hn

end StaircaseTransfer
end ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Sign.RegularCase
end

open CategoryTheory ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.VA
open scoped TensorProduct
noncomputable section
namespace ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Sign.RegularCase
set_option maxHeartbeats 1200000

section SupportVertex
open ImplicitAtlas.Full.VA
open ImplicitAtlas.Impl.Full.XP.Completion.UniversalFunctional.VectorClassImpl
variable {X R : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [CommRing R]
    {κ : Type} [DecidableEq κ] [Fintype κ] [IsEmpty κ] {d : ℤ} (T : GA.Atlas X κ d)
    (hT : GA.UnitsAt T.lab R) (hr : T.charts.reg ∅ = Set.univ)
    (b : R ≃ₗ[R] GA.ObsLine T.lab Finset.univ R)

/-- Untwist the unique vertex on every compact support, using an arbitrary basis. -/
def supportEval (K : KSet X) :
    twistedChains T R ∅ ∅ K ⟶ HA.singularPair R K.1ᶜ :=
  evalChains T.lab Finset.univ _ (deformChainAct T R ∅ ∅ K) (b 1) ≫
    (zero_pair R T hr K).inv

theorem supportEval_iso (K : KSet X) : IsIso (supportEval T hr b K) := by
  haveI := fixed_eval_iso T.lab _ (deformChainAct T R ∅ ∅ K)
    (deformChainAct_one T R ∅ ∅ K) b
  change IsIso (fixedEval R T.lab Finset.univ _
    (deformChainAct T R ∅ ∅ K) (b 1) ≫ (zero_pair R T hr K).inv)
  infer_instance

theorem supportEval_res (K L : KSet X) (h : L.1 ⊆ K.1) :
    twistedRestrict T R ∅ ∅ K L h ≫ supportEval T hr b L =
      supportEval T hr b K ≫ HA.pairMap R K.1ᶜ L.1ᶜ (ContinuousMap.id X)
        (fun _ hx hy => hx (h hy)) := by
  unfold supportEval twistedRestrict
  rw [← Category.assoc,
    ImplicitAtlas.Impl.Full.VA.PartialOrientationStalk.DiagCont.fixedMap_evalChains,
    Category.assoc, Category.assoc]
  congr 1
  dsimp only [rawRestrict, zero_pair]
  rw [HA.pairMap_comp, HA.pairMap_comp]
  rfl

attribute [local instance] supportEval_iso

theorem inverseEval_res (K L : KSet X) (h : L.1 ⊆ K.1) :
    HA.pairMap R K.1ᶜ L.1ᶜ (ContinuousMap.id X) (fun _ hx hy => hx (h hy)) ≫
      inv (supportEval T hr b L) =
    inv (supportEval T hr b K) ≫ twistedRestrict T R ∅ ∅ K L h := by
  rw [IsIso.eq_inv_comp, ← Category.assoc, ← supportEval_res,
    Category.assoc, IsIso.hom_inv_id, Category.comp_id]

def supportPartial :
    HA.KArrow (HA.supportKComplex R (chainShift T) X) (partialRel T R ∅ ∅) where
  app K := (HA.regradeFunctor R (chainShift T)).map (inv (supportEval T hr b K))
  naturality K L h := by
    let F := HA.regradeFunctor R (chainShift T)
    exact (F.map_comp _ _).symm.trans ((congrArg F.map (inverseEval_res T hr b K L h)).trans
      (F.map_comp _ _))

def partialVertex :
    HA.KArrow (partialRel T R ∅ ∅) (virtualRel T R hT) where
  app K := HA.vertexIncl (relDiagram T R hT K) ∅
  naturality K L h := HA.vertexIncl_naturality (relDiagramRes T R hT K L h) ∅

/-- The cochain comparison on the entire compact support system, before
taking either Čech totalization or degree zero. -/
def supportVertex :
    HA.KArrow (HA.supportKComplex R (chainShift T) X) (virtualRel T R hT) :=
  HA.KArrow.comp (supportPartial T hr b) (partialVertex T hT)

theorem supportVertex_iso (K : KSet X) : IsIso ((supportVertex T hT hr b).app K) := by
  haveI := vertex_iso T hT K
  change IsIso ((HA.regradeFunctor R (chainShift T)).map (inv (supportEval T hr b K)) ≫
    HA.vertexIncl (relDiagram T R hT K) ∅)
  infer_instance


def supportAt (m : ℤ) (h : chainShift T = m) :
    HA.KArrow (HA.supportKComplex R m X) (virtualRel T R hT) :=
  h ▸ supportVertex T hT hr b

theorem supportAt_lift (m : ℤ) (h : chainShift T = m) (K : KSet X)
    (N : ℕ) (i : ℤ) (e : (chainIndex m).f N = i) (z : (HA.singularPair R K.1ᶜ).X N) :
    ((supportAt T hT hr b m h).app K).f i
      (((HA.singularPair R K.1ᶜ).extendXIso (chainIndex m) e).inv z) =
      (HA.vertexIncl (relDiagram T R hT K) ∅).f i
        (((twistedChains T R ∅ ∅ K).extendXIso (chainIndex (chainShift T))
          (show (chainIndex (chainShift T)).f N = i by rw [h,e])).inv
          ((inv (supportEval T hr b K)).f N z)) := by
  subst m
  let g := inv (supportEval T hr b K)
  have eq : ((HA.singularPair R K.1ᶜ).extendXIso (chainIndex (chainShift T)) e).inv ≫
      (HomologicalComplex.extendMap g (chainIndex (chainShift T))).f i =
      g.f N ≫ ((twistedChains T R ∅ ∅ K).extendXIso (chainIndex (chainShift T)) e).inv := by
    rw [HomologicalComplex.extendMap_f g (chainIndex (chainShift T)) e,
      Iso.inv_hom_id_assoc]
  exact congrArg ((HA.vertexIncl (relDiagram T R hT K) ∅).f i).hom
    (ConcreteCategory.congr_hom eq z)

theorem empty_shift : chainShift T = d := by
  simp [chainShift, GA.dimE, show (Finset.univ : Finset κ) = ∅ from Subsingleton.elim _ _]

end SupportVertex


section RegradingCycle
open ImplicitAtlas.Full.VA
open ImplicitAtlas.Full.XP.CechAlpha (iCycles_liftSub liftSub hcl)
open ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.VirtualClass
variable {R : Type} [CommRing R]
    (C : ChainComplex (ModuleCat.{0} R) ℕ) (m : ℕ) (d : ℤ)

theorem degreeCast {j k l : ℤ} (e : (chainIndex l).f m = j)
    (e' : (chainIndex l).f m = k) (h : j = k) :
    ((C.extend (chainIndex l)).XIsoOfEq h).inv ≫ (C.extendXIso (chainIndex l) e).hom =
      (C.extendXIso (chainIndex l) e').hom := by
  cases h
  exact Category.id_comp (C.extendXIso (chainIndex l) e).hom

theorem offset_strip (n : ℕ) (hn : n = m)
    (e : (chainIndex (d+m)).f n = d+0) (e' : (chainIndex (m : ℤ)).f n = 0) :
    (C.extendXIso (chainIndex (d+m)) e).hom ≫ HomologicalComplex.Hom.f (𝟙 C) n ≫
      (C.extendXIso (chainIndex (m : ℤ)) e').inv =
    (C.extendXIso (chainIndex (d+m)) (show (chainIndex (d+m)).f m = d+0 by
        subst n; exact e)).hom ≫
      (C.extendXIso (chainIndex (m : ℤ)) (show (chainIndex (m : ℤ)).f m = 0 from sub_self _)).inv := by
  subst n
  rw [HomologicalComplex.id_f, Category.id_comp]

theorem offset_zero :
    (((HA.regradeFunctor R (d+m)).obj C).XIsoOfEq (add_zero d)).inv ≫
      (Offset.map d (m : ℤ) (𝟙 C)).f 0 ≫
      (C.extendXIso (chainIndex (m : ℤ)) (show (chainIndex (m : ℤ)).f m = 0 from sub_self _)).hom =
      (C.extendXIso (chainIndex (d+m))
        (show (chainIndex (d+m)).f m = d from add_sub_cancel_right d (m : ℤ))).hom := by
  have h : (0 : ℤ) ≤ m := Int.natCast_nonneg _
  change _ ≫ Offset.component d (m : ℤ) (𝟙 C) 0 ≫ _ = _
  unfold Offset.component
  rw [dif_pos h, offset_strip C m d ((m : ℤ) - 0).toNat (by simp), Category.assoc, Iso.inv_hom_id,
    Category.comp_id]
  exact degreeCast C m _ _ (add_zero d)

theorem cast_d (K : CochainComplex (ModuleCat.{0} R) ℤ) {i j k : ℤ} (h : i = j) :
    (K.XIsoOfEq h).inv ≫ K.d i k = K.d j k := by
  subst j
  simp

theorem regrade_class (a : ((HA.regradeFunctor R (d+m)).obj C).cycles d)
    (b : C.cycles m)
    (h : (C.extendXIso (chainIndex (d+m))
        (show (chainIndex (d+m)).f m = d from add_sub_cancel_right d (m : ℤ))).hom
      (((HA.regradeFunctor R (d+m)).obj C).iCycles d a) = C.iCycles m b) :
    unshift (d := d) m C (((HA.regradeFunctor R (d+m)).obj C).homologyπ d a) =
      C.homologyπ m b := by
  let K := (HA.regradeFunctor R (d+m)).obj C
  let E := Offset.translate d K
  let f := Offset.map d (m : ℤ) (𝟙 C)
  let x := (K.XIsoOfEq (add_zero d)).inv (K.iCycles d a)
  have h0 : E.d 0 1 x = 0 := by
    change K.d (d+0) (d+1) x = 0
    unfold x
    rw [← ModuleCat.comp_apply]

    rw [cast_d, ← ModuleCat.comp_apply, HomologicalComplex.iCycles_d]
    rfl
  let z := liftSub E 0 ⟨x,h0⟩
  have hz : E.iCycles 0 z = x := iCycles_liftSub E 0 ⟨x,h0⟩
  have ht : (translateHomologyIso K d).inv (K.homologyπ d a) = E.homologyπ 0 z := by
    have he := translateHomologyIso_cycle K d z a (by
      change _ = (K.XIsoOfEq (add_zero d)).hom (E.iCycles 0 z)
      rw [hz]
      unfold x
      rw [← ModuleCat.comp_apply, Iso.inv_hom_id]
      rfl)
    rw [← he, ← ModuleCat.comp_apply, Iso.hom_inv_id]
    rfl
  let e : (chainIndex (m : ℤ)).f m = 0 := sub_self _
  let t := (HomologicalComplex.cyclesMap f 0).hom z
  have hb : (C.extendCyclesIso (chainIndex m) e).hom t = b := by
    apply (ModuleCat.mono_iff_injective (C.iCycles m)).mp inferInstance
    rw [← ModuleCat.comp_apply, HomologicalComplex.extendCyclesIso_hom_iCycles, ModuleCat.comp_apply]
    have he : (C.extend (chainIndex m)).iCycles 0 t = f.f 0 x :=
      (ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i f 0) z).trans (congrArg (f.f 0).hom hz)
    rw [he]
    exact (ConcreteCategory.congr_hom (offset_zero C m d) (K.iCycles d a)).trans h
  have hm := ConcreteCategory.congr_hom (HomologicalComplex.homologyπ_naturality f 0) z
  have hh := ConcreteCategory.congr_hom (C.homologyπ_extendHomologyIso_hom (chainIndex m) e) t
  change (C.extendHomologyIso (chainIndex m) e).hom
    (HomologicalComplex.homologyMap f 0 ((translateHomologyIso K d).inv (K.homologyπ d a))) = _
  rw [ht]
  exact (congrArg (C.extendHomologyIso (chainIndex m) e).hom.hom hm).trans
    (hh.trans (congrArg (C.homologyπ m).hom hb))

end RegradingCycle


/- The horizontal shuffle follows HA/PointHomotopy/Basic, §Zero.
We need the representative itself, uniformly in the other factor and
under changes of obstruction coordinates. -/
section PointUnit
open HomologicalComplex
open ImplicitAtlas.Full.HA ImplicitAtlas.Full.HA.StandardShuffleRegression
open ImplicitAtlas.Full.VA
open ImplicitAtlas.Full.HA.Impl.LocalCross ImplicitAtlas.Full.HA.Impl.ShuffleLeibniz
variable (R : Type) [CommRing R] {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

private def flatPath (n : ℕ) : LatticePath n 0 where
  pos k := (k,0)
  start := rfl
  stop := rfl
  step _ := Or.inl ⟨rfl,rfl⟩

private theorem flat_eq (n : ℕ) (route : LatticePath n 0) : route = flatPath n := by
  have hs (i : Fin (n+1)) : (route.pos i).1.val = i.val := by
    induction i using Fin.induction with
    | zero => rw [route.start]
    | succ i ih =>
      obtain ⟨h,_⟩|⟨_,h⟩ := route.step i
      · rw [h,ih]
        rfl
      · have e (j : Fin (n+1)) : (route.pos j).2 = 0 := Fin.ext (by have := (route.pos j).2.isLt; omega)
        rw [e,e] at h
        simp at h
  have he : route.pos = (flatPath n).pos :=
    funext fun i => Prod.ext (Fin.ext (hs i)) (Fin.ext (by change (route.pos i).2.val = 0; have := (route.pos i).2.isLt; omega))
  cases route
  unfold flatPath at *
  congr

def atom (y : Y) : (singularPair R {y}ᶜ).X 0 :=
  ((singularPairProj R {y}ᶜ).f 0).hom' (Finsupp.single (ContinuousMap.const (stdSimplex 0) y) 1)

theorem atom_cycle (y : Y) :
    ∃ z : (singularPair R {y}ᶜ).cycles 0,
      (singularPair R {y}ᶜ).iCycles 0 z = atom R y := by
  apply ImplicitAtlas.Impl.Full.XP.Completion.UniversalFunctional.VectorClassImpl.exists_cycle
  rw [(singularPair R {y}ᶜ).shape _ _ (by simp [ComplexShape.down_Rel])]
  rfl

def pointUnit (y : Y) : pointH R y 0 :=
  (singularPair R {y}ᶜ).homologyπ 0 (Classical.choose (atom_cycle R y))

theorem atom_map (x : X) (y : Y) (f : C(X,Y)) (hf : Set.MapsTo f {x}ᶜ {y}ᶜ)
    (h : f x = y) : pointMap R x y 0 f hf (pointUnit R x) = pointUnit R y := by
  let u := pairMap R _ _ f hf
  let z := Classical.choose (atom_cycle R x)
  let w := Classical.choose (atom_cycle R y)
  have h1 : (u.f 0).hom' (atom R x) = atom R y := by
    have hv : f.comp (ContinuousMap.const (stdSimplex 0) x) =
        ContinuousMap.const (stdSimplex 0) y := ContinuousMap.ext fun _ => h
    unfold u atom
    rw [adjoin_pairMap_f,adjoin_relativeChainMap_single,hv]
  have h2 : cyclesMap u 0 z = w := by
    apply (ModuleCat.mono_iff_injective ((singularPair R {y}ᶜ).iCycles 0)).mp inferInstance
    have h3 : (singularPair R {x}ᶜ).iCycles 0 z = atom R x := Classical.choose_spec (atom_cycle R x)
    exact (ConcreteCategory.congr_hom (cyclesMap_i u 0) z).trans
      ((congrArg (u.f 0).hom h3).trans (h1.trans (Classical.choose_spec (atom_cycle R y)).symm))
  exact (ConcreteCategory.congr_hom (homologyπ_naturality u 0) z).trans
    (congrArg ((singularPair R {y}ᶜ).homologyπ 0).hom h2)

def insertPoint (y : Y) : C(X,X × Y) :=
  ⟨fun x => (x,y),continuous_id.prod_mk continuous_const⟩

theorem insertPoint_rel (A : Set X) (y : Y) :
    Set.MapsTo (insertPoint y) A (relativeShuffleSet A {y}ᶜ) :=
  fun _ h => Or.inl ⟨h,trivial⟩

theorem insertPoint_punctured (x : X) (y : Y) :
    Set.MapsTo (insertPoint y) {x}ᶜ {(x,y)}ᶜ :=
  fun _ h e => h (congrArg Prod.fst (show (_,y) = (x,y) from e))

theorem shuffle_atom (A : Set X) (n : ℕ) (y : Y) (a : (singularPair R A).X n) :
    relativeShuffle R A {y}ᶜ n 0 a (atom R y) =
      ((pairMap R _ _ _ (insertPoint_rel A y)).f n).hom' a := by
  letI : Unique (LatticePath n 0) := ⟨⟨flatPath n⟩,flat_eq n⟩
  obtain ⟨w,rfl⟩ := singularPairProj_surjective R A n a
  induction w using Finsupp.induction_linear with
  | h0 => simp
  | hadd a b ha hb => simp only [map_add,LinearMap.add_apply,ha,hb]
  | hsingle σ r =>
    change C(stdSimplex n, X) at σ
    have hi : (flatPath n).invCount = 0 := by simp [LatticePath.invCount,flatPath]
    have he : shuffleSimplex (flatPath n) σ (ContinuousMap.const (stdSimplex 0) y) =
        (insertPoint y).comp σ := by
      have h (u : stdSimplex n) (i : Fin (n+1)) :
          (∑ k : Fin (n+1), u.val k * (if k = i then 1 else 0)) = u.val i := by simp
      exact ContinuousMap.ext fun u => Prod.ext (congrArg σ (Subtype.ext (funext (h u)))) rfl
    unfold atom
    rw [relativeShuffle_apply_single,Fintype.sum_unique,adjoin_pairMap_f,
      adjoin_relativeChainMap_single]
    simp only [show (default : LatticePath n 0) = flatPath n from rfl,Nat.zero_mul,
      Nat.mul_zero,zero_add,hi,pow_zero,mul_one,he]
    rfl

theorem pointUnit_right (l : RelativeShuffleLeibniz R) (x : X) (y : Y) (n : ℕ)
    (a : pointH R x n) :
    pointCross R l x y n 0 (a ⊗ₜ[R] pointUnit R y) =
      pointMap R x (x,y) n (insertPoint y) (insertPoint_punctured x y) a := by
  obtain ⟨z,rfl⟩ := LocalProduct.class_surjective (singularPair R {x}ᶜ) n a
  let b := Classical.choose (atom_cycle R y)
  let P := pairMap R _ _ _ (insertPoint_rel {x}ᶜ y)
  let D := singularPair R (relativeShuffleSet {x}ᶜ {y}ᶜ)
  have he : LocalProduct.shuffleCycle R {x}ᶜ {y}ᶜ n 0 l z b = cyclesMap P n z := by
    apply (ModuleCat.mono_iff_injective (D.iCycles n)).mp inferInstance
    have h := LocalProduct.shuffleCycle_rep R {x}ᶜ {y}ᶜ n 0 l z b
    have hb : ((singularPair R {y}ᶜ).iCycles 0).hom b = atom R y := Classical.choose_spec (atom_cycle R y)
    rw [hb,shuffle_atom] at h
    exact h.trans (ConcreteCategory.congr_hom (cyclesMap_i P n) z).symm
  refine (pointCross_rep R l x y n 0 z b).trans ?_
  rw [he]
  have hπ : (D.homologyπ (n+0)).hom (cyclesMap P n z) =
      homologyMap P n ((singularPair R {x}ᶜ).homologyπ n z) :=
    (ConcreteCategory.congr_hom (homologyπ_naturality P n) z).symm
  rw [hπ]
  exact (homologyMap_cast R (rfl : ({x}ᶜ : Set X) = {x}ᶜ)
    (pointShuffleSet x y) (insertPoint y) (insertPoint_rel _ y)
    (insertPoint_punctured x y) n ((singularPair R {x}ᶜ).homologyπ n z)).symm

end PointUnit

section ObsAtom
open ImplicitAtlas.Full.VA
variable (R : Type) [CommRing R] {κ : Type} [DecidableEq κ] [IsEmpty κ] (L : GA.Labels.{0,0} κ)

omit [DecidableEq κ] in
theorem empty_dimE (I : Finset κ) : GA.dimE L I = 0 := by
  simp [GA.dimE, show I = ∅ from Subsingleton.elim _ _]

def atomAt {Y : Type} [TopologicalSpace Y] (y : Y) (m : ℕ) (hm : m = 0) :
    HA.pointH R y m :=
  (eqToHom (congrArg (HA.pointH R y) hm.symm)).hom (pointUnit R y)

def obsAtom (I : Finset κ) : GA.ObsLine L I R :=
  atomAt R (0 : GA.E L I) (GA.dimE L I) (empty_dimE L I)

end ObsAtom


section ObsCrossUnit
open ImplicitAtlas.Full.VA ImplicitAtlas.Full.GA.NormalProduct
variable (R : Type) [CommRing R] {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

theorem homeo_atom (e : X ≃ₜ Y) (x : X) (m : ℕ) (hm : m = 0) :
    HA.pointHomeomorph R e x m (atomAt R x m hm) = atomAt R (e x) m hm := by
  subst m
  exact atom_map R x (e x) ⟨e,e.continuous⟩ (fun _ h he => h (e.injective he)) rfl

theorem inverseCross_atom (l : HA.RelativeShuffleLeibniz R)
    (w : X × Y) (x : X) (v : Y) (hw : w = (x,v)) (r m n : ℕ) (hr : r = m+n)
    (hb : Function.Bijective (HA.pointCross R l x v m n))
    (hz : r = 0) (hm : m = 0) (hn : n = 0) :
    inverseCross R l w x v hw r m n hr hb (atomAt R w r hz) =
      atomAt R x m hm ⊗ₜ[R] atomAt R v n hn := by
  subst w
  subst r
  subst m
  subst n
  change (LinearEquiv.ofBijective _ hb).symm (pointUnit R (x,v)) =
    pointUnit R x ⊗ₜ[R] pointUnit R v
  apply (LinearEquiv.symm_apply_eq _).mpr
  exact ((pointUnit_right R l x v 0 (pointUnit R x)).trans
    (atom_map R x (x,v) (insertPoint v) (insertPoint_punctured x v) rfl)).symm

variable [T2Space X] [CompactSpace X] {κ : Type} [DecidableEq κ]
    [Fintype κ] [IsEmpty κ] {d : ℤ} (T : GA.Atlas X κ d)

theorem obsCross_atom (u : GA.NormalProductLaws T R) (I : Finset κ) :
    obsCross T R u I (obsAtom R T.lab I) (obsAtom R T.lab (Finset.univ \ I)) =
      obsAtom R T.lab Finset.univ := by
  unfold obsCross
  apply (LinearEquiv.symm_apply_eq _).mpr
  unfold GA.obsDecomposition obsAtom
  rw [LinearEquiv.trans_apply]
  have h := homeo_atom R (coordinates T.lab (Finset.subset_univ I)) 0 _ (empty_dimE T.lab Finset.univ)
  let s := Finset.subset_univ I
  let F := inverseCross R u.leibniz (coordinates T.lab s 0) _ _
    (coordinates_zero T.lab s) _ _ _ (sum_dim T.lab s) (u.obs I Finset.univ s)
  exact ((congrArg F h).trans (inverseCross_atom R u.leibniz _ _ _ (coordinates_zero T.lab s)
    _ _ _ (sum_dim T.lab s) (u.obs I Finset.univ s) (empty_dimE T.lab Finset.univ)
      (empty_dimE T.lab I) (empty_dimE T.lab (Finset.univ \ I)))).symm

theorem obs_scalar (u : GA.NormalProductLaws T R)
    (b : R ≃ₗ[R] GA.ObsLine T.lab Finset.univ R) (r : R)
    (hb : b 1 = r • obsAtom R T.lab Finset.univ) :
    b.symm (obsCross T R u ∅ (obsAtom R T.lab ∅) (obsAtom R T.lab (Finset.univ \ ∅))) * r = 1 := by
  rw [obsCross_atom, mul_comm, ← smul_eq_mul, ← map_smul, ← hb,b.symm_apply_apply]

end ObsCrossUnit

section ProjectUnit
open ImplicitAtlas.Full.VA
variable (R : Type) [CommRing R] {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

def dropPoint [Subsingleton Y] : C(X × Y,X) := ⟨Prod.fst,continuous_fst⟩

theorem dropPoint_rel [Subsingleton Y] (x : X) (y : Y) :
    Set.MapsTo dropPoint {(x,y)}ᶜ {x}ᶜ :=
  fun _ h e => h (Prod.ext e (Subsingleton.elim _ _))

theorem drop_pointUnit [Subsingleton Y] (l : HA.RelativeShuffleLeibniz R)
    (x : X) (y : Y) (k m : ℕ) (hm : m = 0) (a : HA.pointH R x k) :
    HA.pointMap R (x,y) x (k+m) dropPoint (dropPoint_rel x y)
      (HA.pointCross R l x y k m (a ⊗ₜ[R] atomAt R y m hm)) =
        HA.relCast R (congrArg (HA.pointH R x) (show k = k+m by rw [hm,Nat.add_zero])) a := by
  subst m
  change HA.pointMap R (x,y) x k dropPoint (dropPoint_rel x y)
      (HA.pointCross R l x y k 0 (a ⊗ₜ[R] pointUnit R y)) = a
  rw [pointUnit_right]
  let P := HA.pairMap R _ _ (insertPoint y) (insertPoint_punctured x y)
  let Q := HA.pairMap R _ _ dropPoint (dropPoint_rel x y)
  have h : P ≫ Q = 𝟙 _ := by
    unfold P Q
    rw [HA.pairMap_comp]
    exact HA.pairMap_id R {x}ᶜ (fun _ h => h)
  have e := HomologicalComplex.homologyMap_comp P Q k
  rw [h,HomologicalComplex.homologyMap_id] at e
  exact ConcreteCategory.congr_hom e.symm a

end ProjectUnit

section BasisCycle
open ImplicitAtlas.Full.VA
open ImplicitAtlas.Impl.Full.XP.Completion.UniversalFunctional.VectorClassImpl
open ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Functional
variable {X R : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [CommRing R]
    {κ : Type} [DecidableEq κ] [Fintype κ] [IsEmpty κ] {d : ℤ} (T : GA.Atlas X κ d)
    (b : R ≃ₗ[R] GA.ObsLine T.lab Finset.univ R)

theorem vector_chain_single (x : (vectorPair R T.lab Finset.univ).X 0) :
    ∃ c : R, x = c • ((HA.singularPairProj R {(0 : GA.E T.lab Finset.univ)}ᶜ).f 0).hom
      (Finsupp.single (ContinuousMap.const (HA.stdSimplex 0) (0 : GA.E T.lab Finset.univ))
        (1 : R) : HA.singularChain R _ 0) := by
  let E := GA.E T.lab Finset.univ
  let a := ((HA.singularPairProj R {(0 : E)}ᶜ).f 0)
  obtain ⟨y,hy⟩ := (ModuleCat.epi_iff_surjective a).mp inferInstance x
  change (C(HA.stdSimplex 0, E) →₀ R) at y
  let t := ContinuousMap.const (HA.stdSimplex 0) (0 : E)
  refine ⟨y t, ?_⟩
  rw [← map_smul]
  refine hy.symm.trans (congrArg a.hom ?_)
  change y = y t • Finsupp.single t 1
  apply Finsupp.ext
  intro u
  have e : u = t := ContinuousMap.ext (fun _ => Subsingleton.elim _ _)
  rw [e,Finsupp.smul_apply,Finsupp.single_eq_same,smul_eq_mul,mul_one]

theorem vector_point_coeff (x : X)
    (u : C(HA.stdSimplex 0, X)) (hu : ∀ a, u a = x)
    (v : (vectorPair R T.lab Finset.univ).homology 0) :
    ∃ (c : R) (z : (HA.singularPair R (fullSupport X).1ᶜ).cycles 0),
      v = c • pointUnit R (0 : GA.E T.lab Finset.univ) ∧
      (HA.singularPair R (fullSupport X).1ᶜ).iCycles 0 z =
        c • ((HA.singularPairProj R (fullSupport X).1ᶜ).f 0).hom
          (Finsupp.single u 1 : HA.singularChain R X 0) ∧
      (HA.singularPair R (fullSupport X).1ᶜ).homologyπ 0 z =
        (HomologicalComplex.homologyMap (from_origin R T x) 0).hom v := by
  let D := vectorPair R T.lab Finset.univ
  obtain ⟨w, rfl⟩ := exists_rep R D 0 v
  obtain ⟨c,hc⟩ := vector_chain_single T ((D.iCycles 0).hom w)
  let t := ContinuousMap.const (HA.stdSimplex 0) (0 : GA.E T.lab Finset.univ)
  let g := ContinuousMap.const (GA.E T.lab Finset.univ) x
  let h : Set.MapsTo g {(0 : GA.E T.lab Finset.univ)}ᶜ (fullSupport X).1ᶜ :=
    fun {a} ha => False.elim (ha (Subsingleton.elim _ _))
  refine ⟨c,(HomologicalComplex.cyclesMap (from_origin R T x) 0).hom w,?_,?_,by rw [map_class]⟩
  · have hw : w = c • Classical.choose (atom_cycle R (0 : GA.E T.lab Finset.univ)) := by
      apply (ModuleCat.mono_iff_injective (D.iCycles 0)).mp inferInstance
      rw [map_smul,Classical.choose_spec (atom_cycle R (0 : GA.E T.lab Finset.univ))]
      exact hc
    rw [hw,map_smul]
    rfl
  rw [map_cycle, hc, map_smul]
  apply congrArg (c • ·)
  have e : g.comp t = u := ContinuousMap.ext (fun a => (hu a).symm)
  have eq := ConcreteCategory.congr_hom
    (congrArg (fun m => m.f 0) (HA.pairMap_proj R _ _ g h))
    (Finsupp.single t 1 : HA.singularChain R _ 0)
  have eq' : (((HA.singularFunctor R).map (X := TopCat.of (GA.E T.lab Finset.univ))
      (Y := TopCat.of X) g).f 0).hom (Finsupp.single t 1 : HA.singularChain R _ 0) =
      (Finsupp.single u 1 : HA.singularChain R X 0) := by
    rw [← e]
    unfold HA.singularFunctor
    show Finsupp.lmapDomain R R _ (Finsupp.single t 1) = _
    rw [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
    rfl
  exact eq.trans (congrArg (((HA.singularPairProj R (fullSupport X).1ᶜ).f 0).hom) eq')

end BasisCycle


section SupportPoint
open ImplicitAtlas.Full.VA
open ImplicitAtlas.Full.XP.CechAlpha (hcl iCycles_liftSub liftSub)
variable {X R : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [CommRing R]
    {κ : Type} [DecidableEq κ] [Fintype κ] [IsEmpty κ] {d : ℤ} (T : GA.Atlas X κ d)
    (hT : GA.UnitsAt T.lab R) (hr : T.charts.reg ∅ = Set.univ)
    {G : HA.KComplex R X}
    (q : ((virtualRel T R hT).obj (fullSupport X)).homology d ≃ₗ[R] HA.compactCechH G d)
    (b : R ≃ₗ[R] GA.ObsLine T.lab Finset.univ R)

attribute [local instance] supportEval_iso

theorem ordinary_vertex (z : ((partialRel T R ∅ ∅).obj (fullSupport X)).homology d) :
    ordinary T hT hr q b
        (q ((HomologicalComplex.homologyMap (HA.vertexIncl (relDiagram T R hT (fullSupport X)) ∅) d).hom z)) =
      (HomologicalComplex.homologyMap (supportEval T hr b (fullSupport X))
          (GA.dimE T.lab Finset.univ)).hom
        (unshift (d := d) _ (twistedChains T R ∅ ∅ (fullSupport X)) z) := by
  haveI := vertex_iso T hT (fullSupport X)
  let f := HA.vertexIncl (relDiagram T R hT (fullSupport X)) ∅
  let V := (HomologicalComplex.homologyFunctor _ _ d).mapIso (asIso f)
  let E := (HomologicalComplex.homologyFunctor _ _ (GA.dimE T.lab Finset.univ)).mapIso
    (asIso (supportEval T hr b (fullSupport X)))
  let U := unshiftEquiv d (GA.dimE T.lab Finset.univ) (twistedChains T R ∅ ∅ (fullSupport X))
  change E.toLinearEquiv (U (V.toLinearEquiv.symm (q.symm (q (V.toLinearEquiv z))))) = E.toLinearEquiv (U z)
  rw [q.symm_apply_apply, LinearEquiv.symm_apply_apply]

theorem ordinary_chain
    (a : LinearMap.ker (((virtualRel T R hT).obj (fullSupport X)).d d (d+1)).hom)
    (z : (HA.singularPair R (fullSupport X).1ᶜ).cycles (GA.dimE T.lab Finset.univ))
    (ha : a.val = (HA.vertexIncl (relDiagram T R hT (fullSupport X)) ∅).f d
        (((twistedChains T R ∅ ∅ (fullSupport X)).extendXIso (chainIndex (chainShift T))
            (show (chainIndex (chainShift T)).f (GA.dimE T.lab Finset.univ) = d from
              add_sub_cancel_right d _)).inv
          ((inv (supportEval T hr b (fullSupport X))).f (GA.dimE T.lab Finset.univ)
            ((HA.singularPair R (fullSupport X).1ᶜ).iCycles (GA.dimE T.lab Finset.univ) z)))) :
    ordinary T hT hr q b (q (hcl _ d a)) =
      (HA.singularPair R (fullSupport X).1ᶜ).homologyπ (GA.dimE T.lab Finset.univ) z := by
  let D := twistedChains T R ∅ ∅ (fullSupport X)
  let K := (HA.regradeFunctor R (chainShift T)).obj D
  let N := GA.dimE T.lab Finset.univ
  let ev := supportEval T hr b (fullSupport X)
  let i := HA.vertexIncl (relDiagram T R hT (fullSupport X)) ∅
  let e : (chainIndex (chainShift T)).f N = d := add_sub_cancel_right d _
  let t := HomologicalComplex.cyclesMap (inv ev) N z
  let v := (D.extendCyclesIso (chainIndex (chainShift T)) e).inv t
  have hu : (D.extendXIso (chainIndex (chainShift T)) e).hom (K.iCycles d v) = D.iCycles N t := by
    have h := ConcreteCategory.congr_hom (D.extendCyclesIso_hom_iCycles (chainIndex (chainShift T)) e) v
    have hv : (D.extendCyclesIso (chainIndex (chainShift T)) e).hom v = t := by
      unfold v
      rw [← ModuleCat.comp_apply, Iso.inv_hom_id]
      rfl
    exact h.symm.trans (congrArg (D.iCycles N).hom hv)
  have hav : K.iCycles d v = (D.extendXIso (chainIndex (chainShift T)) e).inv
      ((inv ev).f N ((HA.singularPair R (fullSupport X).1ᶜ).iCycles N z)) := by
    have ht : D.iCycles N t = (inv ev).f N ((HA.singularPair R (fullSupport X).1ᶜ).iCycles N z) :=
      ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i (inv ev) N) z
    rw [← ht, ← hu, ← ModuleCat.comp_apply, Iso.hom_inv_id]
    rfl
  have hv : liftSub _ d a = HomologicalComplex.cyclesMap i d v := by
    apply ImplicitAtlas.Full.XP.CechAlpha.iCycles_inj
    rw [iCycles_liftSub,ha]
    exact ((ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i i d) v).trans
      (congrArg (i.f d).hom hav)).symm
  have hac : hcl _ d a = (HomologicalComplex.homologyMap i d).hom (K.homologyπ d v) :=
    (congrArg (((virtualRel T R hT).obj (fullSupport X)).homologyπ d).hom hv).trans
      (ConcreteCategory.congr_hom (HomologicalComplex.homologyπ_naturality i d) v).symm
  rw [hac,ordinary_vertex, regrade_class D N d v t hu]
  have ht := ConcreteCategory.congr_hom (HomologicalComplex.homologyπ_naturality (inv ev) N) z
  change (HomologicalComplex.homologyMap ev N).hom (D.homologyπ N t) = _
  have ht' : (HomologicalComplex.homologyMap (inv ev) N).hom
      ((HA.singularPair R (fullSupport X).1ᶜ).homologyπ N z) = D.homologyπ N t := ht
  rw [← ht', ← ModuleCat.comp_apply, ← HomologicalComplex.homologyMap_comp, IsIso.inv_hom_id,
    HomologicalComplex.homologyMap_id]
  rfl


theorem point_basis (x : X) (u : C(HA.stdSimplex 0,X)) (hu : ∀ a, u a = x)
    (m : ℕ) (hm : m = 0) (e : (chainIndex d).f m = d)
    (v : (vectorPair R T.lab Finset.univ).homology m) :
    let D := HA.singularPair R (fullSupport X).1ᶜ
    ∃ (c : R) (z : D.cycles m),
      v = c • atomAt R (0 : GA.E T.lab Finset.univ) m hm ∧
      c • (D.extendXIso (chainIndex d) (show (chainIndex d).f 0 = d by
        change d-((0:ℕ):ℤ) = d; simp)).inv
          (((HA.singularPairProj R (fullSupport X).1ᶜ).f 0).hom
            (Finsupp.single u 1 : HA.singularChain R X 0)) =
        (D.extendXIso (chainIndex d) e).inv (D.iCycles m z) ∧
      D.homologyπ m z = (HomologicalComplex.homologyMap (from_origin R T x) m).hom v := by
  subst m
  intro D
  obtain ⟨c,z,hc,hz,hv⟩ := vector_point_coeff T x u hu v
  refine ⟨c,z,hc,?_,hv⟩
  rw [hz,map_smul]

theorem dual_of_chain (x : X) (u : C(HA.stdSimplex 0,X)) (hu : ∀ a, u a = x)
    (a : LinearMap.ker (((virtualRel T R hT).obj (fullSupport X)).d d (d+1)).hom)
    (ha : a.val = ((supportAt T hT hr b d (empty_shift T)).app (fullSupport X)).f d
      (((HA.singularPair R (fullSupport X).1ᶜ).extendXIso (chainIndex d)
          (show (chainIndex d).f 0 = d by change d-((0:ℕ):ℤ) = d; simp)).inv
        (((HA.singularPairProj R (fullSupport X).1ᶜ).f 0).hom
          (Finsupp.single u 1 : HA.singularChain R X 0)))) :
    ∃ c : R, b 1 = c • obsAtom R T.lab Finset.univ ∧ dualPoint T hT hr q b x = q (hcl _ d (c • a)) := by
  let m := GA.dimE T.lab Finset.univ
  have hm : m = 0 := by
    simp [m,GA.dimE,show (Finset.univ : Finset κ) = ∅ from Subsingleton.elim _ _]
  have e : (chainIndex d).f m = d := by change d-(m:ℤ) = d; rw [hm]; simp
  obtain ⟨c,z,hc,hz,hv⟩ := point_basis T x u hu m hm e (b 1)
  refine ⟨c,hc,?_⟩
  apply (ordinary T hT hr q b).injective
  rw [dualPoint, LinearEquiv.apply_symm_apply]
  refine hv.symm.trans (ordinary_chain T hT hr q b (c • a) z ?_).symm
  change c • a.val = _
  rw [ha,← map_smul,hz]
  exact supportAt_lift T hT hr b d (empty_shift T) (fullSupport X) m d e _
end SupportPoint


section PointWitness
set_option maxHeartbeats 1200000
open ImplicitAtlas (KSet CompactCover)
open ImplicitAtlas.Full.HA.CompactCech
open ImplicitAtlas.Full.XP.CechAlpha (hcl)
variable {R X : Type} [CommRing R] [TopologicalSpace X] [CompactSpace X] [T2Space X]
    {p : ℕ} (f : C(VFC.Rn p, X)) (hf : Topology.IsOpenEmbedding f)
    {G J : HA.KComplex R X} (j : HA.KArrow (HA.degreeZero G) J)
    (i : ℤ) (u : HA.KArrow (HA.supportKComplex R (i+1) X) G)

omit [CompactSpace X] [T2Space X] in
theorem shift_boundary (C : CochainComplex (ModuleCat.{0} R) ℤ)
    (x : C.X i) (y : C.X (i+1)) (h : (C.d i (i+1)).hom x = y) :
    ∃ b : C.X (i+1-1), (C.d (i+1-1) (i+1)).hom b = y := by
  rw [add_sub_cancel_right]
  exact ⟨x,h⟩

def pointLift : LinearMap.ker ((G.obj (wholeK X)).d (i+1) (i+1+1)).hom :=
  ⟨_,map_cocycle (i+1) (u.app (wholeK X)) ⟨stairPoint i R f,stairPoint_cycle i R f⟩⟩

include hf in
theorem compare_staircase (he : i+1 = p) (hG : HA.comparison G)
    (q : (G.obj (wholeK X)).homology (i+1) ≃ₗ[R] HA.compactCechH J (i+1))
    (hq : VA.comparisonSquare G J j (i+1) q) :
    let C := stairCover f hf
    ∃ w : LinearMap.ker ((HA.CompactCech.compactTotal C (HA.degreeZero G)).d (i+1) (i+1+1)).hom,
      q (hcl _ (i+1) (pointLift f i u)) =
        (HA.CompactCech.refinementRelations J (i+1)).mkQ (HA.CompactCech.coverIn J (i+1) C
          ((HomologicalComplex.homologyMap (HA.CompactCech.cechCoeffMap C j) (i+1)).hom (hcl _ (i+1) w))) ∧
      ∀ T : {S : Finset (Fin ((p+1)+(p+1))) // S.card = p+1},
        (((HA.zeroArrow G).app (C.overlap T.val)).f (i+1-p)).hom (w.val p T) =
          (((HA.truncArrow G).app (C.overlap T.val)).f (i+1-p)).hom
            (((u.app (C.overlap T.val)).f (i+1-p)).hom (stairFinal i R f hf p T)) := by
  intro C
  obtain ⟨w,c,hc,hw⟩ := transfer_staircase i f hf u he
    (ImplicitAtlas.Full.EQ.cechAugmentation_natural u C)
  obtain ⟨c',hc'⟩ := shift_boundary i (HA.CompactCech.compactTotal C (HA.CompactCech.truncKComplex G)) c _ hc
  refine ⟨w,staircase_compare (i+1) j q hq hG C (pointLift f i u) w c' hc',?_⟩
  intro T
  exact congrFun (congrFun hw p) T

include hf in
theorem stairFinal_component (R : Type) [CommRing R]
    (T : {S : Finset (Fin ((p+1)+(p+1))) // S.card = p+1}) :
    stairFinal i R f hf p T =
      if T.val = stairFaces p p then
        ((stairSign p).val : R) • colRes (stairCover f hf) (HA.supportKComplex R (i+1) X)
          T.val (i+1-p) (stairGlobal i R f p)
      else 0 := by
  let C := stairCover f hf
  let F := HA.supportKComplex R (i+1) X
  change (((stairSign p).val : R) • selectCol C F p (i+1)
    (stepColumns C F (i+1) (stairFaces p) (stairGlobal i R f)) :
      HA.CompactCech.CechGraded C F (i+1)) p T = _
  simp only [Pi.smul_apply,selectCol, if_true, stepColumns,sparse]
  split_ifs
  · rfl
  · rw [smul_zero]

omit [CompactSpace X] [T2Space X] in
theorem row_value (K : KSet X) (k : ℤ) (hk : k = 0)
    (x : ((HA.degreeZero G).obj K).X k) (y : (G.obj K).X k)
    (z : (G.obj K).cycles 0)
    (hy : ((G.obj K).XIsoOfEq hk).hom y = (G.obj K).iCycles 0 z)
    (hx : (((HA.zeroArrow G).app K).f k).hom x =
      (((HA.truncArrow G).app K).f k).hom y) :
    (HomologicalComplex.singleObjXIsoOfEq (ComplexShape.up ℤ) 0
      ((G.obj K).homology 0) k hk).hom x = (G.obj K).homologyπ 0 z := by
  subst k
  change y = (G.obj K).iCycles 0 z at hy
  subst y
  let e := HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 ((G.obj K).homology 0)
  have h : x = e.inv ((G.obj K).homologyπ 0 z) := by
    apply row_injective G K 0
    exact hx.trans (ConcreteCategory.congr_hom (HA.CompactCech.degreeZeroInclusion_cycles G K) z).symm
  change e.hom x = _
  rw [h, ← ModuleCat.comp_apply, e.inv_hom_id]
  rfl


include hf in
theorem compare_scaled (he : i+1 = p) (hG : HA.comparison G)
    (q : (G.obj (wholeK X)).homology (i+1) ≃ₗ[R] HA.compactCechH J (i+1))
    (hq : VA.comparisonSquare G J j (i+1) q) (r : R) :
    let C := stairCover f hf
    ∃ w : LinearMap.ker ((HA.CompactCech.compactTotal C (HA.degreeZero G)).d (i+1) (i+1+1)).hom,
      q (hcl _ (i+1) (r • pointLift f i u)) =
        (HA.CompactCech.refinementRelations J (i+1)).mkQ (HA.CompactCech.coverIn J (i+1) C
          ((HomologicalComplex.homologyMap (HA.CompactCech.cechCoeffMap C j) (i+1)).hom (hcl _ (i+1) w))) ∧
      ∀ T : {S : Finset (Fin ((p+1)+(p+1))) // S.card = p+1},
        (((HA.zeroArrow G).app (C.overlap T.val)).f (i+1-p)).hom (w.val p T) =
          (((HA.truncArrow G).app (C.overlap T.val)).f (i+1-p)).hom
            (((u.app (C.overlap T.val)).f (i+1-p)).hom (r • stairFinal i R f hf p T)) := by
  intro C
  obtain ⟨w,hw,heq⟩ := compare_staircase f hf j i u he hG q hq
  refine ⟨r • w,?_,?_⟩
  · simp only [map_smul,hw,C]
  intro T
  change (((HA.zeroArrow G).app (C.overlap T.val)).f (i+1-p)).hom (r • w.val p T) = _
  rw [map_smul,map_smul,map_smul,heq]

include hf in
theorem staircase_offtop
    (T : {S : Finset (Fin ((p+1)+(p+1))) // S.card = p+1})
    (ht : T.val ≠ stairFaces p p) (r : R)
    (x : ((HA.degreeZero G).obj ((stairCover f hf).overlap T.val)).X (i+1-p))
    (hx : (((HA.zeroArrow G).app ((stairCover f hf).overlap T.val)).f (i+1-p)).hom x =
          (((HA.truncArrow G).app ((stairCover f hf).overlap T.val)).f (i+1-p)).hom
            (((u.app ((stairCover f hf).overlap T.val)).f (i+1-p)).hom
              (r • stairFinal i R f hf p T))) :
    x = 0 := by
  apply row_injective G _ (i+1-p)
  rw [hx, stairFinal_component, if_neg ht,smul_zero,map_zero,map_zero,map_zero]

end PointWitness


section DualStaircase
open ImplicitAtlas.Full.VA
open ImplicitAtlas.Full.HA.SmallChains ImplicitAtlas.Full.HA.PointHomology
open ImplicitAtlas.Full.XP.CechAlpha (hcl)
open ImplicitAtlas.Full.SA
variable {X R : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [CommRing R]
    {κ : Type} [DecidableEq κ] [Fintype κ] [IsEmpty κ] {i : ℤ} (T : GA.Atlas X κ (i+1))
    (hT : GA.UnitsAt T.lab R) (hr : T.charts.reg ∅ = Set.univ)
    {G : HA.KComplex R X}
    (q : ((virtualRel T R hT).obj (fullSupport X)).homology (i+1) ≃ₗ[R] HA.compactCechH G (i+1))
    (b : R ≃ₗ[R] GA.ObsLine T.lab Finset.univ R)
    {p : ℕ} (f : C(VFC.Rn p,X)) (hf : Topology.IsOpenEmbedding f)

theorem at_first_vertex (p : ℕ) (a : Pt 0) :
    affE (stepVertices (Nat.zero_le p)) a = standardVertices p 0 := by
  have he : ∑ j : Fin 1, a.val j = (1 : NNReal) := a.property
  have h : a.val (0 : Fin 1) = 1 := by simpa using he
  rw [affE_apply]
  simp [h,stepVertices]

theorem dual_stair :
    ∃ c : R, b 1 = c • obsAtom R T.lab Finset.univ ∧ dualPoint T hT hr q b (f (standardVertices p 0)) =
      q (hcl _ (i+1) (c • pointLift f i (supportAt T hT hr b (i+1) (empty_shift T)))) := by
  let u := f.comp (affE (stepVertices (Nat.zero_le p)))
  have hu : ∀ a, u a = f (standardVertices p 0) := fun a => congrArg f (at_first_vertex p a)
  apply dual_of_chain T hT hr q b _ u hu
  let e : (chainIndex (i+1)).f 0 = i+1 := by change i+1-((0:ℕ):ℤ) = i+1; simp
  have hs : stairPoint i R f =
      (degLift i R (wholeK X) 0 e).hom (pairSimplex R (wholeK X).1 u) := by
    unfold stairPoint stairGlobal
    rw [dif_pos (Nat.zero_le p)]
    exact degLift_relocate i e _
  change ((supportAt T hT hr b (i+1) (empty_shift T)).app (wholeK X)).f (i+1) (stairPoint i R f) = _
  rw [hs]
  rfl

include hf in
theorem dual_staircase (he : i+1 = p)
    (j : HA.KArrow (HA.degreeZero (virtualRel T R hT)) G)
    (hq : VA.comparisonSquare (virtualRel T R hT) G j (i+1) q) :
    let C := stairCover f hf
    let H := virtualRel T R hT
    let u := supportAt T hT hr b (i+1) (empty_shift T)
    ∃ (r : R) (w : LinearMap.ker ((HA.CompactCech.compactTotal C (HA.degreeZero H)).d (i+1) (i+1+1)).hom),
      b 1 = r • obsAtom R T.lab Finset.univ ∧
      dualPoint T hT hr q b (f (standardVertices p 0)) =
        (HA.CompactCech.refinementRelations G (i+1)).mkQ (HA.CompactCech.coverIn G (i+1) C
          ((HomologicalComplex.homologyMap (HA.CompactCech.cechCoeffMap C j) (i+1)).hom (hcl _ (i+1) w))) ∧
      ∀ S : {S : Finset (Fin ((p+1)+(p+1))) // S.card = p+1},
        (((HA.zeroArrow H).app (C.overlap S.val)).f (i+1-p)).hom (w.val p S) =
          (((HA.truncArrow H).app (C.overlap S.val)).f (i+1-p)).hom
            (((u.app (C.overlap S.val)).f (i+1-p)).hom (r • stairFinal i R f hf p S)) ∧
        (S.val ≠ stairFaces p p → w.val p S = 0) := by
  intro C H u
  obtain ⟨r,hb,hr'⟩ := dual_stair T hT hr q b f
  obtain ⟨w,hw,hcomp⟩ := compare_scaled f hf j i u he (empty_index_comparison T hT) q hq r
  exact ⟨r,w,hb,hr'.trans hw,fun S => ⟨hcomp S,fun hS =>
    staircase_offtop f hf i u S hS r _ (hcomp S)⟩⟩

end DualStaircase

section ReadVertex
open ImplicitAtlas.Full.VA
variable {R : Type} [CommRing R]

theorem extend_cycle_rep (D : ChainComplex (ModuleCat.{0} R) ℕ) (m : ℤ)
    (p : ℕ) (e : (chainIndex m).f p = 0) (z : D.cycles p) :
    ∃ t : (D.extend (chainIndex m)).cycles 0,
      (D.extend (chainIndex m)).iCycles 0 t = (D.extendXIso (chainIndex m) e).inv (D.iCycles p z) ∧
      (D.extend (chainIndex m)).homologyπ 0 t =
        (D.extendHomologyIso (chainIndex m) e).inv (D.homologyπ p z) := by
  let E := D.extendCyclesIso (chainIndex m) e
  let t := E.inv z
  have ht : E.hom t = z := by
    unfold t
    rw [← ModuleCat.comp_apply, Iso.inv_hom_id]
    rfl
  refine ⟨t,?_,?_⟩
  · have h : (D.extendXIso (chainIndex m) e).hom ((D.extend (chainIndex m)).iCycles 0 t) =
        D.iCycles p z := (ConcreteCategory.congr_hom
          (D.extendCyclesIso_hom_iCycles (chainIndex m) e) t).symm.trans
            (congrArg (D.iCycles p).hom ht)
    rw [← h]
    exact (ConcreteCategory.congr_hom (D.extendXIso (chainIndex m) e).hom_inv_id ((D.extend (chainIndex m)).iCycles 0 t)).symm
  · have h : (D.extendHomologyIso (chainIndex m) e).hom
        ((D.extend (chainIndex m)).homologyπ 0 t) = D.homologyπ p z :=
      (ConcreteCategory.congr_hom (D.homologyπ_extendHomologyIso_hom (chainIndex m) e) t).trans
        (congrArg (D.homologyπ p).hom ht)
    rw [← h]
    exact (ConcreteCategory.congr_hom (D.extendHomologyIso (chainIndex m) e).hom_inv_id ((D.extend (chainIndex m)).homologyπ 0 t)).symm

variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    {κ : Type} [DecidableEq κ] [Fintype κ] [IsEmpty κ] {d : ℤ} (T : GA.Atlas X κ d)
    (hT : GA.UnitsAt T.lab R) (hr : T.charts.reg ∅ = Set.univ)
    (b : R ≃ₗ[R] GA.ObsLine T.lab Finset.univ R)

attribute [local instance] supportEval_iso

theorem vertex_row (K : KSet X) (p : ℕ) (k : ℤ) (hk : k = 0)
    (e : (chainIndex d).f p = k)
    (z : (HA.singularPair R K.1ᶜ).cycles p)
    (x : ((HA.degreeZero (virtualRel T R hT)).obj K).X k)
    (hx : (((HA.zeroArrow (virtualRel T R hT)).app K).f k).hom x =
      (((HA.truncArrow (virtualRel T R hT)).app K).f k).hom
        (((supportAt T hT hr b d (empty_shift T)).app K).f k
          (((HA.singularPair R K.1ᶜ).extendXIso (chainIndex d) e).inv
            ((HA.singularPair R K.1ᶜ).iCycles p z)))) :
    (HomologicalComplex.singleObjXIsoOfEq (ComplexShape.up ℤ) 0
      (((virtualRel T R hT).obj K).homology 0) k hk).hom x =
      relVertexClass T R hT ∅ K p (by rw [empty_shift,e,hk])
        (HomologicalComplex.homologyMap (inv (supportEval T hr b K)) p
          ((HA.singularPair R K.1ᶜ).homologyπ p z)) := by
  cases hk
  let D := twistedChains T R ∅ ∅ K
  let g := inv (supportEval T hr b K)
  let v := HA.vertexIncl (relDiagram T R hT K) ∅
  let a := HomologicalComplex.cyclesMap g p z
  let he : (chainIndex (chainShift T)).f p = 0 := by rw [empty_shift,e]
  obtain ⟨t,ht,hπ⟩ := extend_cycle_rep D (chainShift T) p he a
  let c := HomologicalComplex.cyclesMap v 0 t
  have h : ((supportAt T hT hr b d (empty_shift T)).app K).f 0
      (((HA.singularPair R K.1ᶜ).extendXIso (chainIndex d) e).inv
        ((HA.singularPair R K.1ᶜ).iCycles p z)) = ((virtualRel T R hT).obj K).iCycles 0 c := by
    rw [supportAt_lift]
    have ha : D.iCycles p a = g.f p ((HA.singularPair R K.1ᶜ).iCycles p z) :=
      ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i g p) z
    rw [ha] at ht
    exact ((ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i v 0) t).trans
      (congrArg (v.f 0).hom ht)).symm
  refine (row_value K 0 rfl x _ c h hx).trans ?_
  have hπ' : (D.extend (chainIndex (chainShift T))).homologyπ 0 t =
      (D.extendHomologyIso (chainIndex (chainShift T)) he).inv
        (HomologicalComplex.homologyMap g p ((HA.singularPair R K.1ᶜ).homologyπ p z)) :=
    hπ.trans (congrArg (D.extendHomologyIso (chainIndex (chainShift T)) he).inv.hom
      (ConcreteCategory.congr_hom (HomologicalComplex.homologyπ_naturality g p) z).symm)
  exact (ConcreteCategory.congr_hom (HomologicalComplex.homologyπ_naturality v 0) t).symm.trans
    (congrArg (HomologicalComplex.homologyMap v 0).hom hπ')

end ReadVertex

section UntwistSlice
open ImplicitAtlas.Full.VA
variable {X R : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [CommRing R]
    {κ : Type} [DecidableEq κ] [Fintype κ] [IsEmpty κ] {d : ℤ} (T : GA.Atlas X κ d)
    (hT : GA.UnitsAt T.lab R) (hr : T.charts.reg ∅ = Set.univ)
    (b : R ≃ₗ[R] GA.ObsLine T.lab Finset.univ R)

attribute [local instance] supportEval_iso slice_raw_iso slice_iso

def liftSingular (K : KSet X) :
    HA.singularPair R K.1ᶜ ⟶ sliceChains T R ∅ K :=
  inv (supportEval T hr b K) ≫ inv (sliceChainMap T R ∅ K)

variable (R) in
def asSlice (K : KSet X) :
    HA.singularPair R K.1ᶜ ⟶ HA.singularPair R (sliceSupport T ∅ K)ᶜ :=
  (zero_pair R T hr K).hom ≫ inv (sliceRawMap T R ∅ K)

theorem liftSingular_eval (K : KSet X) :
    liftSingular T hr b K ≫ evalChains T.lab Finset.univ _ (sliceChainAct T R ∅ K) (b 1) =
      asSlice R T hr K := by
  let E := supportEval T hr b K
  let i := sliceChainMap T R ∅ K
  let g := sliceRawMap T R ∅ K
  let e := evalChains T.lab Finset.univ _ (sliceChainAct T R ∅ K) (b 1)
  let f := evalChains T.lab Finset.univ _ (deformChainAct T R ∅ ∅ K) (b 1)
  have he : i ≫ f = e ≫ g :=
    ImplicitAtlas.Impl.Full.VA.PartialOrientationStalk.DiagCont.fixedMap_evalChains
      T.lab Finset.univ _ _ _ _ g (sliceRawMap_equivariant T R ∅ K) (b 1)
  have hf : E ≫ (zero_pair R T hr K).hom = f := by
    unfold E supportEval
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  change (inv E ≫ inv i) ≫ e = (zero_pair R T hr K).hom ≫ inv g
  rw [IsIso.eq_comp_inv, Category.assoc, Category.assoc, ← he, IsIso.inv_hom_id_assoc,
    ← hf, IsIso.inv_hom_id_assoc]

theorem liftSingular_vertex (hd : 0 ≤ d) (K : KSet X)
    (a : (HA.singularPair R K.1ᶜ).homology (sliceN T)) :
    (sliceToZero T hT K hd).inv
      (relVertexClass T R hT ∅ K (sliceN T) (sliceN_index T hd)
        (HomologicalComplex.homologyMap (inv (supportEval T hr b K)) (sliceN T) a)) =
      HomologicalComplex.homologyMap (liftSingular T hr b K) (sliceN T) a := by
  let z := HomologicalComplex.homologyMap (liftSingular T hr b K) (sliceN T) a
  have he : liftSingular T hr b K ≫ sliceChainMap T R ∅ K = inv (supportEval T hr b K) := by
    rw [liftSingular, Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  have hz : HomologicalComplex.homologyMap (sliceChainMap T R ∅ K) (sliceN T) z =
      HomologicalComplex.homologyMap (inv (supportEval T hr b K)) (sliceN T) a := by
    unfold z
    rw [← ModuleCat.comp_apply, ← HomologicalComplex.homologyMap_comp, he]
  rw [← hz]
  change (sliceToZero T hT K hd).inv ((sliceToZero T hT K hd).hom z) = z
  rw [← ModuleCat.comp_apply, Iso.hom_inv_id]
  rfl

theorem liftSingular_eval_all (K : KSet X) (obsInput : GA.ObsLine T.lab Finset.univ R)
    (N : ℕ) (a : (HA.singularPair R K.1ᶜ).homology N) :
    HomologicalComplex.homologyMap (evalChains T.lab Finset.univ _ (sliceChainAct T R ∅ K) obsInput) N
        (HomologicalComplex.homologyMap (liftSingular T hr b K) N a) =
      b.symm obsInput • HomologicalComplex.homologyMap (asSlice R T hr K) N a := by
  let z := HomologicalComplex.homologyMap (liftSingular T hr b K) N a
  have h := ImplicitAtlas.Impl.Full.VA.PartialOrientationStalk.Coh.evalChains_smul
    R T.lab Finset.univ _ (sliceChainAct T R ∅ K) (b 1) (b.symm obsInput) N z
  have he : b.symm obsInput • b 1 = obsInput := by rw [← map_smul, smul_eq_mul,mul_one,b.apply_symm_apply]
  rw [he] at h
  refine h.trans (congrArg (b.symm obsInput • ·) ?_)
  have heq := congrArg (fun g => HomologicalComplex.homologyMap g N) (liftSingular_eval T hr b K)
  dsimp only at heq
  rw [HomologicalComplex.homologyMap_comp] at heq
  exact ConcreteCategory.congr_hom heq a

theorem singular_frame (O : GA.OrientationSystem X R) (u : GA.NormalProductLaws T R)
    (e : GA.OrientationIdentification T R O)
    (j : HA.KArrow (HA.degreeZero (virtualRel T R hT)) (orientationComplex O T.boundary))
    (hj : IsRelativeOrientationIdentification T R hT O u e j)
    (hd : 0 ≤ d) (K : KSet X) (x : X) (hx : x ∈ K.1) (y : T.Regular ∅)
    (p : GA.Foot T.transitions ∅ ∅ y.val (T.base x)) (hy : y.val ∉ T.charts.bd ∅)
    (a : (HA.singularPair R K.1ᶜ).homology (sliceN T))
    (w : GA.ObsLine T.lab ∅ R) (v : GA.ObsLine T.lab (Finset.univ \ ∅) R) :
    let z := relVertexClass T R hT ∅ K (sliceN T) (sliceN_index T hd)
      (HomologicalComplex.homologyMap (inv (supportEval T hr b K)) (sliceN T) a)
    b.symm (obsCross T R u ∅ w v) • HomologicalComplex.homologyMap
        (asSlice R T hr K ≫ toPoint (sliceSupport T ∅ K) (y, 0)
          (slice_point_mem T ∅ K x hx y p)) (sliceN T) a =
      HA.pointCross R u.leibniz y (0 : GA.E T.lab (Finset.univ \ ∅))
        (GA.regDim T ∅) (GA.dimE T.lab (Finset.univ \ ∅))
        ((eqToHom (GA.chartLine_of_not_bd T ∅ y hy R)).hom
          (e ∅ x y p (valueAt O T.boundary K x hx (zerothMap j K z)) w) ⊗ₜ[R] v) := by
  intro z
  refine Eq.trans ?_ (slice_value T hT O u e j hj hd K x hx y p hy z w v)
  unfold z
  rw [liftSingular_vertex, HomologicalComplex.homologyMap_comp, HomologicalComplex.homologyMap_comp,
    ModuleCat.comp_apply,ModuleCat.comp_apply,liftSingular_eval_all,map_smul]


def zeroSlice : C(X, SliceSpace T ∅) :=
  (sliceBack T).comp (toContinuousMap (zero_deformation T hr))

theorem zeroSlice_mem (K : KSet X) (x : X) :
    zeroSlice T hr x ∈ sliceSupport T ∅ K ↔ x ∈ K.1 := by
  change sliceMap T ∅ (sliceBack T (zero_deformation T hr x)) ∈ VA.supp T ∅ ∅ K ↔ _
  rw [slice_back,zero_deformation_supp]

variable (R) in
theorem asSlice_pair (K : KSet X) :
    asSlice R T hr K = HA.pairMap R K.1ᶜ (sliceSupport T ∅ K)ᶜ (zeroSlice T hr)
      (fun x hx he => hx ((zeroSlice_mem T hr K x).mp he)) := by
  unfold asSlice
  rw [IsIso.comp_inv_eq]
  dsimp only [zero_pair,sliceRawMap]
  rw [HA.pairMap_comp]
  exact RelativePartial.pairCongr (fun x => (slice_back T (zero_deformation T hr x)).symm)

theorem zeroSlice_point (K : KSet X) (x : X) (hx : x ∈ K.1)
    (y : T.Regular ∅) (p : GA.Foot T.transitions ∅ ∅ y.val (T.base x)) :
    Set.MapsTo (zeroSlice T hr) K.1ᶜ {(y,(0 : GA.E T.lab (Finset.univ \ ∅)))}ᶜ := by
  intro a ha he
  have e : zeroSlice T hr a = (y,0) := he
  exact ha ((zeroSlice_mem T hr K a).mp
    (by rw [e]; exact slice_point_mem T ∅ K x hx y p))

variable (R) in
theorem asSlice_point (K : KSet X) (x : X) (hx : x ∈ K.1)
    (y : T.Regular ∅) (p : GA.Foot T.transitions ∅ ∅ y.val (T.base x)) :
    asSlice R T hr K ≫ toPoint (sliceSupport T ∅ K) (y,0) (slice_point_mem T ∅ K x hx y p) =
      HA.pairMap R _ _ (zeroSlice T hr) (zeroSlice_point T hr K x hx y p) := by
  rw [asSlice_pair, toPoint, HA.pairMap_comp]
  rfl

end UntwistSlice

section ProjectFrame
open ImplicitAtlas.Full.VA
variable {X R : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [CommRing R]
    {κ : Type} [DecidableEq κ] [Fintype κ] [IsEmpty κ] {d : ℤ} (T : GA.Atlas X κ d)
    (hT : GA.UnitsAt T.lab R) (hr : T.charts.reg ∅ = Set.univ)
    (b : R ≃ₗ[R] GA.ObsLine T.lab Finset.univ R)

attribute [local instance] supportEval_iso

def regularBase : C(X,T.Regular ∅) := dropPoint.comp (zeroSlice T hr)

theorem regularBase_point (K : KSet X) (x : X) (hx : x ∈ K.1)
    (y : T.Regular ∅) (p : GA.Foot T.transitions ∅ ∅ y.val (T.base x)) :
    Set.MapsTo (regularBase T hr) K.1ᶜ {y}ᶜ :=
  (dropPoint_rel y (0 : GA.E T.lab (Finset.univ \ ∅))).comp (zeroSlice_point T hr K x hx y p)

theorem frame_proj (O : GA.OrientationSystem X R) (u : GA.NormalProductLaws T R)
    (e : GA.OrientationIdentification T R O)
    (j : HA.KArrow (HA.degreeZero (virtualRel T R hT)) (orientationComplex O T.boundary))
    (hj : IsRelativeOrientationIdentification T R hT O u e j)
    (hd : 0 ≤ d) (K : KSet X) (x : X) (hx : x ∈ K.1) (y : T.Regular ∅)
    (p : GA.Foot T.transitions ∅ ∅ y.val (T.base x)) (hy : y.val ∉ T.charts.bd ∅)
    (a : (HA.singularPair R K.1ᶜ).homology (sliceN T))
    (r : R) (hb : b 1 = r • obsAtom R T.lab Finset.univ) :
    let z := relVertexClass T R hT ∅ K (sliceN T) (sliceN_index T hd)
      (HomologicalComplex.homologyMap (inv (supportEval T hr b K)) (sliceN T) (r • a))
    HA.relCast R (congrArg (HA.pointH R y)
      (show GA.regDim T ∅ = sliceN T by unfold sliceN; rw [empty_dimE,Nat.add_zero]))
        ((eqToHom (GA.chartLine_of_not_bd T ∅ y hy R)).hom
          (e ∅ x y p (valueAt O T.boundary K x hx (zerothMap j K z)) (obsAtom R T.lab ∅))) =
      HomologicalComplex.homologyMap
        (HA.pairMap R _ _ (regularBase T hr) (regularBase_point T hr K x hx y p)) (sliceN T) a := by
  intro z
  have h := singular_frame T hT hr b O u e j hj hd K x hx y p hy (r • a)
    (obsAtom R T.lab ∅) (obsAtom R T.lab (Finset.univ \ ∅))
  dsimp only at h
  rw [asSlice_point R T hr K x hx y p,map_smul,smul_smul,obs_scalar R T u b r hb,one_smul] at h
  let v := (0 : GA.E T.lab (Finset.univ \ ∅))
  let η := (eqToHom (GA.chartLine_of_not_bd T ∅ y hy R)).hom
          (e ∅ x y p (valueAt O T.boundary K x hx (zerothMap j K z)) (obsAtom R T.lab ∅))
  refine (drop_pointUnit R u.leibniz y v _ _ (empty_dimE T.lab (Finset.univ \ ∅)) η).symm.trans ?_
  refine (congrArg (HA.pointMap R (y,v) y (sliceN T) dropPoint (dropPoint_rel y v)) h.symm).trans ?_
  let P := HA.pairMap R _ _ (zeroSlice T hr) (zeroSlice_point T hr K x hx y p)
  let Q := HA.pairMap R _ _ dropPoint (dropPoint_rel y v)
  have ePQ := HomologicalComplex.homologyMap_comp P Q (sliceN T)
  unfold P Q at ePQ
  rw [HA.pairMap_comp] at ePQ
  exact ConcreteCategory.congr_hom ePQ.symm a

end ProjectFrame

section FrameCast
open ImplicitAtlas.Full.VA
variable {X R : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [CommRing R]
    {κ : Type} [DecidableEq κ] [Fintype κ] [IsEmpty κ] {d : ℤ} (T : GA.Atlas X κ d)
    (hT : GA.UnitsAt T.lab R) (hr : T.charts.reg ∅ = Set.univ)
    (b : R ≃ₗ[R] GA.ObsLine T.lab Finset.univ R)

attribute [local instance] supportEval_iso

omit [IsEmpty κ] [Fintype κ] in
theorem frame_index (m : ℕ) (hm : d = m) : GA.regDim T ∅ = m := by
  simp [GA.regDim,GA.dimE,hm]

theorem frame_proj_cast (O : GA.OrientationSystem X R) (u : GA.NormalProductLaws T R)
    (e : GA.OrientationIdentification T R O)
    (j : HA.KArrow (HA.degreeZero (virtualRel T R hT)) (orientationComplex O T.boundary))
    (hj : IsRelativeOrientationIdentification T R hT O u e j)
    (K : KSet X) (x : X) (hx : x ∈ K.1) (y : T.Regular ∅)
    (p : GA.Foot T.transitions ∅ ∅ y.val (T.base x)) (hy : y.val ∉ T.charts.bd ∅)
    (m : ℕ) (hm : d = m) (a : (HA.singularPair R K.1ᶜ).homology m)
    (r : R) (hb : b 1 = r • obsAtom R T.lab Finset.univ) :
    let z := relVertexClass T R hT ∅ K m (by rw [empty_shift]; exact sub_eq_zero.mpr hm)
      (HomologicalComplex.homologyMap (inv (supportEval T hr b K)) m (r • a))
    HA.relCast R (congrArg (HA.pointH R y) (frame_index T m hm))
        ((eqToHom (GA.chartLine_of_not_bd T ∅ y hy R)).hom
          (e ∅ x y p (valueAt O T.boundary K x hx (zerothMap j K z)) (obsAtom R T.lab ∅))) =
      HomologicalComplex.homologyMap
        (HA.pairMap R _ _ (regularBase T hr) (regularBase_point T hr K x hx y p)) m a := by
  have hd : 0 ≤ d := hm.symm ▸ Int.natCast_nonneg m
  have hs : m = sliceN T := by rw [sliceN,empty_dimE,Nat.add_zero,frame_index T m hm]
  subst m
  exact frame_proj T hT hr b O u e j hj hd K x hx y p hy a r hb

end FrameCast

section RestrictAtom
open ImplicitAtlas.Full.VA
variable (R : Type) [CommRing R] {ι : Type} [DecidableEq ι]

def emptyAtom (L : GA.Labels.{0,0} ι) : GA.ObsLine L ∅ R :=
  atomAt R (0 : GA.E L ∅) _ (by simp [GA.dimE])

theorem atomAt_map {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (x : X) (y : Y) (f : C(X,Y)) (hf : Set.MapsTo f {x}ᶜ {y}ᶜ) (h : f x = y)
    (m n : ℕ) (he : m = n) (hm : m = 0) :
    HA.relCast R (congrArg (HA.pointH R y) he)
      (HA.pointMap R x y m f hf (atomAt R x m hm)) = atomAt R y n (he.symm.trans hm) := by
  subst n
  subst m
  exact atom_map R x y f hf h

theorem emptyAtom_restrict (L : GA.Labels.{0,0} ι) (S : Set ι) :
    obsReindex L S ∅ R (emptyAtom R (L.restrict S)) = emptyAtom R L :=
  atomAt_map R _ _ (reindexMap L S ∅) (reindexMap_mapsTo L S ∅) rfl
    _ _ (dimE_restrict L S ∅) (by simp [GA.dimE])

variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    {d : ℤ} (A : GA.Atlas X ι d) (S : Set ι) (hv : GA.RestrictionValid A S)

theorem transport_twice {V W U : ModuleCat.{0} R} (h : V = W) (k : W = U) (m : V = U) (x : V) :
    (eqToHom k).hom ((eqToHom h).hom x) = (eqToHom m).hom x := by
  subst W
  subst U
  rfl

theorem emptyFrame_restrict (O : GA.OrientationSystem X R)
    (e : GA.OrientationIdentification A R O)
    (x : X) (y : (A.restrict S hv).Regular ∅)
    (p : GA.Foot (A.restrict S hv).transitions ∅ ∅ y.val ((A.restrict S hv).base x))
    (hy : y.val ∉ (A.restrict S hv).charts.bd ∅) (t : O.fiber x) :
    (eqToHom (GA.chartLine_of_not_bd (A.restrict S hv) ∅ y hy R)).hom
      (restrictFrames A S hv R O e ∅ x y p t (emptyAtom R (A.restrict S hv).lab)) =
      (eqToHom (GA.chartLine_of_not_bd A ∅ y hy R)).hom
        (e ∅ x y (restrict_foot A S hv p) t (emptyAtom R A.lab)) := by
  have h := emptyAtom_restrict R A.lab S
  change (eqToHom (GA.chartLine_of_not_bd (A.restrict S hv) ∅ y hy R)).hom
      ((eqToHom (chartLine_restrict A S hv R ∅ y).symm).hom
        (e ∅ x y (restrict_foot A S hv p) t (obsReindex A.lab S ∅ R (emptyAtom R (A.lab.restrict S))))) = _
  rw [h]
  exact transport_twice R _ _ _ _

end RestrictAtom

end ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Sign.RegularCase
end

open CategoryTheory ImplicitAtlas.Full ImplicitAtlas.Full.SA
open ImplicitAtlas.Full.HA.SmallChains ImplicitAtlas.Full.HA.PointHomology

noncomputable section
namespace ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Sign.RegularCase
set_option maxHeartbeats 1000000

section StairOpen
open TopologicalSpace
open ImplicitAtlas.Full.SA
variable {X : Type} [TopologicalSpace X] [T2Space X]
    {p : ℕ} (f : C(VFC.Rn p,X)) (hf : Topology.IsOpenEmbedding f)

abbrev OpenLabel (p : ℕ) := Option (Option (Fin p × Bool))

def compactLabel : StairLabel p → OpenLabel p
  | .inl a => Fin.cases (some none) (fun i => some (some (i,true))) a
  | .inr (.some i) => some (some (i,false))
  | .inr .none => none

include hf in
def stairOpens : OpenLabel p → Opens X
  | none => ⟨(f '' stairBox p (5/2))ᶜ,
      ((stairBox_compact p _).image f.continuous).isClosed.isOpen_compl⟩
  | some none => ⟨f '' stairInterior p (5/2), hf.isOpenMap _ (stairInterior_open p _)⟩
  | some (some (i,true)) => ⟨f '' {x | -1 < x i}, hf.isOpenMap _
      (isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) i).continuous)⟩
  | some (some (i,false)) => ⟨f '' {x | x i < -1}, hf.isOpenMap _
      (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) i).continuous continuous_const)⟩

include hf in
theorem stairPiece_sub [CompactSpace X] (a : StairLabel p) :
    (stairPiece f hf a).1 ⊆ (stairOpens f hf (compactLabel a) : Set X) := by
  cases a with
  | inl a =>
    cases a using Fin.cases with
    | zero =>
      rintro _ ⟨x,⟨hx,_⟩,rfl⟩
      exact ⟨x,fun j => ⟨lt_of_lt_of_le (by norm_num) (hx j).1,
        lt_of_le_of_lt (hx j).2 (by norm_num)⟩,rfl⟩
    | succ i =>
      rintro _ ⟨x,⟨_,hx⟩,rfl⟩
      exact ⟨x,lt_of_lt_of_le (show (-1:ℝ) < 0 by norm_num) (show 0 ≤ x i from hx),rfl⟩
  | inr a =>
    cases a with
    | none =>
      rintro _ he ⟨x,hx,rfl⟩
      exact he ⟨x,fun j => ⟨lt_of_lt_of_le (by norm_num) (hx j).1,
        lt_of_le_of_lt (hx j).2 (by norm_num)⟩,rfl⟩
    | some i =>
      rintro _ ⟨x,⟨_,hx⟩,rfl⟩
      exact ⟨x,lt_of_le_of_lt (show x i ≤ -2 from hx) (show (-2:ℝ) < -1 by norm_num),rfl⟩

include hf in
theorem stairOpen_disjoint :
    Disjoint (stairOpens f hf none : Set X) (stairOpens f hf (some none) : Set X) := by
  apply Set.disjoint_left.mpr
  rintro _ he ⟨x,hx,rfl⟩
  exact he ⟨x,fun j => ⟨(hx j).1.le,(hx j).2.le⟩,rfl⟩

include hf in
theorem stairOpen_opposite (j : Fin p) :
    Disjoint (stairOpens f hf (some (some (j,false))) : Set X)
      (stairOpens f hf (some (some (j,true))) : Set X) := by
  apply Set.disjoint_left.mpr
  rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,he⟩
  have e : y = x := hf.injective he
  subst y
  exact lt_asymm (show x j < -1 from hx) hy

theorem vertex_neg (p : ℕ) (j : Fin p) : standardVertices p 0 j = -1 := by
  change EuclideanSpace.proj j (standardVertices p 0) = (-1 : ℝ)
  simp only [standardVertices, Fin.cons_zero, map_neg, map_sum, PiLp.proj_apply,
    EuclideanSpace.single_apply, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true]

include hf in
def stairOpenCover [CompactSpace X] : PairCover X (compactCompl ⟨{f (standardVertices p 0)},isCompact_singleton⟩) where
  cover :=
    { ι := OpenLabel p
      set := stairOpens f hf
      covers := fun x => by
        obtain ⟨a,ha⟩ := stair_covering f hf x
        exact ⟨compactLabel a,stairPiece_sub f hf a ha⟩ }
  sub := {a | a ≠ some none}
  sub_le := by
    intro a ha x hx
    change x ≠ f (standardVertices p 0)
    intro he
    subst x
    cases a with
    | none =>
      apply hx
      exact ⟨_,fun j => by rw [vertex_neg]; constructor <;> norm_num,rfl⟩
    | some a =>
      cases a with
      | none => exact ha rfl
      | some a =>
        rcases a with ⟨j,(_|_)⟩
        · obtain ⟨y,hy,h⟩ := hx
          have e := hf.injective h
          subst y
          have ht : standardVertices p 0 j < -1 := hy
          rw [vertex_neg] at ht
          exact (lt_irrefl _) ht
        · obtain ⟨y,hy,h⟩ := hx
          have e := hf.injective h
          subst y
          have ht : -1 < standardVertices p 0 j := hy
          rw [vertex_neg] at ht
          exact (lt_irrefl _) ht
  sub_covers := by
    intro x hx
    by_cases h : x ∈ f '' stairBox p (5/2)
    · obtain ⟨y,_,rfl⟩ := h
      have hj : ∃ j, y j ≠ -1 := by
        by_contra! h
        exact hx (show f y = f (standardVertices p 0) from
          congrArg f (PiLp.ext (fun j => (h j).trans (vertex_neg p j).symm)))
      obtain ⟨j,hj⟩ := hj
      rcases lt_or_gt_of_ne hj with h|h
      · exact ⟨some (some (j,false)),by simp, y,h,rfl⟩
      · exact ⟨some (some (j,true)),by simp, y,h,rfl⟩
    · exact ⟨none,by simp,h⟩


def stairLabels (p : ℕ) (a : Fin ((p+1)+(p+1))) : OpenLabel p :=
  compactLabel ((Equiv.sumCongr (Equiv.refl _) (finSuccEquiv p)).toFun
    (finSumFinEquiv.symm a))

include hf in
theorem stair_refines [CompactSpace X] (a : Fin ((p+1)+(p+1))) :
    ((stairCover f hf).piece a).1 ⊆ ((stairOpenCover f hf).cover.set (stairLabels p a) : Set X) :=
  stairPiece_sub f hf _

open scoped Classical

def stairWeight (p : ℕ) (t : Fin (p+1) → OpenLabel p) : ℤ :=
  if ∀ k, t k ≠ none then (halfSpaceMatrix p (fun k => (t k).join)).det else 0

theorem stairWeight_zero (t : Fin (p+1) → OpenLabel p) (h : ∀ k, t k ≠ some none) :
    stairWeight p t = 0 := by
  unfold stairWeight
  split_ifs with ht
  · apply Matrix.det_eq_zero_of_row_eq_zero 0
    intro k
    change (if (t k).join = none then (1 : ℤ) else 0) = 0
    apply if_neg
    cases e : t k with
    | none => exact (ht k e).elim
    | some a => exact fun h' => h k (e.trans (congrArg some h'))
  · rfl

theorem stairWeight_repeat (t : Fin (p+1) → OpenLabel p) (ht : ¬ Function.Injective t) :
    stairWeight p t = 0 := by
  unfold stairWeight
  split_ifs
  · simp only [Function.Injective, not_forall] at ht
    obtain ⟨a,b,hab,hn⟩ := ht
    refine Matrix.det_zero_of_column_eq hn fun j => ?_
    change (if (t a).join = halfSpaceTop p j then (1 : ℤ) else 0) =
      if (t b).join = halfSpaceTop p j then 1 else 0
    rw [hab]
  · rfl

theorem stairWeight_perm (t : Fin (p+1) → OpenLabel p)
    (σ : Equiv.Perm (Fin (p+1))) :
    stairWeight p (t ∘ σ) = ((Equiv.Perm.sign σ : ℤˣ) : ℤ) * stairWeight p t := by
  have he : (∀ k, (t ∘ σ) k ≠ none) ↔ ∀ k, t k ≠ none :=
    ⟨fun h k => by obtain ⟨j,rfl⟩ := σ.surjective k; exact h j,fun h k => h _⟩
  unfold stairWeight
  by_cases h : ∀ k, t k ≠ none
  · have hm : halfSpaceMatrix p (fun k => ((t ∘ σ) k).join) =
        (halfSpaceMatrix p (fun k => (t k).join)).submatrix id σ := by
      ext i j
      rfl
    rw [if_pos (he.mpr h),if_pos h,hm,Matrix.det_permute']
    simp
  · rw [if_neg (mt he.mp h),if_neg h,mul_zero]

include hf in
theorem stairWeight_boundary (t : Fin (p+2) → OpenLabel p)
    (x : X) (hx : ∀ k, x ∈ stairOpens f hf (t k)) :
    ∑ i : Fin (p+2), (-1 : ℤ)^i.val * stairWeight p (t ∘ i.succAbove) = 0 := by
  by_cases ha : ∃ k, t k = some none
  · obtain ⟨k,hk⟩ := ha
    have hne (j : Fin (p+2)) : t j ≠ none := by
      intro hj
      exact Set.disjoint_left.mp (stairOpen_disjoint f hf) (show x ∈ stairOpens f hf none by
        rw [← hj]; exact hx j) (show x ∈ stairOpens f hf (some none) by rw [← hk]; exact hx k)
    let v := fun j => (t j).join
    have hv (j : Fin (p+2)) : t j = some (v j) := by
      unfold v
      cases h : t j with
      | none => exact (hne j h).elim
      | some a => rfl
    have he (i : Fin (p+2)) : stairWeight p (t ∘ i.succAbove) =
        (halfSpaceMatrix p (v ∘ i.succAbove)).det := by
      unfold stairWeight
      rw [if_pos (show ∀ j, (t ∘ i.succAbove) j ≠ none from fun j => hne (i.succAbove j))]
      rfl
    simp only [he]
    apply halfSpace_boundary_det p v
    intro k m j hk hm
    have h₁ := hx k
    have h₂ := hx m
    rw [hv k,hk] at h₁
    rw [hv m,hm] at h₂
    exact Set.disjoint_left.mp (stairOpen_opposite f hf j) h₁ h₂
  · push_neg at ha
    exact Finset.sum_eq_zero fun i _ => by rw [stairWeight_zero (t ∘ i.succAbove) (fun j => ha (i.succAbove j)), mul_zero]

end StairOpen

section WeightedCover
open TopologicalSpace
open ImplicitAtlas.Full.SA
open scoped Classical
variable {X R : Type} [TopologicalSpace X] [CommRing R] {p : ℕ}
    (F : HA.OpenModule R X) (V : HA.OpenCechCover X) (W : Opens X) (z : F.obj W)
    (a : (Fin (p+1) → V.ι) → ℤ)

theorem sections_empty (hF : HA.OpenSheafCondition F) (U : Opens X)
    (hU : IsEmpty ↥U) : Subsingleton (F.obj U) := by
  let g := fun _ : Empty => U
  have he : (⨆ i, g i) = U := by
    simp only [g,iSup_of_empty]
    exact le_antisymm bot_le (fun x hx => (hU.false ⟨x,hx⟩).elim)
  rw [← he]
  have h := hF Empty g (fun i => i.elim) (fun i => i.elim)
  exact ⟨fun x y => h.unique (fun i => i.elim) (fun i => i.elim)⟩

def supportedWeight : HA.CechCochains F V p :=
  fun t => if h : HA.cechPatch V t ≤ W then
    a t • (F.res W _ h).hom z else 0

theorem supportedWeight_zero (t : Fin (p+1) → V.ι) (ht : a t = 0) :
    supportedWeight F V W z a t = 0 := by
  simp [supportedWeight,ht]

theorem supportedWeight_restrict
    (ha : ∀ t, a t ≠ 0 → HA.cechPatch V t ≤ W) (t : Fin (p+1) → V.ι)
    (U : Opens X) (h : U ≤ HA.cechPatch V t) (hU : U ≤ W) :
    (F.res _ _ h).hom (supportedWeight F V W z a t) = a t • (F.res W U hU).hom z := by
  by_cases ht : a t = 0
  · rw [supportedWeight_zero F V W z a t ht, map_zero, ht, zero_smul]
  rw [supportedWeight, dif_pos (ha t ht), map_zsmul]
  exact congrArg (a t • ·) (F.res_res_apply (ha t ht) h z)

theorem supportedWeight_closed (hF : ∀ U : Opens X, IsEmpty ↥U → Subsingleton (F.obj U))
    (ha : ∀ t, a t ≠ 0 → HA.cechPatch V t ≤ W)
    (hb : ∀ t, ¬ Function.Injective t → a t = 0)
    (hc : ∀ (σ : Equiv.Perm (Fin (p+1))) (t : Fin (p+1) → V.ι),
      a (t ∘ σ) = ((Equiv.Perm.sign σ : ℤˣ) : ℤ) * a t)
    (hd : ∀ t : Fin (p+2) → V.ι, ∀ x ∈ HA.cechPatch V t,
      ∑ i : Fin (p+2), (-1 : ℤ)^i.val * a (t ∘ i.succAbove) = 0) :
    supportedWeight F V W z a ∈ HA.cechCocycles F V p := by
  refine ⟨⟨fun t ht => supportedWeight_zero F V W z a t (hb t ht), ?_⟩,?_⟩
  · intro σ t
    by_cases ht : a t = 0
    · rw [supportedWeight_zero F V W z a t ht,
        supportedWeight_zero F V W z a (t ∘ σ) (by rw [hc,ht,mul_zero]),map_zero,smul_zero]
    rw [supportedWeight_restrict F V W z a ha _ _ _ (ha t ht), hc, mul_smul]
    rw [supportedWeight,dif_pos (ha t ht)]
  · change HA.cechD _ _ p (supportedWeight F V W z a) = 0
    funext t
    rcases isEmpty_or_nonempty (HA.cechPatch V t) with h|⟨⟨x,hx⟩⟩
    · exact (hF _ h).elim _ _
    change ∑ i : Fin (p+2), (-1 : ℤ)^i.val •
      (F.res _ _ (HA.cechPatch_le_comp V t i.succAbove)).hom
        (supportedWeight F V W z a (t ∘ i.succAbove)) = 0
    by_cases hw : HA.cechPatch V t ≤ W
    · calc
        _ = ∑ i : Fin (p+2), ((-1 : ℤ)^i.val * a (t ∘ i.succAbove)) • (F.res W _ hw).hom z := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [supportedWeight_restrict F V W z a ha _ _ _ hw, mul_smul]
        _ = 0 := by rw [← Finset.sum_smul,hd t x hx,zero_smul]
    · refine Finset.sum_eq_zero fun i _ => ?_
      have hz : a (t ∘ i.succAbove) = 0 := by
        by_contra h
        exact hw ((HA.cechPatch_le_comp V t i.succAbove).trans (ha _ h))
      rw [supportedWeight_zero F V W z a _ hz,map_zero,smul_zero]

end WeightedCover

section LocalClass
open ImplicitAtlas.Full.SA
variable {X R : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [CommRing R] {p : ℕ}
    (f : C(VFC.Rn p, X)) (hf : Topology.IsOpenEmbedding f)
    (F : HA.OpenModule R X) (z : F.obj (stairOpens f hf (some none)))

include hf in
theorem stairWeight_core (t : Fin (p+1) → OpenLabel p) (ht : stairWeight p t ≠ 0) :
    HA.cechPatch (stairOpenCover f hf).cover t ≤ stairOpens f hf (some none) := by
  have h : ∃ k, t k = some none := by
    by_contra! h
    exact ht (stairWeight_zero t h)
  obtain ⟨k,hk⟩ := h
  intro x hx
  exact hk ▸ (show x ∈ stairOpens f hf (t k) from hx k)

include hf in
theorem stair_cocycle (hF : HA.OpenSheafCondition F) :
    supportedWeight F (stairOpenCover f hf).cover _ z (stairWeight p) ∈
      relCocycles F (stairOpenCover f hf) p := by
  refine ⟨supportedWeight_closed F (stairOpenCover f hf).cover (stairOpens f hf (some none)) z (stairWeight p) (sections_empty F hF)
    (stairWeight_core f hf) (fun t ht => stairWeight_repeat t ht)
    (fun σ t => stairWeight_perm t σ) (fun t x hx => stairWeight_boundary f hf t x hx), ?_⟩
  intro t ht
  exact supportedWeight_zero F (stairOpenCover f hf).cover _ z (stairWeight p) t (stairWeight_zero t ht)

end LocalClass

section StairRead
open ImplicitAtlas.Full.SA
variable {p : ℕ}

abbrev StairTuple (p : ℕ) := {T : Finset (Fin ((p+1)+(p+1))) // T.card = p+1}

def stairTop (p : ℕ) : StairTuple p := ⟨stairFaces p p,stairFaces_card (le_refl p)⟩

theorem stairLabel_pos (j : Fin (p+1)) :
    stairLabels p (stairIdx p j) = some (halfSpaceTop p j) := by
  change compactLabel ((Equiv.sumCongr (Equiv.refl _) (finSuccEquiv p))
    (finSumFinEquiv.symm (finSumFinEquiv (.inl j)))) = _
  rw [Equiv.symm_apply_apply]
  cases j using Fin.cases <;> rfl

theorem halfTop_inj (p : ℕ) : Function.Injective (halfSpaceTop p) := by
  intro a b h
  cases a using Fin.cases <;> cases b using Fin.cases <;> simp_all [halfSpaceTop]

theorem stairRead_top (p : ℕ) (j : Fin (p+1)) :
    (stairTop p).val.orderEmbOfFin (stairTop p).property j = stairIdx p j := by
  let S := stairTop p
  let e := S.val.orderEmbOfFin S.property
  have h (i : Fin (p+1)) : ∃ a, stairIdx p a = e i := by
    have hi : e i ∈ stairFaces p p := Finset.orderEmbOfFin_mem S.val S.property i
    obtain ⟨a,_,ha⟩ := Finset.mem_image.mp hi
    exact ⟨a,ha⟩
  choose g hg using h
  have hm : StrictMono g := by
    intro i j h
    apply (stairIdx_mono p).lt_iff_lt.mp
    rw [hg,hg]
    exact e.strictMono h
  have hr : StrictMono (fun i : Fin (p+1) => (g i.rev).rev) :=
    fun _ _ h => Fin.rev_lt_rev.mpr (hm (Fin.rev_lt_rev.mpr h))
  have hh := hr.id_le j.rev
  change j.rev ≤ (g j.rev.rev).rev at hh
  rw [Fin.rev_rev,Fin.rev_le_rev] at hh
  exact (hg j).symm.trans (congrArg (stairIdx p) (le_antisymm hh (hm.id_le j)))

theorem stairWeight_top (p : ℕ) :
    stairWeight p (stairLabels p ∘ (stairTop p).val.orderEmbOfFin (stairTop p).property) = 1 := by
  have ht : (stairLabels p ∘ (stairTop p).val.orderEmbOfFin (stairTop p).property) =
      fun i => some (halfSpaceTop p i) := funext fun i => by
    rw [Function.comp_apply,stairRead_top,stairLabel_pos]
  have hm : halfSpaceMatrix p (halfSpaceTop p) = 1 := by
    ext i j
    change (if halfSpaceTop p j = halfSpaceTop p i then (1 : ℤ) else 0) = _
    simp [Matrix.one_apply,(halfTop_inj p).eq_iff,eq_comm]
  rw [ht,stairWeight,if_pos (by simp)]
  change (halfSpaceMatrix p (halfSpaceTop p)).det = 1
  rw [hm,Matrix.det_one]

theorem stairLabel_index (i : Fin ((p+1)+(p+1))) (a : Fin (p+1))
    (h : stairLabels p i = some (halfSpaceTop p a)) : i = stairIdx p a := by
  obtain ⟨w,rfl⟩ := (finSumFinEquiv (m := p+1) (n := p+1)).surjective i
  cases w with
  | inl j =>
    exact congrArg (stairIdx p) ((halfTop_inj p) (Option.some.inj ((stairLabel_pos j).symm.trans h)))
  | inr j =>
    have e : compactLabel (.inr (finSuccEquiv p j)) = some (halfSpaceTop p a) := by
      change compactLabel ((Equiv.sumCongr (Equiv.refl _) (finSuccEquiv p))
        (finSumFinEquiv.symm (finSumFinEquiv (.inr j)))) = _ at h
      rw [Equiv.symm_apply_apply] at h
      exact h
    cases hs : finSuccEquiv p j <;> cases a using Fin.cases <;> simp [hs,compactLabel,halfSpaceTop] at e

theorem stairWeight_off (S : StairTuple p) (hs : S ≠ stairTop p) :
    stairWeight p (stairLabels p ∘ S.val.orderEmbOfFin S.property) = 0 := by
  let e := S.val.orderEmbOfFin S.property
  let t := stairLabels p ∘ e
  change stairWeight p t = 0
  unfold stairWeight
  split_ifs with ht
  · by_contra hd
    have h (j : Fin (p+1)) : ∃ a, stairIdx p a = e j := by
      by_contra! hn
      apply hd
      apply Matrix.det_eq_zero_of_column_eq_zero j
      intro i
      change (if (t j).join = halfSpaceTop p i then (1 : ℤ) else 0) = 0
      apply if_neg
      intro he
      apply hn i
      have hj : t j = some (halfSpaceTop p i) := by
        cases hh : t j with
        | none => exact (ht j hh).elim
        | some a =>
          rw [hh] at he
          exact congrArg some he
      exact (stairLabel_index _ _ hj).symm
    have hsub : S.val ⊆ (stairTop p).val := by
      intro i hi
      obtain ⟨j,hj⟩ : ∃ j, e j = i := by
        have : i ∈ Set.range e := by
          rw [show Set.range e = (S.val : Set _) from Finset.range_orderEmbOfFin S.val S.property]
          exact hi
        exact this
      obtain ⟨a,ha⟩ := h j
      exact Finset.mem_image.mpr ⟨a,Finset.mem_filter.mpr ⟨Finset.mem_univ _,Nat.le_of_lt_succ a.isLt⟩,
        ha.trans hj⟩
    exact hs (Subtype.ext (Finset.eq_of_subset_of_card_le hsub
      (le_of_eq ((stairTop p).property.trans S.property.symm))))
  · rfl

end StairRead

section StairGerms
open ImplicitAtlas.Full.SA
variable {X R : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [CommRing R] {p : ℕ}
    (f : C(VFC.Rn p, X)) (hf : Topology.IsOpenEmbedding f)
    (F : HA.OpenModule R X) (z : F.obj (stairOpens f hf (some none)))

include hf in
def stairGerm (S : StairTuple p) :
    (HA.alphaToCompact F).obj ((stairCover f hf).overlap S.val) :=
  HA.CompactCech.germFamily F (stairOpenCover f hf).cover (stairCover f hf)
    (stairLabels p) (stair_refines f hf) p
    (supportedWeight F (stairOpenCover f hf).cover _ z (stairWeight p)) S

include hf in
theorem stairGerm_off (S : StairTuple p) (hs : S ≠ stairTop p) :
    stairGerm f hf F z S = 0 := by
  unfold stairGerm HA.CompactCech.germFamily
  rw [supportedWeight_zero F (stairOpenCover f hf).cover _ z (stairWeight p) _ (stairWeight_off S hs),
    map_zero]

include hf in
theorem stairTop_overlap :
    ((stairCover f hf).overlap (stairTop p).val).1 = {f 0} := by
  change ((stairCover f hf).overlap (stairFaces p p)).1 = _
  rw [stair_overlap,stepSupport_top]
  have h : (0 : VFC.Rn p) ∈ stairBox p 2 := by simp [stairBox]
  rw [Set.inter_eq_right.mpr (Set.singleton_subset_iff.mpr h),Set.image_singleton]

include hf in
theorem stairTop_inside :
    ((stairCover f hf).overlap (stairTop p).val).1 ⊆ (stairOpens f hf (some none)).1 := by
  rw [stairTop_overlap,Set.singleton_subset_iff]
  exact ⟨0,fun j => by norm_num,rfl⟩

include hf in
theorem stairGerm_top :
    stairGerm f hf F z (stairTop p) =
      HA.aroundι F (stairOpens f hf (some none)) _ (stairTop_inside f hf) z := by
  let t := stairLabels p ∘ (stairTop p).val.orderEmbOfFin (stairTop p).property
  have ht : stairWeight p t = 1 := stairWeight_top p
  have hi := stairWeight_core f hf t (by rw [ht]; decide)
  unfold stairGerm HA.CompactCech.germFamily supportedWeight
  rw [dif_pos hi, ht, one_smul, ← ModuleCat.comp_apply, HA.res_aroundι]
  
end StairGerms

section StairPhi
open ImplicitAtlas (KSet CompactCover)
open ImplicitAtlas.Full.VA ImplicitAtlas.Full.HA.CompactCech
open ImplicitAtlas.Full.XP.CechAlpha (top_surj hcl homologyMap_hcl)
open Opposite
variable {X R : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [CommRing R] {p : ℕ}
    (f : C(VFC.Rn p, X)) (hf : Topology.IsOpenEmbedding f)
    {F : HA.KComplex R X} {H : HA.CompactModule R X} {J : HA.OpenModule R X}
    (j : HA.KArrow (HA.degreeZero F) (HA.CompactCech.moduleKComplex H))
    (i : H.Hom (HA.alphaToCompact J))
    (z : J.obj (stairOpens f hf (some none)))
    (w : LinearMap.ker ((HA.CompactCech.compactTotal (stairCover f hf) (HA.degreeZero F)).d (p : ℤ) (p+1)).hom)

theorem stairPhi_germs
    (hw : ∀ S : StairTuple p, S.val ≠ stairFaces p p → w.val p S = 0)
    (ht : (i.app (op ((stairCover f hf).overlap (stairTop p).val)))
      (zerothMap j _ (coeffAt (stairCover f hf) w.val (stairTop p))) =
        HA.aroundι J (stairOpens f hf (some none)) _ (stairTop_inside f hf) z) :
    let C := stairCover f hf
    ((HA.CompactCech.cechCoeffMap C j ≫ HA.CompactCech.cechCoeffMap C (moduleKArrow i)).f p).hom w.val =
      HA.CompactCech.topChain (HA.alphaToCompact J) C p (stairGerm f hf J z) := by
  intro C
  let g := HA.CompactCech.cechCoeffMap C j ≫ HA.CompactCech.cechCoeffMap C (moduleKArrow i)
  obtain ⟨x,hx⟩ := top_surj J C p ((g.f p).hom w.val)
  have he : x = stairGerm f hf J z := by
    funext S
    have hy := coeffAt_top j i C w.val x hx.symm S
    rw [← hy]
    by_cases hs : S = stairTop p
    · subst S
      rw [stairGerm_top]
      exact ht
    · have hne : S.val ≠ stairFaces p p := fun h => hs (Subtype.ext h)
      rw [stairGerm_off f hf J z S hs,coeffAt,hw S hne,map_zero,map_zero,map_zero]
  rw [← he]
  exact hx.symm

theorem stairPhi (hJ : HA.OpenSheafCondition J)
    (Φ : HA.openCechH J p →ₗ[R] HA.compactCechH
      (HA.CompactCech.moduleKComplex (HA.alphaToCompact J)) (p : ℤ))
    (hΦ : HA.CompactCech.IsOpenCompactComparison J p Φ)
    (hw : ∀ S : StairTuple p, S.val ≠ stairFaces p p → w.val p S = 0)
    (ht : (i.app (op ((stairCover f hf).overlap (stairTop p).val)))
      (zerothMap j _ (coeffAt (stairCover f hf) w.val (stairTop p))) =
        HA.aroundι J (stairOpens f hf (some none)) _ (stairTop_inside f hf) z) :
    let C := stairCover f hf
    let V := (stairOpenCover f hf).cover
    HA.CompactCech.coefficient (moduleKArrow i) (p : ℤ)
      ((HA.CompactCech.refinementRelations (HA.CompactCech.moduleKComplex H) (p : ℤ)).mkQ (HA.CompactCech.coverIn _ (p : ℤ) C
        ((HomologicalComplex.homologyMap (HA.CompactCech.cechCoeffMap C j) p).hom (hcl _ p w)))) =
      Φ (HA.CompactCech.openClass J V p (supportedWeight J V _ z (stairWeight p))
        (stair_cocycle f hf J z hJ).1) := by
  intro C V
  let g := HA.CompactCech.cechCoeffMap C j ≫ HA.CompactCech.cechCoeffMap C (moduleKArrow i)
  let y := supportedWeight J V _ z (stairWeight p)
  have hy : y ∈ HA.cechCocycles J V p := (stair_cocycle f hf J z hJ).1
  have he : (g.f p).hom w.val =
      HA.CompactCech.topChain (HA.alphaToCompact J) C p
        (HA.CompactCech.germFamily J V C (stairLabels p) (stair_refines f hf) p y) :=
    stairPhi_germs f hf j i z w hw ht
  have h := map_cocycle (p : ℤ) g w
  have h₀ := h
  rw [he] at h₀
  rw [HA.CompactCech.cechHMap_in, hΦ V y hy C (stairLabels p) (stair_refines f hf) h₀]
  rw [← ModuleCat.comp_apply, ← HomologicalComplex.homologyMap_comp,
    homologyMap_hcl g _ w h, ImplicitAtlas.Full.XP.CechAlpha.cocycleClass_eq]
  exact congrArg (fun x => (HA.CompactCech.refinementRelations _ _).mkQ
    (HA.CompactCech.coverIn _ _ C (hcl _ _ x))) (Subtype.ext he)

end StairPhi

section ValueGerm
open ImplicitAtlas (KSet CompactCover)
open ImplicitAtlas.Full.VA ImplicitAtlas.Full.HA.CompactCech
open Opposite
variable {X R : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [CommRing R]
    (O : GA.OrientationSystem X R) (B : Set X)

omit [T2Space X] [CompactSpace X] in
theorem singleton_germ (K : KSet X) (x : X) (hx : x ∈ K.1) (hK : K.1 = {x})
    (V : TopologicalSpace.Opens X) (hV : K.1 ⊆ V.1)
    (a : (orientationSections O B).obj K) (b : O.openModule.obj V)
    (he : valueAt O B K x hx a = HA.openGerm O.openModule V x (hV hx) b) :
    (HA.alphaToCompactMap (vanishingIncl O B)).app (op K) a =
      HA.aroundι O.openModule V K hV b := by
  have hk : K = ⟨{x},isCompact_singleton⟩ := Subtype.ext hK
  subst K
  rw [valueAt,(orientationSections O B).res_id, Category.id_comp] at he
  exact he

variable {p : ℕ} (f : C(VFC.Rn p, X)) (hf : Topology.IsOpenEmbedding f)
    {F : HA.KComplex R X} (j : HA.KArrow (HA.degreeZero F) (orientationComplex O B))
    (z : O.openModule.obj (stairOpens f hf (some none)))
    (w : LinearMap.ker ((HA.CompactCech.compactTotal (stairCover f hf) (HA.degreeZero F)).d (p : ℤ) (p+1)).hom)

include hf in
theorem stairPhi_value (hJ : HA.OpenSheafCondition O.openModule)
    (Φ : HA.openCechH O.openModule p →ₗ[R] HA.compactCechH
      (HA.CompactCech.moduleKComplex (HA.alphaToCompact O.openModule)) (p : ℤ))
    (hΦ : HA.CompactCech.IsOpenCompactComparison O.openModule p Φ)
    (hw : ∀ S : StairTuple p, S.val ≠ stairFaces p p → w.val p S = 0)
    (hx : f 0 ∈ ((stairCover f hf).overlap (stairTop p).val).1)
    (he : valueAt O B _ (f 0) hx (zerothMap j _ (coeffAt (stairCover f hf) w.val (stairTop p))) =
      HA.openGerm O.openModule _ (f 0) (stairTop_inside f hf hx) z) :
    let C := stairCover f hf
    let V := (stairOpenCover f hf).cover
    HA.CompactCech.coefficient (HA.CompactCech.moduleKArrow (HA.alphaToCompactMap (vanishingIncl O B))) (p : ℤ)
      ((HA.CompactCech.refinementRelations (orientationComplex O B) (p : ℤ)).mkQ (HA.CompactCech.coverIn _ (p : ℤ) C
        ((HomologicalComplex.homologyMap (HA.CompactCech.cechCoeffMap C j) p).hom
          (ImplicitAtlas.Full.XP.CechAlpha.hcl _ p w)))) =
      Φ (HA.CompactCech.openClass O.openModule V p (supportedWeight O.openModule V _ z (stairWeight p))
        (stair_cocycle f hf O.openModule z hJ).1) :=
  stairPhi f hf j (HA.alphaToCompactMap (vanishingIncl O B)) z w hJ Φ hΦ hw
    (singleton_germ O B _ (f 0) hx (stairTop_overlap f hf) _ (stairTop_inside f hf) _ _ he)

end ValueGerm

section TopRead
open ImplicitAtlas (KSet CompactCover chainIndex)
open ImplicitAtlas.Full.VA ImplicitAtlas.Full.SA
open ImplicitAtlas.Full.HA.PointHomology
variable {X R : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [CommRing R]
    {p : ℕ} (f : C(VFC.Rn p, X)) (hf : Topology.IsOpenEmbedding f)

abbrev topK := (stairCover f hf).overlap (stairTop p).val

include hf in
theorem topPair : Set.MapsTo f {(0 : VFC.Rn p)}ᶜ (topK f hf).1ᶜ := by
  intro x hx hy
  rw [topK,stairTop_overlap] at hy
  exact hx (hf.injective (show f x = f 0 from hy))

variable (R) in
def topStandard : (HA.singularPair R (topK f hf).1ᶜ).homology p :=
  (HomologicalComplex.homologyMap (HA.pairMap R _ _ f (topPair f hf)) p).hom
    (HA.relCast R (vectorOrientation_eq R p (VFC.Rn p)) (standardGenerator R p))

include hf in
theorem topRepresentative (i : ℤ) (r : R) :
    let K := topK f hf
    let D := HA.singularPair R K.1ᶜ
    ∃ z : D.cycles p,
      (degLift i R K p rfl).hom (D.iCycles p z) = r • stairFinal i R f hf p (stairTop p) ∧
      D.homologyπ p z = (r * ((stairSign p).val : R)) • topStandard R f hf := by
  intro K D
  let P := HA.pairMap R _ _ f (topPair f hf)
  obtain ⟨a,ha,hπ⟩ := step_standard R p
  let c := r * ((stairSign p).val : R)
  let y := HomologicalComplex.cyclesMap P p a
  have hy : D.iCycles p y = pairSimplex R K.1 (f.comp (affE (stepVertices (le_refl p)))) := by
    refine (ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i P p) a).trans ?_
    change (P.f p).hom (((HA.singularPair R ({0}ᶜ : Set (VFC.Rn p))).iCycles p).hom a) = _
    rw [ha]
    exact pairSimplex_map {0} (topK f hf).1 f (topPair f hf) _
  refine ⟨c • y,?_,?_⟩
  · rw [map_smul,hy,map_smul,stairFinal_component,
      if_pos (show (stairTop p).val = stairFaces p p from rfl),smul_smul]
    unfold colRes stairGlobal
    rw [dif_pos (le_refl p)]
    exact congrArg (c • ·) (degLift_natural i (R := R) (wholeK X) K (Set.subset_univ _) (k := p)
      rfl (f.comp (affE (stepVertices (le_refl p))))).symm
  · rw [map_smul]
    refine congrArg (c • ·) ?_
    exact (ConcreteCategory.congr_hom (HomologicalComplex.homologyπ_naturality P p) a).symm.trans
      (congrArg (HomologicalComplex.homologyMap P p).hom hπ)

variable {κ : Type} [DecidableEq κ] [Fintype κ] [IsEmpty κ] {i : ℤ} (T : GA.Atlas X κ (i+1))
    (hT : GA.UnitsAt T.lab R) (hr : T.charts.reg ∅ = Set.univ)
    (b : R ≃ₗ[R] GA.ObsLine T.lab Finset.univ R)

attribute [local instance] supportEval_iso

include hf in
theorem topVertex (he : i+1 = p) (r : R)
    (x : ((HA.degreeZero (virtualRel T R hT)).obj (topK f hf)).X (i+1-p))
    (hx : (((HA.zeroArrow (virtualRel T R hT)).app (topK f hf)).f (i+1-p)).hom x =
      (((HA.truncArrow (virtualRel T R hT)).app (topK f hf)).f (i+1-p)).hom
        (((supportAt T hT hr b (i+1) (empty_shift T)).app (topK f hf)).f (i+1-p)
          (r • stairFinal i R f hf p (stairTop p)))) :
    let K := topK f hf
    let a := (r * ((stairSign p).val : R)) • topStandard R f hf
    (HomologicalComplex.singleObjXIsoOfEq (ComplexShape.up ℤ) 0
      (((virtualRel T R hT).obj K).homology 0) (i+1-p) (sub_eq_zero.mpr he)).hom x =
      relVertexClass T R hT ∅ K p (by rw [empty_shift]; exact sub_eq_zero.mpr he)
        (HomologicalComplex.homologyMap (inv (supportEval T hr b K)) p a) := by
  intro K a
  obtain ⟨z,hz,hπ⟩ := topRepresentative f hf i r
  rw [← hz] at hx
  unfold a
  rw [← hπ]
  exact vertex_row T hT hr b K p (i+1-p) (sub_eq_zero.mpr he) rfl z x hx

end TopRead

section TopFrame
open ImplicitAtlas (KSet CompactCover chainIndex)
open ImplicitAtlas.Full.VA ImplicitAtlas.Full.SA
open ImplicitAtlas.Full.HA.CompactCech
open ImplicitAtlas.Full.XP.CechAlpha (hcl)
open ImplicitAtlas.Full.HA.PointHomology
variable {X R : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [CommRing R]
    {p : ℕ} (f : C(VFC.Rn p, X)) (hf : Topology.IsOpenEmbedding f)

include hf in
theorem mem_topK : f 0 ∈ (topK f hf).1 := by
  rw [topK,stairTop_overlap]
  rfl

def readClass {F G : HA.KComplex R X} (j : HA.KArrow (HA.degreeZero F) G)
    (k : ℤ) (w : LinearMap.ker ((HA.CompactCech.compactTotal (stairCover f hf) (HA.degreeZero F)).d k (k+1)).hom) :
    HA.compactCechH G k :=
  (HA.CompactCech.refinementRelations G k).mkQ (HA.CompactCech.coverIn G k (stairCover f hf)
    ((HomologicalComplex.homologyMap (HA.CompactCech.cechCoeffMap (stairCover f hf) j) k).hom (hcl _ k w)))

def readVertex {F : HA.KComplex R X} (k : ℤ) (hk : k = p)
    (w : ((HA.CompactCech.compactTotal (stairCover f hf) (HA.degreeZero F)).X k)) :
    (F.obj (topK f hf)).homology 0 :=
  (HomologicalComplex.singleObjXIsoOfEq (ComplexShape.up ℤ) 0
      ((F.obj (topK f hf)).homology 0) (k-p) (sub_eq_zero.mpr hk)).hom (w p (stairTop p))

include hf in
theorem readTransport {F G : HA.KComplex R X} (j : HA.KArrow (HA.degreeZero F) G)
    (k : ℤ) (hk : k = p) (w : LinearMap.ker ((HA.CompactCech.compactTotal (stairCover f hf) (HA.degreeZero F)).d k (k+1)).hom)
    (hw : ∀ S : StairTuple p, S.val ≠ stairFaces p p → w.val p S = 0) :
    ∃ u : LinearMap.ker ((HA.CompactCech.compactTotal (stairCover f hf) (HA.degreeZero F)).d (p : ℤ) (p+1)).hom,
      HEq (readClass f hf j p u) (readClass f hf j k w) ∧
      (∀ S : StairTuple p, S.val ≠ stairFaces p p → u.val p S = 0) ∧
      readVertex f hf p rfl u.val = readVertex f hf k hk w.val := by
  subst k
  exact ⟨w,HEq.rfl,hw,rfl⟩

variable {κ : Type} [DecidableEq κ] [Fintype κ] [IsEmpty κ]
    {d : ℤ} (T : GA.Atlas X κ d)
    (hT : GA.UnitsAt T.lab R) (hr : T.charts.reg ∅ = Set.univ)
    (b : R ≃ₗ[R] GA.ObsLine T.lab Finset.univ R)
    (O : GA.OrientationSystem X R) (u : GA.NormalProductLaws T R)
    (e : GA.OrientationIdentification T R O)
    (j : HA.KArrow (HA.degreeZero (virtualRel T R hT)) (orientationComplex O T.boundary))
    (q : ((virtualRel T R hT).obj (fullSupport X)).homology d ≃ₗ[R]
      HA.compactCechH (orientationComplex O T.boundary) d)

attribute [local instance] supportEval_iso

def frameValue (hd : d = p) (z : ((virtualRel T R hT).obj (topK f hf)).homology 0) : Prop :=
  let K := topK f hf
    ∀ (y : T.Regular ∅) (g : GA.Foot T.transitions ∅ ∅ y.val (T.base (f 0)))
      (hy : y.val ∉ T.charts.bd ∅),
      HA.relCast R (congrArg (HA.pointH R y) (frame_index T p hd))
        ((eqToHom (GA.chartLine_of_not_bd T ∅ y hy R)).hom
          (e ∅ (f 0) y g (valueAt O T.boundary K (f 0) (mem_topK f hf)
            (zerothMap j K z)) (obsAtom R T.lab ∅))) =
      ((stairSign p).val : R) • HomologicalComplex.homologyMap
        (HA.pairMap R _ _ (regularBase T hr)
          (regularBase_point T hr K (f 0) (mem_topK f hf) y g)) p (topStandard R f hf)


theorem frameValue_eq (hd : d = p)
    (hj : IsRelativeOrientationIdentification T R hT O u e j)
    (r : R) (hb : b 1 = r • obsAtom R T.lab Finset.univ)
    (z : ((virtualRel T R hT).obj (topK f hf)).homology 0)
    (hz : z = relVertexClass T R hT ∅ (topK f hf) p (by rw [empty_shift]; exact sub_eq_zero.mpr hd)
      (HomologicalComplex.homologyMap (inv (supportEval T hr b (topK f hf))) p
        ((r * ((stairSign p).val : R)) • topStandard R f hf))) :
    frameValue f hf T hT hr O e j hd z := by
  rw [hz, ← smul_smul]
  intro y g hy
  let K := topK f hf
  exact (frame_proj_cast T hT hr b O u e j hj K (f 0) (mem_topK f hf) y g hy p hd
    (((stairSign p).val : R) • topStandard R f hf) r hb).trans
      (map_smul (HomologicalComplex.homologyMap
        (HA.pairMap R _ _ (regularBase T hr)
          (regularBase_point T hr K (f 0) (mem_topK f hf) y g)) p).hom _ _)

def readsFrame (hd : d = p) (a : HA.compactCechH (orientationComplex O T.boundary) d) : Prop :=
  let C := stairCover f hf
  let H := virtualRel T R hT
  ∃ w : LinearMap.ker ((HA.CompactCech.compactTotal C (HA.degreeZero H)).d (p : ℤ) (p+1)).hom,
    HEq (readClass f hf j p w) a ∧
    (∀ S : StairTuple p, S.val ≠ stairFaces p p → w.val p S = 0) ∧
    frameValue f hf T hT hr O e j hd (readVertex f hf p rfl w.val)

set_option maxHeartbeats 1600000 in
include hf in
theorem dual_frame_succ {i : ℤ} (T : GA.Atlas X κ (i+1))
    (hT : GA.UnitsAt T.lab R) (hr : T.charts.reg ∅ = Set.univ)
    (b : R ≃ₗ[R] GA.ObsLine T.lab Finset.univ R)
    (O : GA.OrientationSystem X R) (u : GA.NormalProductLaws T R)
    (e : GA.OrientationIdentification T R O)
    (j : HA.KArrow (HA.degreeZero (virtualRel T R hT)) (orientationComplex O T.boundary))
    (q : ((virtualRel T R hT).obj (fullSupport X)).homology (i+1) ≃ₗ[R]
      HA.compactCechH (orientationComplex O T.boundary) (i+1))
    (hd : (i+1) = p)
    (hj : IsRelativeOrientationIdentification T R hT O u e j)
    (hq : VA.comparisonSquare (virtualRel T R hT) (orientationComplex O T.boundary) j (i+1) q) :
    readsFrame f hf T hT hr O e j hd (dualPoint T hT hr q b (f (standardVertices p 0))) := by
  have data := dual_staircase T hT hr q b f hf hd j hq
  refine Exists.elim data fun r h => Exists.elim h fun w hw => ?_
  have hw' : dualPoint T hT hr q b (f (standardVertices p 0)) = readClass f hf j (i+1) w := hw.2.1
  refine (readTransport f hf j (i+1) hd w (fun S => (hw.2.2 S).2)).elim fun w' h' => ?_
  refine ⟨w', h'.1.trans (heq_of_eq hw'.symm),h'.2.1,?_⟩
  exact frameValue_eq f hf T hT hr b O u e j hd hj r hw.1 _ (h'.2.2.trans
    (topVertex f hf T hT hr b hd r (w.val p (stairTop p)) (hw.2.2 (stairTop p)).1))


theorem via_predecessor (P : ℤ → Prop) (h : ∀ i : ℤ, P (i+1)) (k : ℤ) : P k :=
  (sub_add_cancel k 1) ▸ h (k-1)

include hf in
theorem dual_frame (hd : d = p)
    (hj : IsRelativeOrientationIdentification T R hT O u e j)
    (hq : VA.comparisonSquare (virtualRel T R hT) (orientationComplex O T.boundary) j d q) :
    readsFrame f hf T hT hr O e j hd (dualPoint T hT hr q b (f (standardVertices p 0))) := by
  let P := fun k : ℤ => ∀ (A : GA.Atlas X κ k) (a : GA.UnitsAt A.lab R)
      (g : A.charts.reg ∅ = Set.univ) (β : R ≃ₗ[R] GA.ObsLine A.lab Finset.univ R)
      (v : GA.NormalProductLaws A R) (η : GA.OrientationIdentification A R O)
      (j' : HA.KArrow (HA.degreeZero (virtualRel A R a)) (orientationComplex O A.boundary))
      (q' : ((virtualRel A R a).obj (fullSupport X)).homology k ≃ₗ[R]
        HA.compactCechH (orientationComplex O A.boundary) k)
      (hk : k = p),
      IsRelativeOrientationIdentification A R a O v η j' →
      VA.comparisonSquare (virtualRel A R a) (orientationComplex O A.boundary) j' k q' →
      readsFrame f hf A a g O η j' hk (dualPoint A a g q' β (f (standardVertices p 0)))
  have all : ∀ k : ℤ, P k := via_predecessor P fun i A a g β v η j' q' hk =>
    dual_frame_succ f hf A a g β O v η j' q' hk
  exact all d T hT hr b u e j q hd hj hq

end TopFrame
end ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Sign.RegularCase
end

open CategoryTheory CategoryTheory.Limits ImplicitAtlas.Full ImplicitAtlas.Full.SA
open ImplicitAtlas.Full.HA.SmallChains ImplicitAtlas.Full.HA.PointHomology
open scoped TensorProduct
noncomputable section
namespace ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Sign.RegularCase
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 500000

section IntegralChange
open ImplicitAtlas.Full.HA
variable (R : Type) [CommRing R] {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

def extendInt (X : Type) [TopologicalSpace X] (k : ℕ) :
    singularChain ℤ X k →ₗ[ℤ] singularChain R X k :=
  Finsupp.linearCombination ℤ (fun σ : C(Pt k,X) => single R σ 1)

theorem extendInt_single (k : ℕ) (σ : C(Pt k,X)) (a : ℤ) :
    extendInt R X k (single ℤ σ a) = (a : R) • single R σ 1 := by
  change Finsupp.linearCombination ℤ (fun τ : C(Pt k,X) => single R τ 1) (Finsupp.single σ a) = _
  rw [Finsupp.linearCombination_single,Int.cast_smul_eq_zsmul]

theorem extendInt_bd (k : ℕ) (c : singularChain ℤ X (k+1)) :
    extendInt R X k (bd ℤ k c) = bd R k (extendInt R X (k+1) c) := by
  induction c using Finsupp.induction_linear with
  | h0 => simp
  | hadd a b ha hb => rw [map_add,map_add,map_add,map_add,ha,hb]
  | hsingle σ a =>
    change extendInt R X k (bd ℤ k (single ℤ σ a)) =
      bd R k (extendInt R X (k+1) (single ℤ σ a))
    rw [bd_single',extendInt_single,map_smul,bd_single,map_sum,Finset.smul_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [map_smul,extendInt_single,Int.cast_one,one_smul, ← Int.cast_smul_eq_zsmul R,
      Int.cast_mul,Int.cast_pow,Int.cast_neg,Int.cast_one,smul_smul,mul_comm]

theorem extendInt_push (k : ℕ) (f : C(X,Y)) (c : singularChain ℤ X k) :
    extendInt R Y k (push ℤ k f c) = push R k f (extendInt R X k c) := by
  induction c using Finsupp.induction_linear with
  | h0 => simp
  | hadd a b ha hb => rw [map_add,map_add,map_add,map_add,ha,hb]
  | hsingle σ a =>
    change extendInt R Y k (push ℤ k f (single ℤ σ a)) =
      push R k f (extendInt R X k (single ℤ σ a))
    rw [push_single,extendInt_single,extendInt_single,map_smul,push_single]

theorem projected_eq (A : Set X) (k : ℕ) (c : singularChain R X k) :
    ((singularPairProj R A).f k).hom' c = 0 ↔
      ∃ a : singularChain R ↥A k, push R k (⟨Subtype.val,continuous_subtype_val⟩ : C(↥A,X)) a = c := by
  rw [← LinearMap.mem_ker,singularPairProj_ker_eq_range]
  rfl

theorem extendInt_kernel (A : Set X) (k : ℕ) (c : singularChain ℤ X k)
    (h : ((singularPairProj ℤ A).f k).hom' c = 0) :
    ((singularPairProj R A).f k).hom' (extendInt R X k c) = 0 := by
  rw [projected_eq] at h ⊢
  obtain ⟨a,rfl⟩ := h
  exact ⟨extendInt R _ _ a, (extendInt_push R k ⟨Subtype.val,continuous_subtype_val⟩ a).symm⟩

end IntegralChange

section IntegralRelation
open ImplicitAtlas.Full.HA
variable (R : Type) [CommRing R] {X : Type} [TopologicalSpace X]

def ModBoundary (A : Set X) (k : ℕ) (c : singularChain R X k) : Prop :=
  ∃ t : singularChain R X (k+1), ((singularPairProj R A).f k).hom' (c - bd R k t) = 0

theorem extendInt_relation (A : Set X) (k : ℕ) (c : singularChain ℤ X k)
    (h : ModBoundary ℤ A k c) : ModBoundary R A k (extendInt R X k c) := by
  obtain ⟨t,ht⟩ := h
  exact ⟨extendInt R X (k+1) t,by simpa only [map_sub,extendInt_bd] using extendInt_kernel R A k _ ht⟩

theorem class_zero_iff_relation (A : Set X) (k : ℕ) (c : singularChain R X k)
    (z : (singularPair R A).cycles k)
    (hz : ((singularPair R A).iCycles k).hom' z = ((singularPairProj R A).f k).hom' c) :
    ((singularPair R A).homologyπ k).hom' z = 0 ↔ ModBoundary R A k c := by
  let K := singularPair R A
  let P := fun m => ((singularPairProj R A).f m).hom'
  let S := ShortComplex.mk (K.toCycles (k+1) k) (K.homologyπ k)
    (K.toCycles_comp_homologyπ (k+1) k)
  have hS : S.Exact := ShortComplex.exact_of_g_is_cokernel S
    (K.homologyIsCokernel (k+1) k (by simp))
  have he (t : singularChain R X (k+1)) :
      (K.iCycles k).hom' ((K.toCycles (k+1) k).hom' (P (k+1) t)) = P k (bd R k t) :=
    (ConcreteCategory.congr_hom (K.toCycles_i (k+1) k) (P (k+1) t)).trans
      (ConcreteCategory.congr_hom ((singularPairProj R A).comm (k+1) k) t)
  change (K.iCycles k).hom' z = P k c at hz
  constructor
  · intro h
    obtain ⟨a,ha⟩ := (ShortComplex.moduleCat_exact_iff S).mp hS z h
    obtain ⟨t,rfl⟩ := singularPairProj_surjective R A (k+1) a
    refine ⟨t,?_⟩
    change P k _ = 0
    rw [map_sub,← he]
    exact sub_eq_zero.mpr (hz.symm.trans (congrArg (K.iCycles k).hom' ha.symm))
  · rintro ⟨t,ht⟩
    have hy := ht
    change P k _ = 0 at hy
    rw [map_sub,sub_eq_zero] at hy
    have h : z = (K.toCycles (k+1) k).hom' (P (k+1) t) := by
      apply (ModuleCat.mono_iff_injective (K.iCycles k)).mp inferInstance
      exact hz.trans (hy.trans (he t).symm)
    rw [h]
    exact ConcreteCategory.congr_hom (K.toCycles_comp_homologyπ (k+1) k) _

end IntegralRelation

section ProductRepresentative
open ImplicitAtlas.Full.HA
variable (R : Type) [CommRing R] {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

def shuffleForm (p q : ℕ) (σ : C(Pt p,X)) (τ : C(Pt q,Y)) : singularChain R (X × Y) (p+q) :=
  ∑ route : LatticePath p q, single R (shuffleSimplex route σ τ) ((-1 : R)^(p*q+route.invCount))

theorem extendInt_shuffle (p q : ℕ) (σ : C(Pt p,X)) (τ : C(Pt q,Y)) :
    extendInt R _ _ (shuffleForm ℤ p q σ τ) = shuffleForm R p q σ τ := by
  rw [shuffleForm,shuffleForm,map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [extendInt_single,Int.cast_pow,Int.cast_neg,Int.cast_one]
  exact (single_eq_smul R _ _).symm

def Represented (A : Set X) (k : ℕ) (a : (singularPair R A).homology k)
    (c : singularChain R X k) : Prop :=
  ∃ z : (singularPair R A).cycles k,
    ((singularPair R A).homologyπ k).hom z = a ∧
    ((singularPair R A).iCycles k).hom z = ((singularPairProj R A).f k).hom' c

theorem represented_cast (A B : Set X) (h : A = B) (k : ℕ)
    (a : (singularPair R A).homology k) (c : singularChain R X k)
    (ha : Represented R A k a c) :
    Represented R B k (relCast R (congrArg (fun S => (singularPair R S).homology k) h) a) c := by
  subst B
  exact ha

theorem represented_pointCross (l : RelativeShuffleLeibniz R)
    (x : X) (y : Y) (p q : ℕ) (a : pointH R x p) (b : pointH R y q)
    (σ : C(Pt p,X)) (τ : C(Pt q,Y))
    (ha : Represented R {x}ᶜ p a (single R σ 1)) (hb : Represented R {y}ᶜ q b (single R τ 1)) :
    Represented R {(x,y)}ᶜ (p+q) (pointCross R l x y p q (a ⊗ₜ[R] b)) (shuffleForm R p q σ τ) := by
  obtain ⟨u,rfl,hu⟩ := ha
  obtain ⟨v,rfl,hv⟩ := hb
  rw [pointCross_rep]
  refine represented_cast R _ _ (pointShuffleSet x y) _ _ _ ⟨_,rfl,?_⟩
  rw [LocalProduct.shuffleCycle_rep,hu,hv]
  unfold single
  rw [relativeShuffle_apply_single,shuffleForm,map_sum]
  simp only [one_mul]
  rfl

end ProductRepresentative

section Transfer
open ImplicitAtlas.Full.HA
variable (R : Type) [CommRing R] {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

theorem represented_smul_iff (A : Set X) (k : ℕ)
    (a b : (singularPair R A).homology k) (c d : singularChain R X k)
    (ha : Represented R A k a c) (hb : Represented R A k b d) (s : R) :
    a = s • b ↔ ModBoundary R A k (c - s • d) := by
  obtain ⟨z,rfl,hz⟩ := ha
  obtain ⟨w,rfl,hw⟩ := hb
  have he := class_zero_iff_relation R A k (c - s • d) (z - s • w) (by
    change ((singularPair R A).iCycles k).hom (z - s • w) = _
    rw [map_sub,map_smul,hz,hw,map_sub,map_smul])
  change ((singularPair R A).homologyπ k).hom (z - s • w) = 0 ↔ _ at he
  rwa [map_sub,map_smul,sub_eq_zero] at he

theorem represented_zsmul_iff (A : Set X) (k : ℕ)
    (a b : (singularPair R A).homology k) (c d : singularChain R X k)
    (ha : Represented R A k a c) (hb : Represented R A k b d) (s : ℤ) :
    a = s • b ↔ ModBoundary R A k (c - s • d) := by
  rw [← Int.cast_smul_eq_zsmul R,← Int.cast_smul_eq_zsmul R]
  exact represented_smul_iff R A k a b c d ha hb _

theorem represented_transfer (A : Set X) (k : ℕ)
    (a b : (singularPair ℤ A).homology k) (c d : singularChain ℤ X k)
    (ha : Represented ℤ A k a c) (hb : Represented ℤ A k b d)
    (a' b' : (singularPair R A).homology k)
    (ha' : Represented R A k a' (extendInt R X k c)) (hb' : Represented R A k b' (extendInt R X k d))
    (s : ℤ) (h : a = s • b) : a' = (s : R) • b' := by
  rw [represented_smul_iff R A k _ _ _ _ ha' hb']
  have he := extendInt_relation R A k _ ((represented_zsmul_iff ℤ A k a b c d ha hb s).mp h)
  rwa [map_sub,map_zsmul,← Int.cast_smul_eq_zsmul R] at he

theorem represented_push (A : Set X) (B : Set Y) (k : ℕ)
    (f : C(X,Y)) (hf : Set.MapsTo f A B)
    (a : (singularPair R A).homology k) (c : singularChain R X k)
    (ha : Represented R A k a c) :
    Represented R B k (HomologicalComplex.homologyMap (pairMap R _ _ f hf) k a) (push R k f c) := by
  obtain ⟨z,rfl,hz⟩ := ha
  let P := pairMap R _ _ f hf
  refine ⟨HomologicalComplex.cyclesMap P k z,
    (ConcreteCategory.congr_hom (HomologicalComplex.homologyπ_naturality P k) z).symm,?_⟩
  exact (ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i P k) z).trans
    ((congrArg (P.f k).hom hz).trans
      (ConcreteCategory.congr_hom (congrArg (fun m => m.f k) (pairMap_proj R A B f hf)) c))

end Transfer

section ModelCross
open ImplicitAtlas.Full.HA ImplicitAtlas.Full.HA.Impl.LocalCross
variable (R : Type) [CommRing R]

def modelGamma (p : ℕ) : pointH R (0 : VFC.Rn p) p :=
  relCast R (vectorOrientation_eq R p (VFC.Rn p)) (standardGenerator R p)

def modelSimplex (p : ℕ) : C(Pt p,VFC.Rn p) := GenericShuffle.affineSimplex (standardVertices p)

theorem modelGamma_rep (p : ℕ) :
    Represented R {(0 : VFC.Rn p)}ᶜ p (modelGamma R p) (single R (modelSimplex p) 1) := by
  refine ⟨Classical.choose (exists_standardCycle R p),?_,(Classical.choose_spec (exists_standardCycle R p)).1⟩
  unfold modelGamma standardGenerator
  rfl'

theorem modelGamma_basis (p : ℕ) :
    Function.Bijective (fun a : R => a • modelGamma R p) := by
  have trans (V W : ModuleCat.{0} R) (e : V = W) (a : V)
      (ha : Function.Bijective (fun r : R => r • a)) :
      Function.Bijective (fun r : R => r • relCast R e a) := by
    subst W
    exact ha
  exact trans _ _ _ _ (standardGenerator_bijective R p)

def modelCross (l : RelativeShuffleLeibniz R) (p q : ℕ) :
    pointH R ((0 : VFC.Rn p),(0 : VFC.Rn q)) (p+q) :=
  pointCross R l (0 : VFC.Rn p) (0 : VFC.Rn q) p q (modelGamma R p ⊗ₜ[R] modelGamma R q)

theorem modelCross_rep (l : RelativeShuffleLeibniz R) (p q : ℕ) :
    Represented R {((0 : VFC.Rn p),(0 : VFC.Rn q))}ᶜ (p+q) (modelCross R l p q)
      (shuffleForm R p q (modelSimplex p) (modelSimplex q)) :=
  represented_pointCross R l 0 0 p q _ _ _ _ (modelGamma_rep R p) (modelGamma_rep R q)

theorem modelCross_spans (l : RelativeShuffleLeibniz R) (p q : ℕ) :
    Function.Surjective (fun a : R => a • modelCross R l p q) := by
  intro x
  obtain ⟨t,rfl⟩ := (pointCross_origin R l p q).2 x
  induction t using TensorProduct.induction_on with
  | zero => exact ⟨0,by simp⟩
  | tmul s t =>
    obtain ⟨r,hr⟩ := (modelGamma_basis R p).2 s
    obtain ⟨r',hr'⟩ := (modelGamma_basis R q).2 t
    refine ⟨r*r',?_⟩
    change r • modelGamma R p = s at hr
    change r' • modelGamma R q = t at hr'
    rw [← hr,← hr',TensorProduct.smul_tmul_smul,map_smul]
    rfl
  | add s t h g =>
    obtain ⟨r,hr⟩ := h
    obtain ⟨r',hr'⟩ := g
    refine ⟨r+r',?_⟩
    dsimp only at hr hr' ⊢
    rw [add_smul,map_add,hr,hr']

end ModelCross

section UniformCross
open ImplicitAtlas.Full.HA ImplicitAtlas.Full.HA.Impl.LocalCross
open ImplicitAtlas.Full.HA.Impl.ShuffleLeibniz
variable (R : Type) [CommRing R]

theorem span_unit {M : Type} [AddCommGroup M] [Module R M] (a b : M)
    (ha : Function.Surjective (fun r : R => r • a))
    (hb : Function.Bijective (fun r : R => r • b)) :
    ∃ s : Rˣ, a = s.val • b := by
  obtain ⟨s,hs⟩ := hb.2 a
  obtain ⟨t,ht⟩ := ha b
  change s • b = a at hs
  change t • a = b at ht
  have hts : t * s = 1 := hb.1 (by
    change (t*s) • b = (1:R) • b
    rw [← smul_smul,hs,ht,one_smul])
  exact ⟨⟨s,t,(mul_comm _ _).trans hts,hts⟩,hs.symm⟩

variable (p q : ℕ) (f : C(VFC.Rn (p+q),VFC.Rn p × VFC.Rn q))
    (hf : Topology.IsOpenEmbedding f) (h0 : f 0 = (0,0))

def joinedGamma :
    pointH R ((0 : VFC.Rn p),(0 : VFC.Rn q)) (p+q) :=
  pointMap R 0 (0,0) (p+q) f (mapsTo_punctured f hf.injective _ _ h0) (modelGamma R (p+q))

theorem joinedGamma_rep :
    Represented R {((0 : VFC.Rn p),(0 : VFC.Rn q))}ᶜ (p+q) (joinedGamma R p q f hf h0)
      (push R (p+q) f (single R (modelSimplex (p+q)) 1)) :=
  represented_push R _ _ _ f (mapsTo_punctured f hf.injective _ _ h0) _ _ (modelGamma_rep R _)


private theorem basic_product_t2 (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space X] [T2Space Y] : T2Space (X × Y) := inferInstance

private theorem metric_t2 (X : Type) [MetricSpace X] : T2Space X := by
  constructor
  intro x y h
  let d := dist x y / 2
  have hd : 0 < d := half_pos (dist_pos.mpr h)
  refine ⟨Metric.ball x d,Metric.ball y d, Metric.isOpen_ball,Metric.isOpen_ball,
    Metric.mem_ball_self hd,Metric.mem_ball_self hd, Set.disjoint_left.mpr ?_⟩
  intro z hx hy
  have h₁ : dist x z < d := by rw [dist_comm]; exact hx
  have h₂ : dist z y < d := hy
  exact (not_lt_of_ge (dist_triangle x z y)) ((add_lt_add h₁ h₂).trans_eq (add_halves _))

private theorem euclidean_t2 (p : ℕ) : T2Space (VFC.Rn p) :=
  metric_t2 (EuclideanSpace ℝ (Fin p))

private theorem blocks_t2 (p q : ℕ) : T2Space (VFC.Rn p × VFC.Rn q) :=
  @basic_product_t2 (VFC.Rn p) (VFC.Rn q) _ _ (euclidean_t2 p) (euclidean_t2 q)

theorem joinedGamma_basis :
    Function.Bijective (fun r : R => r • joinedGamma R p q f hf h0) := by
  let m := pointMap R 0 (0,0) (p+q) f (mapsTo_punctured f hf.injective _ _ h0)
  have he : (fun r : R => r • joinedGamma R p q f hf h0) =
      m ∘ (fun r : R => r • modelGamma R (p+q)) :=
    funext fun r => (map_smul m r (modelGamma R (p+q))).symm
  rw [he]
  letI : T2Space (VFC.Rn p × VFC.Rn q) := blocks_t2 p q
  have hj : Function.Bijective m := pointMap_bijective R f hf 0 (0,0) h0 (p+q)
    (mapsTo_punctured f hf.injective _ _ h0)
  exact hj.comp (modelGamma_basis R (p+q))

theorem signed_cross (l : RelativeShuffleLeibniz R) :
    ∃ s : Rˣ, modelCross R l p q = s.val • joinedGamma R p q f hf h0 :=
  span_unit R _ _ (modelCross_spans R l p q) (joinedGamma_basis R p q f hf h0)

theorem joinedGamma_integer (s : ℤ) :
    (s : R) • joinedGamma R p q f hf h0 = s • joinedGamma R p q f hf h0 :=
  Int.cast_smul_eq_zsmul R s _

include hf h0 in
theorem uniform_cross :
    ∃ s : ℤˣ, ∀ (S : Type) [CommRing S] (l : RelativeShuffleLeibniz S),
      modelCross S l p q = (s.val : S) • joinedGamma S p q f hf h0 := by
  let l₀ : RelativeShuffleLeibniz ℤ := relativeShuffleLeibniz ℤ
  obtain ⟨s,hs⟩ := signed_cross ℤ p q f hf h0 l₀
  refine ⟨s,?_⟩
  intro S _ l
  refine represented_transfer S _ _ _ _ _ _ (modelCross_rep ℤ l₀ p q)
    (joinedGamma_rep ℤ p q f hf h0) _ _ ?_ ?_ s.val ?_
  · rw [extendInt_shuffle]
    exact modelCross_rep S l p q
  · rw [extendInt_push,extendInt_single,Int.cast_one,one_smul]
    exact joinedGamma_rep S p q f hf h0
  · have he := joinedGamma_integer ℤ p q f hf h0 s.val
    rw [Int.cast_id] at he
    exact hs.trans he

end UniformCross

section OrderedBlocks
open ImplicitAtlas.Full.HA

def blocks {p q k : ℕ} (e : Fin p ⊕ Fin q ≃ Fin k) :
    VFC.Rn k ≃ₜ (VFC.Rn p × VFC.Rn q) where
  toFun x := ((EuclideanSpace.equiv (Fin p) ℝ).symm (fun i => x (e (.inl i))),
    (EuclideanSpace.equiv (Fin q) ℝ).symm (fun j => x (e (.inr j))))
  invFun u := (EuclideanSpace.equiv (Fin k) ℝ).symm
    (fun i => Sum.elim (fun j => u.1 j) (fun j => u.2 j) (e.symm i))
  left_inv x := by
    apply PiLp.ext
    intro i
    obtain ⟨a,rfl⟩ := e.surjective i
    change Sum.elim (fun j => x (e (.inl j))) (fun j => x (e (.inr j))) (e.symm (e a)) = x (e a)
    rw [e.symm_apply_apply]
    cases a <;> rfl
  right_inv u := by
    refine Prod.ext (PiLp.ext (fun i => ?_)) (PiLp.ext (fun i => ?_))
    · change Sum.elim (fun j => u.1 j) (fun j => u.2 j) (e.symm (e (.inl i))) = u.1 i
      rw [e.symm_apply_apply]; rfl
    · change Sum.elim (fun j => u.1 j) (fun j => u.2 j) (e.symm (e (.inr i))) = u.2 i
      rw [e.symm_apply_apply]; rfl
  continuous_toFun := ((EuclideanSpace.equiv (Fin p) ℝ).symm.continuous.comp
    (continuous_pi fun i => (EuclideanSpace.proj (𝕜 := ℝ) (e (.inl i))).continuous)).prod_mk
    ((EuclideanSpace.equiv (Fin q) ℝ).symm.continuous.comp
      (continuous_pi fun j => (EuclideanSpace.proj (𝕜 := ℝ) (e (.inr j))).continuous))
  continuous_invFun := by
    refine (EuclideanSpace.equiv (Fin k) ℝ).symm.continuous.comp (continuous_pi fun i => ?_)
    cases e.symm i with
    | inl j => exact (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp continuous_fst
    | inr j => exact (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp continuous_snd

/-- The section frame puts the p normal coordinates first. The cochain model
uses the q test coordinates first. This permutation is fixed before taking
any coefficient ring. -/
def normalBlocks (p q : ℕ) : VFC.Rn (p+q) ≃ₜ (VFC.Rn p × VFC.Rn q) :=
  blocks (((Equiv.sumComm (Fin p) (Fin q)).trans finSumFinEquiv).trans (finCongr (Nat.add_comm q p)))

theorem normalBlocks_zero (p q : ℕ) : normalBlocks p q 0 = (0,0) := rfl

def crossSign (p q : ℕ) : ℤˣ :=
  Classical.choose (uniform_cross p q (toContinuousMap (normalBlocks p q))
    (normalBlocks p q).isOpenEmbedding (normalBlocks_zero p q))

theorem crossSign_eq (R : Type) [CommRing R] (p q : ℕ) (l : RelativeShuffleLeibniz R) :
    modelCross R l p q = ((crossSign p q).val : R) • joinedGamma R p q
      (toContinuousMap (normalBlocks p q)) (normalBlocks p q).isOpenEmbedding (normalBlocks_zero p q) :=
  Classical.choose_spec (uniform_cross p q (toContinuousMap (normalBlocks p q))
    (normalBlocks p q).isOpenEmbedding (normalBlocks_zero p q)) R l

end OrderedBlocks

open TopologicalSpace Opposite ImplicitAtlas

section Ambient
open CategoryTheory TopologicalSpace Opposite
open ImplicitAtlas.Full.SA
variable {X Y R : Type} [TopologicalSpace X] [TopologicalSpace Y] [CommRing R] {p : ℕ}

/-- An extension needs no global retraction, only the separation relations of the labels. -/
structure AmbientOpens (Y : Type) [TopologicalSpace Y] (p : ℕ) where
  set : OpenLabel p → Opens Y
  covers : ∀ y : Y, ∃ a, y ∈ set a
  exterior : Disjoint (set none : Set Y) (set (some none) : Set Y)
  opposite : ∀ j : Fin p, Disjoint (set (some (some (j,false))) : Set Y)
      (set (some (some (j,true))) : Set Y)

variable (V : AmbientOpens Y p)

def AmbientOpens.marked : Opens Y :=
  ⨆ a : {a : OpenLabel p // a ≠ some none}, V.set a.val

theorem AmbientOpens.mem_marked (y : Y) :
    y ∈ V.marked ↔ ∃ a : OpenLabel p, a ≠ some none ∧ y ∈ V.set a := by
  simp [AmbientOpens.marked,TopologicalSpace.Opens.mem_iSup]

def AmbientOpens.pair : PairCover Y V.marked where
  cover := ⟨OpenLabel p,V.set,V.covers⟩
  sub := {a | a ≠ some none}
  sub_le a ha y hy := (V.mem_marked y).mpr ⟨a,ha,hy⟩
  sub_covers y := (V.mem_marked y).mp

theorem AmbientOpens.boundary (t : Fin (p+2) → OpenLabel p)
    (x : Y) (hx : ∀ k, x ∈ V.set (t k)) :
    ∑ i : Fin (p+2), (-1 : ℤ)^i.val * stairWeight p (t ∘ i.succAbove) = 0 := by
  by_cases ha : ∃ k, t k = some none
  · obtain ⟨k,hk⟩ := ha
    have hne (j : Fin (p+2)) : t j ≠ none := by
      intro hj
      exact Set.disjoint_left.mp (V.exterior) (show x ∈ V.set none by
        rw [← hj]; exact hx j) (show x ∈ V.set (some none) by rw [← hk]; exact hx k)
    let v := fun j => (t j).join
    have hv (j : Fin (p+2)) : t j = some (v j) := by
      unfold v
      cases h : t j with
      | none => exact (hne j h).elim
      | some a => rfl
    have he (i : Fin (p+2)) : stairWeight p (t ∘ i.succAbove) =
        (halfSpaceMatrix p (v ∘ i.succAbove)).det := by
      unfold stairWeight
      rw [if_pos (show ∀ j, (t ∘ i.succAbove) j ≠ none from fun j => hne (i.succAbove j))]
      rfl
    simp only [he]
    apply halfSpace_boundary_det p v
    intro k m j hk hm
    have h₁ := hx k
    have h₂ := hx m
    rw [hv k,hk] at h₁
    rw [hv m,hm] at h₂
    exact Set.disjoint_left.mp (V.opposite j) h₁ h₂
  · push_neg at ha
    exact Finset.sum_eq_zero fun i _ => by rw [stairWeight_zero (t ∘ i.succAbove) (fun j => ha (i.succAbove j)), mul_zero]

theorem AmbientOpens.core (t : Fin (p+1) → OpenLabel p) (ht : stairWeight p t ≠ 0) :
    HA.cechPatch V.pair.cover t ≤ V.set (some none) := by
  have h : ∃ k, t k = some none := by
    by_contra! h
    exact ht (stairWeight_zero t h)
  obtain ⟨k,hk⟩ := h
  intro y hy
  exact hk ▸ (show y ∈ V.set (t k) from hy k)

variable (G : HA.OpenModule R Y) (z : G.obj (V.set (some none)))

theorem AmbientOpens.cocycle (hG : ∀ U : Opens Y, IsEmpty ↥U → Subsingleton (G.obj U)) :
    supportedWeight G V.pair.cover _ z (stairWeight p) ∈ relCocycles G V.pair p := by
  refine ⟨supportedWeight_closed G V.pair.cover _ z (stairWeight p) hG V.core
    (fun t ht => stairWeight_repeat t ht) (fun σ t => stairWeight_perm t σ)
    (fun t x hx => V.boundary t x hx),?_⟩
  intro t ht
  exact supportedWeight_zero G V.pair.cover _ z (stairWeight p) t (stairWeight_zero t ht)


theorem ambient_forget (hG : ∀ U : Opens Y, IsEmpty ↥U → Subsingleton (G.obj U)) :
    let c := supportedWeight G V.pair.cover _ z (stairWeight p)
    relPull (ContinuousMap.id Y) (A := ⊥) (A' := V.marked) (fun _ h => h.elim)
      (idCoeff G) p (relClass G V.marked p V.pair c (V.cocycle G z hG)) =
      relClass G ⊥ p (markNone V.pair.cover) c
        ⟨(V.cocycle G z hG).1,fun _ h => (h 0).elim⟩ := by
  intro c
  let m : PairCoverMap (ContinuousMap.id Y) V.pair (markNone V.pair.cover) :=
    ⟨id,fun _ _ h => h,fun _ h => h.elim⟩
  rw [pull_on_pair _ _ _ m]
  have he : m.pull (idCoeff G) p c = c := funext fun t => G.res_self_apply _ _
  exact congrArg Submodule.Quotient.mk (Subtype.ext
    (congrArg (relIn G ⊥ p (markNone V.pair.cover)) he))

variable [T2Space X] [CompactSpace X]
    (f : C(VFC.Rn p, X)) (hf : Topology.IsOpenEmbedding f) (i : C(X,Y))
    (hi : ∀ a, stairOpens f hf a ≤ preOpen i (V.set a))
    (F : HA.OpenModule R X) (ψ : G.Hom (HA.directOpen i F))

include hi in
def ambientMap : PairCoverMap i (markNone V.pair.cover) (markNone (stairOpenCover f hf).cover) :=
  ⟨id,hi,fun _ h => h.elim⟩

omit [CompactSpace X] in
def anchorPull : F.obj (stairOpens f hf (some none)) :=
  (F.res _ _ (hi (some none))).hom ((ψ.app (op (V.set (some none)))).hom z)

include hi in
theorem ambient_pull :
    (ambientMap V f hf i hi).pull ψ p (supportedWeight G V.pair.cover _ z (stairWeight p)) =
      supportedWeight F (stairOpenCover f hf).cover _ (anchorPull V G z f hf i hi F ψ)
        (stairWeight p) := by
  funext t
  let D := HA.cechPatch (stairOpenCover f hf).cover t
  let D' := HA.cechPatch V.pair.cover t
  have hD : D ≤ preOpen i D' := fun _ hx j => hi _ (hx j)
  change (F.res _ _ hD).hom ((ψ.app (op D')).hom
    (supportedWeight G V.pair.cover _ z (stairWeight p) t)) = _
  by_cases ht : stairWeight p t = 0
  · simp [supportedWeight,ht]
  rw [supportedWeight,dif_pos (V.core t ht),supportedWeight,
    dif_pos (stairWeight_core f hf t ht),map_zsmul,map_zsmul,coeff_res i ψ]
  unfold anchorPull
  rw [F.res_res_apply,F.res_res_apply]

omit [T2Space X] [CompactSpace X] in
theorem ambient_eq {U : HA.OpenCechCover X}
    {a b : HA.CechCochains F U p} {ha : a ∈ HA.cechCocycles F U p}
    {hb : b ∈ HA.cechCocycles F U p} (h : a = b) :
    HA.CompactCech.openClass F U p a ha = HA.CompactCech.openClass F U p b hb := by
  subst b
  rfl

include hi in
theorem ambient_open (hG : ∀ U : Opens Y, IsEmpty ↥U → Subsingleton (G.obj U))
    (hF : HA.OpenSheafCondition F) :
    let c := supportedWeight G V.pair.cover _ z (stairWeight p)
    let a := relClass G ⊥ p (markNone V.pair.cover) c
      ⟨(V.cocycle G z hG).1,fun _ h => (h 0).elim⟩
    let b := anchorPull V G z f hf i hi F ψ
    toOpenCechH F ⊥ p (relPull i (A := ⊥) (A' := ⊥) (fun _ h => h) ψ p a) =
      HA.CompactCech.openClass F (stairOpenCover f hf).cover p
        (supportedWeight F (stairOpenCover f hf).cover _ b (stairWeight p))
        (stair_cocycle f hf F b hF).1 := by
  intro c a b
  unfold a
  rw [pull_on_pair i _ ψ (ambientMap V f hf i hi),Data.toOpenCechH_relClass]
  unfold c b
  exact ambient_eq F (ambient_pull V G z f hf i hi F ψ)

end Ambient

section ExtGeometry
open TopologicalSpace ImplicitAtlas.Full.SA
variable {X B : Type} [TopologicalSpace X] [TopologicalSpace B] [T2Space X]
    [CompactSpace X] {p : ℕ} (i : C(X,B)) (f : C(VFC.Rn p, X)) (hf : Topology.IsOpenEmbedding f)
    (U W D : Opens B) (route : C(W,X))

omit [T2Space X] [CompactSpace X] in
def patchPull (A : Opens X) : Opens B :=
  ⟨Subtype.val '' (preOpen route A : Set W), W.2.isOpenMap_subtype_val _ (preOpen route A).2⟩

omit [T2Space X] [CompactSpace X] in
theorem mem_patchPull (A : Opens X) (x : B) :
    x ∈ patchPull W route A ↔ ∃ h : x ∈ W, route ⟨x,h⟩ ∈ A := by
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact ⟨y.2,hy⟩
  · rintro ⟨h,h'⟩
    exact ⟨⟨x,h⟩,h',rfl⟩

include hf in
def patchOutside : Opens B :=
  U ⊓ (⟨(closure (D : Set B))ᶜ,isClosed_closure.isOpen_compl⟩ ⊔
    patchPull W route (stairOpens f hf none))

include hf in
def patchDomain : Opens B := D ⊔ patchOutside f hf U W D route

include hf in
def patchSet : OpenLabel p → Opens (patchDomain f hf U W D route)
  | none => preOpen (openIncl _) (patchOutside f hf U W D route)
  | some none => preOpen (openIncl _) (D ⊓ patchPull W route (stairOpens f hf (some none)))
  | some (some a) => preOpen (openIncl _) (patchPull W route (stairOpens f hf (some (some a))))

variable (hW : W ≤ U) (hD : closure (D : Set B) ⊆ W)
    (hbox : ∀ v ∈ stairBox p (5/2), i (f v) ∈ D)
    (hU : ∀ x, i x ∈ U) (hchart : ∀ v, i (f v) ∈ W)
    (hπ : ∀ x (h : i x ∈ W), route ⟨i x,h⟩ = x)

omit [CompactSpace X] in
include hf hD hW in
theorem patch_le : patchDomain f hf U W D route ≤ U :=
  sup_le (fun _ hx => hW (hD (subset_closure hx))) inf_le_left

omit [CompactSpace X] in
include hf hD hU hbox hπ in
theorem patch_zeros (x : X) : i x ∈ patchDomain f hf U W D route := by
  by_cases h : x ∈ f '' stairBox p (5/2)
  · obtain ⟨v,hv,rfl⟩ := h
    exact Or.inl (hbox v hv)
  refine Or.inr ⟨hU x,?_⟩
  by_cases hz : i x ∈ closure (D : Set B)
  · refine Or.inr ((mem_patchPull W route _ _).mpr ⟨hD hz,?_⟩)
    rw [hπ]
    exact h
  exact Or.inl hz

include hf hD hW in
def patchCover : AmbientOpens (patchDomain f hf U W D route) p where
  set := patchSet f hf U W D route
  covers := by
    intro y
    rcases y.2 with hy|hy
    · have h := hD (subset_closure hy)
      obtain ⟨a,ha⟩ := (stairOpenCover f hf).cover.covers (route ⟨y.1,h⟩)
      change OpenLabel p at a
      change route ⟨y.1,h⟩ ∈ stairOpens f hf a at ha
      refine ⟨a,?_⟩
      have ht := (mem_patchPull W route (stairOpens f hf a) y.1).mpr ⟨h,ha⟩
      rcases a with _|(_|a)
      · exact ⟨hW h,Or.inr ht⟩
      · exact ⟨hy,ht⟩
      · exact ht
    · exact ⟨none,hy⟩
  exterior := by
    apply Set.disjoint_left.mpr
    intro y hy hz
    obtain ⟨hd,hz'⟩ := show y.val ∈ D ⊓ patchPull W route (stairOpens f hf (some none)) from hz
    obtain ⟨h,hc⟩ := (mem_patchPull W route _ _).mp hz'
    rcases (show y.val ∈ patchOutside f hf U W D route from hy).2 with ho|ho
    · exact ho (subset_closure hd)
    · obtain ⟨_,he⟩ := (mem_patchPull W route _ _).mp ho
      exact Set.disjoint_left.mp (stairOpen_disjoint f hf) he hc
  opposite := by
    intro j
    apply Set.disjoint_left.mpr
    intro y hy hz
    obtain ⟨_,h⟩ := (mem_patchPull W route (stairOpens f hf (some (some (j,false)))) y.val).mp hy
    obtain ⟨_,h'⟩ := (mem_patchPull W route (stairOpens f hf (some (some (j,true)))) y.val).mp hz
    exact Set.disjoint_left.mp (stairOpen_opposite f hf j) h h'

include hf hD hW hU hbox hπ hchart in
theorem patch_restrict (j : C(X,patchDomain f hf U W D route)) (hj : ∀ x, (j x).val = i x)
    (a : OpenLabel p) (x : X) :
    j x ∈ (patchCover f hf U W D route hW hD).set a ↔ x ∈ stairOpens f hf a := by
  have eq (V : Opens X) : (j x).val ∈ patchPull W route V ↔ i x ∈ W ∧ x ∈ V := by
    rw [hj,mem_patchPull]
    exact ⟨fun ⟨h,hy⟩ => ⟨h,hπ x h ▸ hy⟩,fun ⟨h,hy⟩ => ⟨h,by rw [hπ]; exact hy⟩⟩
  rcases a with _|(_|a)
  · change (j x).val ∈ U ∧ ((j x).val ∉ closure (D : Set B) ∨
        (j x).val ∈ patchPull W route (stairOpens f hf none)) ↔ _
    rw [eq,hj]
    constructor
    · rintro ⟨_,h|⟨_,h⟩⟩
      · rintro ⟨v,hv,rfl⟩
        exact h (subset_closure (hbox v hv))
      exact h
    · intro h
      refine ⟨hU x,?_⟩
      by_cases hz : i x ∈ closure (D : Set B)
      · exact Or.inr ⟨hD hz,h⟩
      exact Or.inl hz
  · change (j x).val ∈ D ∧ (j x).val ∈ patchPull W route (stairOpens f hf (some none)) ↔ _
    rw [eq,hj]
    refine ⟨fun h => h.2.2, fun h => ⟨?_,?_,h⟩⟩
    · obtain ⟨v,hv,rfl⟩ := h
      exact hbox v fun k => ⟨(hv k).1.le,(hv k).2.le⟩
    · obtain ⟨v,_,rfl⟩ := h
      exact hchart v
  · change (j x).val ∈ patchPull W route (stairOpens f hf (some (some a))) ↔ _
    rw [eq]
    refine ⟨fun h => h.2, fun h => ⟨?_,h⟩⟩
    rcases a with ⟨k,_|_⟩ <;> obtain ⟨v,_,rfl⟩ := h <;> exact hchart v

include hf hD hW hU hbox hπ hchart in
theorem patch_marked (j : C(X,patchDomain f hf U W D route)) (hj : ∀ x, (j x).val = i x)
    (x : X) :
    j x ∈ (patchCover f hf U W D route hW hD).marked ↔ x ≠ f (standardVertices p 0) := by
  rw [AmbientOpens.mem_marked]
  have e := fun a => patch_restrict i f hf U W D route hW hD hbox hU hchart hπ j hj a x
  constructor
  · rintro ⟨a,ha,h⟩
    exact (stairOpenCover f hf).sub_le a ha ((e a).mp h)
  · intro h
    obtain ⟨a,ha,h'⟩ := (stairOpenCover f hf).sub_covers x h
    exact ⟨a,ha,(e a).mpr h'⟩

end ExtGeometry

section ShrinkGeometry
open TopologicalSpace ImplicitAtlas.Full.SA
variable {X B : Type} [TopologicalSpace X] [TopologicalSpace B] [T2Space B] [NormalSpace B]
    {p : ℕ} (i : C(X,B)) (f : C(VFC.Rn p, X))

theorem patch_shrink (W : Opens B) (h : ∀ v, i (f v) ∈ W) :
    ∃ D : Opens B, closure (D : Set B) ⊆ W ∧ ∀ v ∈ stairBox p (5/2), i (f v) ∈ D := by
  let K := (i.comp f) '' stairBox p (5/2)
  have hK : IsClosed K := ((stairBox_compact p _).image (i.comp f).continuous).isClosed
  have hw : K ⊆ W := by
    rintro _ ⟨v,_,rfl⟩
    exact h v
  obtain ⟨S,ho,hS,hc⟩ := normal_exists_closure_subset hK W.2 hw
  exact ⟨⟨S,ho⟩,hc,fun v hv => hS ⟨v,hv,rfl⟩⟩

end ShrinkGeometry

section AnchorRestriction
open TopologicalSpace Opposite Bundle
open scoped Manifold ContDiff Topology TensorProduct
open ImplicitAtlas.Full.SA ImplicitAtlas.Full.VA ImplicitAtlas.Full.HA.CompactCech
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 900000

variable (R : Type) [CommRing R] {B : Type} [TopologicalSpace B] [T2Space B] {n r : ℕ}
  [ChartedSpace (VFC.Rn n) B] [IsManifold 𝓘(ℝ, VFC.Rn n) ∞ B]
  {E : B → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace (VFC.Rn r) E)] [∀ x, TopologicalSpace (E x)]
  [FiberBundle (VFC.Rn r) E] [VectorBundle ℝ (VFC.Rn r) E]
  [ContMDiffVectorBundle ∞ (VFC.Rn r) E 𝓘(ℝ, VFC.Rn n)]
  (s : VFC.Sec n r E) [CompactSpace ↥(VFC.zeros s)]
  (O : GA.OrientationSystem ↥(VFC.zeros s) R) (θ : FibreComparison R s O)


variable {p : ℕ} (U : Opens B) (hU : ∀ x : ↥(VFC.zeros s), x.val ∈ U)
    (V : AmbientOpens U p)
    (σ : homFamilies R n r (E := E) (openIncl U) (V.set (some none)))

omit [T2Space B] [ContMDiffVectorBundle ∞ (VFC.Rn r) E 𝓘(ℝ, VFC.Rn n)] in
theorem hom_empty (W : Opens U) (hW : IsEmpty ↥W) :
    Subsingleton ((homOrientation R n r (E := E) (openIncl U)).obj W) :=
  ⟨fun _ _ => Subtype.ext (funext fun z => (hW.false z).elim)⟩

variable (f : C(VFC.Rn p,↥(VFC.zeros s))) (hf : Topology.IsOpenEmbedding f)
    (hi : ∀ a, stairOpens f hf a ≤ preOpen (zerosInto s U hU) (V.set a))
    (ψ : (homOrientation R n r (E := E) (openIncl U)).Hom
      (HA.directOpen (zerosInto s U hU) O.openModule))
    (hψ : IsComparisonHom R s O θ U hU ψ)

def anchorClass : RelCechH (homOrientation R n r (E := E) (openIncl U)) V.marked p :=
  relClass _ _ _ V.pair _ (V.cocycle (homOrientation R n r (E := E) (openIncl U)) σ
    (hom_empty R (n := n) (r := r) (E := E) U))

include hi hψ in
theorem anchor_restriction {ι : Type} [DecidableEq ι] (A : SectionDataAtlas s ι)
    (Φ : HA.openCechH O.openModule p →ₗ[R]
      HA.CompactCech.compactCechH (HA.CompactCech.moduleKComplex
        (HA.alphaToCompact O.openModule)) (p : ℤ))
    (hΦ : HA.CompactCech.IsOpenCompactComparison O.openModule p Φ)
    {F : HA.KComplex R ↥(VFC.zeros s)}
    (j : HA.KArrow (HA.degreeZero F) (orientationComplex O A.toGA.boundary))
    (w : LinearMap.ker ((HA.CompactCech.compactTotal (stairCover f hf)
      (HA.degreeZero F)).d (p : ℤ) (p+1)).hom)
    (hw : ∀ S : StairTuple p, S.val ≠ stairFaces p p → w.val p S = 0)
    (hx : f 0 ∈ ((stairCover f hf).overlap (stairTop p).val).1)
    (he : θ (f 0) (valueAt O A.toGA.boundary _ (f 0) hx
      (zerothMap j _ (coeffAt (stairCover f hf) w.val (stairTop p)))) =
      σ.1 ⟨zerosInto s U hU (f 0),hi _ (stairTop_inside f hf hx)⟩) :
    IsRestriction R s A O U hU p ψ Φ
      (relPull (ContinuousMap.id U) (A := ⊥) (A' := V.marked) (fun _ h => h.elim)
        (idCoeff _) p (anchorClass R (E := E) U V σ))
      ((HA.CompactCech.refinementRelations (orientationComplex O A.toGA.boundary) (p : ℤ)).mkQ
        (HA.CompactCech.coverIn _ (p : ℤ) (stairCover f hf)
          ((HomologicalComplex.homologyMap (HA.CompactCech.cechCoeffMap (stairCover f hf) j) p).hom
            (ImplicitAtlas.Full.XP.CechAlpha.hcl _ p w)))) := by
  let G := homOrientation R n r (E := E) (openIncl U)
  let hG := hom_empty R (n := n) (r := r) (E := E) U
  let b := anchorPull V G σ f hf (zerosInto s U hU) hi O.openModule ψ
  unfold IsRestriction anchorClass
  rw [ambient_forget V G σ hG,ambient_open V G σ f hf (zerosInto s U hU) hi O.openModule ψ hG O.sheaf]
  apply stairPhi_value O A.toGA.boundary f hf j b w O.sheaf Φ hΦ hw hx
  apply (θ (f 0)).injective
  unfold b anchorPull
  rw [HA.openGerm_res,hψ]
  exact he

end AnchorRestriction

section SupportedOrder
open ImplicitAtlas.Full.XP.CechOpenBasics Data
open scoped Classical

/-- A linear order with a specified initial segment. -/
def Initial {I : Type} (S : Set I) (o : LinearOrder I) : Prop :=
  ∀ i j : I, i ≤ j → j ∈ S → i ∈ S

theorem merge_initial {I J : Type} (S : Set I) (T : Set J) (l r : LinearOrder I)
    (hl : Initial S l) (hr : Initial S r) (t : LinearOrder J) (a b : I → J)
    (ha : ∀ i, a i ∈ T ↔ i ∈ S) (hb : ∀ i, b i ∈ T ↔ i ∈ S)
    (ht : @StrictMono I J l.toPreorder t.toPreorder a)
    (ht' : @StrictMono I J r.toPreorder t.toPreorder b) :
    ∃ (o : LinearOrder J), Initial T o ∧
      @StrictMono I J l.toPreorder o.toPreorder a ∧
      @StrictMono I J r.toPreorder o.toPreorder b := by
  let k := fun i : J => if i ∈ T then (0 : ℕ) else 1
  let f := fun i => toLex (k i,i)
  have hi : Function.Injective f := fun _ _ h => congrArg (fun z => (ofLex z).2) h
  refine ⟨LinearOrder.lift' f hi,?_,?_,?_⟩
  · intro i j hij hj
    have hk : k i ≤ k j :=
      (Prod.Lex.le_iff.mp (show f i ≤ f j from hij)).elim le_of_lt (fun h => le_of_eq h.1)
    by_contra hn
    simp [k,hn,hj] at hk
  · intro i j hij
    change f (a i) < f (a j)
    apply Prod.Lex.lt_iff.mpr
    have e := ht hij
    by_cases hj : a j ∈ T
    · exact Or.inr ⟨(if_pos ((ha i).mpr (hl i j (@le_of_lt _ l.toPreorder i j hij)
        ((ha j).mp hj)))).trans (if_pos hj).symm,e⟩
    by_cases hi' : a i ∈ T
    · exact Or.inl (show k (a i) < k (a j) by simp [k,hi',hj])
    exact Or.inr ⟨(if_neg hi').trans (if_neg hj).symm,e⟩
  · intro i j hij
    change f (b i) < f (b j)
    apply Prod.Lex.lt_iff.mpr
    have e := ht' hij
    by_cases hj : b j ∈ T
    · exact Or.inr ⟨(if_pos ((hb i).mpr (hr i j (@le_of_lt _ r.toPreorder i j hij)
        ((hb j).mp hj)))).trans (if_pos hj).symm,e⟩
    by_cases hi' : b i ∈ T
    · exact Or.inl (show k (b i) < k (b j) by simp [k,hi',hj])
    exact Or.inr ⟨(if_neg hi').trans (if_neg hj).symm,e⟩

theorem double_initial {I : Type} (S : Set I) (l r : LinearOrder I)
    (hl : Initial S l) (hr : Initial S r) :
    ∃ (o : LinearOrder (I ⊕ₗ I)),
      Initial {i | Sum.elim id id (ofLex i) ∈ S} o ∧
      @StrictMono I (I ⊕ₗ I) l.toPreorder o.toPreorder (fun i : I => toLex (Sum.inl i : I ⊕ I)) ∧
      @StrictMono I (I ⊕ₗ I) r.toPreorder o.toPreorder (fun i : I => toLex (Sum.inr i : I ⊕ I)) := by
  obtain ⟨t,ht,ht'⟩ := sum_orders l r
  exact merge_initial S _ l r hl hr t _ _ (fun _ => Iff.rfl) (fun _ => Iff.rfl) ht ht'

variable {X R : Type} [TopologicalSpace X] [CommRing R]
    {F G H : HA.OpenModule R X}
    (pair : ∀ U : Opens X, F.obj U →ₗ[R] G.obj U →ₗ[R] H.obj U)
    {p q m : ℕ} (hm : p + q = m)
    (hpair : ∀ (U W : Opens X) (h : W ≤ U) (x : F.obj U) (y : G.obj U),
      (H.res U W h).hom (pair U x y) = pair W ((F.res U W h).hom x) ((G.res U W h).hom y))
    {A : Opens X} (V : PairCover X A) (S : Set V.cover.ι)
    (a : HA.CechCochains F V.cover p) (ha : a ∈ HA.cechCocycles F V.cover p)
    (hs : a ∈ relVanishing F V.cover S p)
    (b : HA.CechCochains G V.cover q) (hb : b ∈ HA.cechCocycles G V.cover q)
    (ht : b ∈ relVanishing G V.cover (V.sub \ S) q)

include hpair ha hs hb ht in
theorem union_mem (o : LinearOrder V.cover.ι) (ho : Initial S o) :
    cupAlt pair V.cover hm a b ∈ relCocycles H V m := by
  refine ⟨⟨cupAlt_mem _ _ _ _ _,cupAlt_cocycle pair V.cover hm a b hpair ha.2 hb.2⟩,?_⟩
  intro t hu
  exact cup_union_vanish pair hm V.cover ho a b hs ht t fun i =>
    or_iff_not_imp_left.mpr fun h => ⟨hu i,h⟩

def union_class (o : LinearOrder V.cover.ι) (ho : Initial S o) : RelCechH H A m :=
  relClass H A m V _ (union_mem pair hm hpair V S a ha hs b hb ht o ho)

include ha hs hb ht hpair in
theorem union_order (l r : LinearOrder V.cover.ι) (hl : Initial S l) (hr : Initial S r) :
    union_class pair hm hpair V S a ha hs b hb ht l hl =
      union_class pair hm hpair V S a ha hs b hb ht r hr := by
  obtain ⟨o,ho,hl',hr'⟩ := double_initial S l r hl hr
  letI : LinearOrder (doubleCover V).cover.ι := o
  let k := foldOpen V
  let T : Set (doubleCover V).cover.ι := {i | k.toFun i ∈ S}
  let x := k.pull (idCoeff F) p a
  let y := k.pull (idCoeff G) q b
  have ha' : a ∈ relCocycles F V.forget p := ⟨ha,fun _ h => (h 0).elim⟩
  have hb' : b ∈ relCocycles G V.forget q := ⟨hb,fun _ h => (h 0).elim⟩
  have hx : x ∈ HA.cechCocycles F (doubleCover V).cover p :=
    (k.pull_cocycles (idCoeff F) p a ha').1
  have hy : y ∈ HA.cechCocycles G (doubleCover V).cover q :=
    (k.pull_cocycles (idCoeff G) q b hb').1
  have hx' : x ∈ relVanishing F (doubleCover V).cover T p := by
    intro t h
    change (F.res _ _ _).hom (a (k.toFun ∘ t)) = 0
    rw [hs (k.toFun ∘ t) h,map_zero]
  have hy' : y ∈ relVanishing G (doubleCover V).cover ((doubleCover V).sub \ T) q := by
    intro t h
    change (G.res _ _ _).hom (b (k.toFun ∘ t)) = 0
    rw [ht (k.toFun ∘ t) h,map_zero]
  let c := cupAlt pair (doubleCover V).cover hm x y
  have hc : c ∈ relCocycles H (doubleCover V) m :=
    union_mem pair hm hpair (doubleCover V) T x hx hx' y hy hy' o ho
  have e (s : LinearOrder V.cover.ι) (h₀ : Initial S s) (i : Bool)
      (h : StrictMono (copyCover V i).toFun) :
      union_class pair hm hpair V S a ha hs b hb ht s h₀ =
        relClass H A m (doubleCover V) c hc := by
    letI : LinearOrder V.forget.cover.ι := s
    letI : LinearOrder (doubleCover V.forget).cover.ι := o
    rw [← relClass_pull (copyCover V i) c hc]
    cases i
    · exact congrArg Submodule.Quotient.mk (Subtype.ext (congrArg (relIn H A m V)
        (copy_cup pair hm hpair V.forget a ha' b hb' false h).symm))
    · exact congrArg Submodule.Quotient.mk (Subtype.ext (congrArg (relIn H A m V)
        (copy_cup pair hm hpair V.forget a ha' b hb' true h).symm))
  exact (e l hl false hl').trans (e r hr true hr').symm

variable {W : PairCover X A} (g : PairCoverMap (ContinuousMap.id X) V W)

include hs in
theorem union_pull_left :
    g.pull (idCoeff F) p a ∈ relVanishing F W.cover (g.toFun ⁻¹' S) p := by
  intro t h
  change (F.res _ _ _).hom (a (g.toFun ∘ t)) = 0
  rw [hs (g.toFun ∘ t) h,map_zero]

include ht in
theorem union_pull_right :
    g.pull (idCoeff G) q b ∈ relVanishing G W.cover (W.sub \ (g.toFun ⁻¹' S)) q := by
  intro t h
  change (G.res _ _ _).hom (b (g.toFun ∘ t)) = 0
  rw [ht (g.toFun ∘ t) (fun i => ⟨g.maps_sub _ (h i).1,(h i).2⟩),map_zero]

theorem open_pull_mem {L : HA.OpenModule R X} {k : ℕ} {c : HA.CechCochains L V.cover k}
    (hc : c ∈ HA.cechCocycles L V.cover k) :
    g.pull (idCoeff L) k c ∈ HA.cechCocycles L W.cover k :=
  ((forgetMap V g).pull_cocycles (idCoeff L) k c ⟨hc,fun _ h => (h 0).elim⟩).1

include ha hs hb ht hpair in
theorem union_refine (l : LinearOrder V.cover.ι) (r : LinearOrder W.cover.ι)
    (hl : Initial S l) (hr : Initial (g.toFun ⁻¹' S) r) :
    union_class pair hm hpair V S a ha hs b hb ht l hl =
      union_class pair hm hpair W (g.toFun ⁻¹' S) _ (open_pull_mem V g ha)
        (union_pull_left V S a hs g) _ (open_pull_mem V g hb) (union_pull_right V S b ht g) r hr := by
  obtain ⟨s,hg⟩ := order_refinement g.toFun
  have h₀ : Initial (g.toFun ⁻¹' S) s := fun _ _ h h' => hl _ _ (hg h) h'
  rw [union_order pair hm hpair W _ _ _ _ _ _ _ r s hr h₀]
  unfold union_class
  rw [← relClass_pull g]
  have ha' : a ∈ relCocycles F V.forget p := ⟨ha,fun _ h => (h 0).elim⟩
  have hb' : b ∈ relCocycles G V.forget q := ⟨hb,fun _ h => (h 0).elim⟩
  letI : LinearOrder V.forget.cover.ι := l
  letI : LinearOrder W.forget.cover.ι := s
  exact congrArg Submodule.Quotient.mk (Subtype.ext (congrArg (relIn H A m W)
    (cup_refine_mono pair hm hpair V.forget a ha' b hb' (forgetMap V g) hg)))

end SupportedOrder
section SupportedExact

open ImplicitAtlas.Full.XP.CechOpenBasics Data
variable {X R : Type} [TopologicalSpace X] [CommRing R]
    {F G H : HA.OpenModule R X}
    (pair : ∀ U : Opens X, F.obj U →ₗ[R] G.obj U →ₗ[R] H.obj U)
    {p q m : ℕ} (hm : p + q = m)
    (hpair : ∀ (U W : Opens X) (h : W ≤ U) (x : F.obj U) (y : G.obj U),
      (H.res U W h).hom (pair U x y) = pair W ((F.res U W h).hom x) ((G.res U W h).hom y))
    {A : Opens X} (V : PairCover X A) [o : LinearOrder V.cover.ι] (S : Set V.cover.ι)
    (ho : Initial S o)
    (a : HA.CechCochains F V.cover p) (b : HA.CechCochains G V.cover q)

variable {D : Opens X} (hD : ∀ i ∈ S, V.cover.set i ≤ D)
    (hS : ∀ x ∈ D, ∃ i ∈ S, x ∈ V.cover.set i)

def unionCover : PairCover X (D ⊔ A) where
  cover := V.cover
  sub := S ∪ V.sub
  sub_le := by
    intro i hi x hx
    rcases hi with h|h
    · exact Or.inl (hD i h hx)
    exact Or.inr (V.sub_le i h hx)
  sub_covers := by
    intro x hx
    rcases hx with h|h
    · obtain ⟨i,hi,hx⟩ := hS x h
      exact ⟨i,Or.inl hi,hx⟩
    obtain ⟨i,hi,hx⟩ := V.sub_covers x h
    exact ⟨i,Or.inr hi,hx⟩

include hpair ho in
theorem union_exact (ha : a ∈ HA.cechCocycles F V.cover p) (hs : a ∈ relVanishing F V.cover S p)
    (hb : b ∈ relCoboundaries G V q) : cupAlt pair V.cover hm a b ∈ relCoboundaries H (unionCover V S hD hS) m := by
  letI : LinearOrder (unionCover V S hD hS).cover.ι := o
  cases q with
  | zero =>
    have he : b = 0 := (Submodule.mem_bot R).mp hb
    rw [he, show cupAlt pair V.cover hm a (0 : HA.CechCochains G V.cover 0) = 0 by
      funext t; simp [cupAlt, cupRaw, pull]]
    exact zero_mem _
  | succ q =>
    obtain ⟨u, ⟨-, hu⟩, rfl⟩ := hb
    obtain ⟨k, hk, rfl⟩ : ∃ k, p+q = k ∧ m = k+1 := ⟨p+q, rfl, by omega⟩
    refine ⟨((-1 : ℤ)^p) • cupAlt pair V.cover hk a u,
      Submodule.smul_of_tower_mem _ _ ⟨cupAlt_mem _ _ _ _ _, cup_union_vanish pair hk V.cover ho a u hs hu⟩, ?_⟩
    rw [map_zsmul]
    refine alt_ext (Submodule.smul_of_tower_mem _ _ (cechD_alt H V.cover (cupAlt_mem _ _ _ _ _)))
      (cupAlt_mem _ _ _ _ _) ?_
    intro t ht
    have ha' : HA.cechD F V.cover p a = 0 := ha.2
    rw [Pi.smul_apply]
    change (-1 : ℤ)^p • HA.cechD H V.cover k (cupAlt pair V.cover hk a u) t = _
    rw [cup_leibniz pair V.cover hk a u hpair t ht, ha',
      cupAlt_strictMono pair V.cover _ _ u t ht]
    simp only [cupRaw, pull, Pi.zero_apply, map_zero, LinearMap.zero_apply, zero_add, smul_smul,
      ← mul_pow, neg_mul_neg, mul_one, one_pow, one_smul]

end SupportedExact

section SupportedDescent
open ImplicitAtlas.Full.XP.CechOpenBasics Data
open scoped Classical

variable {X R : Type} [TopologicalSpace X] [CommRing R]
    {F G H : HA.OpenModule R X}
    (pair : ∀ U : Opens X, F.obj U →ₗ[R] G.obj U →ₗ[R] H.obj U)
    {p q m : ℕ} (hm : p + q = m)
    (hpair : ∀ (U W : Opens X) (h : W ≤ U) (x : F.obj U) (y : G.obj U),
      (H.res U W h).hom (pair U x y) = pair W ((F.res U W h).hom x) ((G.res U W h).hom y))
    {D A : Opens X} (V : PairCover X D) (W : PairCover X A)

def firstMark : Set (prodPair V.cover W).cover.ι := {i | i.1 ∈ V.sub}

def supportPair : PairCover X (D ⊔ A) :=
  unionCover (prodPair V.cover W) (firstMark V W) (D := D)
    (fun i hi _ h => V.sub_le i.1 hi h.1) (fun x hx => by
      obtain ⟨i,hi,hix⟩ := V.sub_covers x hx
      obtain ⟨j,hjx⟩ := W.cover.covers x
      exact ⟨(i,j),hi,hix,hjx⟩)

def supportOrd : LinearOrder (prodPair V.cover W).cover.ι :=
  (marked_order (firstMark V W)).choose

theorem supportInitial : Initial (firstMark V W) (supportOrd V W) :=
  (marked_order (firstMark V W)).choose_spec

def supportCup :
    HA.CechCochains F V.cover p →ₗ[R] HA.CechCochains G W.cover q →ₗ[R] RelAmbient H (D ⊔ A) m := by
  let P := prodPair V.cover W
  letI : LinearOrder P.cover.ι := supportOrd V W
  let L := cupLinear pair hm P.cover
  let p₁ := (prodPairFst V.forget W).pull (idCoeff F) p
  let p₂ := (prodPairSnd V.cover W).pull (idCoeff G) q
  refine LinearMap.mk₂ R (fun a b => relIn H (D ⊔ A) m (supportPair V W) (L (p₁ a) (p₂ b))) ?_ ?_ ?_ ?_
  all_goals intros; simp only [map_add, map_smul, LinearMap.smul_apply, LinearMap.add_apply]

variable (a : HA.CechCochains F V.cover p) (b : HA.CechCochains G W.cover q)
    (ha : a ∈ relCocycles F V p) (hb : b ∈ relCocycles G W q)

include ha in
theorem support_first :
    (prodPairFst V.forget W).pull (idCoeff F) p a ∈
      relVanishing F (prodPair V.cover W).cover (firstMark V W) p := by
  intro t h
  change (F.res _ _ _).hom (a (Prod.fst ∘ t)) = 0
  rw [ha.2 (Prod.fst ∘ t) h,map_zero]

include hb in
theorem support_last :
    (prodPairSnd V.cover W).pull (idCoeff G) q b ∈
      relVanishing G (prodPair V.cover W).cover ((supportPair V W).sub \ firstMark V W) q := by
  intro t h
  change (G.res _ _ _).hom (b (Prod.snd ∘ t)) = 0
  rw [hb.2 (Prod.snd ∘ t) (fun i => (h i).1.resolve_left (h i).2),map_zero]

include hpair ha hb in
theorem support_mem : supportCup pair hm V W a b ∈ relZ H (D ⊔ A) m :=
  Submodule.mem_iSup_of_mem (supportPair V W) ⟨_,
    union_mem pair hm hpair (supportPair V W) (firstMark V W) _
      (open_pull_mem V.forget (prodPairFst V.forget W) ha.1)
      (support_first V W a ha) _ (open_pull_mem W (prodPairSnd V.cover W) hb.1)
      (support_last V W b hb) (supportOrd V W) (supportInitial V W),rfl⟩

def supportClass : RelCechH H (D ⊔ A) m :=
  Submodule.Quotient.mk ⟨supportCup pair hm V W a b, support_mem pair hm hpair V W a b ha hb⟩

include hpair ha hb in
theorem support_refine {W' : PairCover X A} (g : PairCoverMap (ContinuousMap.id X) W W') :
    supportClass pair hm hpair V W' a (g.pull (idCoeff G) q b)
      ha (g.pull_cocycles (idCoeff G) q b hb) =
      supportClass pair hm hpair V W a b ha hb := by
  let P := supportPair V W
  let Q := supportPair V W'
  let k : PairCoverMap (ContinuousMap.id X) P Q := {
    toFun := fun i => (i.1,g.toFun i.2)
    le := fun i _ h => ⟨h.1,g.le i.2 h.2⟩
    maps_sub := fun i h => Or.imp id (g.maps_sub i.2) h }
  let u := prodPairFst V.forget W
  let v := prodPairSnd V.cover W
  let u' := prodPairFst V.forget W'
  let v' := prodPairSnd V.cover W'
  let a₀ := u.pull (idCoeff F) p a
  let b₀ := v.pull (idCoeff G) q b
  have he : k.pull (idCoeff F) p a₀ = u'.pull (idCoeff F) p a :=
    funext fun _ => F.res_res_apply _ _ _
  have he' : k.pull (idCoeff G) q b₀ = v'.pull (idCoeff G) q (g.pull (idCoeff G) q b) :=
    funext fun _ => (G.res_res_apply _ _ _).trans (G.res_res_apply _ _ _).symm
  symm
  refine Eq.trans (union_refine pair hm hpair P (firstMark V W) a₀
    (open_pull_mem V.forget u ha.1) (support_first V W a ha) b₀
    (open_pull_mem W v hb.1) (support_last V W b hb) k (supportOrd V W)
    (supportOrd V W') (supportInitial V W) (supportInitial V W')) ?_
  letI : LinearOrder Q.cover.ι := supportOrd V W'
  exact congrArg Submodule.Quotient.mk (Subtype.ext (congrArg (relIn H (D ⊔ A) m Q)
    (congrArg₂ (fun x y => cupAlt pair Q.cover hm x y) he he')))

include hpair ha in
theorem support_exact (h : b ∈ relCoboundaries G W q) :
    supportCup pair hm V W a b ∈ relB H (D ⊔ A) m := by
  let P := prodPair V.cover W
  letI : LinearOrder P.cover.ι := supportOrd V W
  let u := prodPairFst V.forget W
  let v := prodPairSnd V.cover W
  have hd : ∀ i ∈ firstMark V W, P.cover.set i ≤ D :=
    fun i hi _ hz => V.sub_le i.1 hi hz.1
  have hs : ∀ x ∈ D, ∃ i ∈ firstMark V W, x ∈ P.cover.set i := by
    intro x hx
    obtain ⟨i,hi,hix⟩ := V.sub_covers x hx
    obtain ⟨j,hjx⟩ := W.cover.covers x
    exact ⟨(i,j),hi,hix,hjx⟩
  exact Submodule.mem_sup_left (Submodule.mem_iSup_of_mem (supportPair V W)
    ⟨_,union_exact pair hm hpair P (firstMark V W) (supportInitial V W) _ _ hd hs
      (open_pull_mem V.forget u ha.1) (support_first V W a ha)
      (v.pull_coboundaries (idCoeff G) q b h),rfl⟩)

include hpair ha in
theorem support_linear (A : Opens X) :
    ∃ L : RelCechH G A q →ₗ[R] RelCechH H (D ⊔ A) m,
      ∀ (W : PairCover X A) b (hb : b ∈ relCocycles G W q),
        L (relClass G A q W b hb) = supportClass pair hm hpair V W a b ha hb := by
  apply descend (fun W => supportCup pair hm V W a)
    (fun W b hb => support_mem pair hm hpair V W a b ha hb)
  · exact fun W b h => support_exact pair hm hpair V W a b ha h
  · exact fun W _ g b hb => support_refine pair hm hpair V W a b ha hb g

end SupportedDescent

section PullSupported
open ImplicitAtlas.Full.XP.CechOpenBasics Data

variable {X Y R : Type} [TopologicalSpace X] [TopologicalSpace Y] [CommRing R]
    {F G H : HA.OpenModule R X} {F' G' H' : HA.OpenModule R Y}
    {A D : Opens X} {A' D' : Opens Y} (f : C(X,Y))

def exactPull (V : PairCover Y A') (h : ∀ x, x ∈ A ↔ f x ∈ A') :
    PairCoverMap f V (exactCover f V h) :=
  ⟨id, fun _ _ hx => hx, fun _ hx => hx⟩

theorem exactPull_eval (V : PairCover Y A') (h : ∀ x, x ∈ A ↔ f x ∈ A')
    (δ : F'.Hom (HA.directOpen f F)) (n : ℕ) (c : HA.CechCochains F' V.cover n)
    (t : Fin (n+1) → V.cover.ι) :
    (exactPull f V h).pull δ n c t = (δ.app (op (HA.cechPatch V.cover t))).hom (c t) :=
  F.res_self_apply _ _

theorem pull_projection {T' : Opens Y} {T : Opens X}
    (V : PairCover Y A') (W : PairCover Y T')
    (h : ∀ x, x ∈ A ↔ f x ∈ A') (h' : ∀ x, x ∈ T ↔ f x ∈ T')
    (u : PairCoverMap (ContinuousMap.id Y) V W)
    (v : PairCoverMap (ContinuousMap.id X) (exactCover f V h) (exactCover f W h'))
    (hv : v.toFun = u.toFun)
    (δ : F'.Hom (HA.directOpen f F)) (n : ℕ) (c : HA.CechCochains F' V.cover n) :
    (exactPull f W h').pull δ n (u.pull (idCoeff F') n c) =
      v.pull (idCoeff F) n ((exactPull f V h).pull δ n c) := by
  funext t
  let P := HA.cechPatch W.cover t
  let Q := HA.cechPatch V.cover (u.toFun ∘ t)
  have he : P ≤ Q := fun _ hx j => u.le _ (hx j)
  rw [exactPull_eval]
  change (δ.app (op P)).hom ((F'.res Q P he).hom (c (u.toFun ∘ t))) = _
  rw [coeff_res f δ]
  have hx : HA.cechPatch (exactCover f W h').cover t ≤
      HA.cechPatch (exactCover f V h).cover (v.toFun ∘ t) :=
    fun _ hx j => v.le _ (hx j)
  change _ = (F.res _ _ hx).hom ((exactPull f V h).pull δ n c (v.toFun ∘ t))
  revert hx
  rw [hv]
  intro hx
  rw [exactPull_eval]
  rfl

theorem exact_cup (V : PairCover Y A') (h : ∀ x, x ∈ A ↔ f x ∈ A')
    (φ : F'.Hom (HA.directOpen f F)) (γ : G'.Hom (HA.directOpen f G))
    (η : H'.Hom (HA.directOpen f H))
    (pair : ∀ U : Opens X, F.obj U →ₗ[R] G.obj U →ₗ[R] H.obj U)
    (pair' : ∀ U : Opens Y, F'.obj U →ₗ[R] G'.obj U →ₗ[R] H'.obj U)
    (hnat : ∀ (V : Opens Y) (u : F'.obj V) (v : G'.obj V),
      (η.app (op V)).hom (pair' V u v) =
        pair (preOpen f V) ((φ.app (op V)).hom u) ((γ.app (op V)).hom v))
    {p q m : ℕ} (hm : p + q = m) (a : HA.CechCochains F' V.cover p)
    (b : HA.CechCochains G' V.cover q) [o : LinearOrder V.cover.ι]
    (hc : cupAlt pair' V.cover hm a b ∈ relCocycles H' V m) :
    letI : LinearOrder (exactCover f V h).cover.ι := o
    (exactPull f V h).pull η m (cupAlt pair' V.cover hm a b) =
      cupAlt pair (exactCover f V h).cover hm
        ((exactPull f V h).pull φ p a) ((exactPull f V h).pull γ q b) := by
  letI : LinearOrder (exactCover f V h).cover.ι := o
  let k := exactPull f V h
  refine alt_ext (k.pull_cocycles η m _ hc).1.1 (cupAlt_mem _ _ _ _ _) ?_
  intro t ht
  rw [exactPull_eval, cupAlt_strictMono pair' V.cover hm a b t ht,
    cupAlt_strictMono pair _ hm _ _ t ht]
  unfold cupRaw pull
  rw [hnat,coeff_res f φ,coeff_res f γ,exactPull_eval,exactPull_eval]
  rfl


theorem support_pull (V : PairCover Y D') (W : PairCover Y A')
    (hD : ∀ x, x ∈ D ↔ f x ∈ D') (hA : ∀ x, x ∈ A ↔ f x ∈ A')
    (φ : F'.Hom (HA.directOpen f F)) (γ : G'.Hom (HA.directOpen f G))
    (η : H'.Hom (HA.directOpen f H))
    (pair : ∀ U : Opens X, F.obj U →ₗ[R] G.obj U →ₗ[R] H.obj U)
    (pair' : ∀ U : Opens Y, F'.obj U →ₗ[R] G'.obj U →ₗ[R] H'.obj U)
    (hnat : ∀ (V : Opens Y) (u : F'.obj V) (v : G'.obj V),
      (η.app (op V)).hom (pair' V u v) =
        pair (preOpen f V) ((φ.app (op V)).hom u) ((γ.app (op V)).hom v))
    (hpair : ∀ (U W : Opens X) (h : W ≤ U) (x : F.obj U) (y : G.obj U),
      (H.res U W h).hom (pair U x y) = pair W ((F.res U W h).hom x) ((G.res U W h).hom y))
    (hpair' : ∀ (U W : Opens Y) (h : W ≤ U) (x : F'.obj U) (y : G'.obj U),
      (H'.res U W h).hom (pair' U x y) = pair' W ((F'.res U W h).hom x) ((G'.res U W h).hom y))
    {p q m : ℕ} (hm : p + q = m) (a : HA.CechCochains F' V.cover p)
    (b : HA.CechCochains G' W.cover q) (ha : a ∈ relCocycles F' V p)
    (hb : b ∈ relCocycles G' W q) :
    relPull f (A := D ⊔ A) (A' := D' ⊔ A')
      (fun x h => Or.imp (hD x).mp (hA x).mp h) η m (supportClass pair' hm hpair' V W a b ha hb) =
    supportClass pair hm hpair (exactCover f V hD) (exactCover f W hA)
      _ _ ((exactPull f V hD).pull_cocycles φ p a ha)
        ((exactPull f W hA).pull_cocycles γ q b hb) := by
  let V₀ := exactCover f V hD
  let W₀ := exactCover f W hA
  let P := supportPair V W
  let Q := supportPair V₀ W₀
  let u := prodPairFst V.forget W
  let v := prodPairSnd V.cover W
  let u₀ := prodPairFst V₀.forget W₀
  let v₀ := prodPairSnd V₀.cover W₀
  let a' := u.pull (idCoeff F') p a
  let b' := v.pull (idCoeff G') q b
  letI : LinearOrder P.cover.ι := supportOrd V W
  have hx : ∀ x, x ∈ D ⊔ A ↔ f x ∈ D' ⊔ A' :=
    fun x => or_congr (hD x) (hA x)
  have hc : cupAlt pair' P.cover hm a' b' ∈ relCocycles H' P m :=
    union_mem pair' hm hpair' P (firstMark V W) _
      (open_pull_mem V.forget u ha.1)
      (support_first V W a ha) _ (open_pull_mem W v hb.1)
      (support_last V W b hb) (supportOrd V W) (supportInitial V W)
  change relPull f _ η m (relClass H' _ m P _ hc) = _
  rw [pull_on_pair _ _ _ (exactPull f P hx)]
  have he : (exactPull f P hx).pull φ p a' =
      u₀.pull (idCoeff F) p ((exactPull f V hD).pull φ p a) :=
    pull_projection f V.forget (prodPair V.cover W).forget (A := ⊥) (T := ⊥)
      (fun _ => Iff.rfl) (fun _ => Iff.rfl) u u₀ rfl φ p a
  have he' : (exactPull f P hx).pull γ q b' =
      v₀.pull (idCoeff G) q ((exactPull f W hA).pull γ q b) :=
    pull_projection f W (prodPair V.cover W) hA hA v v₀ rfl γ q b
  have eq := exact_cup f P hx φ γ η pair pair' hnat hm a' b' hc
  rw [he,he'] at eq
  exact congrArg Submodule.Quotient.mk (Subtype.ext (congrArg (relIn H (D ⊔ A) m Q) eq))

end PullSupported

section SupportedCupValue
open Data ImplicitAtlas.Full.XP.CechOpenBasics
variable {X R : Type} [TopologicalSpace X] [CommRing R]
    {F G H : HA.OpenModule R X}
    (pair : ∀ U : Opens X, F.obj U →ₗ[R] G.obj U →ₗ[R] H.obj U)
    {p q m : ℕ} (hm : p + q = m)
    (hpair : ∀ (U W : Opens X) (h : W ≤ U) (x : F.obj U) (y : G.obj U),
      (H.res U W h).hom (pair U x y) = pair W ((F.res U W h).hom x) ((G.res U W h).hom y))
    {D A : Opens X} (V : PairCover X D) (W : PairCover X A)

include hpair in
theorem support_forget (a : HA.CechCochains F V.cover p) (b : HA.CechCochains G W.cover q)
    (ha : a ∈ relCocycles F V p) (hb : b ∈ relCocycles G W q) :
    IsCupProduct pair hm
      (relPull (ContinuousMap.id X) (A := ⊥) (A' := D) (fun _ h => h.elim)
        (idCoeff F) p (relClass F D p V a ha))
      (relClass G A q W b hb)
      (relPull (ContinuousMap.id X) (A := A) (A' := D ⊔ A)
        (fun _ h => Or.inr h) (idCoeff H) m (supportClass pair hm hpair V W a b ha hb)) := by
  let P := prodPair V.cover W
  let Q := supportPair V W
  let u : PairCoverMap (ContinuousMap.id X) V P.forget := prodPairFst V W
  let v := prodPairSnd V.cover W
  let w : PairCoverMap (ContinuousMap.id X) Q P := ⟨id, fun _ _ h => h, fun _ h => Or.inr h⟩
  let a' := u.pull (idCoeff F) p a
  let b' := v.pull (idCoeff G) q b
  letI : LinearOrder P.cover.ι := supportOrd V W
  let c := cupAlt pair P.cover hm a' b'
  have hc : c ∈ relCocycles H Q m :=
    union_mem pair hm hpair Q (firstMark V W) _
      (open_pull_mem V.forget (prodPairFst V.forget W) ha.1)
      (support_first V W a ha) _ (open_pull_mem W v hb.1)
      (support_last V W b hb) (supportOrd V W) (supportInitial V W)
  refine ⟨P, supportOrd V W, a', u.pull_cocycles (idCoeff F) p a ha,
    b', v.pull_cocycles (idCoeff G) q b hb, _, w.pull_cocycles (idCoeff H) m c hc,
    pull_on_pair _ _ _ u a ha, (relClass_pull v b hb).symm, pull_on_pair _ _ _ w c hc, ?_⟩
  intro t ht
  have he : w.pull (idCoeff H) m c t = c t := H.res_self_apply _ _
  exact he.trans (cupAlt_strictMono pair P.cover hm a' b' t ht)

end SupportedCupValue

section SpaceProduct
open Data ImplicitAtlas.Full.XP.CechOpenBasics
open scoped Classical

variable (p q : ℕ)

theorem test_marked_iff (i : FaceLabel (p+q)) :
    leftLabel p q i ≠ none ↔ (labelRank (middle p q) i).val < p := by
  rcases i with _|⟨k,b⟩
  · change none ≠ (none : FaceLabel p) ↔ p < p
    simp
  rw [rank_val]
  unfold leftLabel
  change (if h : k.val < p then some ((⟨k.val,h⟩ : Fin p),b) else none) ≠ none ↔
    (if k.val < p then k.val else k.val + 1) < p
  split_ifs with h
  · exact iff_of_true (by simp) h
  exact iff_of_false (by simp) (by omega)

theorem initial_labels :
    Initial {a : FaceLabel (p+q) | leftLabel p q a ≠ none} (labelOrder (middle p q)) := by
  intro i j h hj
  change labelCode (middle p q) i ≤ labelCode (middle p q) j at h
  exact (test_marked_iff p q i).mpr
    (lt_of_le_of_lt (bit_le h) ((test_marked_iff p q j).mp hj))

variable {X : Type} [TopologicalSpace X] {D A : Opens X}
    (V : PairCover X D) (W : PairCover X A)
    (f : C(X,VFC.Rn (p+q))) (h : ∀ x, x ∈ D ⊔ A ↔ f x ∈ punctured (p+q))
    (u : FaceLabel (p+q) → V.cover.ι) (v : FaceLabel (p+q) → W.cover.ι)
    (hu : ∀ a, preOpen f ((halfSpaceCover (p+q)).cover.set a) ≤ V.cover.set (u a))
    (hv : ∀ a, preOpen f ((halfSpaceCover (p+q)).cover.set a) ≤ W.cover.set (v a))
    (hm : ∀ a, u a ∈ V.sub ↔ leftLabel p q a ≠ none)
    (hn : ∀ a, rightLabel p q a ≠ none → v a ∈ W.sub)

def combineMap : PairCoverMap (ContinuousMap.id X) (supportPair V W)
    (exactCover f (halfSpaceCover (p+q)) h) where
  toFun i := (u i,v i)
  le i _ hi := ⟨hu i hi,hv i hi⟩
  maps_sub := by
    rintro _ ⟨⟨i,b⟩,rfl⟩
    by_cases hi : i.val < p
    · exact Or.inl ((hm _).mpr (by simp [leftLabel,hi]))
    · exact Or.inr (hn _ (by simp [rightLabel,hi]))

variable (R : Type) [CommRing R]
    (a : HA.CechCochains (locallyConstantOpen X (modelHom R (p+q) q)) V.cover p)
    (b : HA.CechCochains (locallyConstantOpen X (modelOrientation R q)) W.cover q)
    (α : modelHom R (p+q) q) (β : modelOrientation R q)

include hm hn hu hv in
theorem combined_split
    (ha : a ∈ relCocycles (locallyConstantOpen X (modelHom R (p+q) q)) V p)
    (hb : b ∈ relCocycles (locallyConstantOpen X (modelOrientation R q)) W q)
    (he : ∀ (t : Fin (p+1) → FaceLabel (p+q)) (z : HA.cechPatch V.cover (u ∘ t)),
      (a (u ∘ t)).1 z = (halfSpaceMatrix p (leftLabel p q ∘ t)).det • α)
    (he' : ∀ (t : Fin (q+1) → FaceLabel (p+q)) (z : HA.cechPatch W.cover (v ∘ t)),
      (b (v ∘ t)).1 z = (halfSpaceMatrix q (rightLabel p q ∘ t)).det • β) :
    supportClass (modelPair R (p+q) q) (show p+q=p+q from rfl) (fun _ _ _ _ _ => rfl)
      V W a b ha hb =
    relPull f (A := D ⊔ A) (A' := punctured (p+q)) (fun x => (h x).mp)
      (locallyConstantPull (modelOrientation R (p+q)) f) (p+q)
      (halfSpaceClass R (p+q) (α β)) := by
  let Q := exactCover f (halfSpaceCover (p+q)) h
  let P := supportPair V W
  let k := combineMap p q V W f h u v hu hv hm hn
  let F := locallyConstantOpen X (modelHom R (p+q) q)
  let G := locallyConstantOpen X (modelOrientation R q)
  let H := locallyConstantOpen X (modelOrientation R (p+q))
  let l := prodPairFst V.forget W
  let r := prodPairSnd V.cover W
  letI : LinearOrder Q.cover.ι := labelOrder (middle p q)
  have hk : Initial (k.toFun ⁻¹' firstMark V W) (labelOrder (middle p q)) :=
    fun i j hij hj => (hm i).mpr (initial_labels p q i j hij ((hm j).mp hj))
  refine Eq.trans (union_refine (modelPair R (p+q) q) (show p+q=p+q from rfl)
    (fun _ _ _ _ _ => rfl) P (firstMark V W) _ (open_pull_mem V.forget l ha.1)
    (support_first V W a ha) _ (open_pull_mem W r hb.1)
    (support_last V W b hb) k (supportOrd V W) _ (supportInitial V W) hk) ?_
  unfold halfSpaceClass
  rw [pull_on_pair _ _ _ (exactPull f (halfSpaceCover (p+q)) h)]
  let a' := k.pull (idCoeff F) p (l.pull (idCoeff F) p a)
  let b' := k.pull (idCoeff G) q (r.pull (idCoeff G) q b)
  let c := (exactPull f (halfSpaceCover (p+q)) h).pull
    (locallyConstantPull (modelOrientation R (p+q)) f) (p+q) (halfSpaceCochain R (p+q) (α β))
  have hc : c ∈ relCocycles H Q (p+q) :=
    (exactPull f (halfSpaceCover (p+q)) h).pull_cocycles _ _ _ (halfSpaceCochain_mem _ _ _)
  have e : cupAlt (modelPair R (p+q) q) Q.cover (show p+q=p+q from rfl) a' b' = c := by
    refine alt_ext (cupAlt_mem _ _ _ _ _) hc.1.1 ?_
    intro t ht
    rw [cupAlt_strictMono _ _ _ _ _ t ht]
    refine Subtype.ext (funext fun z => ?_)
    let i := frontFace (show p+q=p+q from rfl)
    let j := backFace (show p+q=p+q from rfl)
    have hz : f z.val ∈ HA.cechPatch (halfSpaceCover (p+q)).cover t := z.2
    let z₁ : HA.cechPatch V.cover (u ∘ t ∘ i) := ⟨z.1,fun n => hu _ (z.2 (i n))⟩
    let z₂ : HA.cechPatch W.cover (v ∘ t ∘ j) := ⟨z.1,fun n => hv _ (z.2 (j n))⟩
    change (a (u ∘ t ∘ i)).1 z₁ ((b (v ∘ t ∘ j)).1 z₂) =
      (halfSpaceCochain R (p+q) (α β) t).1 ⟨_,hz⟩
    rw [he,he']
    exact (ordered_model_pair p q α β t ht ⟨_,hz⟩).symm
  exact congrArg Submodule.Quotient.mk (Subtype.ext (congrArg (relIn H (D ⊔ A) (p+q) Q) e))

end SpaceProduct
end ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Sign.RegularCase
end


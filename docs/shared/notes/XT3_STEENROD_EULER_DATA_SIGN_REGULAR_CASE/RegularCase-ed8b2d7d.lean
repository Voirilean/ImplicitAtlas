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

open CategoryTheory TopologicalSpace Opposite Bundle
open scoped Manifold ContDiff Topology TensorProduct
open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.SA

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Sign.RegularCase

set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 500000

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
    let π₁ : C(P, VFC.Rn r) :=
      ⟨fun z => z.val.val.1, (continuous_subtype_val.comp continuous_subtype_val).fst⟩
    let D := preOpen π₁ (punctured r)
    let e := trivializationAt (VFC.Rn r) E x.val
    ∃ h : ∀ z ∈ D, f z ∈ compactCompl (zerosCompact s U hU),
      relPull f (A := D) (A' := compactCompl (zerosCompact s U hU)) h
        (trivializationCoeff R r e (openIncl U) f (fun z => hbase z.val)) r (eulerOn R s τ U hU) =
      relPull π₁ (A := D) (A' := punctured r) (fun _ h => h)
        (locallyConstantPull (modelOrientation R r) π₁) r (tautologicalClass R r) := by
  intro P f π₁ D e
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
  exact ⟨h, eulerOn_trivial s e hU f h (fun z => hbase z.val) π₁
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
  refine ⟨F, inferInstance, i, fun j => K j.1, U, ξ, fun j => hKc j.1, ?_, ?_, ?_, ?_, ?_⟩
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

theorem labelCode_injective (k : Fin (n+1)) : Function.Injective (labelCode k) := by
  intro x y e
  have he : labelRank k x = labelRank k y := by
    apply Fin.ext
    unfold labelCode at e
    split_ifs at e <;> omega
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
      rw [Fin.le_def]
      split_ifs at he <;> omega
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


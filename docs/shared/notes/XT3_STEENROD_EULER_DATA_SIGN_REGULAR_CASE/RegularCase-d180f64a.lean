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



end ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Sign.RegularCase
end


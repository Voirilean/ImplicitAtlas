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

end ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Sign.RegularCase
end


import ImplicitAtlas.Specs.SectionCompatibility
import ImplicitAtlas.Specs.AtlasTwoCone
import ImplicitAtlas.Specs.VirtualPush
import ImplicitAtlas.Specs.VirtualCochains
import ImplicitAtlas.Specs.CechAugmentationLimit
import ImplicitAtlas.Specs.CechCoefficientMap
import ImplicitAtlas.Specs.DegreeZeroInclusion

/-!
# Pardon, first-stage theorems (project roadmap §§9–12)

Boundaryless topological atlases, trivial covering groups. The real coordinate
spaces have their standard orientations. The orientation line on the base
need not be trivial. Cochain degrees and virtual dimensions are integers.
All singular chains use rational coefficients.
-/

open CategoryTheory CategoryTheory.Limits Bundle
open scoped Manifold ContDiff
noncomputable section
namespace ImplicitAtlas.PhaseOne

/-- Def. 5.3.1 and Def. 3.1.1. The family acts on the actual section and
the actual forgetful footprints. Only the zero set must be compact. -/
def SectionTheorem : Prop :=
  ∀ {B : Type} [TopologicalSpace B] [T2Space B] {n r : ℕ}
    [ChartedSpace (VFC.Rn n) B] [IsManifold 𝓘(ℝ, VFC.Rn n) ∞ B]
    {E : B → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [TopologicalSpace (TotalSpace (VFC.Rn r) E)] [∀ x, TopologicalSpace (E x)]
    [FiberBundle (VFC.Rn r) E] [VectorBundle ℝ (VFC.Rn r) E]
    [ContMDiffVectorBundle ∞ (VFC.Rn r) E 𝓘(ℝ, VFC.Rn n)]
    (s : VFC.Sec n r E), IsCompact (VFC.zeros s) →
    ∃ (m : ℕ) (k : Fin m → ℕ) (D : Thickening n r E k),
      regularCover s D ∧ IsAtlas (sectionCharts s D) (sectionFootprints s D) ((n : ℤ) - r)

section Compact
variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]

/-- Three specified arrows of (A.5.3) for n = 0, giving (A.5.1)
by composing the first two with the inverse of the third. -/
def Comparison (F : KPresheaf X) : Prop :=
  ∀ q : ℤ, Function.Bijective (cechAugmentH F q) ∧
    Function.Bijective (cechHMap (truncProjection F) q) ∧
    Function.Bijective (cechHMap (degreeZeroInclusion F) q) ∧
    ∃! c : (F.obj ⟨Set.univ, isCompact_univ⟩).homology q ≃ₗ[ℚ]
        CechH (degreeZeroPresheaf F) q,
      ∀ z, cechHMap (degreeZeroInclusion F) q (c z) =
        cechHMap (truncProjection F) q (cechAugmentH F q z)

/-- The degree-zero coefficient is a locally constant rational line.
Trivializations commute with every compact restriction in their domain. -/
def OrientationLine (F : KPresheaf X) : Prop :=
  ∀ x : X, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧
    ∃ e : ∀ (K : KSet X), K.val ⊆ U →
          (F.obj K).homology 0 ≃ₗ[ℚ] LocallyConstant ↥K.val ℚ,
      ∀ (K L : KSet X) (h : L.val ⊆ K.val) (g : K.val ⊆ U)
        (z : (F.obj K).homology 0) (y : ↥L.val),
        e L (h.trans g) (HomologicalComplex.homologyMap (F.res K L h) 0 z) y =
          e K g z ⟨y.val, h y.property⟩

section FiniteAtlas
variable {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ} (A : Atlas X ι d)

/-- The regular footprint V_I of Lemma 4.3.1. -/
def regularFoot (I : Finset ι) : Set X :=
  {x | ∃ y ∈ A.charts.reg I, Foot A.charts A.transitions ∅ I y (A.base x)}

/-- At t = 1 on I, the free coordinates outside I and the regular chart
give E_(A∖I) × X_I^reg, the stabilized local model of (4.3.14).
The deformation equations determine all remaining coordinates. -/
def chartSlice (I : Finset ι) : Set ↥(deformation A I I) :=
  {p | ∀ a ∈ I, p.val.2.1 a = 1}

def sliceIncl (I : Finset ι) : C(↥(chartSlice A I), ↥(deformation A I I)) :=
  ⟨Subtype.val, continuous_subtype_val⟩

/-- Comparison from relative chains of the stabilized chart with
support over K to the diagonal term by the actual slice inclusion. -/
def sliceMap (I : Finset ι) (K : KSet X) :=
  (chainRegrade (d + ∑ a : ι, (A.charts.dim a : ℤ))).map
    (relativeMap ((sliceIncl A I) ⁻¹' (deformationSupport A I I K)ᶜ)
      (deformationSupport A I I K)ᶜ (sliceIncl A I) (fun _ h => h))

/-- Identify the virtual orientation coefficient on each regular footprint
by local relative homology (Def. 4.1.3, Lemma 4.3.2, Prop. 4.3.3).
The second arrow is prescribed on every degree by the vertex inclusion
into the direct sum. Only on V_I is this arrow required to identify H⁰. -/
def ChartOrientations : Prop :=
  ∀ (σ : BarFlag (Finset ι) 0) (K : KSet X),
    (∀ q : ℤ, Function.Bijective (HomologicalComplex.homologyMap (sliceMap A (σ 0) K) q)) ∧
    ∃ j : (partialVirtual A (σ 0) (σ 0)).obj K ⟶ (virtualCochains A).obj K,
      (∀ (q : ℤ) (x : ((partialVirtual A (σ 0) (σ 0)).obj K).X q),
        j.f q x = barTotalIn (virtualDiagram A K) 0 q
          (cast (congrArg (BarColumn (virtualDiagram A K) 0)
            (show q = q + ((0 : ℕ) : ℤ) by simp))
            (barIn (virtualDiagram A K) 0 q σ x))) ∧
      (K.val ⊆ regularFoot A (σ 0) →
        Function.Bijective (HomologicalComplex.homologyMap j 0))

end FiniteAtlas

section Pair
variable {d : ℤ} (A : Atlas X Bool d)

/-- Def. 2.1.1 as stipulated at the beginning of §2.3 (p.18). -/
def Proto : Prop := A.charts.reg ∅ = ∅ ∧
  ∀ I : Finset Bool, I.Nonempty → A.charts.reg I = Set.univ

/-- Quotient away the additional points outside a smaller support. -/
def cut {Y : Type} [TopologicalSpace Y] (B S : Set Y) :=
  relativeMap B (B ∪ Sᶜ) (ContinuousMap.id _) (fun _ h => Or.inl h)

/-- The footprint of a zero lies in K. Free obstruction coordinates are
already forced to be zero by the supports of (2.3.12). -/
def over (I : Finset Bool) (K : KSet X) (y : A.charts.space I) : Prop :=
  ∃ x ∈ K.val, Foot A.charts A.transitions ∅ I y (A.base x)

abbrev pairShift : ℤ := d + (A.charts.dim false : ℤ) + (A.charts.dim true : ℤ)

abbrev pairArrow :=
  (chainRegrade (pairShift A)).map
    (twoArrow (pairCoord A false) (pairCoord A true) (pairP A) (pairQ A)
      (pairU A) (pairV A) (pairHU A) (pairHV A))

/-- The actual global push in §2.3.4 (p.23) agrees with the three
obstruction projections and vanishes on the shifted source. -/
def PairPushFormula : Prop :=
  CochainComplex.mappingCone.inr (pairArrow A) ≫ atlasTwoPush A =
    (chainRegrade (pairShift A)).map
      (twoProjection (pairCoord A false) (pairCoord A true) (pairP A) (pairQ A)) ∧
  (CochainComplex.mappingCone.inl (pairArrow A)).comp
    (CochainComplex.HomComplex.Cochain.ofHom (atlasTwoPush A))
    (show (-1 : ℤ) + 0 = -1 by rfl) = 0

/-- The two terms on the left of (2.3.12) restricted to support over K. -/
def cutSource (K : KSet X) :=
  let f := pairCoord A false
  let g := pairCoord A true
  (chainRegrade (pairShift A)).map (biprod.map
    (cut {x | obstruction f g (atOne f g x) ≠ 0} {x | over A Finset.univ K x.1.val})
    (cut {x | obstruction f g (atZero f g x) ≠ 0} {x | over A Finset.univ K x.2.val}))

/-- The three terms on the right with the full interval in the centre. -/
def cutTarget (K : KSet X) :=
  (chainRegrade (pairShift A)).map (biprod.map
    (cut {x | pairP A x ≠ 0} {x | over A {false} K x.1})
    (biprod.map
      (cut {x | obstruction (pairCoord A false) (pairCoord A true) x ≠ 0}
        {x | over A Finset.univ K x.val.2.2})
      (cut {x | pairQ A x ≠ 0} {x | over A {true} K x.2})))

/-- §2.3.5 (p.24). Specify the supported cone by its degreewise quotients.
The global identification is part of the data. Surjectivity and the exact
kernel on both cone summands characterize the supported complex and its
restriction maps up to unique isomorphism under the global cone. -/
def SupportedCone (F : KPresheaf X)
    (e : atlasTwoCone A ≅ F.obj ⟨Set.univ, isCompact_univ⟩) : Prop :=
  ∀ (K : KSet X) (q : ℤ),
    let restr := (e.hom ≫ F.res ⟨Set.univ, isCompact_univ⟩ K (Set.subset_univ _)).f q
    Function.Surjective restr ∧
    ∀ z : (atlasTwoCone A).X q, restr z = 0 ↔
      (cutSource A K).f (q+1)
        ((CochainComplex.mappingCone.fst (pairArrow A)).1.v q (q+1) rfl z) = 0 ∧
      (cutTarget A K).f q
        ((CochainComplex.mappingCone.snd (pairArrow A)).v q q (add_zero q) z) = 0

end Pair
end Compact

/-- §2.3.4–5. The concrete global complex has its obstruction push
atlasTwoPush. Require a supported realization, purity and the canonical
comparison (2.3.17), with the orientation coefficient retained. -/
def TwoChartTheorem : Prop :=
  ∀ {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    {d : ℤ} (A : Atlas X Bool d), Proto A → PairPushFormula A ∧
    ∃ (F : KPresheaf X) (e : atlasTwoCone A ≅ F.obj ⟨Set.univ, isCompact_univ⟩),
      SupportedCone A F e ∧ F.isPure ∧ OrientationLine F ∧ Comparison F

/-- Proposition A.5.4 (A.5.1) and its application, Proposition 4.3.3 and
Theorem 4.3.4 (4.3.17). Trivial groups imply local orientability (4.1.2). -/
def PureComparisonTheorem : Prop :=
  ∀ {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X],
    (∀ F : KPresheaf X, F.isPure → Comparison F) ∧
    (∀ {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ} (A : Atlas X ι d),
      (virtualCochains A).isPure ∧ OrientationLine (virtualCochains A) ∧
      ChartOrientations A ∧ Comparison (virtualCochains A))

def FirstStage : Prop := SectionTheorem ∧ TwoChartTheorem ∧ PureComparisonTheorem

end ImplicitAtlas.PhaseOne
end

import Mathlib
import ImplicitAtlas.Specs.Full.VA.VirtualTotal
import ImplicitAtlas.Impl.Full.VA.OrientedComparison.Coefficients
import ImplicitAtlas.Specs.Full.GA.VirtualOrientation
import ImplicitAtlas.Specs.Full.GA.RelativeVirtualOrientation
import ImplicitAtlas.Specs.Full.HA.HomotopyDescent
import ImplicitAtlas.Specs.Full.HA.CompactCechComparison

/-!
# Pardon §4.3–4.4: oriented comparison and the long exact sequences of `(X, ∂X)`

arXiv:1309.2370v6, (4.3.1)–(4.3.18), Lemmas 4.3.1–2, Proposition 4.3.3, Theorem 4.3.4,
(4.4.1)–(4.4.4) and Proposition 4.4.2 (pp. 37–40).

This is a SPEC file (card VA04). It defines the orientation coefficient presheaves, the
diagonal slices, the local characterization of the orientation identifications and the
comparison squares, and it states the theorems to be proved. No purity, existence,
commutativity or exactness statement of the paper is assumed.

Sign convention. As in `GA.obsDecomposition` and `GA.chartDecomposition`, the normal factor
is always on the right: the diagonal slice is `X_I^reg × E_{A∖I}` and
`o_{E_A} ≅ o_{E_I} ⊗ o_{E_{A∖I}}`. With the factors exchanged the local formulas for
different `I ⊆ J` would differ by `(-1)^{d · dim E_{J∖I}}`.
-/

open CategoryTheory TopologicalSpace Opposite
open scoped TensorProduct
noncomputable section

namespace ImplicitAtlas.Full.HA

/-- `H⁰F`, placed in degree zero (the coefficient presheaf of (A.5.1)). -/
def degreeZero {R X : Type} [CommRing R] [TopologicalSpace X] (F : KComplex R X) : KComplex R X :=
  CompactCech.zeroKComplex F

end ImplicitAtlas.Full.HA

namespace ImplicitAtlas.Full.VA
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 1000000

/-! ## The orientation coefficients -/

section Coefficients
variable {X R : Type} [TopologicalSpace X] [CommRing R] (O : GA.OrientationSystem X R)

/-- Compact sections of the orientation sheaf vanishing on `B`. -/
def orientationSections (B : Set X) : HA.CompactModule R X :=
  HA.alphaToCompact (vanishingOpen O B)

/-- The coefficient complex in degree zero. `B = ∅` is `o_X`; `B = ∂X` is
`o_{X rel ∂} = j_! j^* o_X`. -/
def orientationComplex (B : Set X) : HA.KComplex R X :=
  HA.CompactCech.moduleKComplex (orientationSections O B)

/-- The value of a compact section at a point of the compactum. -/
def valueAt (B : Set X) (K : KSet X) (x : X) (hx : x ∈ K.1) :
    (orientationSections O B).obj K ⟶ O.fiber x :=
  (orientationSections O B).res K ⟨{x}, isCompact_singleton⟩ (Set.singleton_subset_iff.mpr hx) ≫
    HA.aroundStalkMap (vanishingIncl O B) {x}

/-- The maps on `K`-sections underlying a morphism from `H⁰F` to a degree zero module. -/
def zerothMap {F : HA.KComplex R X} {G : HA.CompactModule R X}
    (j : HA.KArrow (HA.degreeZero F) (HA.CompactCech.moduleKComplex G)) (K : KSet X) :
    (F.obj K).homology 0 ⟶ G.obj K :=
  (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 ((F.obj K).homology 0)).inv ≫
    (j.app K).f 0 ≫
    (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (G.obj K)).hom

/-- `H⁰F ≅ G` through `j` on every compactum. -/
def ZerothIso {F : HA.KComplex R X} {G : HA.CompactModule R X}
    (j : HA.KArrow (HA.degreeZero F) (HA.CompactCech.moduleKComplex G)) : Prop :=
  ∀ K : KSet X, Function.Bijective (zerothMap j K)

end Coefficients

/-! ## The diagonal slices (4.3.13)–(4.3.14) -/

section Slice
variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ} (A : GA.Atlas X ι d)
  (R : Type) [CommRing R] (I : Finset ι)

/-- `X_I^reg × E_{A∖I}`. -/
abbrev SliceSpace := A.Regular I × GA.E A.lab (Finset.univ \ I)

/-- `∂X_I^reg × E_{A∖I}`. -/
abbrev BoundarySliceSpace := GA.BoundaryRegular A I × GA.E A.lab (Finset.univ \ I)

def sliceVec (y : A.Regular I) (v : GA.E A.lab (Finset.univ \ I)) : GA.E A.lab Finset.univ :=
  fun a => if h : a.val ∈ I then A.charts.coord I ⟨a.val, h⟩ y.val
    else v ⟨a.val, Finset.mem_sdiff.mpr ⟨a.property, h⟩⟩

/-- `t_α = 1` for `α ∈ I` and `0` otherwise. -/
def sliceTime : ι → ℝ := fun a => if a ∈ I then 1 else 0

theorem positiveIndex_sliceTime : positiveIndex (sliceTime I) = I := by
  ext a
  rw [mem_positiveIndex]
  unfold sliceTime
  split_ifs with h <;> simp [h]

theorem slice_mem (y : A.Regular I) (v : GA.E A.lab (Finset.univ \ I)) :
    (sliceVec A I y v, sliceTime I, y.val) ∈ deform A I I := by
  refine ⟨Finset.Subset.refl I, y.property, fun a => ?_, fun a ha => if_neg ha, fun a => ?_, ?_⟩
  · show (0 : ℝ) ≤ sliceTime I a
    unfold sliceTime
    split_ifs <;> norm_num
  · have ha : a.val ∈ I := a.property
    show A.charts.coord I a y.val = sliceTime I a.val • sliceVec A I y v ⟨a.val, Finset.mem_univ _⟩
    unfold sliceTime sliceVec
    rw [if_pos ha, dif_pos ha, one_smul]
  · have key : ∀ P : Finset ι, P = I →
        ∃ y' ∈ A.charts.reg P, GA.Foot A.transitions P I y.val y' := by
      rintro P rfl
      exact ⟨y.val, y.property, (A.compatible.1 P y.val y.val).2 rfl⟩
    exact key _ (positiveIndex_sliceTime I)

/-- The diagonal slice `X_I^reg × E_{A∖I} → X_{I,I,A}`. -/
def sliceMap : C(SliceSpace A I, ↥(deform A I I)) where
  toFun m := ⟨(sliceVec A I m.1 m.2, sliceTime I, m.1.val), slice_mem A I m.1 m.2⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (Continuous.prod_mk (continuous_pi fun a => ?_)
      (Continuous.prod_mk continuous_const (continuous_subtype_val.comp continuous_fst))) _
    by_cases h : a.val ∈ I
    · simp only [sliceVec, dif_pos h]
      exact (A.charts.continuous_coord I ⟨a.val, h⟩).comp
        (continuous_subtype_val.comp continuous_fst)
    · simp only [sliceVec, dif_neg h]
      exact (continuous_apply _).comp continuous_snd

/-- `Γ_A` acts on the slice through `Γ_I` and `Γ_{A∖I}`. -/
def sliceAct (g : GA.Gamma A.lab Finset.univ) : C(SliceSpace A I, SliceSpace A I) where
  toFun m := (GA.regCont A I (GA.gammaRes A.lab (Finset.subset_univ I) g) m.1,
    GA.rhoI A.lab (Finset.univ \ I) (GA.gammaRes A.lab Finset.sdiff_subset g) m.2)
  continuous_toFun := Continuous.prod_mk
    ((GA.regCont A I _).continuous.comp continuous_fst)
    ((GA.rhoI A.lab (Finset.univ \ I) _).continuous.comp continuous_snd)

theorem sliceMap_equivariant (g : GA.Gamma A.lab Finset.univ) (m : SliceSpace A I) :
    sliceMap A I (sliceAct A I g m) = deformAct A I I g (sliceMap A I m) := by
  refine Subtype.ext (Prod.ext ?_ (Prod.ext rfl rfl))
  funext a
  show sliceVec A I (sliceAct A I g m).1 (sliceAct A I g m).2 a =
    A.lab.ρ a.val (g a) (sliceVec A I m.1 m.2 a)
  unfold sliceVec
  split_ifs with h
  · exact A.charts.coord_act I ⟨a.val, h⟩ (GA.gammaRes A.lab (Finset.subset_univ I) g) m.1.val
  · rfl

def sliceSupport (K : KSet X) : Set (SliceSpace A I) := sliceMap A I ⁻¹' supp A I I K

def sliceChainAct (K : KSet X) (g : GA.Gamma A.lab Finset.univ) :
    HA.singularPair R (sliceSupport A I K)ᶜ ⟶ HA.singularPair R (sliceSupport A I K)ᶜ :=
  HA.pairMap R _ _ (sliceAct A I g) (fun m hm h => hm (by
    have h' : sliceMap A I (sliceAct A I g m) ∈ supp A I I K := h
    rw [sliceMap_equivariant] at h'
    exact (deformAct_mem_supp_iff A I I g K _).mp h'))

/-- The `Γ_A`-fixed twisted chains of the slice, with support over `K`. -/
def sliceChains (K : KSet X) : ChainComplex (ModuleCat.{0} R) ℕ :=
  fixedChains R A.lab Finset.univ
    (HA.singularPair R (sliceSupport A I K)ᶜ) (sliceChainAct A R I K)

def sliceRawMap (K : KSet X) :
    HA.singularPair R (sliceSupport A I K)ᶜ ⟶ HA.singularPair R (supp A I I K)ᶜ :=
  HA.pairMap R _ _ (sliceMap A I) (fun _ hm h => hm h)

theorem sliceRawMap_equivariant (K : KSet X) (g : GA.Gamma A.lab Finset.univ) :
    sliceChainAct A R I K g ≫ sliceRawMap A R I K =
      sliceRawMap A R I K ≫ deformChainAct A R I I K g := by
  unfold sliceChainAct sliceRawMap deformChainAct
  rw [HA.pairMap_comp, HA.pairMap_comp]
  exact RelativePartial.pairCongr fun m => sliceMap_equivariant A I g m

/-- The chain map (4.3.14). -/
def sliceChainMap (K : KSet X) : sliceChains A R I K ⟶ twistedChains A R I I K :=
  fixedMap R A.lab Finset.univ _ (sliceChainAct A R I K) _ (deformChainAct A R I I K)
    (sliceRawMap A R I K) (sliceRawMap_equivariant A R I K)

def boundarySliceIncl : C(BoundarySliceSpace A I, SliceSpace A I) where
  toFun m := (m.1.val, m.2)
  continuous_toFun := Continuous.prod_mk (continuous_subtype_val.comp continuous_fst) continuous_snd

def boundarySliceMap : C(BoundarySliceSpace A I, ↥(boundaryPart A I I)) where
  toFun m := ⟨sliceMap A I (boundarySliceIncl A I m), m.1.property⟩
  continuous_toFun :=
    ((sliceMap A I).continuous.comp (boundarySliceIncl A I).continuous).subtype_mk _

def boundarySliceAct (g : GA.Gamma A.lab Finset.univ) :
    C(BoundarySliceSpace A I, BoundarySliceSpace A I) where
  toFun m := (GA.bdCont A I (GA.gammaRes A.lab (Finset.subset_univ I) g) m.1,
    GA.rhoI A.lab (Finset.univ \ I) (GA.gammaRes A.lab Finset.sdiff_subset g) m.2)
  continuous_toFun := Continuous.prod_mk
    ((GA.bdCont A I _).continuous.comp continuous_fst)
    ((GA.rhoI A.lab (Finset.univ \ I) _).continuous.comp continuous_snd)

theorem boundarySliceIncl_act (g : GA.Gamma A.lab Finset.univ) (m : BoundarySliceSpace A I) :
    boundarySliceIncl A I (boundarySliceAct A I g m) =
      sliceAct A I g (boundarySliceIncl A I m) := rfl

def boundarySliceSupport (K : KSet X) : Set (BoundarySliceSpace A I) :=
  boundarySliceMap A I ⁻¹' boundarySupport A I I K

def boundarySliceChainAct (K : KSet X) (g : GA.Gamma A.lab Finset.univ) :
    HA.singularPair R (boundarySliceSupport A I K)ᶜ ⟶
      HA.singularPair R (boundarySliceSupport A I K)ᶜ :=
  HA.pairMap R _ _ (boundarySliceAct A I g) (fun m hm h => hm (by
    have h' : sliceMap A I (sliceAct A I g (boundarySliceIncl A I m)) ∈ supp A I I K := h
    rw [sliceMap_equivariant] at h'
    exact (deformAct_mem_supp_iff A I I g K _).mp h'))

def boundarySliceChains (K : KSet X) : ChainComplex (ModuleCat.{0} R) ℕ :=
  fixedChains R A.lab Finset.univ
    (HA.singularPair R (boundarySliceSupport A I K)ᶜ) (boundarySliceChainAct A R I K)

def boundarySliceRawMap (K : KSet X) :
    HA.singularPair R (boundarySliceSupport A I K)ᶜ ⟶
      HA.singularPair R (boundarySupport A I I K)ᶜ :=
  HA.pairMap R _ _ (boundarySliceMap A I) (fun _ hm h => hm h)

theorem boundarySliceRawMap_equivariant (K : KSet X) (g : GA.Gamma A.lab Finset.univ) :
    boundarySliceChainAct A R I K g ≫ boundarySliceRawMap A R I K =
      boundarySliceRawMap A R I K ≫ boundaryChainAct A R I I K g := by
  unfold boundarySliceChainAct boundarySliceRawMap boundaryChainAct
  rw [HA.pairMap_comp, HA.pairMap_comp]
  exact RelativePartial.pairCongr fun m =>
    Subtype.ext (sliceMap_equivariant A I g (boundarySliceIncl A I m))

/-- The chain map onto the boundary part, the top row of (4.3.13). -/
def boundarySliceChainMap (K : KSet X) :
    boundarySliceChains A R I K ⟶ boundaryChains A R I I K :=
  fixedMap R A.lab Finset.univ _ (boundarySliceChainAct A R I K) _ (boundaryChainAct A R I I K)
    (boundarySliceRawMap A R I K) (boundarySliceRawMap_equivariant A R I K)

/-- Lemma 4.3.2: both slice maps are quasi-isomorphisms. To be proved. -/
def SliceQuasiIsoStatement : Prop :=
  GA.UnitsAt A.lab R → GA.LocallyOrientable A → ∀ (I : Finset ι) (K : KSet X),
    QuasiIso (sliceChainMap A R I K) ∧ QuasiIso (boundarySliceChainMap A R I K)

theorem coord_zero_of_foot {x : X} (y : A.Regular I)
    (p : GA.Foot A.transitions ∅ I y.val (A.base x)) (a : ι) (ha : a ∈ I) :
    A.charts.coord I ⟨a, ha⟩ y.val = 0 := by
  obtain ⟨_, hz, _⟩ := p
  exact hz ⟨a, ha⟩ (Finset.not_mem_empty a)

/-- The point `(y, 0)` of the slice over `x ∈ K` lies in the support. -/
theorem slice_point_mem (K : KSet X) (x : X) (hx : x ∈ K.1) (y : A.Regular I)
    (p : GA.Foot A.transitions ∅ I y.val (A.base x)) :
    (y, (0 : GA.E A.lab (Finset.univ \ I))) ∈ sliceSupport A I K := by
  refine ⟨?_, x, hx, p⟩
  show sliceVec A I y 0 = 0
  funext a
  unfold sliceVec
  split_ifs with h
  · exact coord_zero_of_foot A I y p a.val h
  · rfl

theorem boundarySlice_point_mem (K : KSet X) (x : X) (hx : x ∈ K.1) (y : GA.BoundaryRegular A I)
    (p : GA.Foot A.transitions ∅ I y.val.val (A.base x)) :
    (y, (0 : GA.E A.lab (Finset.univ \ I))) ∈ boundarySliceSupport A I K :=
  slice_point_mem A I K x hx y.val p

end Slice

/-! ## Local homology classes of fixed twisted chains -/

section LocalMap
variable {R : Type} [CommRing R] {M : Type} [TopologicalSpace M]

/-- The map of pairs `(M, M ∖ S) → (M, M ∖ p)` for `p ∈ S`. -/
def toPoint (S : Set M) (p : M) (hp : p ∈ S) :
    HA.singularPair R Sᶜ ⟶ HA.singularPair R ({p}ᶜ : Set M) :=
  HA.pairMap R _ _ (ContinuousMap.id M) (fun q hq h => hq (by
    have e : q = p := h
    exact e ▸ hp))

end LocalMap

/-! ## Vertex classes and the orientation identifications -/

section Identification
variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ} (A : GA.Atlas X ι d)
  (R : Type) [CommRing R] (h : GA.UnitsAt A.lab R)

/-- The chain degree of virtual cochain degree zero. -/
abbrev chainShift (A : GA.Atlas X ι d) : ℤ := d + (GA.dimE A.lab Finset.univ : ℤ)

/-- The class in `H⁰_vir(K rel ∂)` of a class of the vertex `(I, I)`. -/
def relVertexClass (I : Finset ι) (K : KSet X) (N : ℕ) (hN : (chainIndex (chainShift A)).f N = 0) :
    (twistedChains A R I I K).homology N ⟶ ((virtualRel A R h).obj K).homology 0 :=
  ((twistedChains A R I I K).extendHomologyIso (chainIndex (chainShift A)) hN).inv ≫
    HomologicalComplex.homologyMap (HA.vertexIncl (relDiagram A R h K) I) 0

/-- The singular chains of the slice relative to the complement of `(y, 0)`. -/
abbrev slicePair (I : Finset ι) (y : A.Regular I) : ChainComplex (ModuleCat.{0} R) ℕ :=
  HA.singularPair R
    ({(y, (0 : GA.E A.lab (Finset.univ \ I)))}ᶜ : Set (SliceSpace A I))

abbrev boundarySlicePair (I : Finset ι) (y : GA.BoundaryRegular A I) :
    ChainComplex (ModuleCat.{0} R) ℕ :=
  HA.singularPair R
    ({(y, (0 : GA.E A.lab (Finset.univ \ I)))}ᶜ : Set (BoundarySliceSpace A I))

variable (O : GA.OrientationSystem X R) (u : GA.NormalProductLaws A R)
  (e : GA.OrientationIdentification A R O)

/-- `w × v ∈ o_{E_A}` for `w ∈ o_{E_I}` and `v ∈ o_{E_{A∖I}}`. -/
def obsCross (I : Finset ι) (w : GA.ObsLine A.lab I R)
    (v : GA.ObsLine A.lab (Finset.univ \ I) R) : GA.ObsLine A.lab Finset.univ R :=
  (GA.obsDecomposition A R u I Finset.univ (Finset.subset_univ I)).symm (w ⊗ₜ[R] v)

/-- **The local description of the identification (4.3.2)** (Lemma 4.3.2): `j` identifies
`H⁰_vir(- rel ∂)` with `o_{X rel ∂}` and, on every diagonal slice class `c`, the local
homology class of `c` at `(y, 0)`, paired with `w × v`, is `η(w) × v`, where
`η = e_I(x, y)(j[c](x)) ∈ Hom(o_{E_I}, o_{X_I^reg})`. -/
def IsRelativeOrientationIdentification
    (j : HA.KArrow (HA.degreeZero (virtualRel A R h)) (orientationComplex O A.boundary)) : Prop :=
  ZerothIso j ∧
  ∀ (I : Finset ι) (K : KSet X) (x : X) (hx : x ∈ K.1) (y : A.Regular I)
    (p : GA.Foot A.transitions ∅ I y.val (A.base x)) (hy : y.val ∉ A.charts.bd I)
    (hN : (chainIndex (chainShift A)).f
      (GA.regDim A I + GA.dimE A.lab (Finset.univ \ I)) = 0)
    (c : (sliceChains A R I K).homology (GA.regDim A I + GA.dimE A.lab (Finset.univ \ I)))
    (w : GA.ObsLine A.lab I R) (v : GA.ObsLine A.lab (Finset.univ \ I) R),
    HomologicalComplex.homologyMap
        (evalChains A.lab Finset.univ _ (sliceChainAct A R I K) (obsCross A R u I w v) ≫
          toPoint (sliceSupport A I K) (y, 0) (slice_point_mem A I K x hx y p))
        (GA.regDim A I + GA.dimE A.lab (Finset.univ \ I)) c =
      HA.pointCross R u.leibniz y (0 : GA.E A.lab (Finset.univ \ I))
        (GA.regDim A I) (GA.dimE A.lab (Finset.univ \ I))
        ((eqToHom (GA.chartLine_of_not_bd A I y hy R)).hom
          (e I x y p (valueAt O A.boundary K x hx
            (zerothMap j K (relVertexClass A R h I K _ hN
              (HomologicalComplex.homologyMap (sliceChainMap A R I K) _ c)))) w) ⊗ₜ[R] v)

/-- **The local description of (4.3.1)** for the cones (4.3.13): a cycle of the absolute
vertex is a pair (boundary chain `a'`, chain `b`).  At an interior point the value is read from
`b`, coming from a slice chain, whatever `a'` is (`a'` is supported over the atlas boundary); at a
boundary point it is read from `a`, when both components come from the slices, the outward normal
being first in the cone as in (A.6.3).  The interior clause does not ask for a chain degree of the
first component, so it is not vacuous when `d + dim E_𝒜 = 0`. -/
def IsAbsoluteOrientationIdentification
    (j : HA.KArrow (HA.degreeZero (virtualAbs A R h)) (orientationComplex O ∅)) : Prop :=
  ZerothIso j ∧
  (∀ (I : Finset ι) (K : KSet X) (N : ℕ) (hN : (chainIndex (chainShift A)).f N = 0)
    (z : ((partialAbs A R I I).obj K).cycles 0)
    (a' : ↥(((boundaryK A R I I).obj K).X (0 + 1))) (b : (sliceChains A R I K).X N),
    (((partialAbs A R I I).obj K).iCycles 0).hom z =
      ((a', ((twistedChains A R I I K).extendXIso (chainIndex (chainShift A)) hN).inv.hom
          (((sliceChainMap A R I K).f N).hom b)) :
        ↥(((boundaryK A R I I).obj K).X (0 + 1)) × ↥(((partialRel A R I I).obj K).X 0)) →
    ∀ (x : X) (hx : x ∈ K.1),
      let s := zerothMap j K
        (HomologicalComplex.homologyMap (HA.vertexIncl (absDiagram A R h K) I) 0
          ((((partialAbs A R I I).obj K).homologyπ 0).hom z))
      ∀ (y : A.Regular I) (p : GA.Foot A.transitions ∅ I y.val (A.base x))
        (hy : y.val ∉ A.charts.bd I)
        (_ : N = GA.regDim A I + GA.dimE A.lab (Finset.univ \ I))
        (w : GA.ObsLine A.lab I R) (v : GA.ObsLine A.lab (Finset.univ \ I) R)
        (ζ : (slicePair A R I y).cycles
          (GA.regDim A I + GA.dimE A.lab (Finset.univ \ I)))
        (b' : (sliceChains A R I K).X (GA.regDim A I + GA.dimE A.lab (Finset.univ \ I)))
        (_ : HEq b b'),
        ((slicePair A R I y).iCycles
            (GA.regDim A I + GA.dimE A.lab (Finset.univ \ I))).hom ζ =
          ((evalChains A.lab Finset.univ _ (sliceChainAct A R I K) (obsCross A R u I w v) ≫
            toPoint (sliceSupport A I K) (y, 0) (slice_point_mem A I K x hx y p)).f
              (GA.regDim A I + GA.dimE A.lab (Finset.univ \ I))).hom b' →
        ((slicePair A R I y).homologyπ
            (GA.regDim A I + GA.dimE A.lab (Finset.univ \ I))).hom ζ =
          HA.pointCross R u.leibniz y (0 : GA.E A.lab (Finset.univ \ I))
            (GA.regDim A I) (GA.dimE A.lab (Finset.univ \ I))
            ((eqToHom (GA.chartLine_of_not_bd A I y hy R)).hom
              (e I x y p (valueAt O ∅ K x hx s) w) ⊗ₜ[R] v)) ∧
  (∀ (I : Finset ι) (K : KSet X) (N M : ℕ) (hN : (chainIndex (chainShift A)).f N = 0)
    (hM : (chainIndex (chainShift A)).f M = 1)
    (z : ((partialAbs A R I I).obj K).cycles 0)
    (a : (boundarySliceChains A R I K).X M) (b : (sliceChains A R I K).X N),
    (((partialAbs A R I I).obj K).iCycles 0).hom z =
      ((((boundaryChains A R I I K).extendXIso (chainIndex (chainShift A)) hM).inv.hom
          (((boundarySliceChainMap A R I K).f M).hom a),
        ((twistedChains A R I I K).extendXIso (chainIndex (chainShift A)) hN).inv.hom
          (((sliceChainMap A R I K).f N).hom b)) :
        ↥(((boundaryK A R I I).obj K).X (0 + 1)) × ↥(((partialRel A R I I).obj K).X 0)) →
    ∀ (x : X) (hx : x ∈ K.1),
      let s := zerothMap j K
        (HomologicalComplex.homologyMap (HA.vertexIncl (absDiagram A R h K) I) 0
          ((((partialAbs A R I I).obj K).homologyπ 0).hom z))
      ∀ (y : GA.BoundaryRegular A I) (p : GA.Foot A.transitions ∅ I y.val.val (A.base x))
        (_ : M = GA.regDim A I - 1 + GA.dimE A.lab (Finset.univ \ I))
        (w : GA.ObsLine A.lab I R) (v : GA.ObsLine A.lab (Finset.univ \ I) R)
        (ζ : (boundarySlicePair A R I y).cycles
          (GA.regDim A I - 1 + GA.dimE A.lab (Finset.univ \ I)))
        (a' : (boundarySliceChains A R I K).X
          (GA.regDim A I - 1 + GA.dimE A.lab (Finset.univ \ I)))
        (_ : HEq a a'),
        ((boundarySlicePair A R I y).iCycles
            (GA.regDim A I - 1 + GA.dimE A.lab (Finset.univ \ I))).hom ζ =
          ((evalChains A.lab Finset.univ _ (boundarySliceChainAct A R I K)
              (obsCross A R u I w v) ≫
            toPoint (boundarySliceSupport A I K) (y, 0)
              (boundarySlice_point_mem A I K x hx y p)).f
              (GA.regDim A I - 1 + GA.dimE A.lab (Finset.univ \ I))).hom a' →
        ((boundarySlicePair A R I y).homologyπ
            (GA.regDim A I - 1 + GA.dimE A.lab (Finset.univ \ I))).hom ζ =
          HA.pointCross R u.leibniz y (0 : GA.E A.lab (Finset.univ \ I))
            (GA.regDim A I - 1) (GA.dimE A.lab (Finset.univ \ I))
            ((eqToHom (GA.chartLine_of_bd A I y.val y.property R)).hom
              (e I x y.val p (valueAt O ∅ K x hx s) w) ⊗ₜ[R] v))

end Identification

/-! ## Purity, local `H⁰` and normalized gluing (Lemma 4.3.1, Proposition 4.3.3) -/

section Purity
variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ} (A : GA.Atlas X ι d)
  (R : Type) [CommRing R] (h : GA.UnitsAt A.lab R)

/-- Lemma 4.3.1, purity of the partial complexes. To be proved. -/
def PartialPurityStatement : Prop :=
  GA.UnitsAt A.lab R → GA.LocallyOrientable A → ∀ I J : Finset ι, I ⊆ J → HA.pureK (partialRel A R I J) ∧ HA.pureK (partialAbs A R I J)

/-- The complement of `V_I ∩ V_J`: `j_! j^* o_X` consists of sections vanishing there. -/
def outsideFoot (I J : Finset ι) : Set X := (A.regularImage I ∩ A.regularImage J)ᶜ

variable (O : GA.OrientationSystem X R)

/-- (4.3.1)–(4.3.2): local supports of the degree zero cohomology. To be proved. -/
def PartialZerothStatement : Prop :=
  GA.UnitsAt A.lab R → GA.LocallyOrientable A → GA.IsOrientation A R O →
  ∀ I J : Finset ι, I ⊆ J →
    (∃ j : HA.KArrow (HA.degreeZero (partialRel A R I J))
        (orientationComplex O (outsideFoot A I J ∪ A.boundary)), ZerothIso j) ∧
    (∃ j : HA.KArrow (HA.degreeZero (partialAbs A R I J))
        (orientationComplex O (outsideFoot A I J)), ZerothIso j)

variable (u : GA.NormalProductLaws A R) (e : GA.OrientationIdentification A R O)

/-- Proposition 4.3.3, normalized gluing: the local identifications commute with the
weighted transfers `(#Γ_{J∖J'})⁻¹` of Definition 4.2.6 and agree on the vertices with one
global identification satisfying the local description. To be proved. -/
def NormalizedGluingStatement : Prop :=
  GA.LocallyOrientable A → GA.CompatibleIdentification A R O e →
  ∃ (loc : ∀ I J : Finset ι, I ⊆ J → HA.KArrow (HA.degreeZero (partialRel A R I J))
        (orientationComplex O (outsideFoot A I J ∪ A.boundary)))
    (glob : HA.KArrow (HA.degreeZero (virtualRel A R h)) (orientationComplex O A.boundary)),
    (∀ I J (hIJ : I ⊆ J), ZerothIso (loc I J hIJ)) ∧
    IsRelativeOrientationIdentification A R h O u e glob ∧
    (∀ (I J I' J' : Finset ι) (a : I ⊆ I') (b : I' ⊆ J') (c : J' ⊆ J) (hIJ : I ⊆ J)
      (hsub : outsideFoot A I' J' ∪ A.boundary ⊆ outsideFoot A I J ∪ A.boundary)
      (K : KSet X) (z : ((partialRel A R I J).obj K).homology 0),
      zerothMap (loc I' J' b) K
          (HomologicalComplex.homologyMap
            (transitionWeight A.lab R h J J' • (relTransfer A R I J a b c).app K) 0 z) =
        (HA.alphaToCompactMap (coeffInclusion O hsub)).app (op K) (zerothMap (loc I J hIJ) K z)) ∧
    (∀ (I : Finset ι) (hsub : A.boundary ⊆ outsideFoot A I I ∪ A.boundary) (K : KSet X)
      (z : ((partialRel A R I I).obj K).homology 0),
      zerothMap glob K
          (HomologicalComplex.homologyMap (HA.vertexIncl (relDiagram A R h K) I) 0 z) =
        (HA.alphaToCompactMap (coeffInclusion O hsub)).app (op K)
          (zerothMap (loc I I (Finset.Subset.refl I)) K z))

/-- The absolute half of the normalized gluing of Proposition 4.3.3. To be proved. -/
def AbsoluteGluingStatement : Prop :=
  GA.LocallyOrientable A → GA.CompatibleIdentification A R O e →
  ∃ (loc : ∀ I J : Finset ι, I ⊆ J → HA.KArrow (HA.degreeZero (partialAbs A R I J))
        (orientationComplex O (outsideFoot A I J)))
    (glob : HA.KArrow (HA.degreeZero (virtualAbs A R h)) (orientationComplex O ∅)),
    (∀ I J (hIJ : I ⊆ J), ZerothIso (loc I J hIJ)) ∧
    IsAbsoluteOrientationIdentification A R h O u e glob ∧
    (∀ (I J I' J' : Finset ι) (a : I ⊆ I') (b : I' ⊆ J') (c : J' ⊆ J) (hIJ : I ⊆ J)
      (hsub : outsideFoot A I' J' ⊆ outsideFoot A I J)
      (K : KSet X) (z : ((partialAbs A R I J).obj K).homology 0),
      zerothMap (loc I' J' b) K
          (HomologicalComplex.homologyMap
            (transitionWeight A.lab R h J J' • (absTransfer A R I J a b c).app K) 0 z) =
        (HA.alphaToCompactMap (coeffInclusion O hsub)).app (op K) (zerothMap (loc I J hIJ) K z)) ∧
    (∀ (I : Finset ι) (hsub : (∅ : Set X) ⊆ outsideFoot A I I) (K : KSet X)
      (z : ((partialAbs A R I I).obj K).homology 0),
      zerothMap glob K
          (HomologicalComplex.homologyMap (HA.vertexIncl (absDiagram A R h K) I) 0 z) =
        (HA.alphaToCompactMap (coeffInclusion O hsub)).app (op K)
          (zerothMap (loc I I (Finset.Subset.refl I)) K z))

end Purity

/-! ## The comparison (4.3.17)–(4.3.18) -/

section Comparison

/-- The square of (A.5.3) with the specified arrows: `c` is the canonical comparison
`H^q F(X) → Ȟ^q(X; H⁰F)` followed by the identification `j`. -/
def comparisonSquare {X R : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] [CommRing R]
    (F G : HA.KComplex R X) (j : HA.KArrow (HA.degreeZero F) G) (q : ℤ)
    (c : (F.obj ⟨Set.univ, isCompact_univ⟩).homology q ≃ₗ[R] HA.compactCechH G q) : Prop :=
  ∀ z, ∃ w, HA.coefficient (HA.zeroArrow F) q w =
    HA.coefficient (HA.truncArrow F) q (HA.augment F q z) ∧ HA.coefficient j q w = c z

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ} (A : GA.Atlas X ι d)
  (R : Type) [CommRing R] (h : GA.UnitsAt A.lab R)

/-- Purity and the comparison (A.5.1) for both virtual cochain presheaves. To be proved. -/
def pureComparison : Prop :=
  GA.LocallyOrientable A →
    HA.pureK (virtualAbs A R h) ∧ HA.pureK (virtualRel A R h) ∧
    HA.comparison (virtualAbs A R h) ∧ HA.comparison (virtualRel A R h)

/-- The comparisons `H^q_vir(X rel ∂) ≅ Ȟ^q(X; o_{X rel ∂})` given by the formula: the
canonical map of (A.5.1) followed by an identification compatible with the equivariant
chart frames. -/
def relativeIdentification (O : GA.OrientationSystem X R) (q : ℤ) :
    Set (((virtualRel A R h).obj ⟨Set.univ, isCompact_univ⟩).homology q ≃ₗ[R]
      HA.compactCechH (orientationComplex O A.boundary) q) :=
  {c | ∃ (u : GA.NormalProductLaws A R) (e : GA.OrientationIdentification A R O),
    GA.CompatibleIdentification A R O e ∧
    ∃ j, IsRelativeOrientationIdentification A R h O u e j ∧
      comparisonSquare (virtualRel A R h) (orientationComplex O A.boundary) j q c}

/-- The comparisons `H^q_vir(X) ≅ Ȟ^q(X; o_X)`. -/
def absoluteIdentification (O : GA.OrientationSystem X R) (q : ℤ) :
    Set (((virtualAbs A R h).obj ⟨Set.univ, isCompact_univ⟩).homology q ≃ₗ[R]
      HA.compactCechH (orientationComplex O ∅) q) :=
  {c | ∃ (u : GA.NormalProductLaws A R) (e : GA.OrientationIdentification A R O),
    GA.CompatibleIdentification A R O e ∧
    ∃ j, IsAbsoluteOrientationIdentification A R h O u e j ∧
      comparisonSquare (virtualAbs A R h) (orientationComplex O ∅) j q c}

/-- Proposition 4.3.3 and Theorem 4.3.4 for an orientation with frames `e`. To be proved. -/
def OrientedComparisonStatement : Prop :=
  GA.LocallyOrientable A →
    pureComparison A R h ∧ SliceQuasiIsoStatement A R ∧ PartialPurityStatement A R ∧
    ∀ (O : GA.OrientationSystem X R) (e : GA.OrientationIdentification A R O),
      GA.CompatibleIdentification A R O e →
      ∃ u : GA.NormalProductLaws A R,
        PartialZerothStatement A R O ∧ NormalizedGluingStatement A R h O u e ∧
        AbsoluteGluingStatement A R h O u e ∧
        (∃! j, IsRelativeOrientationIdentification A R h O u e j) ∧
        (∃! j, IsAbsoluteOrientationIdentification A R h O u e j) ∧
        (∀ q : ℤ, (relativeIdentification A R h O q).Nonempty) ∧
        (∀ q : ℤ, (absoluteIdentification A R h O q).Nonempty)

end Comparison

/-! ## The virtual side of (4.4.1) -/

section Boundary
variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ} (A : GA.Atlas X ι d)
  (R : Type) [CommRing R] (h : GA.UnitsAt A.lab R)

/-- The interval diagram of the boundary complexes, with the weights of Definition 4.2.6. -/
def bdDiagram (K : KSet X) : HA.Diagram R (Finset ι) :=
  weightRight A.lab R h
    { obj := fun I J _ => (boundaryK A R I J).obj K
      map := fun {I J _ _} _ e' a b => (boundaryTransfer A R I J a e' b).app K
      map_id := fun {I J} e => congrArg (fun f => f.app K) (boundaryTransfer_id A R I J e)
      map_comp := fun {I J _ _ _ _} _ e' e'' a b c f =>
        congrArg (fun u => u.app K) (boundaryTransfer_comp A R I J a e' b c e'' f) }

def bdDiagramRes (K L : KSet X) (hKL : L.1 ⊆ K.1) :
    HA.DiagramHom (bdDiagram A R h K) (bdDiagram A R h L) where
  app I J _ := (boundaryK A R I J).res K L hKL
  naturality {I J I' J'} e e' a b := by
    change (transitionWeight A.lab R h J J' • (boundaryTransfer A R I J a e' b).app K) ≫
        (boundaryK A R I' J').res K L hKL =
      (boundaryK A R I J).res K L hKL ≫
        (transitionWeight A.lab R h J J' • (boundaryTransfer A R I J a e' b).app L)
    rw [Linear.smul_comp, Linear.comp_smul]
    exact congrArg (transitionWeight A.lab R h J J' • ·)
      ((boundaryTransfer A R I J a e' b).naturality K L hKL).symm

/-- `C^{•-1}_vir(K ∩ ∂X)`, the homotopy colimit of the boundary complexes. -/
def virtualBd : HA.KComplex R X where
  obj K := HA.totalDiagram (bdDiagram A R h K)
  res K L hKL := HA.totalMap (bdDiagramRes A R h K L hKL)
  res_id K := by
    have e : bdDiagramRes A R h K K (Set.Subset.refl K.1) = HA.DiagramHom.id (bdDiagram A R h K) :=
      HA.DiagramHom.ext _ _ fun I J _ => (boundaryK A R I J).res_id K
    exact (congrArg HA.totalMap e).trans (HA.totalMap_id (bdDiagram A R h K))
  res_comp K L M hKL hLM := by
    have e : HA.DiagramHom.comp (bdDiagramRes A R h K L hKL) (bdDiagramRes A R h L M hLM) =
        bdDiagramRes A R h K M (hLM.trans hKL) :=
      HA.DiagramHom.ext _ _ fun I J _ => (boundaryK A R I J).res_comp K L M hKL hLM
    exact (HA.totalMap_comp _ _).symm.trans (congrArg HA.totalMap e)

def bdDiagramArrow (K : KSet X) : HA.DiagramHom (bdDiagram A R h K) (relDiagram A R h K) where
  app I J _ := (boundaryArrow A R I J).app K
  naturality {I J I' J'} e e' a b := by
    change (transitionWeight A.lab R h J J' • (boundaryTransfer A R I J a e' b).app K) ≫
        (boundaryArrow A R I' J').app K =
      (boundaryArrow A R I J).app K ≫
        (transitionWeight A.lab R h J J' • (relTransfer A R I J a e' b).app K)
    rw [Linear.smul_comp, Linear.comp_smul]
    exact congrArg (transitionWeight A.lab R h J J' • ·) (boundary_square A R I J a e' b K)

/-- The first arrow of (4.4.1). -/
def virtualBoundaryArrow : HA.KArrow (virtualBd A R h) (virtualRel A R h) where
  app K := HA.totalMap (bdDiagramArrow A R h K)
  naturality K L hKL := by
    have e : HA.DiagramHom.comp (bdDiagramRes A R h K L hKL) (bdDiagramArrow A R h L) =
        HA.DiagramHom.comp (bdDiagramArrow A R h K) (relDiagramRes A R h K L hKL) :=
      HA.DiagramHom.ext _ _ fun I J _ => (boundaryArrow A R I J).naturality K L hKL
    exact (HA.totalMap_comp _ _).symm.trans
      ((congrArg HA.totalMap e).trans (HA.totalMap_comp _ _))

/-- `C^•_vir(K ∩ ∂X)`: the shift removes the degree of the normal line. -/
def virtualBoundary : HA.KComplex R X := HA.objectwiseShift (virtualBd A R h) 1

/-- The absolute virtual cochains are the cone of the first arrow (homotopy colimits commute
with cones): identifications compatible with the inclusion and with the vertices. -/
structure VirtualCone where
  iso : ∀ K : KSet X, (virtualAbs A R h).obj K ≅ (HA.kCone (virtualBoundaryArrow A R h)).obj K
  natural : ∀ (K L : KSet X) (hKL : L.1 ⊆ K.1),
    (virtualAbs A R h).res K L hKL ≫ (iso L).hom =
      (iso K).hom ≫ (HA.kCone (virtualBoundaryArrow A R h)).res K L hKL
  incl : ∀ K : KSet X, (virtualIncl A R h).app K ≫ (iso K).hom =
    (HA.CompactCech.kConeIncl (virtualBoundaryArrow A R h)).app K
  vertex : ∀ (I : Finset ι) (K : KSet X) (q : ℤ)
    (x : ((boundaryK A R I I).obj K).X (q + 1)) (y : ((partialRel A R I I).obj K).X q),
    ((iso K).hom.f q).hom (((HA.vertexIncl (absDiagram A R h K) I).f q).hom
        (((x, y) : ↥(((boundaryK A R I I).obj K).X (q + 1)) ×
          ↥(((partialRel A R I I).obj K).X q)) : ((partialAbs A R I I).obj K).X q)) =
      (((((HA.vertexIncl (bdDiagram A R h K) I).f (q + 1)).hom x,
        ((HA.vertexIncl (relDiagram A R h K) I).f q).hom y) :
        ↥(((virtualBd A R h).obj K).X (q + 1)) × ↥(((virtualRel A R h).obj K).X q)) :
        ((HA.kCone (virtualBoundaryArrow A R h)).obj K).X q)

/-- The second arrow `C_vir(X) → C_vir(∂X)` of (4.4.1) for a cone identification. -/
def virtualProjection (φ : VirtualCone A R h) (K : KSet X) :
    (virtualAbs A R h).obj K ⟶ (virtualBoundary A R h).obj K :=
  (φ.iso K).hom ≫ (HA.CompactCech.kConeProj (virtualBoundaryArrow A R h)).app K

/-- Exactness of the long sequence of (4.4.1) on global cohomology. The connecting map
takes a cycle `x` of the boundary to its image in the relative complex. To be proved. -/
def VirtualLongExactStatement (φ : VirtualCone A R h) : Prop :=
  ∀ q : ℤ,
    let K : KSet X := ⟨Set.univ, isCompact_univ⟩
    Function.Exact
      (HomologicalComplex.homologyMap ((virtualIncl A R h).app K) q).hom
      (HomologicalComplex.homologyMap (virtualProjection A R h φ K) q).hom ∧
    (∀ z : ((virtualRel A R h).obj K).homology (q + 1),
      HomologicalComplex.homologyMap ((virtualIncl A R h).app K) (q + 1) z = 0 ↔
      ∃ (x : ((virtualBoundary A R h).obj K).cycles q) (x' : ((virtualBd A R h).obj K).X (q + 1))
        (r : ((virtualRel A R h).obj K).cycles (q + 1)),
        HEq ((((virtualBoundary A R h).obj K).iCycles q).hom x) x' ∧
        (((virtualRel A R h).obj K).iCycles (q + 1)).hom r =
          (((virtualBoundaryArrow A R h).app K).f (q + 1)).hom x' ∧
        (((virtualRel A R h).obj K).homologyπ (q + 1)).hom r = z) ∧
    (∀ (x : ((virtualBoundary A R h).obj K).cycles q) (x' : ((virtualBd A R h).obj K).X (q + 1))
      (r : ((virtualRel A R h).obj K).cycles (q + 1)),
      HEq ((((virtualBoundary A R h).obj K).iCycles q).hom x) x' →
      (((virtualRel A R h).obj K).iCycles (q + 1)).hom r =
        (((virtualBoundaryArrow A R h).app K).f (q + 1)).hom x' →
      ((((virtualRel A R h).obj K).homologyπ (q + 1)).hom r = 0 ↔
        ∃ z : ((virtualAbs A R h).obj K).homology q,
          HomologicalComplex.homologyMap (virtualProjection A R h φ K) q z =
            (((virtualBoundary A R h).obj K).homologyπ q).hom x))

end Boundary

/-! ## The sheaf side (4.4.2) and Proposition 4.4.2 -/

section Pair
variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ} (A : GA.Atlas X ι d)
  (R : Type) [CommRing R] (O : GA.OrientationSystem X R)

variable (hb : GA.BoundaryRestrictionValid A) (Obd : GA.OrientationSystem ↥A.boundary R)
  (e : GA.OrientationIdentification A R O) (he : GA.CompatibleIdentification A R O e)
  (eb : GA.OrientationIdentification (GA.boundaryAtlas A hb) R Obd)
  (heb : GA.CompatibleIdentification (GA.boundaryAtlas A hb) R Obd eb)

/-- Compact sections of `i_* o_{∂X}`. -/
def boundarySections : HA.CompactModule R X :=
  HA.alphaToCompact (HA.directOpen (GA.boundaryInclusion A) Obd.openModule)

/-- The short sequence `0 → o_{X rel ∂} → o_X → i_* o_{∂X} → 0` of (4.4.2), on compact
sections. The normal line is suppressed as in Remark 4.4.1. -/
def orientationShortComplex : HA.CompactCech.KShortComplex R X where
  F := orientationSections O A.boundary
  G := orientationSections O ∅
  H := boundarySections A R Obd
  u := HA.alphaToCompactMap (coeffInclusion O (Set.empty_subset A.boundary))
  v := HA.alphaToCompactMap
    (vanishingIncl O ∅ ≫ GA.boundaryRestriction A hb O Obd e he eb heb)
  comp_zero K := by
    have h0 : coeffInclusion O (Set.empty_subset A.boundary) ≫
        (vanishingIncl O ∅ ≫ GA.boundaryRestriction A hb O Obd e he eb heb) = 0 := by
      apply NatTrans.ext
      funext U
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro a
      exact boundaryRestriction_vanishing A R O hb Obd e he eb heb U.unop a.val a.property
    change HA.aroundStalkMap (coeffInclusion O (Set.empty_subset A.boundary)) K.1 ≫
      HA.aroundStalkMap
        (vanishingIncl O ∅ ≫ GA.boundaryRestriction A hb O Obd e he eb heb) K.1 = 0
    rw [← HA.aroundStalkMap_comp, h0]
    apply Limits.colimit.hom_ext
    intro U
    rw [HA.aroundStalkMap_ι, Limits.comp_zero]
    exact Limits.zero_comp

/-- The standard connecting relation `δ : Ȟ^q(H) → Ȟ^{q+1}(F)` on Čech cochains: lift a
cocycle of `H` to a cochain of `G` over some finite compact cover and apply `d`. -/
def CechConnects (S : HA.CompactCech.KShortComplex R X) (q : ℤ)
    (a : HA.compactCechH (HA.CompactCech.moduleKComplex S.H) q)
    (b : HA.compactCechH (HA.CompactCech.moduleKComplex S.F) (q + 1)) : Prop :=
  ∃ (n : ℕ) (C : CompactCover X n)
    (η : (HA.compactTotal C (HA.CompactCech.moduleKComplex S.H)).cycles q)
    (γ : (HA.compactTotal C (HA.CompactCech.moduleKComplex S.G)).X q)
    (φ : (HA.compactTotal C (HA.CompactCech.moduleKComplex S.F)).cycles (q + 1)),
    ((HA.CompactCech.cechCoeffMap C (HA.CompactCech.moduleKArrow S.v)).f q).hom γ =
      ((HA.compactTotal C (HA.CompactCech.moduleKComplex S.H)).iCycles q).hom η ∧
    ((HA.CompactCech.cechCoeffMap C (HA.CompactCech.moduleKArrow S.u)).f (q + 1)).hom
        (((HA.compactTotal C (HA.CompactCech.moduleKComplex S.F)).iCycles (q + 1)).hom φ) =
      ((HA.compactTotal C (HA.CompactCech.moduleKComplex S.G)).d q (q + 1)).hom γ ∧
    a = (HA.refinementRelations (HA.CompactCech.moduleKComplex S.H) q).mkQ
      (HA.CompactCech.coverIn _ q C
        (((HA.compactTotal C (HA.CompactCech.moduleKComplex S.H)).homologyπ q).hom η)) ∧
    b = (HA.refinementRelations (HA.CompactCech.moduleKComplex S.F) (q + 1)).mkQ
      (HA.CompactCech.coverIn _ (q + 1) C
        (((HA.compactTotal C (HA.CompactCech.moduleKComplex S.F)).homologyπ (q + 1)).hom φ))

/-- The value in `o_{∂X, x}` of a compact section of `i_* o_{∂X}`. -/
def boundaryValueAt (K : KSet X) (x : ↥A.boundary) (hx : x.val ∈ K.1)
    (s : (boundarySections A R Obd).obj K) : Obd.fiber x :=
  GA.boundaryDirectIso A Obd x
    (((boundarySections A R Obd).res K ⟨{x.val}, isCompact_singleton⟩
      (Set.singleton_subset_iff.mpr hx)).hom s)

variable (h : GA.UnitsAt A.lab R)

/-- **The identification `H⁰_vir(∂X) ≅ i_* o_{∂X}`** (Theorem 4.3.4 for `∂X`), by its local
description: on the boundary diagonal slice the local class at `(y, 0)` paired with `w × v`
is `η(w) × v`, where `η` is the frame at `(x, y)` of the section of `o_X` which corresponds
to the value of `jb` under the fibre comparison `GA.boundaryFiber` (A.6.3). -/
def IsBoundaryOrientationIdentification (u : GA.NormalProductLaws A R)
    (jb : HA.KArrow (HA.degreeZero (virtualBoundary A R h))
      (HA.CompactCech.moduleKComplex (boundarySections A R Obd))) : Prop :=
  ZerothIso jb ∧
  ∀ (I : Finset ι) (K : KSet X) (M : ℕ) (hM : (chainIndex (chainShift A)).f M = 1)
    (z : ((virtualBoundary A R h).obj K).cycles 0)
    (a : (boundarySliceChains A R I K).X M),
    HEq ((((virtualBoundary A R h).obj K).iCycles 0).hom z)
      (((HA.vertexIncl (bdDiagram A R h K) I).f 1).hom
        (((boundaryChains A R I I K).extendXIso (chainIndex (chainShift A)) hM).inv.hom
          (((boundarySliceChainMap A R I K).f M).hom a))) →
    ∀ (x : ↥A.boundary) (hx : x.val ∈ K.1) (y : GA.BoundaryRegular A I)
      (p : GA.Foot A.transitions ∅ I y.val.val (A.base x.val))
      (_ : M = GA.regDim A I - 1 + GA.dimE A.lab (Finset.univ \ I))
      (w : GA.ObsLine A.lab I R) (v : GA.ObsLine A.lab (Finset.univ \ I) R)
      (ζ : (boundarySlicePair A R I y).cycles
        (GA.regDim A I - 1 + GA.dimE A.lab (Finset.univ \ I)))
      (a' : (boundarySliceChains A R I K).X
        (GA.regDim A I - 1 + GA.dimE A.lab (Finset.univ \ I)))
      (_ : HEq a a'),
      ((boundarySlicePair A R I y).iCycles
          (GA.regDim A I - 1 + GA.dimE A.lab (Finset.univ \ I))).hom ζ =
        ((evalChains A.lab Finset.univ _ (boundarySliceChainAct A R I K)
            (obsCross A R u I w v) ≫
          toPoint (boundarySliceSupport A I K) (y, 0)
            (boundarySlice_point_mem A I K x.val hx y p)).f
            (GA.regDim A I - 1 + GA.dimE A.lab (Finset.univ \ I))).hom a' →
      ((boundarySlicePair A R I y).homologyπ
          (GA.regDim A I - 1 + GA.dimE A.lab (Finset.univ \ I))).hom ζ =
        HA.pointCross R u.leibniz y (0 : GA.E A.lab (Finset.univ \ I))
          (GA.regDim A I - 1) (GA.dimE A.lab (Finset.univ \ I))
          ((eqToHom (GA.chartLine_of_bd A I y.val y.property R)).hom
            (e I x.val y.val p
              ((GA.boundaryFiber A hb O Obd e he eb heb x).symm
                (boundaryValueAt A R Obd K x hx
                  (zerothMap jb K
                    ((((virtualBoundary A R h).obj K).homologyπ 0).hom z)))) w) ⊗ₜ[R] v)

/-- Proposition 4.4.2: the squares (4.4.4) on `H⁰` and the three squares of (4.4.3),
including the connecting homomorphisms. To be proved. -/
def PairSequenceStatement : Prop :=
  GA.LocallyOrientable A →
  ∀ (u : GA.NormalProductLaws A R)
    (jr : HA.KArrow (HA.degreeZero (virtualRel A R h)) (orientationComplex O A.boundary))
    (ja : HA.KArrow (HA.degreeZero (virtualAbs A R h)) (orientationComplex O ∅)),
    IsRelativeOrientationIdentification A R h O u e jr →
    IsAbsoluteOrientationIdentification A R h O u e ja →
    ∃ (φ : VirtualCone A R h)
      (jb : HA.KArrow (HA.degreeZero (virtualBoundary A R h))
        (HA.CompactCech.moduleKComplex (boundarySections A R Obd))),
      let S := orientationShortComplex A R O hb Obd e he eb heb
      let K : KSet X := ⟨Set.univ, isCompact_univ⟩
      IsBoundaryOrientationIdentification A R O hb Obd e he eb heb h u jb ∧
      (∀ q : ℤ,
        (∃ c, comparisonSquare (virtualRel A R h) (orientationComplex O A.boundary) jr q c) ∧
        (∃ c, comparisonSquare (virtualAbs A R h) (orientationComplex O ∅) ja q c) ∧
        (∃ c, comparisonSquare (virtualBoundary A R h)
          (HA.CompactCech.moduleKComplex (boundarySections A R Obd)) jb q c)) ∧
      VirtualLongExactStatement A R h φ ∧
      S.stalkExact ∧
      (∀ (L : KSet X) (z : ((virtualRel A R h).obj L).homology 0),
        zerothMap ja L (HomologicalComplex.homologyMap ((virtualIncl A R h).app L) 0 z) =
          S.u.app (op L) (zerothMap jr L z)) ∧
      (∀ (L : KSet X) (z : ((virtualAbs A R h).obj L).homology 0),
        zerothMap jb L (HomologicalComplex.homologyMap (virtualProjection A R h φ L) 0 z) =
          S.v.app (op L) (zerothMap ja L z)) ∧
      ∀ (cr : ∀ q : ℤ, ((virtualRel A R h).obj K).homology q ≃ₗ[R]
            HA.compactCechH (orientationComplex O A.boundary) q)
        (ca : ∀ q : ℤ, ((virtualAbs A R h).obj K).homology q ≃ₗ[R]
            HA.compactCechH (orientationComplex O ∅) q)
        (cb : ∀ q : ℤ, ((virtualBoundary A R h).obj K).homology q ≃ₗ[R]
            HA.compactCechH (HA.CompactCech.moduleKComplex (boundarySections A R Obd)) q),
        (∀ q, comparisonSquare (virtualRel A R h) (orientationComplex O A.boundary) jr q (cr q)) →
        (∀ q, comparisonSquare (virtualAbs A R h) (orientationComplex O ∅) ja q (ca q)) →
        (∀ q, comparisonSquare (virtualBoundary A R h)
          (HA.CompactCech.moduleKComplex (boundarySections A R Obd)) jb q (cb q)) →
        ∀ q : ℤ,
          (∀ z, ca q (HomologicalComplex.homologyMap ((virtualIncl A R h).app K) q z) =
            HA.coefficient (HA.CompactCech.moduleKArrow S.u) q (cr q z)) ∧
          (∀ z, cb q (HomologicalComplex.homologyMap (virtualProjection A R h φ K) q z) =
            HA.coefficient (HA.CompactCech.moduleKArrow S.v) q (ca q z)) ∧
          (∀ (x : ((virtualBoundary A R h).obj K).cycles q)
            (x' : ((virtualBd A R h).obj K).X (q + 1))
            (r : ((virtualRel A R h).obj K).cycles (q + 1)),
            HEq ((((virtualBoundary A R h).obj K).iCycles q).hom x) x' →
            (((virtualRel A R h).obj K).iCycles (q + 1)).hom r =
              (((virtualBoundaryArrow A R h).app K).f (q + 1)).hom x' →
            CechConnects R S q
              (cb q ((((virtualBoundary A R h).obj K).homologyπ q).hom x))
              (cr (q + 1) ((((virtualRel A R h).obj K).homologyπ (q + 1)).hom r)))

end Pair

end ImplicitAtlas.Full.VA
end

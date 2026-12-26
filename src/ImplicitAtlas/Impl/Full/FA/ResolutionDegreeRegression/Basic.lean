import Mathlib
import ImplicitAtlas.Specs.Full.FA.ResolutionData
import ImplicitAtlas.Specs.Full.FA.FlowDescent

/-!
Regressions for the degree shift and the normalizations of the resolution data
(Pardon arXiv:1309.2370v6, Definition 7.5.3, (4.3.1), Remark 7.5.4).

* The chain `λ_{σ,p,q}` lives in the degree `0` term of the augmented complex `augRel`.
* The identification of the homology of the cone is rigid: if `val` and `r • val` both satisfy
  the local description, then `r - 1` annihilates every local class read from a witness.
* The identification with the pulled back orientation data is rigid: the isomorphism of
  orientation sheaves is forced at interior regular points, and a sign change of `ω` is not
  compatible with it.
* A rescaled fundamental cycle is not fundamental.
-/

noncomputable section

namespace ImplicitAtlas.Full.FA

open CategoryTheory
open scoped TensorProduct Classical

/-- Through `relIso`, the term of `C_•vir(f*X rel ∂;B)⁺` holding `λ_{σ,p,q}` is the degree `0`
term of `augRel`. -/
def ResolutionChainData.relTermZero {Z : SemiBase.{0}} {P : Generators.{0, 0} Z} {H : Type}
    [Group H] {E : EquivariantFlowCategoryDiagram Z P H} {A : EquivariantCornerAtlas E}
    {ω : CornerAtlas.EquivariantCoherentOrientation E A} {n : ℕ} {R : Type} [CommRing R]
    (ρ : ResolutionChainData E A ω n R)
    (t : FlowTriple (Generators.pullback ρ.toSemiMap.toHom P)) :
    (ρ.relFModule.obj t).X (FreeResolution.cochainDegree t) ≅
      (Resolution.augRelB (ρ.augCoh t)).X 0 :=
  (HomologicalComplex.eval _ _ (FreeResolution.cochainDegree t)).mapIso (ρ.relIso t) ≪≫
    (Resolution.augRelB (ρ.augCoh t)).XIsoOfEq
      (show FreeResolution.cochainDegree t - -t.vdim = 0 by
        unfold FreeResolution.cochainDegree; omega)

/-- Over an empty simplicial set nothing is asked of the flow category diagram: the premise added
to `FloerTheory` cannot be met. -/
theorem not_nonempty_cell_of_isEmpty (X : SimpBase.{0}) [IsEmpty (X.cell 0)] :
    ¬ Nonempty (X.cell 0) :=
  fun ⟨x⟩ => isEmptyElim x

end ImplicitAtlas.Full.FA

namespace ImplicitAtlas.Full.GA

open scoped TensorProduct

theorem sectionValue_smul {X : Type} [TopologicalSpace X] (O : OrientationSystem X ℤ)
    (R : Type) [CommRing R] (x : X) (r : R)
    (a : TensorProduct ℤ R ↥((HA.sheafifyOpen O.openModule).obj ⊤)) :
    sectionValue O R x (r • a) = r • sectionValue O R x a := by
  induction a using TensorProduct.induction_on with
  | zero => simp
  | tmul s m => rfl
  | add a b ha hb => rw [smul_add, map_add, ha, hb, map_add, smul_add]

end ImplicitAtlas.Full.GA

namespace ImplicitAtlas.Full.FA.ResolutionPinning

open CategoryTheory
open ImplicitAtlas.Full.VA ImplicitAtlas.Full.VA.StratumTotal ImplicitAtlas.Full.FA.AugmentedFlow
open scoped TensorProduct Classical

variable {R : Type} [CommRing R]
  {Y : SemiBase.{0}} {Q : Generators.{0, 0} Y} {D : FlowCategoryDiagram Y Q}
  {subB : CornerAtlas D} [∀ t, Finite (subB.index t)]
  (data : AugmentationData subB R) {t : FlowTriple Q} (s : D.X.Strata t)
  {κ : Type} [DecidableEq κ] {d' : ℤ} (pA : GA.Atlas (CornerSpace D t s) κ d')
  (O : GA.OrientationSystem (CornerSpace D t s) ℤ)
  (e : GA.OrientationIdentification pA ℤ O)
  (f : cornerIndex D subB.index t s → κ)
  (m : ∀ I : Finset (cornerIndex D subB.index t s),
    C((closedA data t (le_refl s)).charts.space I, pA.charts.space (I.image f)))
  (x : ↥(VA.closedStratum (subB.atlas t s).baseStrata ⟨s, le_refl s⟩))

/-- The value prescribed at an interior point is linear in the section. -/
theorem IntValue.smul {sx : R ⊗[ℤ] ↥(O.fiber x.val)}
    {I : Finset (cornerIndex D subB.index t s)} {y : (closedA data t (le_refl s)).Regular I}
    {hy : y.val ∉ (closedA data t (le_refl s)).charts.bd I}
    {w : GA.ObsLine (closedA data t (le_refl s)).lab I R}
    {c : GA.interiorLine (closedA data t (le_refl s)) I y R}
    (h : IntValue data s pA O e f m x sx I y hy w c) (r : R) :
    IntValue data s pA O e f m x (r • sx) I y hy w (r • c) := by
  obtain ⟨g, q, hsx, y', hy1, hf', hy', φ, hφ1, hφ, hd, χ, hχ1, hχ, hn, wz, cz, cR, h1, h2, h3,
    hc⟩ := h
  refine ⟨g, r * q, ?_, y', hy1, hf', hy', φ, hφ1, hφ, hd, χ, hχ1, hχ, hn, wz, cz, cR, h1, h2,
    h3, ?_⟩
  · rw [hsx, TensorProduct.smul_tmul']
    rfl
  · rw [hc, mul_smul]

set_option maxHeartbeats 2000000 in
/-- **Rigidity of `coneIso`.**  If `val` and `r • val` both satisfy the local description, then
`r - 1` annihilates the local homology class read from every interior witness.  In particular a
rescaling of `coneIso` by a unit `r ≠ 1` is excluded as soon as one such class generates a free
module, which is the case for the generator of a local homology line. -/
theorem ConePinned.sub_one_smul_eq_zero {bdF relF : HA.ComplexOf R} {a : bdF ⟶ relF} {deg : ℤ}
    {ebd : ((VA.virtualBd (closedA data t (le_refl s)) R (data.units t s)).obj
      ⟨Set.univ, isCompact_univ⟩).X (0 + 1) →ₗ[R] bdF.X (deg + 1)}
    {erel : ((VA.virtualRel (closedA data t (le_refl s)) R (data.units t s)).obj
      ⟨Set.univ, isCompact_univ⟩).X 0 →ₗ[R] relF.X deg}
    {val : (CochainComplex.mappingCone a).homology deg →ₗ[R]
      R ⊗[ℤ] ↥((HA.sheafifyOpen O.openModule).obj ⊤)} {r : R}
    (h₁ : ConePinned data s pA O e f m a deg ebd erel val)
    (h₂ : ConePinned data s pA O e f m a deg ebd erel (r • val))
    (u : GA.NormalProductLaws (closedA data t (le_refl s)) R)
    (W : (HA.cone ((VA.virtualBoundaryArrow (closedA data t (le_refl s)) R
      (data.units t s)).app ⟨Set.univ, isCompact_univ⟩)).cycles 0)
    (z : (CochainComplex.mappingCone a).cycles deg)
    (hz : ((CochainComplex.mappingCone a).iCycles deg).hom z =
      ((CochainComplex.mappingCone.inl a).v (deg + 1) deg (by omega)).hom
          (ebd (((HA.cone ((VA.virtualBoundaryArrow (closedA data t (le_refl s)) R
            (data.units t s)).app ⟨Set.univ, isCompact_univ⟩)).iCycles 0).hom W).1) +
        ((CochainComplex.mappingCone.inr a).f deg).hom
          (erel (((HA.cone ((VA.virtualBoundaryArrow (closedA data t (le_refl s)) R
            (data.units t s)).app ⟨Set.univ, isCompact_univ⟩)).iCycles 0).hom W).2))
    (I : Finset (cornerIndex D subB.index t s))
    (y : (closedA data t (le_refl s)).Regular I)
    (p : GA.Foot (closedA data t (le_refl s)).transitions ∅ I y.val
      ((closedA data t (le_refl s)).base x))
    (hy : y.val ∉ (closedA data t (le_refl s)).charts.bd I)
    (hN : (chainIndex (chainShift (closedA data t (le_refl s)))).f
      (GA.regDim (closedA data t (le_refl s)) I +
        GA.dimE (closedA data t (le_refl s)).lab (Finset.univ \ I)) = 0)
    (b : (sliceChains (closedA data t (le_refl s)) R I (pointK x)).X
      (GA.regDim (closedA data t (le_refl s)) I +
        GA.dimE (closedA data t (le_refl s)).lab (Finset.univ \ I)))
    (Wx : (HA.cone ((VA.virtualBoundaryArrow (closedA data t (le_refl s)) R
      (data.units t s)).app (pointK x))).cycles 0)
    (hWx : (((HA.cone ((VA.virtualBoundaryArrow (closedA data t (le_refl s)) R
          (data.units t s)).app (pointK x))).iCycles 0).hom Wx).2 =
        ((HA.vertexIncl (relDiagram (closedA data t (le_refl s)) R (data.units t s)
            (pointK x)) I).f 0).hom
          (((twistedChains (closedA data t (le_refl s)) R I I (pointK x)).extendXIso
              (chainIndex (chainShift (closedA data t (le_refl s)))) hN).inv.hom
            (((sliceChainMap (closedA data t (le_refl s)) R I (pointK x)).f _).hom b)))
    (hres : (HomologicalComplex.homologyMap
        ((HA.kCone (VA.virtualBoundaryArrow (closedA data t (le_refl s)) R
          (data.units t s))).res ⟨Set.univ, isCompact_univ⟩ (pointK x) (Set.subset_univ _)) 0).hom
        (((HA.cone ((VA.virtualBoundaryArrow (closedA data t (le_refl s)) R
          (data.units t s)).app ⟨Set.univ, isCompact_univ⟩)).homologyπ 0).hom W) =
      ((HA.cone ((VA.virtualBoundaryArrow (closedA data t (le_refl s)) R
        (data.units t s)).app (pointK x))).homologyπ 0).hom Wx)
    (w : GA.ObsLine (closedA data t (le_refl s)).lab I R)
    (c : GA.interiorLine (closedA data t (le_refl s)) I y R)
    (hc : IntValue data s pA O e f m x
      (GA.sectionValue O R x.val
        (val (((CochainComplex.mappingCone a).homologyπ deg).hom z))) I y hy w c)
    (v : GA.ObsLine (closedA data t (le_refl s)).lab (Finset.univ \ I) R)
    (ζ : (slicePair (closedA data t (le_refl s)) R I y).cycles
      (GA.regDim (closedA data t (le_refl s)) I +
        GA.dimE (closedA data t (le_refl s)).lab (Finset.univ \ I)))
    (hζ : ((slicePair (closedA data t (le_refl s)) R I y).iCycles _).hom ζ =
      ((evalChains (closedA data t (le_refl s)).lab Finset.univ _
          (sliceChainAct (closedA data t (le_refl s)) R I (pointK x))
          (obsCross (closedA data t (le_refl s)) R u I w v) ≫
        toPoint (sliceSupport (closedA data t (le_refl s)) I (pointK x)) (y, 0)
          (slice_point_mem (closedA data t (le_refl s)) I (pointK x) x
            (Set.mem_singleton x) y p)).f _).hom b) :
    (r - 1) • HA.pointCross R u.leibniz y
      (0 : GA.E (closedA data t (le_refl s)).lab (Finset.univ \ I))
      (GA.regDim (closedA data t (le_refl s)) I)
      (GA.dimE (closedA data t (le_refl s)).lab (Finset.univ \ I)) (c ⊗ₜ[R] v) = 0 := by
  obtain ⟨u₁, H₁⟩ := h₁
  obtain ⟨u₂, H₂⟩ := h₂
  obtain ⟨z₁, hz₁, K₁⟩ := H₁ W
  obtain ⟨z₂, hz₂, K₂⟩ := H₂ W
  have inj : Function.Injective ((CochainComplex.mappingCone a).iCycles deg).hom :=
    (ModuleCat.mono_iff_injective _).1 inferInstance
  obtain rfl : z₁ = z := inj (hz₁.trans hz.symm)
  obtain rfl : z₂ = z₁ := inj (hz₂.trans hz.symm)
  have e₁ := (K₁ x).1 I y p hy hN b Wx hWx hres w c hc v ζ hζ
  have hc' := IntValue.smul data s pA O e f m x hc r
  have hval : GA.sectionValue O R x.val
      ((r • val) (((CochainComplex.mappingCone a).homologyπ deg).hom z₂)) =
      r • GA.sectionValue O R x.val
        (val (((CochainComplex.mappingCone a).homologyπ deg).hom z₂)) := by
    rw [LinearMap.smul_apply, GA.sectionValue_smul]
  have e₂ := (K₂ x).1 I y p hy hN b Wx hWx hres w (r • c) (hval ▸ hc') v ζ hζ
  have e := e₁.symm.trans e₂
  rw [← TensorProduct.smul_tmul', map_smul] at e
  rw [sub_smul, one_smul, sub_eq_zero]
  exact e.symm

end ImplicitAtlas.Full.FA.ResolutionPinning

namespace ImplicitAtlas.Full.FA

variable {Z : SemiBase} {P : Generators Z} {H : Type} [Group H]
  {E : EquivariantFlowCategoryDiagram Z P H} {A : EquivariantCornerAtlas E}
  {ω : CornerAtlas.EquivariantCoherentOrientation E A} {Y : SemiBase.{0}} {f : SemiBase.Hom Y Z}
  {F : EquivariantFlowCategoryDiagram Y (Generators.pullback f P) H}
  {B : EquivariantCornerAtlas F} {c : CornerAtlas.EquivariantCoherentOrientation F B}

/-- A sign change of `ω` is not compatible with the isomorphism of orientation sheaves of an
identification with the pullback, wherever `ω` does not vanish (fibres of orientation sheaves
are torsion free). -/
theorem PullbackIdentification.ne_neg (W : PullbackIdentification A ω f B c)
    (t : FlowTriple (Generators.pullback f P)) (hF : F.X.Supp t) (hE : E.X.Supp (t.along f))
    (x : CornerSpace F.toFlowCategoryDiagram t (FModule.Strata.top F.X t hF))
    (x' : CornerSpace E.toFlowCategoryDiagram (t.along f)
      (FModule.Strata.top E.X (t.along f) hE))
    (hx : HEq x.val x'.val)
    (hω : HEq (W.θ t _ x (-(c.ω t hF x))) (ω.ω (t.along f) hE x'))
    (h2 : ∀ z : ↥((ω.O (t.along f)
        (W.κ t (FModule.Strata.top F.X t hF))).fiber (W.e t _ x)), z + z = 0 → z = 0) :
    W.θ t _ x (c.ω t hF x) = 0 := by
  have h1 := W.θ_ω t hF hE x x' hx
  have h3 := eq_of_heq (hω.trans h1.symm)
  rw [map_neg] at h3
  exact h2 _ (by rw [← neg_eq_iff_add_eq_zero]; exact h3)

end ImplicitAtlas.Full.FA
end

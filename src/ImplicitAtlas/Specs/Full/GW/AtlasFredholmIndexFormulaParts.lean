import ImplicitAtlas.Specs.Full.GW.AtlasFredholmIndexParts
import ImplicitAtlas.Impl.Full.GW.NormalizationRealIndex.Basic
import ImplicitAtlas.Impl.Full.GW.NodalIndexTransfer.Basic

/-! Pardon arXiv:1309.2370v6, B.5.1-2 and B.5.5-9.
Split interface for `XT3_GW_REG_FAMILY_FREDHOLM_INDEX_FORMULA`
(`PregluingClass → NearbyIndexFormula`). -/

noncomputable section
open scoped Manifold ContDiff
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.AtlasRegularityStages
open ImplicitAtlas.Full.GW.AtlasFamily ImplicitAtlas.Full.GW.AtlasFamily.FredholmParts
open Set Topology Filter

namespace ImplicitAtlas.Full.GW.AtlasFamily.FredholmParts.Index.FormulaParts
open AN EL DM NodalIndex

/-- The underlying abstract nodal curve of the fibre at parameter `p`. -/
def fibCurve {I : Context} (g : G I) (p : g.D.P) : NodalCurve :=
  (g.D.S.P.obj (g.D.base p)).val.curve

/-- The fibre map `u_p` pulled back along `realise` to the abstract nodal curve `fibCurve g p`. -/
def fibMap {I : Context} (g : G I) (p : g.D.P) : (fibCurve g p).C → I.X :=
  fun x => g.u p (g.D.S.P.realise (g.D.base p) x)

/-- Compact normalized pullback bundle `u_p^* TX` over `(fibCurve g p).N` together with
holomorphic charts, real frames `e`, distinct node pairs, and stabilizing-divisor marked points. -/
structure BundleData (I : Context) (g : G I) (p : g.D.P) where
  A : Type
  [finA : Fintype A]
  bundle : CompactNormalizedBundle (fibCurve g p).N A (Fin (Module.finrank ℝ I.V))
  chart_holo : ∀ a : A,
    IsOpen (bundle.S.chart a).source ∧
    ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω
      (fun z : (fibCurve g p).N => ((bundle.S.chart a z 0 : ℝ) : ℂ) +
        ((bundle.S.chart a z 1 : ℝ) : ℂ) * Complex.I) (bundle.S.chart a).source ∧
    ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω
      (fun w : ℂ => (bundle.S.chart a).symm ![w.re, w.im])
      {w : ℂ | ![w.re, w.im] ∈ (bundle.S.chart a).target}
  e : ∀ (_ : A) (z : (fibCurve g p).N),
    (Fin (Module.finrank ℝ I.V) → ℝ) ≃L[ℝ]
      TangentSpace 𝓘(ℝ, I.V) (fibMap g p ((fibCurve g p).ν z))
  e_cont : letI := I.J.ac.manifold
    ∀ a (v : Fin (Module.finrank ℝ I.V) → ℝ), ContinuousOn (fun z : (fibCurve g p).N =>
      (⟨fibMap g p ((fibCurve g p).ν z), e a z v⟩ : TangentBundle 𝓘(ℝ, I.V) I.X))
      (bundle.S.chart a).source
  e_smooth : letI := I.J.ac.manifold
    ∀ a (v : Fin (Module.finrank ℝ I.V) → ℝ), ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, I.V).tangent ∞
      (fun z : (fibCurve g p).N =>
        (⟨fibMap g p ((fibCurve g p).ν z), e a z v⟩ : TangentBundle 𝓘(ℝ, I.V) I.X))
      (bundle.S.chart a).source
  e_trans : ∀ a b z, z ∈ (bundle.S.chart a).source → z ∈ (bundle.S.chart b).source →
    ∀ v, e b z (Matrix.mulVec (bundle.T.trans a b z) v) = e a z v
  e_J : ∀ a z, z ∈ (bundle.S.chart a).source → ∀ v,
    e a z (Matrix.mulVec (bundle.J.J a (bundle.S.chart a z)) v) =
      I.J.ac.endo (fibMap g p ((fibCurve g p).ν z)) (e a z v)
  smooth_u : (fibCurve g p).IsSmooth 𝓘(ℝ, I.V) (fibMap g p)
  pushes_class : PushesCurveClass (fibCurve g p).surface (fibCurve g p).ν (fibMap g p) I.β
  pNode : Fin (fibCurve g p).numNodes → NodePair bundle.S (Fin (Module.finrank ℝ I.V))
  qMark : Fin g.D.S.stab.ℓ → MarkedPoint bundle.S
  TSub : Fin g.D.S.stab.ℓ → Submodule ℝ (Fin (Module.finrank ℝ I.V) → ℝ)
  distinct : DistinctIncidence pNode qMark TSub
  pNode_ν : ∀ i, (fibCurve g p).ν (pNode i).plus = (fibCurve g p).ν (pNode i).minus
  pNode_cover : ∀ z₁ z₂ : (fibCurve g p).N, z₁ ≠ z₂ →
    (fibCurve g p).ν z₁ = (fibCurve g p).ν z₂ →
    ∃ i, (z₁ = (pNode i).plus ∧ z₂ = (pNode i).minus) ∨
      (z₁ = (pNode i).minus ∧ z₂ = (pNode i).plus)
  pNode_glue : ∀ i (v : Fin (Module.finrank ℝ I.V) → ℝ),
    (e (pNode i).minusChart (pNode i).minus (Matrix.mulVec (pNode i).glue v) : I.V) =
      (e (pNode i).plusChart (pNode i).plus v : I.V)
  qMark_ν : ∀ j, g.D.S.P.realise (g.D.base p) ((fibCurve g p).ν (qMark j).pt) = g.tip p j
  TSub_eq : ∀ j (v : Fin (Module.finrank ℝ I.V) → ℝ),
    v ∈ TSub j ↔
      (e (qMark j).chart (qMark j).pt v : I.V) ∈ g.D.S.stab.D.tangent (g.u p (g.tip p j))

attribute [instance] BundleData.finA

theorem BundleData.pullbackGeometry {I : Context} {g : G I} {p : g.D.P} (B : BundleData I g p) :
    PullbackGeometry I.J (fibCurve g p) (fibMap g p) B.bundle :=
  ⟨B.chart_holo, B.e, B.e_cont, B.e_trans, B.e_J⟩

/-- Canonical vertical inclusions of the Fredholm comparison square (B.5.7) from the
unweighted nodal Sobolev realization into the weighted fibre `(w.f p)`. -/
structure CanonicalInclusions (I : Context) (g : G I) (w : W g) (p : g.D.P)
    (B : BundleData I g p)
    {Wsp Ysp : Type} [NormedAddCommGroup Wsp] [NormedSpace ℝ Wsp] [CompleteSpace Wsp]
    [NormedAddCommGroup Ysp] [NormedSpace ℝ Ysp] [CompleteSpace Ysp]
    (RW : SobolevRealization B.bundle.S B.bundle.T g.D.k 2 Wsp)
    (RY : SobolevRealization B.bundle.S B.bundle.F (g.D.k - 1) 2 Ysp)
    (evP evM : Fin (fibCurve g p).numNodes → Wsp →L[ℝ] (Fin (Module.finrank ℝ I.V) → ℝ))
    (evQ : Fin g.D.S.stab.ℓ → Wsp →L[ℝ] (Fin (Module.finrank ℝ I.V) → ℝ)) where
  i : (↥(continuousNodalSubspace B.pNode evP evM evQ B.TSub) × g.D.S.E) →L[ℝ] (w.f p).X
  j : Ysp →L[ℝ] (w.f p).H
  i_inj : Function.Injective i
  j_inj : Function.Injective j
  j_dense : DenseRange j
  i_coeff : ∀ (ξ : ↥(continuousNodalSubspace B.pNode evP evM evQ B.TSub)) (e : g.D.S.E),
    w.coeff p (i (ξ, e)) = e
  i_fld : ∀ (ξ : ↥(continuousNodalSubspace B.pNode evP evM evQ B.TSub)) (e : g.D.S.E)
    (a : B.A) (z : (fibCurve g p).N), z ∈ (B.bundle.S.chart a).source →
    IsPointValue B.bundle.S (RW.sec ξ.val) a z
      ((B.e a z).symm (w.fld p (i (ξ, e)) (g.D.S.P.realise (g.D.base p) ((fibCurve g p).ν z))))
  j_form : ∀ (η : Ysp) (a : B.A),
    RY.sec η a =ᵐ[MeasureTheory.volume.restrict (B.bundle.S.core a)]
      fun y =>
        let z := (B.bundle.S.chart a).symm y
        (B.e a z).symm
          (w.form p (j η) (g.D.S.P.norm (g.D.base p) z)
            (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ)
              (fun u => g.D.S.P.norm (g.D.base p) ((B.bundle.S.chart a).symm u)) y (planeDir 0)))

/-- Child 1 (`BUNDLE`): From `PregluingClass`, every good family eventually admits
a compact normalized pullback bundle `BundleData I g p` near `p = 0`. -/
def BundleExists : Prop :=
  PregluingClass →
    ∀ (I : Context) (g : G I), g.Good →
      ∀ᶠ p in 𝓝 (0 : g.D.P), Nonempty (BundleData I g p)

/-- Child 2 (`INCLUSIONS`): Given a compact normalized bundle and Sobolev realizations
with point evaluations, the canonical inclusions `i` and `j` exist. -/
def InclusionsExist : Prop :=
  ∀ (I : Context) (g : G I) (w : W g), g.Good → w.Good →
    ∀ᶠ p in 𝓝 (0 : g.D.P),
      ∀ (B : BundleData I g p)
        (Wsp Ysp : Type) [NormedAddCommGroup Wsp] [NormedSpace ℝ Wsp] [CompleteSpace Wsp]
        [NormedAddCommGroup Ysp] [NormedSpace ℝ Ysp] [CompleteSpace Ysp]
        (RW : SobolevRealization B.bundle.S B.bundle.T g.D.k 2 Wsp)
        (RY : SobolevRealization B.bundle.S B.bundle.F (g.D.k - 1) 2 Ysp)
        (evP evM : Fin (fibCurve g p).numNodes → Wsp →L[ℝ] (Fin (Module.finrank ℝ I.V) → ℝ))
        (evQ : Fin g.D.S.stab.ℓ → Wsp →L[ℝ] (Fin (Module.finrank ℝ I.V) → ℝ)),
        (∀ i, IsPointEvaluation B.bundle.S RW.sec (B.pNode i).plusChart (B.pNode i).plus (evP i).toLinearMap) →
        (∀ i, IsPointEvaluation B.bundle.S RW.sec (B.pNode i).minusChart (B.pNode i).minus (evM i).toLinearMap) →
        (∀ j, IsPointEvaluation B.bundle.S RW.sec (B.qMark j).chart (B.qMark j).pt (evQ j).toLinearMap) →
        Nonempty (CanonicalInclusions I g w p B RW RY evP evM evQ)

/-- Child 3 (`COMPARE`): On the canonical inclusions, `(w.f p).D` intertwines with
a compact perturbation `D|_L.coprod b + K` of the restricted unweighted operator `D`. -/
def OperatorCompare : Prop :=
  ∀ (I : Context) (g : G I) (w : W g), g.Good → w.Good →
    ∀ᶠ p in 𝓝 (0 : g.D.P),
      ∀ (B : BundleData I g p)
        (Wsp Ysp : Type) [NormedAddCommGroup Wsp] [NormedSpace ℝ Wsp] [CompleteSpace Wsp]
        [NormedAddCommGroup Ysp] [NormedSpace ℝ Ysp] [CompleteSpace Ysp]
        (RW : SobolevRealization B.bundle.S B.bundle.T g.D.k 2 Wsp)
        (RY : SobolevRealization B.bundle.S B.bundle.F (g.D.k - 1) 2 Ysp)
        (D : Wsp →L[ℝ] Ysp)
        (evP evM : Fin (fibCurve g p).numNodes → Wsp →L[ℝ] (Fin (Module.finrank ℝ I.V) → ℝ))
        (evQ : Fin g.D.S.stab.ℓ → Wsp →L[ℝ] (Fin (Module.finrank ℝ I.V) → ℝ))
        (inc : CanonicalInclusions I g w p B RW RY evP evM evQ),
        ActsAsOperator B.bundle g.D.k RW RY D →
        (∀ i, IsPointEvaluation B.bundle.S RW.sec (B.pNode i).plusChart (B.pNode i).plus (evP i).toLinearMap) →
        (∀ i, IsPointEvaluation B.bundle.S RW.sec (B.pNode i).minusChart (B.pNode i).minus (evM i).toLinearMap) →
        (∀ j, IsPointEvaluation B.bundle.S RW.sec (B.qMark j).chart (B.qMark j).pt (evQ j).toLinearMap) →
        ∃ (b : g.D.S.E →L[ℝ] Ysp)
          (K : (↥(continuousNodalSubspace B.pNode evP evM evQ B.TSub) × g.D.S.E) →L[ℝ] Ysp),
          IsCompactOperator K ∧
          ∀ x, (w.f p).D (inc.i x) =
            inc.j (((restrictedOperator D (continuousNodalSubspace B.pNode evP evM evQ B.TSub)).coprod b + K) x)

/-- Child 4 (`LIFT`): Elliptic regularity lifting across the canonical inclusions:
if `(w.f p).D x ∈ Set.range inc.j`, then `x ∈ Set.range inc.i`. -/
def EllipticLift : Prop :=
  ∀ (I : Context) (g : G I) (w : W g), g.Good → w.Good →
    ∀ᶠ p in 𝓝 (0 : g.D.P),
      ∀ (B : BundleData I g p)
        (Wsp Ysp : Type) [NormedAddCommGroup Wsp] [NormedSpace ℝ Wsp] [CompleteSpace Wsp]
        [NormedAddCommGroup Ysp] [NormedSpace ℝ Ysp] [CompleteSpace Ysp]
        (RW : SobolevRealization B.bundle.S B.bundle.T g.D.k 2 Wsp)
        (RY : SobolevRealization B.bundle.S B.bundle.F (g.D.k - 1) 2 Ysp)
        (evP evM : Fin (fibCurve g p).numNodes → Wsp →L[ℝ] (Fin (Module.finrank ℝ I.V) → ℝ))
        (evQ : Fin g.D.S.stab.ℓ → Wsp →L[ℝ] (Fin (Module.finrank ℝ I.V) → ℝ))
        (inc : CanonicalInclusions I g w p B RW RY evP evM evQ),
        (∀ i, IsPointEvaluation B.bundle.S RW.sec (B.pNode i).plusChart (B.pNode i).plus (evP i).toLinearMap) →
        (∀ i, IsPointEvaluation B.bundle.S RW.sec (B.pNode i).minusChart (B.pNode i).minus (evM i).toLinearMap) →
        (∀ j, IsPointEvaluation B.bundle.S RW.sec (B.qMark j).chart (B.qMark j).pt (evQ j).toLinearMap) →
        ∀ x : (w.f p).X, (w.f p).D x ∈ Set.range inc.j → x ∈ Set.range inc.i

end ImplicitAtlas.Full.GW.AtlasFamily.FredholmParts.Index.FormulaParts
end

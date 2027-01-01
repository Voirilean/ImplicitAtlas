import ImplicitAtlas.Specs.Full.GW.AtlasFredholmParts
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Comp.Fwd.Norm

/-!
# Normalization isomorphism, `(0,1)`-form transport, and tangent velocity for `Stabilization`

Connects the stable thickened representative `a` (from `Slice.Same`) to the geometric family
fibre `g.D.Riem p` via `normIso = e.lift.trans (g.D.S.P.norm (g.D.base p))`, defines the
parallel-transported `(0,1)`-form `transportForm : g.Form p` (verifying its algebraic `(0,1)`
conditions for `g.TargetSq`), and extracts the tangent direction `velDir : Directions a.val`.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.GW.AtlasFamily
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Comp.Fwd
open DM

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.Stabilization

set_option maxHeartbeats 800000

section Iso

variable {I : Context} {g : G I} {w : W g} {p : g.D.P}
  {a : StableThickened I.J I.β (FinFam I.data I.B)}

/-- Biholomorphism between the normalization of `a.val.domain` and `g.D.Riem p`. -/
def normIso
    (e : MarkedCurve.Iso a.val.domain
      (dropAux (n := I.n) (r := g.D.S.stab.ℓ) (g.D.S.P.obj (g.D.base p)).val)) :
    a.val.domain.curve.N ≃ₘ^ω⟮𝓘(ℂ, ℂ), 𝓘(ℂ, ℂ)⟯ g.D.Riem p :=
  e.lift.trans (g.D.S.P.norm (g.D.base p))

lemma normIso_ν
    (e : MarkedCurve.Iso a.val.domain
      (dropAux (n := I.n) (r := g.D.S.stab.ℓ) (g.D.S.P.obj (g.D.base p)).val))
    (z : a.val.domain.curve.N) :
    (g.D.norm p).ν (normIso (g := g) (p := p) e z) =
      g.D.S.P.realise (g.D.base p) (e.hom (a.val.domain.curve.ν z)) := by
  change (g.D.S.P.geom.norm (g.D.base p)).ν (g.D.S.P.norm (g.D.base p) (e.lift z)) = _
  rw [← g.D.S.P.descent (g.D.base p) (e.lift z), e.hom_ν z]
  rfl

lemma normIso_symm_ν
    (e : MarkedCurve.Iso a.val.domain
      (dropAux (n := I.n) (r := g.D.S.stab.ℓ) (g.D.S.P.obj (g.D.base p)).val))
    (z : g.D.Riem p) :
    g.D.S.P.realise (g.D.base p)
      (e.hom (a.val.domain.curve.ν ((normIso (g := g) (p := p) e).symm z))) =
      (g.D.norm p).ν z := by
  have h := normIso_ν (g := g) (p := p) e ((normIso (g := g) (p := p) e).symm z)
  simpa using h.symm

lemma contMDiff_normIso_real
    (e : MarkedCurve.Iso a.val.domain
      (dropAux (n := I.n) (r := g.D.S.stab.ℓ) (g.D.S.P.obj (g.D.base p)).val)) :
    ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (normIso (g := g) (p := p) e) :=
  contMDiff_real_of_complex (normIso (g := g) (p := p) e).contMDiff

lemma contMDiff_normIso_symm_real
    (e : MarkedCurve.Iso a.val.domain
      (dropAux (n := I.n) (r := g.D.S.stab.ℓ) (g.D.S.P.obj (g.D.base p)).val)) :
    ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (normIso (g := g) (p := p) e).symm :=
  contMDiff_real_of_complex (normIso (g := g) (p := p) e).symm.contMDiff

lemma mfderiv_normIso_j
    (e : MarkedCurve.Iso a.val.domain
      (dropAux (n := I.n) (r := g.D.S.stab.ℓ) (g.D.S.P.obj (g.D.base p)).val))
    (z : a.val.domain.curve.N) (v : TangentSpace 𝓘(ℝ, ℂ) z) :
    mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (normIso (g := g) (p := p) e) z
        (a.val.domain.curve.surface.j z v) =
      (g.D.norm p).surface.j (normIso (g := g) (p := p) e z)
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (normIso (g := g) (p := p) e) z v) := by
  let Φ := normIso (g := g) (p := p) e
  have hC : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) Φ z := Φ.contMDiff.mdifferentiable (by simp) z
  have hhasC : HasMFDerivAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) Φ z (mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) Φ z) := hC.hasMFDerivAt
  have hhasR : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Φ z
      ((mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) Φ z).restrictScalars ℝ) := by
    refine ⟨hhasC.1, ?_⟩
    have hf : HasFDerivAt (writtenInExtChartAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) z Φ)
        (mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) Φ z) (extChartAt 𝓘(ℂ, ℂ) z z) :=
      hasFDerivWithinAt_univ.mp (by simpa [modelWithCornersSelf_coe] using hhasC.2)
    simpa [modelWithCornersSelf_coe] using hasFDerivWithinAt_univ.mpr (hf.restrictScalars ℝ)
  rw [hhasR.mfderiv]
  let vC : ℂ := v
  change (mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) Φ z) (Complex.I • vC) =
    Complex.I • (mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) Φ z) vC
  exact map_smul _ Complex.I vC

lemma mfderiv_normIso_symm_j
    (e : MarkedCurve.Iso a.val.domain
      (dropAux (n := I.n) (r := g.D.S.stab.ℓ) (g.D.S.P.obj (g.D.base p)).val))
    (z : g.D.Riem p) (v : TangentSpace 𝓘(ℝ, ℂ) z) :
    mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (normIso (g := g) (p := p) e).symm z
        ((g.D.norm p).surface.j z v) =
      a.val.domain.curve.surface.j ((normIso (g := g) (p := p) e).symm z)
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (normIso (g := g) (p := p) e).symm z v) := by
  let Φ := (normIso (g := g) (p := p) e).symm
  have hC : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) Φ z := Φ.contMDiff.mdifferentiable (by simp) z
  have hhasC : HasMFDerivAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) Φ z (mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) Φ z) := hC.hasMFDerivAt
  have hhasR : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Φ z
      ((mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) Φ z).restrictScalars ℝ) := by
    refine ⟨hhasC.1, ?_⟩
    have hf : HasFDerivAt (writtenInExtChartAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) z Φ)
        (mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) Φ z) (extChartAt 𝓘(ℂ, ℂ) z z) :=
      hasFDerivWithinAt_univ.mp (by simpa [modelWithCornersSelf_coe] using hhasC.2)
    simpa [modelWithCornersSelf_coe] using hasFDerivWithinAt_univ.mpr (hf.restrictScalars ℝ)
  rw [hhasR.mfderiv]
  let vC : ℂ := v
  change (mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) Φ z) (Complex.I • vC) =
    Complex.I • (mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) Φ z) vC
  exact map_smul _ Complex.I vC

open Classical in
/-- Transport an ordinary `(0,1)`-form `η` on `a.val.domain.curve.N` to `g.Form p`,
setting it to `0` at node preimages and parallel-transporting from `a.val.u` to `g.u p`. -/
def transportForm
    (e : MarkedCurve.Iso a.val.domain
      (dropAux (n := I.n) (r := g.D.S.stab.ℓ) (g.D.S.P.obj (g.D.base p)).val))
    (η : ∀ z : a.val.domain.curve.N,
      TangentSpace 𝓘(ℝ, ℂ) z → TangentSpace 𝓘(ℝ, I.V) (a.val.u (a.val.domain.curve.ν z))) :
    g.Form p :=
  fun z v =>
    let q := (g.D.norm p).ν z
    if q.val ∈ g.D.reg then
      g.tube.pt (a.val.u (a.val.domain.curve.ν ((normIso (g := g) (p := p) e).symm z)))
        (g.u p q)
        (η ((normIso (g := g) (p := p) e).symm z)
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (normIso (g := g) (p := p) e).symm z v))
    else 0

lemma transportForm_alg (hg : g.Good) {ξ : (w.f p).X} (hdom : ξ ∈ w.dom p)
    (e : MarkedCurve.Iso a.val.domain
      (dropAux (n := I.n) (r := g.D.S.stab.ℓ) (g.D.S.P.obj (g.D.base p)).val))
    (hmap : ∀ c, (w.tuple p ξ).map (g.D.S.P.realise (g.D.base p) (e.hom c)) = a.val.u c)
    {η : ∀ z : a.val.domain.curve.N,
      TangentSpace 𝓘(ℝ, ℂ) z → TangentSpace 𝓘(ℝ, I.V) (a.val.u (a.val.domain.curve.ν z))}
    (hη : Form a.val η) (z : g.D.Riem p) :
    let q := (g.D.norm p).ν z
    (∃ l : ℂ →ₗ[ℝ] I.V, transportForm (g := g) (p := p) e η z = ⇑l) ∧
    (q.val ∉ g.D.reg → transportForm (g := g) (p := p) e η z = 0) ∧
    ∀ v : ℂ, transportForm (g := g) (p := p) e η z (Complex.I * v) =
      -I.J.ac.endo (g.u p q) (transportForm (g := g) (p := p) e η z v) := by
  classical
  dsimp only
  set q := (g.D.norm p).ν z
  set z' := (normIso (g := g) (p := p) e).symm z
  set c' := a.val.domain.curve.ν z'
  have hu_eq : a.val.u c' = (w.tuple p ξ).map q := by
    rw [← hmap c', normIso_symm_ν (g := g) (p := p) e z]
  have hmem_tgt : (a.val.u c', g.u p q) ∈ g.tube.target := by
    have hsrc : (⟨g.u p q, w.fld p ξ q⟩ : I.TX) ∈ g.tube.source := hdom.2.2.1 q
    have ht1 : (g.u p q, a.val.u c') ∈ g.tube.target := by
      rw [hu_eq]
      exact (hg.2.2.2.1.2.2.2.2.2.2.1 _ hsrc).1
    exact (hg.2.2.2.1.2.2.2.2.2.2.2 _ _ ht1).1
  refine ⟨?_, ?_, ?_⟩
  · by_cases hreg : q.val ∈ g.D.reg
    · obtain ⟨L, hL⟩ := (hη z').1
      refine ⟨(g.tube.pt (a.val.u c') (g.u p q)).toLinearMap.comp
        (L.comp (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (normIso (g := g) (p := p) e).symm z).toLinearMap), ?_⟩
      funext v
      simp only [transportForm, q, hreg, ↓reduceIte, LinearMap.comp_apply, LinearEquiv.coe_coe,
        ContinuousLinearMap.coe_coe]
      change g.tube.pt (a.val.u c') (g.u p q) (η z' _) =
        g.tube.pt (a.val.u c') (g.u p q) (L _)
      rw [hL]
      rfl
    · refine ⟨0, ?_⟩
      funext v
      simp only [transportForm, q, hreg, ↓reduceIte, LinearMap.zero_apply]
  · intro hnot
    funext v
    simp only [transportForm, q, hnot, ↓reduceIte, Pi.zero_apply]
  · intro v
    by_cases hreg : q.val ∈ g.D.reg
    · simp only [transportForm, q, hreg, ↓reduceIte]
      have hj : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (normIso (g := g) (p := p) e).symm z (Complex.I * v) =
          a.val.domain.curve.surface.j z'
            (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (normIso (g := g) (p := p) e).symm z v) :=
        mfderiv_normIso_symm_j (g := g) (p := p) e z v
      rw [hj]
      have hanti := (hη z').2 (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (normIso (g := g) (p := p) e).symm z v)
      change g.tube.pt (a.val.u c') (g.u p q)
          (η z' (a.val.domain.curve.surface.j z' _)) =
        -I.J.ac.endo (g.u p q) (g.tube.pt (a.val.u c') (g.u p q) (η z' _))
      rw [hanti, map_neg]
      have hpt := ((hg.2.2.2.1.2.2.2.2.2.2.2 (a.val.u c') (g.u p q) hmem_tgt).2.2.2
        (η z' (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (normIso (g := g) (p := p) e).symm z v))).2
      exact congrArg Neg.neg hpt
    · simp only [transportForm, q, hreg, ↓reduceIte, map_zero, neg_zero]

/-- Tangent direction along `a.val.u` induced by `ξ' : (w.f p).X` at a zero `ξ` via `g.tube.exp`. -/
def velDir (ξ ξ' : (w.f p).X)
    (e : MarkedCurve.Iso a.val.domain
      (dropAux (n := I.n) (r := g.D.S.stab.ℓ) (g.D.S.P.obj (g.D.base p)).val)) :
    Directions a.val :=
  fun c =>
    let q := g.D.S.P.realise (g.D.base p) (e.hom c)
    mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) (g.tube.exp (g.u p q)) (w.fld p ξ q) (w.fld p ξ' q)

end Iso

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.Stabilization

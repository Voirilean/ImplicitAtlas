import ImplicitAtlas.Specs.Full.HF.TrajectoriesSplit

noncomputable section

open scoped Manifold ContDiff Topology
open Set Filter
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.DM ImplicitAtlas.Full.AN

namespace ImplicitAtlas.Full.HF.TrajDMUniqueSplit

/-- An ordered triple of pairwise distinct marking indices in `Fin n`. -/
abbrev MarkTriple (n : ℕ) :=
  {t : Fin n × Fin n × Fin n // t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.1 ≠ t.2.2}

/-- Canonical characterization of the 3-mark stabilization map `M.curve.C → AN.RiemannSphere`
sending `(M.mark t.1.1, M.mark t.1.2.1, M.mark t.1.2.2)` to `(0, 1, ∞)` on a genus-0 marked curve:
continuous on `M.curve.C`, holomorphic on the normalization `M.curve.N`, injective on a unique
connected component `K` of `M.curve.N` (the median component of the triple), and constant on
every other connected component of `M.curve.N`. -/
def IsThreeMarkMap {n : ℕ} (M : GW.MarkedCurve 0 n) (t : MarkTriple n)
    (f : M.curve.C → AN.RiemannSphere) : Prop :=
  Continuous f ∧
  ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (f ∘ M.curve.ν) ∧
  f (M.mark t.1.1) = OnePoint.some 0 ∧
  f (M.mark t.1.2.1) = OnePoint.some 1 ∧
  f (M.mark t.1.2.2) = OnePoint.infty ∧
  ∃! K : ConnectedComponents M.curve.N,
    Set.InjOn (f ∘ M.curve.ν) {x | ConnectedComponents.mk x = K} ∧
    ∀ K' : ConnectedComponents M.curve.N, K' ≠ K →
      ∀ x y : M.curve.N, ConnectedComponents.mk x = K' → ConnectedComponents.mk y = K' →
        f (M.curve.ν x) = f (M.curve.ν y)

private lemma connectedComponents_mk_map {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {g : X → Y} (hg : Continuous g) {x y : X}
    (hxy : ConnectedComponents.mk x = ConnectedComponents.mk y) :
    ConnectedComponents.mk (g x) = ConnectedComponents.mk (g y) := by
  have hcc : connectedComponent x = connectedComponent y := Quotient.exact hxy
  have hy : y ∈ connectedComponent x := hcc ▸ mem_connectedComponent
  have hgy : g y ∈ connectedComponent (g x) :=
    (isPreconnected_connectedComponent.image g hg.continuousOn).subset_connectedComponent
      (mem_image_of_mem g mem_connectedComponent) (mem_image_of_mem g hy)
  exact Quotient.sound (connectedComponent_eq hgy)

/-- `IsThreeMarkMap` is invariant under precomposition by an isomorphism of marked curves. -/
theorem IsThreeMarkMap.comp_iso {n : ℕ} {M₁ M₂ : GW.MarkedCurve 0 n}
    (e : GW.MarkedCurve.Iso M₁ M₂) {t : MarkTriple n}
    {f : M₂.curve.C → AN.RiemannSphere} (hf : IsThreeMarkMap M₂ t f) :
    IsThreeMarkMap M₁ t (f ∘ e.hom) := by
  rcases hf with ⟨hcont, hhol, h0, h1, hinf, K, ⟨hinj, hconst⟩, huniq⟩
  have hcomp_ν : (f ∘ e.hom) ∘ M₁.curve.ν = (f ∘ M₂.curve.ν) ∘ e.lift := by
    funext x
    simp only [Function.comp_apply, e.hom_ν]
  refine ⟨hcont.comp e.continuous_hom, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hcomp_ν]
    exact hhol.comp e.lift.contMDiff
  · simp only [Function.comp_apply, e.hom_mark, h0]
  · simp only [Function.comp_apply, e.hom_mark, h1]
  · simp only [Function.comp_apply, e.hom_mark, hinf]
  · let eCC : ConnectedComponents M₁.curve.N ≃ ConnectedComponents M₂.curve.N :=
      { toFun := Quotient.lift (fun x => ConnectedComponents.mk (e.lift x)) fun _ _ h =>
          connectedComponents_mk_map e.lift.continuous (Quotient.sound h)
        invFun := Quotient.lift (fun y => ConnectedComponents.mk (e.lift.symm y)) fun _ _ h =>
          connectedComponents_mk_map e.lift.symm.continuous (Quotient.sound h)
        left_inv := fun c => Quotient.inductionOn c fun x => by
          change ConnectedComponents.mk (e.lift.symm (e.lift x)) = ConnectedComponents.mk x
          rw [e.lift.symm_apply_apply]
        right_inv := fun c => Quotient.inductionOn c fun y => by
          change ConnectedComponents.mk (e.lift (e.lift.symm y)) = ConnectedComponents.mk y
          rw [e.lift.apply_symm_apply] }
    have heCC_mk : ∀ x : M₁.curve.N, eCC (ConnectedComponents.mk x) = ConnectedComponents.mk (e.lift x) :=
      fun _ => rfl
    refine ⟨eCC.symm K, ⟨?_, ?_⟩, ?_⟩
    · intro x hx y hy hxy
      rw [hcomp_ν] at hxy
      have hx' : ConnectedComponents.mk (e.lift x) = K := by
        rw [← heCC_mk, hx, eCC.apply_symm_apply]
      have hy' : ConnectedComponents.mk (e.lift y) = K := by
        rw [← heCC_mk, hy, eCC.apply_symm_apply]
      exact e.lift.injective (hinj hx' hy' hxy)
    · intro K' hK' x y hx hy
      have hne : eCC K' ≠ K := fun h => hK' (eCC.injective (h.trans (eCC.apply_symm_apply K).symm))
      have hx' : ConnectedComponents.mk (e.lift x) = eCC K' := by rw [← heCC_mk, hx]
      have hy' : ConnectedComponents.mk (e.lift y) = eCC K' := by rw [← heCC_mk, hy]
      simpa only [Function.comp_apply, e.hom_ν] using hconst (eCC K') hne (e.lift x) (e.lift y) hx' hy'
    · intro K₁ ⟨hinj₁, hconst₁⟩
      apply eCC.injective
      rw [eCC.apply_symm_apply]
      refine huniq (eCC K₁) ⟨?_, ?_⟩
      · intro x hx y hy hxy
        have hx' : ConnectedComponents.mk (e.lift.symm x) = K₁ := by
          apply eCC.injective
          rw [heCC_mk, e.lift.apply_symm_apply]
          exact hx
        have hy' : ConnectedComponents.mk (e.lift.symm y) = K₁ := by
          apply eCC.injective
          rw [heCC_mk, e.lift.apply_symm_apply]
          exact hy
        have hxy' : ((f ∘ e.hom) ∘ M₁.curve.ν) (e.lift.symm x) =
            ((f ∘ e.hom) ∘ M₁.curve.ν) (e.lift.symm y) := by
          rw [hcomp_ν]
          simpa only [Function.comp_apply, e.lift.apply_symm_apply] using hxy
        exact e.lift.symm.injective (hinj₁ hx' hy' hxy')
      · intro K₂ hK₂ x y hx hy
        have hne : eCC.symm K₂ ≠ K₁ := fun h => hK₂ (by rw [← h, eCC.apply_symm_apply])
        have hx' : ConnectedComponents.mk (e.lift.symm x) = eCC.symm K₂ := by
          apply eCC.injective
          rw [heCC_mk, e.lift.apply_symm_apply, eCC.apply_symm_apply]
          exact hx
        have hy' : ConnectedComponents.mk (e.lift.symm y) = eCC.symm K₂ := by
          apply eCC.injective
          rw [heCC_mk, e.lift.apply_symm_apply, eCC.apply_symm_apply]
          exact hy
        have h := hconst₁ (eCC.symm K₂) hne (e.lift.symm x) (e.lift.symm y) hx' hy'
        simpa only [Function.comp_apply, e.hom_ν, e.lift.apply_symm_apply] using h

/-- Existence and uniqueness of the canonical 3-mark stabilization map on every stable genus-0
marked curve with `n ≥ 3` marks. -/
def ThreeMarkMapExistsUnique : Prop :=
  ∀ (n : ℕ), 3 ≤ n → ∀ (M : DM.StableMarked 0 n) (t : MarkTriple n),
    ∃! f : M.val.curve.C → AN.RiemannSphere, IsThreeMarkMap M.val t f

/-- The canonical 3-mark stabilization map selected by `IsThreeMarkMap`. -/
def canonicalThreeMarkMap (hEU : ThreeMarkMapExistsUnique) {n : ℕ} (hn : 3 ≤ n)
    (M : DM.StableMarked 0 n) (t : MarkTriple n) :
    M.val.curve.C → AN.RiemannSphere :=
  Classical.choose (hEU n hn M t).exists

theorem canonicalThreeMarkMap_spec (hEU : ThreeMarkMapExistsUnique) {n : ℕ} (hn : 3 ≤ n)
    (M : DM.StableMarked 0 n) (t : MarkTriple n) :
    IsThreeMarkMap M.val t (canonicalThreeMarkMap hEU hn M t) :=
  Classical.choose_spec (hEU n hn M t).exists

theorem canonicalThreeMarkMap_eq_of_is (hEU : ThreeMarkMapExistsUnique) {n : ℕ} (hn : 3 ≤ n)
    (M : DM.StableMarked 0 n) (t : MarkTriple n) {f : M.val.curve.C → AN.RiemannSphere}
    (hf : IsThreeMarkMap M.val t f) :
    f = canonicalThreeMarkMap hEU hn M t :=
  (hEU n hn M t).unique hf (canonicalThreeMarkMap_spec hEU hn M t)

theorem canonicalThreeMarkMap_iso_invariant (hEU : ThreeMarkMapExistsUnique) {n : ℕ} (hn : 3 ≤ n)
    {M₁ M₂ : DM.StableMarked 0 n} (e : GW.MarkedCurve.Iso M₁.val M₂.val)
    (t : MarkTriple n) (z : M₁.val.curve.C) :
    canonicalThreeMarkMap hEU hn M₂ t (e.hom z) = canonicalThreeMarkMap hEU hn M₁ t z := by
  have h1 : IsThreeMarkMap M₁.val t (canonicalThreeMarkMap hEU hn M₂ t ∘ e.hom) :=
    (canonicalThreeMarkMap_spec hEU hn M₂ t).comp_iso e
  exact congrFun (canonicalThreeMarkMap_eq_of_is hEU hn M₁ t h1) z

/-- Descended canonical 3-mark evaluation on `DM.PointedClasses 0 n`. -/
def canonicalCrossRatioPt (hEU : ThreeMarkMapExistsUnique) (n : ℕ) (hn : 3 ≤ n)
    (t : MarkTriple n) : DM.PointedClasses 0 n → AN.RiemannSphere :=
  Quotient.lift (fun p => canonicalThreeMarkMap hEU hn p.1 t p.2) fun p q hpq => by
    obtain ⟨f, hf, _hm, hfz⟩ := hpq
    obtain ⟨e, he⟩ := (DM.iso_mem_iff).1 hf
    have h1 := canonicalThreeMarkMap_iso_invariant hEU hn e t p.2
    have h2 : e.hom p.2 = q.2 := by
      have : f p.2 = q.2 := hfz
      rwa [← he] at this
    rw [h2] at h1
    exact h1.symm

/-- Descended canonical 3-mark evaluation of mark `l` on `DM.StableClasses 0 n`. -/
def canonicalCrossRatioMark (hEU : ThreeMarkMapExistsUnique) (n : ℕ) (hn : 3 ≤ n)
    (t : MarkTriple n) (l : Fin n) : DM.StableClasses 0 n → AN.RiemannSphere :=
  Quotient.lift (fun M => canonicalThreeMarkMap hEU hn M t (M.val.mark l)) fun M₁ M₂ hM => by
    obtain ⟨f, hf, _hm⟩ := hM
    obtain ⟨e, he⟩ := (DM.iso_mem_iff).1 hf
    have h1 := canonicalThreeMarkMap_iso_invariant hEU hn e t (M₁.val.mark l)
    rw [e.hom_mark l] at h1
    exact h1.symm

/-- Combined canonical cross-ratio tuple on `DM.PointedClasses 0 n`. -/
def canonicalCrossRatioTuple (hEU : ThreeMarkMapExistsUnique) (n : ℕ) (hn : 3 ≤ n)
    (p : DM.PointedClasses 0 n) :
    (MarkTriple n → AN.RiemannSphere) × (MarkTriple n × Fin n → AN.RiemannSphere) :=
  (fun t => canonicalCrossRatioPt hEU n hn t p,
   fun q => canonicalCrossRatioMark hEU n hn q.1 q.2
     (DM.UniversalCurve.coarseProjQuot (DM.markedRelation 0 n) p))

/-- Child 1 (`XT3_HF_TRAJ_DM_UNIQUE_INJ`): existence/uniqueness of `IsThreeMarkMap` and
injectivity of `canonicalCrossRatioTuple` on `DM.PointedClasses 0 n` for all `n ≥ 3`. -/
def CrossRatioInjectivityStep : Prop :=
  ∃ hEU : ThreeMarkMapExistsUnique,
    ∀ (n : ℕ) (hn : 3 ≤ n),
      Function.Injective (canonicalCrossRatioTuple hEU n hn)

/-- Child 2 (`XT3_HF_TRAJ_DM_UNIQUE_CONT`): continuity of `canonicalCrossRatioPt ∘ P.total`
on every `CurvePatch 0 n` (`n ≥ 3`) without `CurvePatchHolomorphic`. -/
def CrossRatioContinuityStep : Prop :=
  ∀ (hEU : ThreeMarkMapExistsUnique) (n : ℕ) (hn : 3 ≤ n)
    (P : DM.CurvePatch 0 n) (t : MarkTriple n),
    Continuous (fun z : P.T => canonicalCrossRatioPt hEU n hn t (P.total z))

end ImplicitAtlas.Full.HF.TrajDMUniqueSplit

import ImplicitAtlas.Specs.Full.GW.AtlasFredholmFormulaParts
import ImplicitAtlas.Specs.Full.GW.AtlasFredholmParts
import ImplicitAtlas.Specs.Full.GW.AtlasFredholmIndexParts
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Formula.Bundle
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Formula.Points
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Formula.Model
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Formula.Absorb
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Formula.Strong
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Comp.Fwd.Norm

/-! The index formula from the three comparison statements: the compact model on the
normalization has the required index, and the linearized operator of the chart differs from
it by the two isometric-type inclusions of the comparison criterion. -/

noncomputable section
open scoped Manifold ContDiff Topology
open MeasureTheory Set Filter

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Formula

-- `GW.Vertical` stays closed: it also has `Model` and `Coordinates`.
open ImplicitAtlas.Full ImplicitAtlas.Full.GW
open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL ImplicitAtlas.Full.DM
open ImplicitAtlas.Full.GW.AtlasFamily ImplicitAtlas.Full.GW.AtlasFamily.IndexFormula

/-- Only the preimages of nodes can leave the smooth locus of the family. -/
lemma finite_singular {I : Context} (g : G I) (p : g.D.P) :
    {z : (curve g p).N | (point g p z).val ∉ g.D.reg}.Finite := by
  have hdesc : ∀ z', point g p z' =
      (g.D.S.P.geom.norm (g.D.base p)).ν (g.D.S.P.norm (g.D.base p) z') :=
    fun z' => g.D.S.P.descent (g.D.base p) z'
  have hsub : {z : (curve g p).N | (point g p z).val ∉ g.D.reg} ⊆
      (curve g p).ν ⁻¹' (curve g p).nodes := by
    intro z hz
    have hz' : ((g.D.S.P.geom.norm (g.D.base p)).ν
        (g.D.S.P.norm (g.D.base p) z)).val ∉ g.D.reg := by
      rw [← hdesc z]; exact hz
    obtain ⟨x, y, hxy, hfib⟩ := (g.D.S.P.geom.norm (g.D.base p)).two_lifts _ hz'
    have key : ∀ t, (g.D.S.P.geom.norm (g.D.base p)).ν t =
          (g.D.S.P.geom.norm (g.D.base p)).ν (g.D.S.P.norm (g.D.base p) z) →
        (curve g p).ν ((g.D.S.P.norm (g.D.base p)).symm t) = (curve g p).ν z := by
      intro t ht
      apply (g.D.S.P.realise (g.D.base p)).injective
      change point g p ((g.D.S.P.norm (g.D.base p)).symm t) = point g p z
      rw [hdesc, hdesc, (g.D.S.P.norm (g.D.base p)).apply_symm_apply, ht]
    refine ⟨(g.D.S.P.norm (g.D.base p)).symm x, (g.D.S.P.norm (g.D.base p)).symm y, ?_, ?_, ?_⟩
    · exact fun h => hxy ((g.D.S.P.norm (g.D.base p)).symm.injective h)
    · exact key x ((hfib x).2 (Or.inl rfl))
    · exact key y ((hfib y).2 (Or.inr rfl))
  refine Set.Finite.subset ?_ hsub
  refine Set.Finite.preimage' (curve g p).nodes_finite fun c hc => ?_
  obtain ⟨a, b, hab, ha, hb⟩ := hc
  refine Set.Finite.subset ((Set.finite_singleton b).insert a) fun z hz => ?_
  have hz' : (curve g p).ν z = c := hz
  rcases (curve g p).fibre_le_two a b z (ha.trans hb.symm) (ha.trans hz'.symm) with
    h | h | h
  · exact absurd h hab
  · exact Or.inl h.symm
  · exact Or.inr h.symm

lemma finite_singular_chart {I : Context} (g : G I) (p : g.D.P) {A : Type} [Fintype A]
    (B : CompactNormalizedBundle (curve g p).N A (Fin (Module.finrank ℝ I.V))) (a : A) :
    {y : PlaneCoord | y ∈ (B.S.chart a).target ∧
      (point g p ((B.S.chart a).symm y)).val ∉ g.D.reg}.Finite := by
  refine Set.Finite.of_finite_image (f := (B.S.chart a).symm) ?_ ?_
  · exact (finite_singular g p).subset (by rintro _ ⟨y, hy, rfl⟩; exact hy.2)
  · exact (B.S.chart a).symm.injOn.mono fun y hy => hy.1

/-- The divisor has real codimension two. -/
lemma finrank_quot_tangent {I : Context} (g : G I) (x : I.X) (hx : x ∈ g.D.S.stab.D.carrier) :
    Module.finrank ℝ (TangentSpace 𝓘(ℝ, I.V) x ⧸ g.D.S.stab.D.tangent x) = 2 := by
  obtain ⟨-, -, -, q, -, hs, ht, -⟩ := g.D.S.stab.D.localModel x hx
  rw [ht]
  exact (LinearMap.quotKerEquivOfSurjective _ hs).finrank_eq.trans (by simp)

/-- **The index formula from linearization, embedding and lifting.** -/
theorem formula_of (hA : LinearizeStatement) (hB : EmbedStatement) (hC : LiftStatement)
    (hcls : FredholmParts.PregluingClass) : FredholmParts.Index.NearbyIndexFormula := by
  intro I g w hg hw
  have hk : IsStandingOrder g.D.k := by
    obtain ⟨-, -, -, -, -, -, -, -, hk, -⟩ := hg.1
    exact hk
  have hΩ : g.D.Ω ∈ 𝓝 (0 : g.D.P) := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hΩo, hΩ0, -⟩ := hg.1
    exact hΩo.mem_nhds hΩ0
  filter_upwards [hcls I g hg, hA I g w hg hw, hB I g w hg hw, hC I g w hg hw, hΩ]
    with p hrep hAp hBp hCp hpΩ
  intro hF
  haveI : FiniteDimensional ℝ I.V := I.J.ac.finite
  haveI := I.J.ac.manifold
  have hP := hg.2.2.2.2.1.2.2 p hpΩ
  -- the preglued map on the abstract curve
  have hu : (curve g p).IsSmooth 𝓘(ℝ, I.V)
      (fun c => g.u p (g.D.S.P.realise (g.D.base p) c)) := by
    have h1 : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, I.V) ∞ (g.u p ∘ (g.D.norm p).ν) := hP.1
    have h2 := h1.comp (contMDiff_real_of_complex (g.D.S.P.norm (g.D.base p)).contMDiff)
    have heq : (fun c => g.u p (g.D.S.P.realise (g.D.base p) c)) ∘ (curve g p).ν =
        (g.u p ∘ (g.D.norm p).ν) ∘ g.D.S.P.norm (g.D.base p) :=
      funext fun z => congrArg (g.u p) (g.D.S.P.descent (g.D.base p) z)
    show ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, I.V) ∞
      ((fun c => g.u p (g.D.S.P.realise (g.D.base p) c)) ∘ (curve g p).ν)
    rw [heq]
    exact h2
  have hβ := ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Comp.Fwd.pushesCurveClass_of_norm
    (P := g.D.S.P) (g.D.base p) (u := g.u p) hrep
  obtain ⟨A, iA, B, e, hch, hsm, htr, hJ⟩ := exists_pullbackBundle I.J (curve g p)
    (fun c => g.u p (g.D.S.P.realise (g.D.base p) c)) hu
  have hB' : NodalIndex.PullbackGeometry I.J (curve g p)
      (fun c => g.u p (g.D.S.P.realise (g.D.base p) c)) B :=
    ⟨hch, e, fun a v => (hsm a v).continuousOn, htr, hJ⟩
  let F : Frames g p B :=
    { isOpen_source := fun a => (hch a).1
      holomorphic := fun a => (hch a).2.1
      holomorphic_symm := fun a => (hch a).2.2
      e := e
      smooth := hsm
      trans := htr
      complex := hJ }
  obtain ⟨Z, m, lam, β, hL⟩ := hAp A B F
  -- marked points, divisor, nodes
  have hmk_eq : ∀ j, tipMark g p j =
      (g.D.S.P.obj (g.D.base p)).val.mark (Fin.natAdd I.n j) := fun j =>
    (g.D.S.P.realise (g.D.base p)).toEquiv.symm_apply_eq.2
      (Subtype.ext (g.D.S.P.mark (g.D.base p) (Fin.natAdd I.n j)).symm)
  have hmk : legalMarks (curve g p).ν (fun j => tipMark g p j) := by
    have hleg := (g.D.S.P.obj (g.D.base p)).val.legal
    rw [show (fun j => tipMark g p j) =
      fun j => (g.D.S.P.obj (g.D.base p)).val.mark (Fin.natAdd I.n j) from funext hmk_eq]
    refine ⟨hleg.1.comp fun a b h => Fin.ext ?_, fun j => hleg.2 _⟩
    simpa using congrArg Fin.val h
  let T' : Fin g.D.S.stab.ℓ → Submodule ℝ I.V :=
    fun j => g.D.S.stab.D.tangent (g.u p (g.tip p j))
  have hT : ∀ j, Module.finrank ℝ (I.V ⧸ T' j) = 2 := by
    intro j
    have h0 : ∀ᶠ v : I.V in 𝓝 0,
        g.tube.exp (g.u p (g.tip p j)) v ∈ g.D.S.stab.D.interior ↔
          v ∈ g.D.S.stab.D.tangent (g.u p (g.tip p j)) := hP.2.2.1 j
    have hexp : g.tube.exp (g.u p (g.tip p j)) 0 = g.u p (g.tip p j) :=
      (hg.2.2.2.1.2.2.2.2.2.1 (g.u p (g.tip p j))).2.1
    have hmem := h0.self_of_nhds.2 (Submodule.zero_mem _)
    rw [hexp] at hmem
    exact finrank_quot_tangent g _ hmem.1
  obtain ⟨nd, q, T, hd, hnode, hsurj, hglue, htip, htan⟩ :=
    exists_incidence (Γ := curve g p) B.S e (fun j => tipMark g p j) hmk T' hT
  have hInc : Incidence F nd q T := ⟨hnode, hsurj, hglue, htip, htan⟩
  -- the compact model
  let Zt : ZeroOneTerm B := ⟨Z, hL.Z_smooth, hL.Z_compat⟩
  obtain ⟨W, Y, iW, sW, cW, iY, sY, cY, RW, RY, Dm, hDm, l, rgt, t, hl, hr, ht, hfred⟩ :=
    exists_compactModel I.J (curve g p)
      (fun c => g.u p (g.D.S.P.realise (g.D.base p) c)) I.β I.c hu hβ I.chern Zt.absorbed
      hB' g.D.k hk nd q T hd g.D.S.E
  let N : Model B nd q :=
    { Wc := W, Yc := Y, normedW := iW, spaceW := sW, completeW := cW,
      normedY := iY, spaceY := sY, completeY := cY,
      RW := RW, RY := RY, l := l, r := rgt, t := t,
      eval_l := hl, eval_r := hr, eval_t := ht }
  obtain ⟨i, j, hCo⟩ := hBp A B F nd q T hInc N
  -- the finite rank terms of the linearization
  have hy : ∀ k : Fin m, ∃ y : N.Yc,
      ∀ a, N.RY.sec y a =ᵐ[volume.restrict (B.S.core a)] β k a := fun k =>
    N.RY.surj _ (mem_sobolevSections_of_smooth B.S B.F (g.D.k - 1) 2 (β k)
      B.hasOpenOverlaps (fun a => hL.β_smooth k (g.D.k - 1) a) (hL.β_compat k))
  choose yv hyv using hy
  let K : (↥(N.constrained T) × g.D.S.E) →L[ℝ] N.Yc :=
    (∑ k, (lam k).smulRight (yv k)).comp i
  have hK : IsCompactOperator K := (isCompactOperator_sum_smulRight lam yv).comp_clm i
  let D0 : (↥(N.constrained T) × g.D.S.E) →L[ℝ] N.Yc :=
    (restrictedOperator Dm (N.constrained T)).coprod (0 : g.D.S.E →L[ℝ] N.Yc) + K
  have hfd := hfred (0 : g.D.S.E →L[ℝ] N.Yc) K hK
  have hcomm : ∀ v, (w.f p).D (i v) = j (D0 v) := by
    intro v
    refine hCo.form_ext _ _ fun a => ?_
    have hsub : B.S.core a ⊆ (B.S.chart a).target :=
      subset_closure.trans (B.S.relCompact_core a).2
    have hD0 : D0 v = Dm v.1.1 + ∑ k, lam k (i v) • yv k := by
      simp [D0, K, ContinuousLinearMap.sum_apply]
    have hform : ∀ᵐ x ∂volume.restrict (B.S.core a),
        formValue w B (j (D0 v)) a x = F.e a ((B.S.chart a).symm x) (N.RY.sec (D0 v) a x) :=
      ae_restrict_of_ae_restrict_of_subset hsub (hCo.form_eq (D0 v) a)
    have hsec : ∀ x, N.RY.sec (D0 v) a x =
        N.RY.sec (Dm v.1.1) a x + ∑ k, lam k (i v) • N.RY.sec (yv k) a x := by
      intro x
      simp [hD0, map_add, map_sum, map_smul, Finset.sum_apply]
    have hβae : ∀ᵐ x ∂volume.restrict (B.S.core a), ∀ k, N.RY.sec (yv k) a x = β k a x :=
      ae_all_iff.2 fun k => hyv k a
    have hZs := finite_singular_chart g p B a
    have hop : N.RY.sec (Dm v.1.1) a =ᵐ[volume.restrict (B.S.core a)]
        (Zt.absorbed.localOperator a).applySmooth (localField w F (i v) a) := by
      refine ae_eq_applySmooth (Zt.absorbed.localOperator a) (B.S.isOpen_core a)
        (Zt.absorbed.localOperator_smoothElliptic a) (v := N.RW.sec v.1.1 a) (k := g.D.k)
        hk ?_ (hDm v.1.1 a) hZs ?_ ?_
      · exact (show IsSobolevSection B.S B.T g.D.k 2 (N.RW.sec v.1.1) from N.RW.mem v.1.1).2 a
      · intro x hx hxZ
        have hreg : (point g p ((B.S.chart a).symm x)).val ∈ g.D.reg :=
          by_contra fun h => hxZ ⟨hsub hx, h⟩
        exact hL.differentiable (i v) a x (hsub hx) hreg
      · filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub (hCo.field_eq v a)]
          with x hx
        unfold localField
        rw [hx]
        exact ((F.e a ((B.S.chart a).symm x)).symm_apply_apply _).symm
    have hZae : ∀ᵐ x ∂volume.restrict (B.S.core a), x ∉ {y : PlaneCoord |
        y ∈ (B.S.chart a).target ∧ (point g p ((B.S.chart a).symm y)).val ∉ g.D.reg} :=
      ae_restrict_of_ae (compl_mem_ae_iff.2 (hZs.measure_zero volume))
    filter_upwards [ae_restrict_mem (B.S.isOpen_core a).measurableSet, hZae, hform, hop, hβae]
      with x hx hxZ h1 h2 h3
    have hreg : (point g p ((B.S.chart a).symm x)).val ∈ g.D.reg :=
      by_contra fun h => hxZ ⟨hsub hx, h⟩
    have hs : (∑ k, lam k (i v) • N.RY.sec (yv k) a x) = ∑ k, lam k (i v) • β k a x :=
      Finset.sum_congr rfl fun k _ => by rw [h3 k]
    have hsum : N.RY.sec (D0 v) a x =
        (B.localOperator a).applySmooth (localField w F (i v) a) x +
          Matrix.mulVec (Z a x) (localField w F (i v) a x) + ∑ k, lam k (i v) • β k a x := by
      rw [hsec x, h2, Zt.absorbed_applySmooth a _ x (hsub hx), hs] <;> rfl
    rw [hL.formula (i v) a x (hsub hx) hreg, h1, hsum]
  have hcc := comparison_criterion D0 (w.f p).D i j hcomm hCo.injective_i hCo.injective_j
    hCo.denseRange_j hfd.1 ((fredholmCondition_iff_isFredholmOperator _).2 hF)
    (fun x hx => hCp A B F nd q T hInc N i j hCo Z m lam β hL x hx)
  have hgenus : (curve g p).arithmeticGenus = (I.g : ℤ) :=
    (g.D.S.P.obj (g.D.base p)).val.genus_eq
  exact hcc.2.2.symm.trans (hfd.2.trans (by rw [hgenus]; ring))

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Formula

end

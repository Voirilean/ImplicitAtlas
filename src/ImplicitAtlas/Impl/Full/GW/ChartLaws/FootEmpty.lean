import ImplicitAtlas.Impl.Full.GW.ChartLaws.Germ
import ImplicitAtlas.Impl.Full.GW.TopologyExists.Main
import ImplicitAtlas.Impl.Full.GW.GromovBubbling.ClassStableRange.Basic
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Comp.Bwd.Empty.GromovLift
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Comp.Bwd.Empty.ChartSolve

/-!
# Openness of the footprint condition (empty index)

With no datum in the family, the topology of the space of stable maps is the Gromov topology.
Incidence and fibre identification for `d` persist on a small `forgottenBall`: the ball lifts to
fibres of a curve patch around a rigidification, the intersections with `d.D` are solved for in
adapted charts, and the remarked curve stays in the germ of the family of `d`.
-/

noncomputable section
open Set Filter Metric
open scoped Topology Manifold ContDiff Classical
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.GW.SliceHomeoBwdStages
open ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Comp.Bwd.Empty.ChartPDE
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Comp.Bwd.Empty.ChartSolve
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Comp.Bwd.Empty.GromovLift
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Comp.Bwd.Nonempty.Track.PatchPullback
  (hausdorff_subset_open_of_compact)
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientChart.Banach.Sol.Core.Op.Tuple
  (codimTwo_tangent_eq_ker sup_ker_eq_top_iff_surjective mfderiv_chart_surjective)

namespace ImplicitAtlas.Impl.Full.GW.ChartLaws.FootEmpty

variable {g n : ℕ} {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace X] [ChartedSpace E X] {M : ClosedSymplectic E X}
  {atlas : ThickeningAtlas} {J : TameJ M} {β : H₂ X}

private lemma curveDerivative_eq (A : MarkedCurve g n) (u : A.curve.C → X) (z : A.curve.C)
    (t : branchTangent A z) :
    (curveDerivative A u z t : E) =
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (u ∘ A.curve.ν) (branchAt A z) t : E) := by
  unfold curveDerivative
  generalize branchAt_spec A z = e
  revert t e
  unfold branchTangent
  generalize branchAt A z = b
  intro t e
  subst e
  rfl

private lemma mfderiv_point_eq {N : Type} [TopologicalSpace N] [ChartedSpace ℂ N]
    (f : N → X) {y y' : N} (h : y = y') (t : ℂ) :
    (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) f y t : E) = mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) f y' t := by
  subst h
  rfl

private lemma mfderiv_base_eq (c : X → E) {y y' : X} (h : y = y') (t : E) :
    (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c y t : E) = mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c y' t := by
  subst h
  rfl

/-- Surjectivity of the normal derivative, read through an adapted chart and a
reparametrisation of the branch through `z`. -/
private lemma normalDerivative_surjective_iff_chart
    (D : IncidenceDivisor E X) {c : PartialHomeomorph X E}
    (hc : c ∈ (by letI := D.manifold; exact IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ X))
    {p : E →L[ℝ] ℝ × ℝ} (hp : Function.Surjective p)
    (hleft : ∀ x ∈ c.source, (x ∈ D.carrier ↔ p (c x) = 0) ∧ x ∉ D.bdry)
    (A : MarkedCurve g n) (u : A.curve.C → X)
    (hu : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ (u ∘ A.curve.ν))
    (z : A.curve.C) (hz : z ∉ specialPoints A) (hsrc : u z ∈ c.source) (hcar : u z ∈ D.carrier)
    {N' : Type} [TopologicalSpace N'] [ChartedSpace ℂ N'] (Φ : N' → A.curve.surface.carrier)
    (w : N') (hΦd : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Φ w)
    (hΦs : Function.Surjective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Φ w))
    (hw : A.curve.ν (Φ w) = z) (v : N' → X) (hv : v = (u ∘ A.curve.ν) ∘ Φ) :
    Function.Surjective (normalDerivative D A u z) ↔
      Function.Surjective (p.comp ((mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c (v w)).comp
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) v w))) := by
  subst hv
  letI : IsManifold 𝓘(ℝ, E) ∞ X := D.manifold
  have hbr : branchAt A z = Φ w := branchAt_unique A z hz _ hw
  have hpt : ((u ∘ A.curve.ν) ∘ Φ) w = u z := congrArg u hw
  have htan := codimTwo_tangent_eq_ker D.toCodimTwoSubmanifold hc hp hleft hsrc hcar
  have hL : Function.Surjective (p.comp (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c (u z))).toLinearMap := by
    intro q
    obtain ⟨t, ht⟩ := (hp.comp (mfderiv_chart_surjective hc hsrc)) q
    exact ⟨t, ht⟩
  rw [normalDerivative_surjective_iff, htan, sup_ker_eq_top_iff_surjective hL]
  have hchain : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ((u ∘ A.curve.ν) ∘ Φ) w =
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (u ∘ A.curve.ν) (Φ w)).comp
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Φ w) :=
    mfderiv_comp w (hu.mdifferentiable (by simp) _) hΦd
  have hD : ∀ t : ℂ, (curveDerivative A u z t : E) =
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (u ∘ A.curve.ν) (Φ w) t := fun t =>
    (curveDerivative_eq A u z t).trans (mfderiv_point_eq _ hbr t)
  have hR : ∀ s : ℂ, (p.comp ((mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c (((u ∘ A.curve.ν) ∘ Φ) w)).comp
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ((u ∘ A.curve.ν) ∘ Φ) w))) s =
      p (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c (u z)
        (curveDerivative A u z (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Φ w s : ℂ))) := by
    intro s
    refine congrArg p ?_
    refine (mfderiv_base_eq c hpt _).trans ?_
    refine congrArg (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c (u z)) ?_
    rw [hchain]
    exact (hD _).symm
  constructor
  · intro h q
    obtain ⟨t, ht⟩ := h q
    obtain ⟨s, hs⟩ := hΦs (t : ℂ)
    refine ⟨s, (hR s).trans ?_⟩
    rw [hs]
    exact ht
  · intro h q
    obtain ⟨s, hs⟩ := h q
    exact ⟨(mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Φ w s : ℂ), (hR s).symm.trans hs⟩

/-- The parametrisation of the branches of `A` by the normalization of a patch fibre. -/
private lemma branch_reparam {ℓ : ℕ} (Q : CurvePatch g (n+ℓ)) (q : Q.B) {A : MarkedCurve g n}
    (κ : MarkedCurve.Iso A (dropAux (n := n) (r := ℓ) (Q.obj q).val)) :
    ∃ Φ : (Q.geom.norm q).surface.carrier → A.curve.surface.carrier,
      (∀ w, MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Φ w) ∧
      (∀ w, Function.Surjective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Φ w)) ∧
      ∀ w, κ.hom (A.curve.ν (Φ w)) = (Q.realise q).symm ((Q.geom.norm q).ν w) := by
  let Ψ := κ.lift.trans (Q.norm q)
  refine ⟨Ψ.symm, fun w => ?_, fun w => ?_, fun w => ?_⟩
  · exact (contMDiff_real_of_complex Ψ.symm.contMDiff).mdifferentiable (by simp) w
  · have h1 : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Ψ.symm w :=
      (contMDiff_real_of_complex Ψ.symm.contMDiff).mdifferentiable (by simp) w
    have h2 : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Ψ (Ψ.symm w) :=
      (contMDiff_real_of_complex Ψ.contMDiff).mdifferentiable (by simp) (Ψ.symm w)
    intro v
    refine ⟨mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Ψ (Ψ.symm w) v, ?_⟩
    have h1' : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Ψ.symm (Ψ (Ψ.symm w)) := by
      rw [Ψ.apply_symm_apply]; exact h1
    have hc := mfderiv_comp (I := 𝓘(ℝ, ℂ)) (I' := 𝓘(ℝ, ℂ)) (I'' := 𝓘(ℝ, ℂ))
      (Ψ.symm w) h1' h2
    have hid : (Ψ.symm ∘ Ψ) = id := funext Ψ.symm_apply_apply
    rw [hid, mfderiv_id] at hc
    have hc' := congrArg (fun L : TangentSpace 𝓘(ℝ, ℂ) (Ψ.symm w) →L[ℝ]
        TangentSpace 𝓘(ℝ, ℂ) (Ψ.symm w) => L v) hc.symm
    change (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Ψ.symm (Ψ (Ψ.symm w)))
        ((mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Ψ (Ψ.symm w)) v) = v at hc'
    have hpt := Ψ.apply_symm_apply w
    generalize Ψ (Ψ.symm w) = p at hc' hpt
    subst hpt
    exact hc'
  · apply (Q.realise q).injective
    rw [Homeomorph.apply_symm_apply]
    change Q.realise q (κ.hom (A.curve.ν (κ.lift.symm ((Q.norm q).symm w)))) = _
    rw [κ.hom_ν, Diffeomorph.apply_symm_apply]
    have hdesc := Q.descent q ((Q.norm q).symm w)
    simpa only [Diffeomorph.apply_symm_apply] using hdesc

/-- A non-special point goes to a smooth point of the patch fibre. -/
private lemma smooth_of_not_special {ℓ : ℕ} (Q : CurvePatch g (n+ℓ)) (q : Q.B)
    {A : MarkedCurve g n} (κ : MarkedCurve.Iso A (dropAux (n := n) (r := ℓ) (Q.obj q).val))
    {z : A.curve.C} (hz : z ∉ specialPoints A) :
    (Q.realise q (κ.hom z)).val ∈
      Q.F.smoothLocus 𝓘(ℝ, BaseModel g (n+ℓ)) 𝓘(ℝ, TotalModel g (n+ℓ)) := by
  by_contra hns
  obtain ⟨w₁, w₂, hne, hlifts⟩ := (Q.geom.norm q).two_lifts
    ⟨(Q.realise q (κ.hom z)).val, (Q.realise q (κ.hom z)).property⟩ hns
  have h1 : (Q.geom.norm q).ν w₁ = Q.realise q (κ.hom z) :=
    Subtype.ext (congrArg Subtype.val ((hlifts w₁).mpr (Or.inl rfl)))
  have h2 : (Q.geom.norm q).ν w₂ = Q.realise q (κ.hom z) :=
    Subtype.ext (congrArg Subtype.val ((hlifts w₂).mpr (Or.inr rfl)))
  have hQ : ∀ w, (Q.geom.norm q).ν w = Q.realise q (κ.hom z) →
      A.curve.ν (κ.lift.symm ((Q.norm q).symm w)) = z := by
    intro w hw
    apply κ.hom.injective
    apply (Q.realise q).injective
    rw [← hw, κ.hom_ν, Diffeomorph.apply_symm_apply]
    have hdesc := Q.descent q ((Q.norm q).symm w)
    simpa only [Diffeomorph.apply_symm_apply] using hdesc
  exact hz (Or.inl ⟨_, _,
    fun heq => hne ((Q.norm q).symm.injective (κ.lift.symm.injective heq)),
    hQ w₁ h1, hQ w₂ h2⟩)

set_option maxHeartbeats 4000000 in
/-- In a fixed curve patch around `a`, incidence and fibre identification for `d` hold for all
holomorphic graphs close to that of `a`. -/
private lemma exists_patch_incident
    (hol : atlas.Holomorphic) (a : StableMap J β g n) {ℓ : ℕ} (hℓ : stableRange g (n+ℓ))
    (Q : CurvePatch g (n+ℓ)) (hQ_hol : CurvePatchHolomorphic Q) (gm : AN.GraphMetric Q.T X)
    (q₀ : Q.B) (κ₀ : MarkedCurve.Iso a.domain (dropAux (n := n) (r := ℓ) (Q.obj q₀).val))
    (d : ThickeningDatum g n atlas J)
    (h_inc : d.incident a.domain a.u) (φ₀ : a.domain.curve.C → d.C)
    (hid : d.IsFibreIdentification a.domain a.u h_inc φ₀) :
    ∃ (U_B : Set Q.B) (δ : ℝ), IsOpen U_B ∧ q₀ ∈ U_B ∧ 0 < δ ∧
      ∀ (b : StableMap J β g n) (q : Q.B), q ∈ U_B →
        ∀ κ : MarkedCurve.Iso b.domain (dropAux (n := n) (r := ℓ) (Q.obj q).val),
        IsHolomorphicOnNormalization J (Q.geom.norm q).surface (Q.geom.norm q).ν
          (fun w : Q.F.fibre q => b.u (κ.hom.symm ((Q.realise q).symm w))) →
        gm.hausdorffEdist
            (range fun w : Q.F.fibre q => (w.1, b.u (κ.hom.symm ((Q.realise q).symm w))))
            (range fun w : Q.F.fibre q₀ => (w.1, a.u (κ₀.hom.symm ((Q.realise q₀).symm w))))
          < ENNReal.ofReal δ →
        ∃ h : d.incident b.domain b.u, ∃ φ, d.IsFibreIdentification b.domain b.u h φ := by
  classical
  letI := J.ac.manifold
  letI : FiniteDimensional ℝ E := J.ac.finite
  haveI := M.hausdorff
  haveI := Q.geom.total_hausdorff
  let u₀ : Q.F.fibre q₀ → X := fun w => a.u (κ₀.hom.symm ((Q.realise q₀).symm w))
  have hu₀_hol : IsHolomorphicOnNormalization J (Q.geom.norm q₀).surface (Q.geom.norm q₀).ν u₀ :=
    jhol_transport Q q₀ a κ₀
  -- The intersection points of `a`.
  obtain ⟨eI, m₀, σ₀, ι₀, -⟩ := hid
  have hT : TransverseToDivisor d.D a.domain a.u := ((meetsExactly_iff _ _ _ _).mp h_inc).1
  let e₁ : ↥(a.u ⁻¹' d.D.carrier) ≃ Fin d.r := eI.trans σ₀.symm
  let z : Fin d.r → a.domain.curve.C := d.extra (A := a.domain) (u := a.u) e₁
  have hz_mem : ∀ j, a.u (z j) ∈ d.D.carrier := fun j => (e₁.symm j).property
  have hz_inj : Function.Injective z := fun _ _ h => e₁.symm.injective (Subtype.ext h)
  have hz_all : ∀ w, a.u w ∈ d.D.carrier → ∃ j, z j = w := fun w hw =>
    ⟨e₁ ⟨w, hw⟩, congrArg Subtype.val (e₁.symm_apply_apply ⟨w, hw⟩)⟩
  have hz_int : ∀ j, a.u (z j) ∈ d.D.interior := fun j =>
    ⟨hz_mem j, fun hb => by
      have : z j ∈ a.u ⁻¹' d.D.bdry := hb
      rw [hT.2.1] at this
      exact this⟩
  have hz_nspec : ∀ j, z j ∉ specialPoints a.domain := fun j => (hT.2.2 _ (hz_mem j)).1
  have hz_legal : legalMarks a.domain.curve.ν (Fin.append a.domain.mark z) :=
    d.extra_legal h_inc e₁
  have hz_auxmark : ∀ j, ι₀.hom (z j) =
      (d.family.obj m₀).val.mark (finSumFinEquiv (Sum.inr j : Fin n ⊕ Fin d.r)) := by
    intro j
    have h := ι₀.hom_mark (finSumFinEquiv (Sum.inr (σ₀ j) : Fin n ⊕ Fin d.r))
    have h1 : (d.withIntersections h_inc eI).mark
        (finSumFinEquiv (Sum.inr (σ₀ j) : Fin n ⊕ Fin d.r)) = z j := by
      change Fin.append a.domain.mark (d.extra (A := a.domain) (u := a.u) eI) _ = _
      rw [finSumFinEquiv_apply_right, Fin.append_right]
      rfl
    have h2 : (reindex (n := n) (d.family.obj m₀).val σ₀).mark
        (finSumFinEquiv (Sum.inr (σ₀ j) : Fin n ⊕ Fin d.r)) =
        (d.family.obj m₀).val.mark (finSumFinEquiv (Sum.inr j : Fin n ⊕ Fin d.r)) := by
      change (d.family.obj m₀).val.mark (auxIndex n σ₀ _) = _
      rw [auxIndex_apply]
      simp
    rw [h1] at h
    exact h.trans h2
  have hz_oldmark : ∀ i : Fin n, ι₀.hom (a.domain.mark i) =
      (d.family.obj m₀).val.mark (finSumFinEquiv (Sum.inl i : Fin n ⊕ Fin d.r)) := by
    intro i
    have h := ι₀.hom_mark (finSumFinEquiv (Sum.inl i : Fin n ⊕ Fin d.r))
    have h1 : (d.withIntersections h_inc eI).mark
        (finSumFinEquiv (Sum.inl i : Fin n ⊕ Fin d.r)) = a.domain.mark i := by
      change Fin.append a.domain.mark (d.extra (A := a.domain) (u := a.u) eI) _ = _
      rw [finSumFinEquiv_apply_left, Fin.append_left]
    have h2 : (reindex (n := n) (d.family.obj m₀).val σ₀).mark
        (finSumFinEquiv (Sum.inl i : Fin n ⊕ Fin d.r)) =
        (d.family.obj m₀).val.mark (finSumFinEquiv (Sum.inl i : Fin n ⊕ Fin d.r)) := by
      change (d.family.obj m₀).val.mark (auxIndex n σ₀ _) = _
      rw [auxIndex_apply]
      simp
    rw [h1] at h
    exact h.trans h2
  have hC₀ : MarkedCurve.Iso
      (⟨a.domain.curve, Fin.append a.domain.mark z, hz_legal, a.domain.genus_eq⟩ :
        MarkedCurve g (n + d.r)) (d.family.obj m₀).val :=
    { lift := ι₀.lift
      hom := ι₀.hom
      hom_ν := ι₀.hom_ν
      hom_mark := fun k => by
        obtain ⟨x, rfl⟩ := (finSumFinEquiv (m := n) (n := d.r)).surjective k
        cases x with
        | inl i =>
          change ι₀.hom (Fin.append a.domain.mark z _) = _
          rw [finSumFinEquiv_apply_left, Fin.append_left, ← finSumFinEquiv_apply_left]
          exact hz_oldmark i
        | inr j =>
          change ι₀.hom (Fin.append a.domain.mark z _) = _
          rw [finSumFinEquiv_apply_right, Fin.append_right, ← finSumFinEquiv_apply_right]
          exact hz_auxmark j }
  -- The germ of the family of `d` around the remarked curve.
  let y₀ : Fin d.r → (Q.obj q₀).val.curve.C := fun j => κ₀.hom (z j)
  have hleg₀ : Label.valid (n := n) (ℓ := ℓ) (P := Q) ⟨q₀, y₀⟩ :=
    ChartLaws.Foot.legal_newLabels (B := (Q.obj q₀).val) κ₀ z hz_legal
  have hmarked : MarkedCurve.Iso
      (Label.marked (n := n) (ℓ := ℓ) (P := Q) ⟨q₀, y₀⟩ hleg₀) (d.family.obj m₀).val :=
    (ChartLaws.Foot.remarkIso (B := (Q.obj q₀).val) κ₀ z hz_legal).symm.trans hC₀
  obtain ⟨O', hO'_open, hO'_mem, hgerm⟩ :=
    ChartLaws.Germ.exists_family_germ hol hℓ d Q hQ_hol q₀ y₀ hleg₀ m₀ hmarked
  let P : Fin d.r → Q.T := fun j => (Q.realise q₀ (y₀ j)).val
  have hP_proj : ∀ j, Q.F.proj (P j) = q₀ := fun j => (Q.realise q₀ (y₀ j)).property
  have hP_inj : Function.Injective P := by
    intro j k h
    exact hz_inj (κ₀.hom.injective ((Q.realise q₀).injective (Subtype.ext h)))
  obtain ⟨U₁, V₁, hU₁, hV₁, hqU₁, hPV₁, hUV⟩ :=
    isOpen_prod_iff.mp hO'_open q₀ P hO'_mem
  obtain ⟨V, hV, hVsub⟩ := isOpen_pi_iff'.mp hV₁ P hPV₁
  obtain ⟨N, hN, hNdisj⟩ := (Set.finite_range P).t2_separation
  let Mk : Set Q.T := {q | ∀ k : Fin n, q ≠ Q.F.mark (Fin.castAdd ℓ k) (Q.F.proj q)}
  have hMk : IsOpen Mk := by
    have heq : Mk = ⋂ k : Fin n,
        {q : Q.T | q = Q.F.mark (Fin.castAdd ℓ k) (Q.F.proj q)}ᶜ := by
      ext q; simp [Mk]
    rw [heq]
    exact isOpen_iInter_of_finite fun k =>
      (isClosed_eq continuous_id
        ((Q.F.mark_continuous _).comp Q.F.proj_continuous)).isOpen_compl
  have hP_Mk : ∀ j, P j ∈ Mk := by
    intro j k h
    rw [hP_proj j, ← Q.mark q₀ (Fin.castAdd ℓ k)] at h
    have h' := (Q.realise q₀).injective (Subtype.ext h)
    have h'' : κ₀.hom (z j) = κ₀.hom (a.domain.mark k) := h'.trans (κ₀.hom_mark k).symm
    exact hz_nspec j (Or.inr ⟨k, (κ₀.hom.injective h'').symm⟩)
  let Reg : Set Q.T :=
    Q.F.smoothLocus 𝓘(ℝ, BaseModel g (n + ℓ)) 𝓘(ℝ, TotalModel g (n + ℓ))
  have hP_Reg : ∀ j, P j ∈ Reg := fun j => smooth_of_not_special Q q₀ κ₀ (hz_nspec j)
  let Wreq : Fin d.r → Set Q.T := fun j => Reg ∩ Mk ∩ N (P j) ∩ V j
  have hWreq_open : ∀ j, IsOpen (Wreq j) := fun j =>
    ((Q.geom.open_smooth.inter hMk).inter (hN (P j)).2).inter (hV j).1
  have hP_Wreq : ∀ j, P j ∈ Wreq j := fun j =>
    ⟨⟨⟨hP_Reg j, hP_Mk j⟩, (hN (P j)).1⟩, (hV j).2⟩
  -- Adapted charts of `d.D` at the intersection points.
  have hchart := fun j => d.D.localModel (a.u (z j)) (hz_mem j)
  choose c hc_atlas hx_src p hp_surj hnorm_surj htang_eq hchar using hchart
  have hleft : ∀ j, ∀ x ∈ (c j).source,
      (x ∈ d.D.carrier ↔ p j (c j x) = 0) ∧ x ∉ d.D.bdry := by
    intro j
    rcases hchar j with ⟨_, hl⟩ | ⟨hb, _⟩
    · exact hl
    · exact ((hz_int j).2 hb).elim
  have hu₀P : ∀ j, u₀ ⟨P j, hP_proj j⟩ = a.u (z j) := by
    intro j
    have h : (⟨P j, hP_proj j⟩ : Q.F.fibre q₀) = Q.realise q₀ (κ₀.hom (z j)) := rfl
    change a.u (κ₀.hom.symm ((Q.realise q₀).symm ⟨P j, hP_proj j⟩)) = a.u (z j)
    rw [h, Homeomorph.symm_apply_apply, Equiv.symm_apply_apply]
  have hsol : ∀ j, ∃ (W_p : Set Q.T) (U_B : Set Q.B) (δ : ℝ),
      IsOpen W_p ∧ P j ∈ W_p ∧ W_p ⊆ Wreq j ∧ IsOpen U_B ∧ q₀ ∈ U_B ∧ 0 < δ ∧
      ∀ (b : Q.B), b ∈ U_B → ∀ (u : Q.F.fibre b → X),
        IsHolomorphicOnNormalization J (Q.geom.norm b).surface (Q.geom.norm b).ν u →
        gm.hausdorffEdist (Set.range fun w : Q.F.fibre b => (w.1, u w))
          (Set.range fun w : Q.F.fibre q₀ => (w.1, u₀ w)) < ENNReal.ofReal δ →
        ∃ w : Q.F.fibre b, w.1 ∈ W_p ∧ u w ∈ d.D.carrier ∧ u w ∈ (c j).source ∧
          (∀ w_n : (Q.geom.norm b).surface.carrier, ((Q.geom.norm b).ν w_n).val = w.1 →
            Function.Surjective ((p j).comp
              ((mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (c j) (u ((Q.geom.norm b).ν w_n))).comp
                (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (u ∘ (Q.geom.norm b).ν) w_n)))) ∧
          ∀ w' : Q.F.fibre b, w'.1 ∈ W_p → u w' ∈ d.D.carrier → w' = w := by
    intro j
    obtain ⟨Φ, hΦd, hΦs, hΦ⟩ := branch_reparam Q q₀ κ₀
    have hv : u₀ ∘ (Q.geom.norm q₀).ν = (a.u ∘ a.domain.curve.ν) ∘ Φ := by
      funext t
      change a.u (κ₀.hom.symm ((Q.realise q₀).symm ((Q.geom.norm q₀).ν t))) =
        a.u (a.domain.curve.ν (Φ t))
      rw [← hΦ t, Equiv.symm_apply_apply]
    refine exists_unique_transverse_intersection hQ_hol J
      ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Comp.Bwd.Elliptic.Basic.proved
      gm (hP_proj j) (hP_Reg j) (Wreq j) (hWreq_open j) (hP_Wreq j) u₀ hu₀_hol (c j)
      (hc_atlas j) (p j) (c j).source d.D.carrier (c j).open_source subset_rfl
      (by rw [hu₀P]; exact hx_src j)
      (by rw [hu₀P]; exact (hleft j _ (hx_src j)).1.mp (hz_mem j))
      (fun x hx => (hleft j x hx).1) (fun w₀ hw₀ => ?_)
    have hw : a.domain.curve.ν (Φ w₀) = z j := by
      apply κ₀.hom.injective
      have h : (Q.geom.norm q₀).ν w₀ = Q.realise q₀ (κ₀.hom (z j)) := Subtype.ext hw₀
      rw [hΦ w₀, h, Homeomorph.symm_apply_apply]
    exact (normalDerivative_surjective_iff_chart d.D (hc_atlas j) (hp_surj j) (hleft j)
      a.domain a.u hT.1 (z j) (hz_nspec j) (hx_src j) (hz_mem j) Φ w₀ (hΦd w₀) (hΦs w₀) hw
      (u₀ ∘ (Q.geom.norm q₀).ν) hv).mp (hT.2.2 (z j) (hz_mem j)).2
  choose Wp Ub δs hWp_open hP_Wp hWp_sub hUb_open hq_Ub hδs_pos hsolve using hsol
  -- Closeness of graphs excludes further intersections.
  let O : Set (Q.T × X) := {s | s.2 ∉ d.D.carrier} ∪ {s | s.1 ∈ ⋃ j, Wp j}
  have hO_open : IsOpen O :=
    (d.D.compact.isClosed.isOpen_compl.preimage continuous_snd).union
      ((isOpen_iUnion hWp_open).preimage continuous_fst)
  let K : Set (Q.T × X) := range fun w : Q.F.fibre q₀ => (w.1, u₀ w)
  have hK : IsCompact K := by
    haveI : CompactSpace (Q.geom.norm q₀).surface.carrier := (Q.geom.norm q₀).surface.compact
    have h : K = range fun s => ((((Q.geom.norm q₀).ν s).1, u₀ ((Q.geom.norm q₀).ν s)) :
        Q.T × X) :=
      ((Q.geom.norm q₀).onto.range_comp fun w : Q.F.fibre q₀ => ((w.1, u₀ w) : Q.T × X)).symm
    rw [h]
    exact isCompact_range ((continuous_subtype_val.comp (Q.geom.norm q₀).continuous).prod_mk
      hu₀_hol.1.continuous)
  have hKO : K ⊆ O := by
    rintro _ ⟨w, rfl⟩
    by_cases hw : u₀ w ∈ d.D.carrier
    · obtain ⟨j, hj⟩ := hz_all (κ₀.hom.symm ((Q.realise q₀).symm w)) hw
      refine Or.inr (mem_iUnion.mpr ⟨j, ?_⟩)
      have hw' : w = Q.realise q₀ (κ₀.hom (z j)) := by
        rw [hj, Equiv.apply_symm_apply, Homeomorph.apply_symm_apply]
      change w.1 ∈ Wp j
      rw [hw']
      exact hP_Wp j
    · exact Or.inl hw
  obtain ⟨δO, hδO_pos, hδO⟩ : ∃ δ : ℝ, 0 < δ ∧
      ∀ S : Set (Q.T × X), gm.hausdorffEdist S K < ENNReal.ofReal δ → S ⊆ O := by
    have hK' : @IsCompact (Q.T × X)
        gm.metric.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace K := by
      rw [gm.compatible]; exact hK
    have hO_gm : @IsOpen (Q.T × X)
        gm.metric.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace O := by
      rw [gm.compatible]; exact hO_open
    letI : MetricSpace (Q.T × X) := gm.metric
    exact hausdorff_subset_open_of_compact hK' hO_gm hKO
  obtain ⟨δ, hδ_pos, hδ_O, hδ_j⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ δO ∧ ∀ j, δ ≤ δs j := by
    obtain ⟨o, ho⟩ := Finite.exists_min (fun o : Option (Fin d.r) => Option.elim o δO δs)
    refine ⟨Option.elim o δO δs, ?_, ho none, fun j => ho (some j)⟩
    cases o with
    | none => exact hδO_pos
    | some j => exact hδs_pos j
  have hUB_open : IsOpen (U₁ ∩ ⋂ j, Ub j) := hU₁.inter (isOpen_iInter_of_finite hUb_open)
  have hq₀_UB : q₀ ∈ U₁ ∩ ⋂ j, Ub j := ⟨hqU₁, mem_iInter.mpr hq_Ub⟩
  refine ⟨U₁ ∩ ⋂ j, Ub j, δ, hUB_open, hq₀_UB, hδ_pos,
    fun b q hqU κ hb_hol hclose => ?_⟩
  let u_b : Q.F.fibre q → X := fun w => b.u (κ.hom.symm ((Q.realise q).symm w))
  have hsol_b := fun j => hsolve j q (mem_iInter.mp hqU.2 j) u_b hb_hol
    (lt_of_lt_of_le hclose (ENNReal.ofReal_le_ofReal (hδ_j j)))
  choose w hw_W hw_car hw_src hw_surj hw_uniq using hsol_b
  let z' : Fin d.r → b.domain.curve.C := fun j => κ.hom.symm ((Q.realise q).symm (w j))
  have hreal : ∀ j, Q.realise q (κ.hom (z' j)) = w j := fun j => by
    simp only [z', Equiv.apply_symm_apply, Homeomorph.apply_symm_apply]
  have hz'_int : ∀ j, b.u (z' j) ∈ d.D.interior := fun j =>
    ⟨hw_car j, (hleft j _ (hw_src j)).2⟩
  have hz'_nspec : ∀ j, z' j ∉ specialPoints b.domain := by
    intro j hspec
    have hwreq : (w j).1 ∈ Wreq j := hWp_sub j (hw_W j)
    rcases hspec with ⟨n₁, n₂, hne, h1, h2⟩ | ⟨k, hk⟩
    · have hlift' : ∀ s, b.domain.curve.ν s = z' j →
          (Q.geom.norm q).ν (Q.norm q (κ.lift s)) = w j := by
        intro s hs
        rw [← Q.descent, ← hreal j, ← hs, κ.hom_ν]
        rfl
      have hreg : ((Q.geom.norm q).ν (Q.norm q (κ.lift n₁))).val ∈ Reg := by
        rw [hlift' n₁ h1]
        exact hwreq.1.1.1
      have heq := (Q.geom.norm q).unique_lift _ _ hreg
        ((hlift' n₁ h1).trans (hlift' n₂ h2).symm)
      exact hne (κ.lift.injective ((Q.norm q).injective heq))
    · refine hwreq.1.1.2 k ?_
      have hwp : Q.F.proj (w j).1 = q := (w j).2
      rw [hwp, ← Q.mark q (Fin.castAdd ℓ k), ← hreal j, ← hk, κ.hom_mark k]
      rfl
  have hz'_surj : ∀ j, Function.Surjective (normalDerivative d.D b.domain b.u (z' j)) := by
    intro j
    obtain ⟨Φ, hΦd, hΦs, hΦ⟩ := branch_reparam Q q κ
    obtain ⟨s, hs⟩ := (Q.geom.norm q).onto (w j)
    have hv : u_b ∘ (Q.geom.norm q).ν = (b.u ∘ b.domain.curve.ν) ∘ Φ := by
      funext t
      change b.u (κ.hom.symm ((Q.realise q).symm ((Q.geom.norm q).ν t))) =
        b.u (b.domain.curve.ν (Φ t))
      rw [← hΦ t, Equiv.symm_apply_apply]
    have hsw : b.domain.curve.ν (Φ s) = z' j := by
      apply κ.hom.injective
      apply (Q.realise q).injective
      rw [hΦ s, Homeomorph.apply_symm_apply, hs, hreal j]
    refine (normalDerivative_surjective_iff_chart d.D (hc_atlas j) (hp_surj j) (hleft j)
      b.domain b.u b.hol.1 (z' j) (hz'_nspec j) (hw_src j) (hw_car j) Φ s (hΦd s) (hΦs s) hsw
      (u_b ∘ (Q.geom.norm q).ν) hv).mpr ?_
    exact hw_surj j s (by rw [hs])
  have hz'_inj : Function.Injective z' := by
    intro i j h
    by_contra hne
    have hdisj := hNdisj (mem_range_self i) (mem_range_self j) (hP_inj.ne hne)
    have hww : w i = w j := by
      rw [← hreal i, ← hreal j, h]
    refine Set.disjoint_left.mp hdisj (hWp_sub i (hw_W i)).1.2 ?_
    rw [hww]
    exact (hWp_sub j (hw_W j)).1.2
  have hz'_all : ∀ t, b.u t ∈ d.D.carrier → ∃ j, z' j = t := by
    intro t ht
    have hu : u_b (Q.realise q (κ.hom t)) = b.u t := by
      change b.u (κ.hom.symm ((Q.realise q).symm (Q.realise q (κ.hom t)))) = b.u t
      rw [Homeomorph.symm_apply_apply, Equiv.symm_apply_apply]
    have hmem : (((Q.realise q (κ.hom t)).val, b.u t) : Q.T × X) ∈
        range (fun x : Q.F.fibre q => ((x.1, u_b x) : Q.T × X)) :=
      ⟨Q.realise q (κ.hom t), Prod.ext rfl hu⟩
    have hsub := hδO _ (lt_of_lt_of_le hclose (ENNReal.ofReal_le_ofReal hδ_O))
    rcases hsub hmem with h | h
    · exact (h ht).elim
    · obtain ⟨j, hj⟩ := mem_iUnion.mp h
      refine ⟨j, ?_⟩
      have heq := hw_uniq j (Q.realise q (κ.hom t)) hj (by rw [hu]; exact ht)
      change κ.hom.symm ((Q.realise q).symm (w j)) = t
      rw [← heq, Homeomorph.symm_apply_apply, Equiv.symm_apply_apply]
  let y' : Fin d.r → (Q.obj q).val.curve.C := fun j => κ.hom (z' j)
  have hy'O : (q, fun j => (Q.realise q (y' j)).val) ∈ O' := by
    have heq : (fun j => (Q.realise q (y' j)).val) = fun j => (w j).1 :=
      funext fun j => congrArg Subtype.val (hreal j)
    rw [heq]
    exact hUV ⟨hqU.1, hVsub fun j _ => (hWp_sub j (hw_W j)).2⟩
  obtain ⟨hleg, m, τ, ⟨i⟩⟩ := hgerm q y' hy'O
  exact ChartLaws.Germ.incident_identified_of_family d b.domain b.u b.hol.1 z' hz'_int hz'_inj
    hz'_all hz'_nspec hz'_surj m τ
    (fun hz => ⟨(ChartLaws.Foot.remarkIso (B := (Q.obj q).val) κ z' hz).trans i⟩)

/-- Incidence and fibre identification for finitely many data persist, simultaneously for one
representative, on a small `forgottenBall`. -/
theorem exists_forgottenBall_incident
    {D : GraphMetrics X} (hD : D.DMCompatible) (hol : atlas.Holomorphic)
    (a : StableMap J β g n) (ρ : DM.Rigidification a.domain)
    {ι : Type} [Finite ι] (d : ι → ThickeningDatum g n atlas J)
    (hinc : ∀ k, ∃ h : (d k).incident a.domain a.u,
      ∃ φ, (d k).IsFibreIdentification a.domain a.u h φ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ y ∈ forgottenBall D a ρ ε,
      ∃ b : StableMap J β g n, b.classOf = y ∧
        ∀ k, ∃ h : (d k).incident b.domain b.u,
          ∃ φ, (d k).IsFibreIdentification b.domain b.u h φ := by
  classical
  letI := J.ac.manifold
  letI : FiniteDimensional ℝ E := J.ac.finite
  haveI := M.hausdorff
  -- The curve patch around the rigidified domain.
  have hrange_ρ : stableRange g (n + ρ.ℓ) :=
    ImplicitAtlas.Impl.Full.GW.GromovBubbling.ClassStableRange.Basic.proved
      (rigidCentre a ρ).curve ρ.rigid
  obtain ⟨A, hA⟩ := hD.1
  obtain ⟨hHolQ_all, hAtlasQ, _, _⟩ := hA g (n + ρ.ℓ) hrange_ρ
  let x₀ : StableClasses g (n + ρ.ℓ) :=
    DM.DMcoarsePoint (markedRelation g (n + ρ.ℓ)) (rigidCentre a ρ).curve
  let Q : CurvePatch g (n + ρ.ℓ) := A g (n + ρ.ℓ) hrange_ρ x₀
  have hQ_hol : CurvePatchHolomorphic Q := hHolQ_all x₀
  have hQ_mem : x₀ ∈ Set.range Q.base := (hAtlasQ.2.2.2.2.2.1 x₀).1
  have hQ_patch : patchTopology D.curves Q := (hAtlasQ.2.2.2.2.2.1 x₀).2
  have hQ_comp : @CompactSpace (PointedClasses g (n + ρ.ℓ))
      (D.curves.points g (n + ρ.ℓ)).toUniformSpace.toTopologicalSpace := hAtlasQ.2.2.1
  have hQ_proj_cont : @Continuous (PointedClasses g (n + ρ.ℓ)) (StableClasses g (n + ρ.ℓ))
      (D.curves.points g (n + ρ.ℓ)).toUniformSpace.toTopologicalSpace
      (D.curves.curves g (n + ρ.ℓ)).toUniformSpace.toTopologicalSpace
      (UniversalCurve.coarseProjQuot (markedRelation g (n + ρ.ℓ))) := hAtlasQ.2.2.2.2.1
  obtain ⟨q₀, hq₀_eq⟩ := hQ_mem
  obtain ⟨_, ⟨iQ, rfl⟩, _⟩ :=
    (DM.DMcoarsePoint_eq (markedRelation g (n + ρ.ℓ)) (rigidCentre a ρ).curve (Q.obj q₀)).mp
      hq₀_eq.symm
  obtain ⟨gm⟩ := exists_graphMetric M D Q hQ_patch hQ_comp
  haveI := Q.geom.total_hausdorff
  let κ₀ : MarkedCurve.Iso a.domain (dropAux (n := n) (r := ρ.ℓ) (Q.obj q₀).val) :=
    { hom := iQ.hom
      lift := iQ.lift
      hom_ν := iQ.hom_ν
      hom_mark := fun i => by
        simpa [dropAux, rigidCentre, ExtraMarks.curve, DM.addMarks] using
          iQ.hom_mark (Fin.castAdd ρ.ℓ i) }
  choose h_inc φ₀ hid using hinc
  have hloc := fun k => exists_patch_incident hol a hrange_ρ Q hQ_hol gm q₀ κ₀ (d k)
    (h_inc k) (φ₀ k) (hid k)
  choose U δs hU_open hqU₀ hδs_pos hall using hloc
  obtain ⟨δ, hδ_pos, hδ_le⟩ : ∃ δ : ℝ, 0 < δ ∧ ∀ k, δ ≤ δs k := by
    haveI := Fintype.ofFinite ι
    obtain ⟨o, ho⟩ := Finite.exists_min (fun o : Option ι => Option.elim o (1 : ℝ) δs)
    refine ⟨Option.elim o (1 : ℝ) δs, ?_, fun k => ho (some k)⟩
    cases o with
    | none => exact one_pos
    | some k => exact hδs_pos k
  obtain ⟨ε, hε, hlift⟩ := forgottenBall_to_patch D a ρ Q hQ_patch hQ_proj_cont q₀ iQ gm
    (isOpen_iInter_of_finite hU_open) (mem_iInter.mpr hqU₀) hδ_pos
  refine ⟨ε, hε, fun y hy => ?_⟩
  obtain ⟨b, hb_eq, q, hqU, κ, hb_hol, hclose⟩ := hlift y hy
  exact ⟨b, hb_eq, fun k => hall k b q (mem_iInter.mp hqU k) κ hb_hol
    (lt_of_lt_of_le hclose (ENNReal.ofReal_le_ofReal (hδ_le k)))⟩

end ImplicitAtlas.Impl.Full.GW.ChartLaws.FootEmpty
end

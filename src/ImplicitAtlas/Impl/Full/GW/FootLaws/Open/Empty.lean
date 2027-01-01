import ImplicitAtlas.Impl.Full.GW.FootLaws.Open.GermMap
import ImplicitAtlas.Impl.Full.GW.FootLaws.Open.GraphClose
import ImplicitAtlas.Impl.Full.GW.TopologyExists.Main
import ImplicitAtlas.Impl.Full.GW.GromovBubbling.ClassStableRange.Basic
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Comp.Bwd.Empty.GromovLift
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Comp.Bwd.Empty.ChartSolve

/-!
# Openness of the forgetful map for empty index sets (`I = ∅`)

Proves `open_forget_empty`: when `I` is empty and `K` is nonempty, the image of any open set
`U ⊆ GWSpace data β K` intersected with `zeroLocus data β I K` under `forget` is open in any
topology `τ_I` presenting the Gromov topology via `emptyEquiv`.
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

namespace ImplicitAtlas.Impl.Full.GW.FootLaws.Open.Empty

variable {g n : ℕ} {V X : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [TopologicalSpace X] [ChartedSpace V X] {W : ClosedSymplectic V X}
  {atlas : ThickeningAtlas} {J : TameJ W} {β : H₂ X}
  {Idx : Type} [DecidableEq Idx] {data : Idx → ThickeningDatum g n atlas J}

private lemma curveDerivative_eq (A : MarkedCurve g n) (u : A.curve.C → X) (z : A.curve.C)
    (t : branchTangent A z) :
    (curveDerivative A u z t : V) =
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, V) (u ∘ A.curve.ν) (branchAt A z) t : V) := by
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
    (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, V) f y t : V) = mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, V) f y' t := by
  subst h; rfl

private lemma mfderiv_base_eq (c : X → V) {y y' : X} (h : y = y') (t : V) :
    (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) c y t : V) = mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) c y' t := by
  subst h; rfl

private lemma normalDerivative_surjective_iff_chart
    (D : IncidenceDivisor V X) {c : PartialHomeomorph X V}
    (hc : c ∈ (by letI := D.manifold; exact IsManifold.maximalAtlas 𝓘(ℝ, V) ∞ X))
    {p : V →L[ℝ] ℝ × ℝ} (hp : Function.Surjective p)
    (hleft : ∀ x ∈ c.source, (x ∈ D.carrier ↔ p (c x) = 0) ∧ x ∉ D.bdry)
    (A : MarkedCurve g n) (u : A.curve.C → X)
    (hu : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, V) ∞ (u ∘ A.curve.ν))
    (z : A.curve.C) (hz : z ∉ specialPoints A) (hsrc : u z ∈ c.source) (hcar : u z ∈ D.carrier)
    {N' : Type} [TopologicalSpace N'] [ChartedSpace ℂ N'] (Φ : N' → A.curve.surface.carrier)
    (w : N') (hΦd : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Φ w)
    (hΦs : Function.Surjective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Φ w))
    (hw : A.curve.ν (Φ w) = z) (v : N' → X) (hv : v = (u ∘ A.curve.ν) ∘ Φ) :
    Function.Surjective (normalDerivative D A u z) ↔
      Function.Surjective (p.comp ((mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) c (v w)).comp
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, V) v w))) := by
  subst hv
  letI : IsManifold 𝓘(ℝ, V) ∞ X := D.manifold
  have hbr : branchAt A z = Φ w := branchAt_unique A z hz _ hw
  have hpt : ((u ∘ A.curve.ν) ∘ Φ) w = u z := congrArg u hw
  have htan := codimTwo_tangent_eq_ker D.toCodimTwoSubmanifold hc hp hleft hsrc hcar
  have hL : Function.Surjective (p.comp (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) c (u z))).toLinearMap := by
    intro q
    obtain ⟨t, ht⟩ := (hp.comp (mfderiv_chart_surjective hc hsrc)) q
    exact ⟨t, ht⟩
  rw [normalDerivative_surjective_iff, htan, sup_ker_eq_top_iff_surjective hL]
  have hchain : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, V) ((u ∘ A.curve.ν) ∘ Φ) w =
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, V) (u ∘ A.curve.ν) (Φ w)).comp
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Φ w) :=
    mfderiv_comp w (hu.mdifferentiable (by simp) _) hΦd
  have hD : ∀ t : ℂ, (curveDerivative A u z t : V) =
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, V) (u ∘ A.curve.ν) (Φ w) t := fun t =>
    (curveDerivative_eq A u z t).trans (mfderiv_point_eq _ hbr t)
  have hR : ∀ s : ℂ, (p.comp ((mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) c (((u ∘ A.curve.ν) ∘ Φ) w)).comp
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, V) ((u ∘ A.curve.ν) ∘ Φ) w))) s =
      p (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) c (u z)
        (curveDerivative A u z (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Φ w s : ℂ))) := by
    intro s
    refine congrArg p ?_
    refine (mfderiv_base_eq c hpt _).trans ?_
    refine congrArg (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) c (u z)) ?_
    rw [hchain]
    exact (hD _).symm
  constructor
  · intro h q
    obtain ⟨t, ht⟩ := h q
    obtain ⟨s, hs⟩ := hΦs (t : ℂ)
    refine ⟨s, (hR s).trans ?_⟩
    rw [hs]; exact ht
  · intro h q
    obtain ⟨s, hs⟩ := h q
    exact ⟨(mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Φ w s : ℂ), (hR s).symm.trans hs⟩

private lemma branch_reparam {ℓ : ℕ} (Q : CurvePatch g (n + ℓ)) (q : Q.B) {A : MarkedCurve g n}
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

private lemma smooth_of_not_special {ℓ : ℕ} (Q : CurvePatch g (n + ℓ)) (q : Q.B)
    {A : MarkedCurve g n} (κ : MarkedCurve.Iso A (dropAux (n := n) (r := ℓ) (Q.obj q).val))
    {z : A.curve.C} (hz : z ∉ specialPoints A) :
    (Q.realise q (κ.hom z)).val ∈
      Q.F.smoothLocus 𝓘(ℝ, BaseModel g (n + ℓ)) 𝓘(ℝ, TotalModel g (n + ℓ)) := by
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

set_option maxHeartbeats 2000000 in
/-- Continuous local family germ for a single datum `d` on a rigidifying curve patch `Q`,
together with the ordered intersection points `z` and `y₀`. -/
private lemma single_empty_datum_germ
    (hol : atlas.Holomorphic) (a : StableMap J β g n) {ℓ : ℕ} (hℓ : stableRange g (n + ℓ))
    (Q : CurvePatch g (n + ℓ)) (hQ_hol : CurvePatchHolomorphic Q) (q₀ : Q.B)
    (κ₀ : MarkedCurve.Iso a.domain (dropAux (n := n) (r := ℓ) (Q.obj q₀).val))
    (d : ThickeningDatum g n atlas J)
    (h_inc : d.incident a.domain a.u) (φ₀ : a.domain.curve.C → d.C)
    (hid : d.IsFibreIdentification a.domain a.u h_inc φ₀) :
    ∃ (z : Fin d.r → a.domain.curve.C)
      (U' : Set (PatchLabels Q d.r)) (Ψ : PatchLabels Q d.r × Q.T → d.C),
      (∀ j, a.u (z j) ∈ d.D.interior) ∧ Function.Injective z ∧
      (∀ w, a.u w ∈ d.D.carrier → ∃ j, z j = w) ∧
      (∀ j, z j ∉ specialPoints a.domain) ∧
      @IsOpen _ (Label.labelTop Q d.r) U' ∧
      (⟨q₀, fun j => κ₀.hom (z j)⟩ : PatchLabels Q d.r) ∈ U' ∧
      @ContinuousOn (PatchLabels Q d.r × Q.T) d.C
        (@instTopologicalSpaceProd _ _ (Label.labelTop Q d.r) _) _
        Ψ (Label.domain (P := Q) U') ∧
      (∀ w : Q.F.fibre q₀,
        Ψ (⟨q₀, fun j => κ₀.hom (z j)⟩, w.1) = φ₀ (κ₀.hom.symm ((Q.realise q₀).symm w))) ∧
      ∀ p ∈ U', ∃ hleg : Label.valid (n := n) (ℓ := ℓ) (P := Q) p,
        ∃ (m : d.M) (τ : Equiv.Perm (Fin d.r))
          (i : MarkedCurve.Iso (Label.marked (n := n) (ℓ := ℓ) (P := Q) p hleg)
            (reindex (n := n) (d.family.obj m).val τ)),
          ∀ x, Ψ (p, (Q.realise p.1 x).val) = (d.family.realise m (i.hom x)).val := by
  classical
  obtain ⟨eI, m₀, σ₀, ι₀, hφ₀⟩ := hid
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
      rw [hT.2.1] at this; exact this⟩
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
      rw [finSumFinEquiv_apply_right, Fin.append_right]; rfl
    have h2 : (reindex (n := n) (d.family.obj m₀).val σ₀).mark
        (finSumFinEquiv (Sum.inr (σ₀ j) : Fin n ⊕ Fin d.r)) =
        (d.family.obj m₀).val.mark (finSumFinEquiv (Sum.inr j : Fin n ⊕ Fin d.r)) := by
      change (d.family.obj m₀).val.mark (auxIndex n σ₀ _) = _
      rw [auxIndex_apply]; simp
    rw [h1] at h; exact h.trans h2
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
      rw [auxIndex_apply]; simp
    rw [h1] at h; exact h.trans h2
  let hC₀ : MarkedCurve.Iso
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
  let y₀ : Fin d.r → (Q.obj q₀).val.curve.C := fun j => κ₀.hom (z j)
  have hleg₀ : Label.valid (n := n) (ℓ := ℓ) (P := Q) ⟨q₀, y₀⟩ :=
    ChartLaws.Foot.legal_newLabels (B := (Q.obj q₀).val) κ₀ z hz_legal
  let hmarked : MarkedCurve.Iso
      (Label.marked (n := n) (ℓ := ℓ) (P := Q) ⟨q₀, y₀⟩ hleg₀) (d.family.obj m₀).val :=
    (ChartLaws.Foot.remarkIso (B := (Q.obj q₀).val) κ₀ z hz_legal).symm.trans hC₀
  obtain ⟨U', Ψ, hU'_open, hU'_mem, hΨ_cont, hΨ_center, hΨ_fib⟩ :=
    GermMap.exists_family_germ_map hol hℓ d Q hQ_hol q₀ y₀ hleg₀ m₀ hmarked
  refine ⟨z, U', Ψ, hz_int, hz_inj, hz_all, hz_nspec, hU'_open, hU'_mem, hΨ_cont, ?_, hΨ_fib⟩
  intro w
  let x := (Q.realise q₀).symm w
  have hw : (Q.realise q₀ x).val = w.1 := congrArg Subtype.val ((Q.realise q₀).apply_symm_apply w)
  rw [← hw, hΨ_center x]
  exact (hφ₀ (κ₀.hom.symm x)).symm

set_option maxHeartbeats 2000000 in
/-- Solves transverse intersections for a single datum `d` inside prescribed target windows `W_tgt`
on the rigidifying patch `Q`, producing fibre identifications via `Ψ`. -/
private lemma single_empty_datum_solve
    (a : StableMap J β g n) {ℓ : ℕ}
    (Q : CurvePatch g (n + ℓ)) (hQ_hol : CurvePatchHolomorphic Q) (gm : AN.GraphMetric Q.T X)
    (q₀ : Q.B) (κ₀ : MarkedCurve.Iso a.domain (dropAux (n := n) (r := ℓ) (Q.obj q₀).val))
    (d : ThickeningDatum g n atlas J) (h_inc : d.incident a.domain a.u)
    (z : Fin d.r → a.domain.curve.C) (hz_int : ∀ j, a.u (z j) ∈ d.D.interior)
    (hz_inj : Function.Injective z) (hz_all : ∀ w, a.u w ∈ d.D.carrier → ∃ j, z j = w)
    (hz_nspec : ∀ j, z j ∉ specialPoints a.domain)
    (U' : Set (PatchLabels Q d.r)) (Ψ : PatchLabels Q d.r × Q.T → d.C)
    (hΨ_fib : ∀ p ∈ U', ∃ hleg : Label.valid (n := n) (ℓ := ℓ) (P := Q) p,
      ∃ (m : d.M) (τ : Equiv.Perm (Fin d.r))
        (i : MarkedCurve.Iso (Label.marked (n := n) (ℓ := ℓ) (P := Q) p hleg)
          (reindex (n := n) (d.family.obj m).val τ)),
        ∀ x, Ψ (p, (Q.realise p.1 x).val) = (d.family.realise m (i.hom x)).val)
    (W_tgt : Fin d.r → Set Q.T)
    (hWtgt_open : ∀ j, IsOpen (W_tgt j))
    (hWtgt_mem : ∀ j, (Q.realise q₀ (κ₀.hom (z j))).val ∈ W_tgt j) :
    ∃ (U_B : Set Q.B) (δ : ℝ), IsOpen U_B ∧ q₀ ∈ U_B ∧ 0 < δ ∧
      ∀ (b : StableMap J β g n) (q : Q.B), q ∈ U_B →
        ∀ κ : MarkedCurve.Iso b.domain (dropAux (n := n) (r := ℓ) (Q.obj q).val),
        IsHolomorphicOnNormalization J (Q.geom.norm q).surface (Q.geom.norm q).ν
          (fun w : Q.F.fibre q => b.u (κ.hom.symm ((Q.realise q).symm w))) →
        gm.hausdorffEdist
            (range fun w : Q.F.fibre q => (w.1, b.u (κ.hom.symm ((Q.realise q).symm w))))
            (range fun w : Q.F.fibre q₀ => (w.1, a.u (κ₀.hom.symm ((Q.realise q₀).symm w))))
          < ENNReal.ofReal δ →
        ∃ y' : Fin d.r → (Q.obj q).val.curve.C,
          (∀ j, (Q.realise q (y' j)).val ∈ W_tgt j) ∧
          ((⟨q, y'⟩ : PatchLabels Q d.r) ∈ U' →
            ∃ h : d.incident b.domain b.u,
              d.IsFibreIdentification b.domain b.u h
                (fun w => Ψ (⟨q, y'⟩, (Q.realise q (κ.hom w)).val))) := by
  classical
  letI := J.ac.manifold
  letI : FiniteDimensional ℝ V := J.ac.finite
  haveI := W.hausdorff
  haveI := Q.geom.total_hausdorff
  let u₀ : Q.F.fibre q₀ → X := fun w => a.u (κ₀.hom.symm ((Q.realise q₀).symm w))
  have hu₀_hol : IsHolomorphicOnNormalization J (Q.geom.norm q₀).surface (Q.geom.norm q₀).ν u₀ :=
    jhol_transport Q q₀ a κ₀
  have hT : TransverseToDivisor d.D a.domain a.u := ((meetsExactly_iff _ _ _ _).mp h_inc).1
  have hz_mem : ∀ j, a.u (z j) ∈ d.D.carrier := fun j => (hz_int j).1
  let P : Fin d.r → Q.T := fun j => (Q.realise q₀ (κ₀.hom (z j))).val
  have hP_proj : ∀ j, Q.F.proj (P j) = q₀ := fun j => (Q.realise q₀ (κ₀.hom (z j))).property
  have hP_inj : Function.Injective P := by
    intro j k h
    exact hz_inj (κ₀.hom.injective ((Q.realise q₀).injective (Subtype.ext h)))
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
  let Wreq : Fin d.r → Set Q.T := fun j => Reg ∩ Mk ∩ N (P j) ∩ W_tgt j
  have hWreq_open : ∀ j, IsOpen (Wreq j) := fun j =>
    ((Q.geom.open_smooth.inter hMk).inter (hN (P j)).2).inter (hWtgt_open j)
  have hP_Wreq : ∀ j, P j ∈ Wreq j := fun j =>
    ⟨⟨⟨hP_Reg j, hP_Mk j⟩, (hN (P j)).1⟩, hWtgt_mem j⟩
  have hchart := fun j => d.D.localModel (a.u (z j)) (hz_mem j)
  choose c hc_atlas hx_src p hp_surj _ _ hchar using hchart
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
              ((mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (c j) (u ((Q.geom.norm b).ν w_n))).comp
                (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, V) (u ∘ (Q.geom.norm b).ν) w_n)))) ∧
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
  -- Exclusion of extra intersections.
  let O : Set (Q.T × X) := {s | s.2 ∉ d.D.carrier} ∪ {s | s.1 ∈ ⋃ j, Wp j}
  have hO_open : IsOpen O :=
    (d.D.compact.isClosed.isOpen_compl.preimage continuous_snd).union
      ((isOpen_iUnion hWp_open).preimage continuous_fst)
  let Kset : Set (Q.T × X) := range fun w : Q.F.fibre q₀ => (w.1, u₀ w)
  have hK : IsCompact Kset := by
    haveI : CompactSpace (Q.geom.norm q₀).surface.carrier := (Q.geom.norm q₀).surface.compact
    have h : Kset = range fun s => ((((Q.geom.norm q₀).ν s).1, u₀ ((Q.geom.norm q₀).ν s)) :
        Q.T × X) :=
      ((Q.geom.norm q₀).onto.range_comp fun w : Q.F.fibre q₀ => ((w.1, u₀ w) : Q.T × X)).symm
    rw [h]
    exact isCompact_range ((continuous_subtype_val.comp (Q.geom.norm q₀).continuous).prod_mk
      hu₀_hol.1.continuous)
  have hKO : Kset ⊆ O := by
    rintro _ ⟨w, rfl⟩
    by_cases hw : u₀ w ∈ d.D.carrier
    · obtain ⟨j, hj⟩ := hz_all (κ₀.hom.symm ((Q.realise q₀).symm w)) hw
      refine Or.inr (mem_iUnion.mpr ⟨j, ?_⟩)
      have hw' : w = Q.realise q₀ (κ₀.hom (z j)) := by
        rw [hj, Equiv.apply_symm_apply, Homeomorph.apply_symm_apply]
      change w.1 ∈ Wp j; rw [hw']; exact hP_Wp j
    · exact Or.inl hw
  obtain ⟨δO, hδO_pos, hδO⟩ : ∃ δ : ℝ, 0 < δ ∧
      ∀ S : Set (Q.T × X), gm.hausdorffEdist S Kset < ENNReal.ofReal δ → S ⊆ O := by
    have hK' : @IsCompact (Q.T × X)
        gm.metric.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace Kset := by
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
  refine ⟨⋂ j, Ub j, δ, isOpen_iInter_of_finite hUb_open, mem_iInter.mpr hq_Ub, hδ_pos,
    fun b q hqU κ hb_hol hclose => ?_⟩
  let u_b : Q.F.fibre q → X := fun w => b.u (κ.hom.symm ((Q.realise q).symm w))
  have hsol_b := fun j => hsolve j q (mem_iInter.mp hqU j) u_b hb_hol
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
        rw [← Q.descent, ← hreal j, ← hs, κ.hom_ν]; rfl
      have hreg : ((Q.geom.norm q).ν (Q.norm q (κ.lift n₁))).val ∈ Reg := by
        rw [hlift' n₁ h1]; exact hwreq.1.1.1
      have heq := (Q.geom.norm q).unique_lift _ _ hreg
        ((hlift' n₁ h1).trans (hlift' n₂ h2).symm)
      exact hne (κ.lift.injective ((Q.norm q).injective heq))
    · refine hwreq.1.1.2 k ?_
      have hwp : Q.F.proj (w j).1 = q := (w j).2
      rw [hwp, ← Q.mark q (Fin.castAdd ℓ k), ← hreal j, ← hk, κ.hom_mark k]; rfl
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
      apply κ.hom.injective; apply (Q.realise q).injective
      rw [hΦ s, Homeomorph.apply_symm_apply, hs, hreal j]
    exact (normalDerivative_surjective_iff_chart d.D (hc_atlas j) (hp_surj j) (hleft j)
      b.domain b.u b.hol.1 (z' j) (hz'_nspec j) (hw_src j) (hw_car j) Φ s (hΦd s) (hΦs s) hsw
      (u_b ∘ (Q.geom.norm q).ν) hv).mpr (hw_surj j s (by rw [hs]))
  have hz'_inj : Function.Injective z' := by
    intro i j h
    by_contra hne
    have hdisj := hNdisj (mem_range_self i) (mem_range_self j) (hP_inj.ne hne)
    have hww : w i = w j := by rw [← hreal i, ← hreal j, h]
    refine Set.disjoint_left.mp hdisj (hWp_sub i (hw_W i)).1.2 ?_
    rw [hww]; exact (hWp_sub j (hw_W j)).1.2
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
  refine ⟨y', fun j => ?_, fun hy'_U' => ?_⟩
  · have h : (Q.realise q (y' j)).val = (w j).1 := congrArg Subtype.val (hreal j)
    rw [h]; exact (hWp_sub j (hw_W j)).2
  · obtain ⟨_, m, τ, i, hi⟩ := hΨ_fib ⟨q, y'⟩ hy'_U'
    exact GermMap.incident_identified_of_family_map d b.domain b.u b.hol.1 z' hz'_int
      hz'_inj hz'_all hz'_nspec hz'_surj m τ
      (fun w => Ψ (⟨q, y'⟩, (Q.realise q (κ.hom w)).val))
      (fun hz => ⟨(ChartLaws.Foot.remarkIso (B := (Q.obj q).val) κ z' hz).trans i, fun w => by
        dsimp only
        rw [hi (κ.hom w)]; rfl⟩)

set_option maxHeartbeats 2000000 in
/-- For empty `I ⊆ K` with `K` nonempty, the forgetful map sends `U ∩ zeroLocus` to an open set
in any topology `τ_I` presenting the Gromov topology via `emptyEquiv`. -/
theorem open_forget_empty
    {D : GraphMetrics X} (hD : D.DMCompatible) (hol : atlas.Holomorphic)
    {I K : Finset Idx} (hIK : I ⊆ K) (hI : IsEmpty ↥I)
    (hst : ForgetStable (data := data) β I K hIK)
    (τ_I : TopologicalSpace (GWSpace data β I))
    (hτ_I : PresentsGromov D J β g n
      (TopologicalSpace.coinduced (emptyEquiv (J := J) (β := β) (α := FinFam data I)) τ_I))
    (gm_K : AN.GraphMetric (∀ k : ↥K, (data k.1).C) X)
    {U : Set (GWSpace data β K)}
    (hU : @IsOpen _ (thickenedTopology (J := J) (β := β) (α := FinFam data K) gm_K) U) :
    @IsOpen _ τ_I
      {x : GWSpace data β I | ∃ y ∈ U, ∃ hy : y ∈ zeroLocus data β I K,
        forget hst y hy = x} := by
  classical
  haveI := hI
  let S : Set (GWSpace data β I) :=
    {x | ∃ y ∈ U, ∃ hy : y ∈ zeroLocus data β I K, forget hst y hy = x}
  have h : @IsOpen _ (TopologicalSpace.coinduced
      (emptyEquiv (J := J) (β := β) (α := FinFam data I)) τ_I)
      (emptyEquiv (J := J) (β := β) (α := FinFam data I) '' S) := by
    letI := TopologicalSpace.coinduced
      (emptyEquiv (J := J) (β := β) (α := FinFam data I)) τ_I
    refine subset_interior_iff_isOpen.mp fun y_sm hy_sm => ?_
    obtain ⟨_, ⟨y, hyU, hyz, rfl⟩, rfl⟩ := hy_sm
    obtain ⟨a, rfl⟩ := Quotient.exists_rep y
    let a_I : StableThickened J β (FinFam data I) :=
      ⟨ThickenedMap.restrict hIK a.1 hyz, hst a hyz a.2⟩
    have hforget_a : forget hst ⟦a⟧ hyz = a_I.classOf := forget_mk hst a hyz hyz
    rw [hforget_a]
    let a₀ : StableMap J β g n := emptyToStable a_I
    have heq_a₀ : emptyEquiv (J := J) (β := β) (α := FinFam data I) a_I.classOf = a₀.classOf := rfl
    rw [heq_a₀]
    -- Unpack `U` at `a.classOf`.
    obtain ⟨δ_K, Wp, hδ_K, hWp, hU_sub⟩ :=
      GermMap.thickenedTopology_nhds_decomp gm_K hU hyU
    -- Rigidification and curve patch around `a₀`.
    obtain ⟨ρ⟩ := (ImplicitAtlas.Impl.Full.GW.TopologyExists.gromovTests W D hD J β g n).1 a₀
    have hrange_ρ : stableRange g (n + ρ.ℓ) :=
      ImplicitAtlas.Impl.Full.GW.GromovBubbling.ClassStableRange.Basic.proved
        (rigidCentre a₀ ρ).curve ρ.rigid
    obtain ⟨A, hA⟩ := hD.1
    obtain ⟨hHolQ_all, hAtlasQ, _, _⟩ := hA g (n + ρ.ℓ) hrange_ρ
    let x₀ : StableClasses g (n + ρ.ℓ) :=
      DM.DMcoarsePoint (markedRelation g (n + ρ.ℓ)) (rigidCentre a₀ ρ).curve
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
      (DM.DMcoarsePoint_eq (markedRelation g (n + ρ.ℓ)) (rigidCentre a₀ ρ).curve (Q.obj q₀)).mp
        hq₀_eq.symm
    obtain ⟨gm_Q⟩ := exists_graphMetric W D Q hQ_patch hQ_comp
    let κ₀ : MarkedCurve.Iso a₀.domain (dropAux (n := n) (r := ρ.ℓ) (Q.obj q₀).val) :=
      { hom := iQ.hom
        lift := iQ.lift
        hom_ν := iQ.hom_ν
        hom_mark := fun i => by
          simpa [dropAux, rigidCentre, ExtraMarks.curve, DM.addMarks] using
            iQ.hom_mark (Fin.castAdd ρ.ℓ i) }
    let u₀ : Q.F.fibre q₀ → X := fun w => a₀.u (κ₀.hom.symm ((Q.realise q₀).symm w))
    have hu₀_cont : Continuous u₀ := by
      haveI := Q.geom.total_hausdorff
      haveI : CompactSpace (Q.geom.norm q₀).surface.carrier := (Q.geom.norm q₀).surface.compact
      have hqmap : Topology.IsQuotientMap (Q.geom.norm q₀).ν :=
        ((Q.geom.norm q₀).continuous.isClosedMap).isQuotientMap (Q.geom.norm q₀).continuous
          (Q.geom.norm q₀).onto
      exact hqmap.continuous_iff.mpr (jhol_transport Q q₀ a₀ κ₀).1.continuous
    -- Step 1: continuous family germs for all `k ∈ K`.
    have hg := fun k : ↥K =>
      single_empty_datum_germ hol a₀ hrange_ρ Q hQ_hol q₀ κ₀ (data k.1)
        (a.1.incident k) (a.1.φ k) (a.1.identifies k)
    choose z U' Ψ hz_int hz_inj hz_all hz_nspec hU'_open hU'_mem hΨ_cont hΨ_center hΨ_fib
      using hg
    -- Step 2: graph closeness from `gm_Q` to `gm_K`.
    obtain ⟨U_Q, W_kj, δ_Q, hUQ_open, hq₀_UQ, hWkj_prop, hδQ_pos, hgraph_close⟩ :=
      GraphClose.graph_close_empty Q q₀ gm_Q gm_K u₀ hu₀_cont
        (fun k j => κ₀.hom (z k j)) U' hU'_open hU'_mem Ψ hΨ_cont hδ_K
    -- Step 3: solve transverse intersections inside `W_kj` for each `k ∈ K`.
    have hs := fun k : ↥K =>
      single_empty_datum_solve a₀ Q hQ_hol gm_Q q₀ κ₀ (data k.1) (a.1.incident k)
        (z k) (hz_int k) (hz_inj k) (hz_all k) (hz_nspec k)
        (U' k) (Ψ k) (hΨ_fib k) (W_kj k) (fun j => (hWkj_prop k j).1) (fun j => (hWkj_prop k j).2)
    choose U_B δs hUB_open hq₀_UB hδs_pos hsolve using hs
    obtain ⟨δ, hδ_pos, hδ_Q, hδ_k⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ δ_Q ∧ ∀ k : ↥K, δ ≤ δs k := by
      obtain ⟨o, ho⟩ := Finite.exists_min (fun o : Option ↥K => Option.elim o δ_Q δs)
      refine ⟨Option.elim o δ_Q δs, ?_, ho none, fun k => ho (some k)⟩
      cases o with
      | none => exact hδQ_pos
      | some k => exact hδs_pos k
    obtain ⟨ε, hε, hlift⟩ := forgottenBall_to_patch D a₀ ρ Q hQ_patch hQ_proj_cont q₀ iQ gm_Q
      (hUQ_open.inter (isOpen_iInter_of_finite hUB_open))
      ⟨hq₀_UQ, mem_iInter.mpr hq₀_UB⟩ hδ_pos
    refine (hτ_I a₀ ρ _).mpr ⟨ε, hε, fun y' hy' => ?_⟩
    obtain ⟨b, rfl, q, hq, κ, hb_hol, hclose⟩ := hlift y' hy'
    have hsol_b := fun k : ↥K =>
      hsolve k b q (mem_iInter.mp hq.2 k) κ hb_hol
        (lt_of_lt_of_le hclose (ENNReal.ofReal_le_ofReal (hδ_k k)))
    choose y' hy'_W hy'_lift using hsol_b
    obtain ⟨hy'_U', hhd_K⟩ := hgraph_close q hq.1 y' hy'_W
    have hinc_id := fun k : ↥K => hy'_lift k (hy'_U' k)
    choose inc_K hid_K using hinc_id
    let r : StableThickened J β (FinFam data I) := stableToEmpty (α := FinFam data I) b
    let inc : ∀ k : ↥K, k.1 ∉ I → (data k.1).incident r.1.domain r.1.u := fun k _ => inc_K k
    let φ : ∀ k : ↥K, k.1 ∉ I → r.1.domain.curve.C → (data k.1).C :=
      fun k _ w => Ψ k (⟨q, y' k⟩, (Q.realise q (κ.hom w)).val)
    let hid : ∀ k : ↥K, (hk : k.1 ∉ I) →
        (data k.1).IsFibreIdentification r.1.domain r.1.u (inc k hk) (φ k hk) :=
      fun k _ => hid_K k
    let lift := GermMap.liftStableOfIdentifications hIK r inc φ hid
    refine ⟨r.classOf, ⟨lift.classOf, ?_,
      GermMap.liftStableOfIdentifications_mem_zeroLocus hIK r inc φ hid,
      GermMap.forget_liftStableOfIdentifications hIK hst r inc φ hid⟩,
      (emptyEquiv (J := J) (β := β) (α := FinFam data I)).apply_symm_apply b.classOf⟩
    refine hU_sub lift.classOf ?_ ?_
    · have hclose_Q := hhd_K (fun w => b.u (κ.hom.symm ((Q.realise q).symm w)))
        (lt_of_lt_of_le hclose (ENNReal.ofReal_le_ofReal hδ_Q))
      have hlift_img : imageOf lift.classOf =
          Set.range (fun w : Q.F.fibre q =>
            ((fun k : ↥K => Ψ k (⟨q, y' k⟩, w.1)), b.u (κ.hom.symm ((Q.realise q).symm w)))) := by
        ext p; constructor
        · rintro ⟨w, rfl⟩
          refine ⟨Q.realise q (κ.hom w), Prod.ext (funext fun k => ?_) ?_⟩
          · have hkI : k.1 ∉ I := fun hmem => hI.false ⟨k.1, hmem⟩
            dsimp only [lift, GermMap.liftStableOfIdentifications]
            rw [dif_neg hkI]
          · change b.u (κ.hom.symm ((Q.realise q).symm (Q.realise q (κ.hom w)))) = b.u w
            rw [Homeomorph.symm_apply_apply, Equiv.symm_apply_apply]
        · rintro ⟨w, rfl⟩
          refine ⟨κ.hom.symm ((Q.realise q).symm w), Prod.ext (funext fun k => ?_) rfl⟩
          have hkI : k.1 ∉ I := fun hmem => hI.false ⟨k.1, hmem⟩
          dsimp only [lift, GermMap.liftStableOfIdentifications]
          rw [dif_neg hkI]
          simp only [φ, Equiv.apply_symm_apply, Homeomorph.apply_symm_apply]
      have ha_img : imageOf a.classOf =
          Set.range (fun w : Q.F.fibre q₀ =>
            ((fun k : ↥K => Ψ k (⟨q₀, fun j => κ₀.hom (z k j)⟩, w.1)), u₀ w)) := by
        ext p; constructor
        · rintro ⟨w, rfl⟩
          refine ⟨Q.realise q₀ (κ₀.hom w), Prod.ext (funext fun k => ?_) ?_⟩
          · dsimp only
            rw [hΨ_center k (Q.realise q₀ (κ₀.hom w)), Homeomorph.symm_apply_apply,
              Equiv.symm_apply_apply]
          · change a₀.u (κ₀.hom.symm ((Q.realise q₀).symm (Q.realise q₀ (κ₀.hom w)))) = a.1.u w
            rw [Homeomorph.symm_apply_apply, Equiv.symm_apply_apply]; rfl
        · rintro ⟨w, rfl⟩
          refine ⟨κ₀.hom.symm ((Q.realise q₀).symm w), Prod.ext (funext fun k => ?_) rfl⟩
          exact (hΨ_center k w).symm
      change gm_K.hausdorffEdist (imageOf lift.classOf) (imageOf a.classOf) < ENNReal.ofReal δ_K
      rw [hlift_img, ha_img]
      exact hclose_Q
    · intro k
      have hkI : k.1 ∉ I := fun hmem => hI.false ⟨k.1, hmem⟩
      have h1 : sParam k lift.classOf = 0 := dif_neg hkI
      have h2 : sParam k a.classOf = 0 := hyz k hkI
      rw [h1, ← h2]
      exact (hWp k).2
  have h' := (isOpen_coinduced
    (f := emptyEquiv (J := J) (β := β) (α := FinFam data I)) (t := τ_I)).mp h
  rwa [(emptyEquiv (J := J) (β := β) (α := FinFam data I)).injective.preimage_image] at h'

end ImplicitAtlas.Impl.Full.GW.FootLaws.Open.Empty
end

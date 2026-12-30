import ImplicitAtlas.Specs.Full.GW.ThickenedEquation

/-!
# The forgetful maps preserve stability (card XT3_GW_FORGET_STABLE)

Pardon, *Implicit atlases and virtual fundamental cycles*, arXiv:1309.2370v6, §9.2,
Definitions 9.2.3 and 9.2.4: the forgetful map `ψ_{IJ}` takes values in *stable* thickened maps.

For `I ≠ ∅` this is `ThickenedMap.isStable_of_nonempty`.  For `I = ∅` and `α ∈ K`, adding the
points of `u ⁻¹' D_α` to `C` gives a marked curve isomorphic to a fibre of `C_α → M_α`, which is
stable; an automorphism of `C` fixing the marks and commuting with `u` permutes the finite set
`u ⁻¹' D_α`, and the ones inducing the same permutation differ by automorphisms of that fibre.
-/

noncomputable section
open scoped Manifold ContDiff
namespace ImplicitAtlas.Full.GW
open DM

variable {g n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace V X] {W : ClosedSymplectic V X}
  {atlas : ThickeningAtlas} {J : TameJ W}

/-- If adding the points of `u ⁻¹' D_α` to `A` gives a curve isomorphic to a fibre of the family
of `α`, then only finitely many analytic automorphisms of `A` fix the marks and commute with
`u`. -/
theorem finite_marked_automorphisms_of_identification (α : ThickeningDatum g n atlas J)
    (A : MarkedCurve g n) (u : A.curve.C → X) (h : α.incident A u) (φ : A.curve.C → α.C)
    (hφ : α.IsFibreIdentification A u h φ) :
    {τ : Equiv.Perm A.curve.C | τ ∈ A.curve.analyticAut ∧ (∀ k, τ (A.mark k) = A.mark k) ∧
      ∀ z, u (τ z) = u z}.Finite := by
  obtain ⟨e, m, σ, ι, -⟩ := hφ
  have hDfin : Finite ↥(u ⁻¹' α.D.carrier) := Finite.of_equiv _ e.symm
  let S : Set (Equiv.Perm A.curve.C) :=
    {τ | τ ∈ A.curve.analyticAut ∧ (∀ k, τ (A.mark k) = A.mark k) ∧ ∀ z, u (τ z) = u z}
  change S.Finite
  -- the automorphisms inducing a given self-map `f` of `u ⁻¹' D_α`
  let F : (↥(u ⁻¹' α.D.carrier) → ↥(u ⁻¹' α.D.carrier)) → Set (Equiv.Perm A.curve.C) :=
    fun f => {τ | τ ∈ S ∧ ∀ x : ↥(u ⁻¹' α.D.carrier), τ x.1 = (f x).1}
  have hF : ∀ f, (F f).Finite := by
    intro f
    rcases (F f).eq_empty_or_nonempty with hf | ⟨τ₁, hτ₁⟩
    · rw [hf]
      exact Set.finite_empty
    have hfin : Finite (automorphismGroup (markedRelation g (n + α.r)) (α.family.obj m).val) :=
      (α.family.obj m).property
    have key : ∀ τ ∈ F f, ∃ a : automorphismGroup (markedRelation g (n + α.r))
        (α.family.obj m).val, ∀ z, a.1 (ι.hom z) = ι.hom (τ₁.symm (τ z)) := by
      intro τ hτ
      obtain ⟨φ₁, hφ₁⟩ := hτ₁.1.1
      obtain ⟨φ₂, hφ₂⟩ := hτ.1.1
      have hD : ∀ x : ↥(u ⁻¹' α.D.carrier), τ₁.symm (τ x.1) = x.1 := fun x => by
        rw [Equiv.symm_apply_eq, hτ.2 x, hτ₁.2 x]
      have hA : ∀ k, τ₁.symm (τ (A.mark k)) = A.mark k := fun k => by
        rw [Equiv.symm_apply_eq, hτ.1.2.1 k, hτ₁.1.2.1 k]
      let κ : MarkedCurve.Iso (α.withIntersections h e) (α.withIntersections h e) :=
        { lift := φ₂.trans φ₁.symm
          hom := τ.trans τ₁.symm
          hom_ν := fun z => by
            show τ₁.symm (τ (A.curve.ν z)) = A.curve.ν (φ₁.symm (φ₂ z))
            rw [Equiv.symm_apply_eq, hφ₂, hφ₁, Diffeomorph.apply_symm_apply]
          hom_mark := fun i => by
            refine Fin.addCases (fun k => ?_) (fun j => ?_) i
            · show τ₁.symm (τ (Fin.append A.mark (α.extra e) (Fin.castAdd α.r k))) =
                Fin.append A.mark (α.extra e) (Fin.castAdd α.r k)
              rw [Fin.append_left]
              exact hA k
            · show τ₁.symm (τ (Fin.append A.mark (α.extra e) (Fin.natAdd n j))) =
                Fin.append A.mark (α.extra e) (Fin.natAdd n j)
              rw [Fin.append_right]
              exact hD (e.symm j) }
      let μ := ι.symm.trans (κ.trans ι)
      let μ' : MarkedCurve.Iso (α.family.obj m).val (α.family.obj m).val :=
        { lift := μ.lift
          hom := μ.hom
          hom_ν := μ.hom_ν
          hom_mark := fun i => by
            have hi := μ.hom_mark ((auxIndex n σ).symm i)
            change μ.hom ((α.family.obj m).val.mark (auxIndex n σ ((auxIndex n σ).symm i))) =
              (α.family.obj m).val.mark (auxIndex n σ ((auxIndex n σ).symm i)) at hi
            rwa [Equiv.apply_symm_apply] at hi }
      refine ⟨⟨μ'.hom, ⟨μ', rfl⟩, μ'.hom_mark⟩, fun z => ?_⟩
      show ι.hom (τ₁.symm (τ (ι.hom.symm (ι.hom z)))) = ι.hom (τ₁.symm (τ z))
      rw [Equiv.symm_apply_apply]
    choose a ha using fun τ : ↥(F f) => key τ.1 τ.2
    have hinj : Function.Injective a := by
      intro τ τ' hττ'
      apply Subtype.ext
      refine Equiv.ext fun z => ?_
      have h1 := ha τ z
      have h2 := ha τ' z
      rw [hττ', h2] at h1
      exact (τ₁.symm.injective (ι.hom.injective h1)).symm
    haveI := hfin
    exact Set.finite_coe_iff.mp (Finite.of_injective a hinj)
  refine Set.Finite.subset (Set.finite_iUnion hF) ?_
  intro τ hτ
  have hmap : ∀ x : ↥(u ⁻¹' α.D.carrier), τ x.1 ∈ u ⁻¹' α.D.carrier := fun x => by
    show u (τ x.1) ∈ α.D.carrier
    rw [hτ.2.2]
    exact x.2
  exact Set.mem_iUnion.2 ⟨fun x => ⟨τ x.1, hmap x⟩, hτ, fun _ => rfl⟩

/-- **The forgetful maps preserve stability** (Pardon, Def. 9.2.4). -/
theorem forgetStableStatement {Idx : Type} (data : Idx → ThickeningDatum g n atlas J) (β : H₂ X) :
    ForgetStableStatement data β := by
  intro I K hIK b hz hb
  by_cases hI : I.Nonempty
  · haveI : Nonempty ↥I := hI.to_subtype
    exact ThickenedMap.isStable_of_nonempty _
  by_cases hK : K.Nonempty
  · obtain ⟨k, hk⟩ := hK
    have hfin := finite_marked_automorphisms_of_identification (data k) b.domain b.u
      (b.incident ⟨k, hk⟩) (b.φ ⟨k, hk⟩) (b.identifies ⟨k, hk⟩)
    show Set.Finite _
    refine Set.Finite.subset hfin ?_
    rintro τ ⟨h1, h2, h3, -⟩
    exact ⟨h1, h2, h3⟩
  · show Set.Finite _
    refine Set.Finite.subset hb ?_
    rintro τ ⟨h1, h2, h3, -⟩
    exact ⟨h1, h2, h3, fun i => (hK ⟨i.1, i.2⟩).elim⟩

end ImplicitAtlas.Full.GW

import ImplicitAtlas.Specs.Full.GW.ThickenedEquation

/-!
# Orbit bijection for GW forgetful maps (Pardon §9.2, Def. 9.2.4)

Proves `ForgetBijection hst` for any family of thickening data `data : Idx → ThickeningDatum g n atlas J`
and any `hst : ForgetStableStatement data β`:
1. `Γ_{K \ I}` preserves the zero locus `(s_{K \ I} | M_K)⁻¹(0)`.
2. The forgetful map `ψ_{IK}` maps the zero locus into the footprint `U_{IK}`.
3. Two points of the zero locus have the same image under `ψ_{IK}` iff they lie in the same
   `Γ_{K \ I}`-orbit (using `ThickeningFamily.full` on each index in `K \ I`).
4. `ψ_{IK}` is surjective onto `U_{IK}` (extending a footprint representative by zero parameters).
-/

noncomputable section
open scoped Manifold ContDiff
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW

namespace ImplicitAtlas.Impl.Full.GW.ForgetBijection.Main

section Helpers

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace V X]
  {W : ClosedSymplectic V X} {atlas : ThickeningAtlas} {J : TameJ W}
  {g n : ℕ}

private theorem auxIndex_one {r : ℕ} :
    auxIndex n (1 : Equiv.Perm (Fin r)) = Equiv.refl (Fin (n + r)) := by
  ext i
  obtain ⟨z, rfl⟩ := (finSumFinEquiv (m := n) (n := r)).surjective i
  rw [auxIndex_apply]
  cases z <;> rfl

/-- Given an isomorphism `e : MarkedCurve.Iso A B` intertwining `uA` and `uB`, any two fibre
identifications `φA` and `φB` for the same thickening datum `α` differ by an element of `α.Γ`. -/
private theorem exists_gamma_of_iso (α : ThickeningDatum g n atlas J)
    {A B : MarkedCurve g n} {uA : A.curve.C → X} {uB : B.curve.C → X}
    (e : MarkedCurve.Iso A B) (hu : ∀ x, uA x = uB (e.hom x))
    {ha : α.incident A uA} {hb : α.incident B uB}
    {φA : A.curve.C → α.C} {φB : B.curve.C → α.C}
    (hφA : α.IsFibreIdentification A uA ha φA)
    (hφB : α.IsFibreIdentification B uB hb φB) :
    ∃ γ : α.Γ, ∀ x, γ • φA x = φB (e.hom x) := by
  obtain ⟨eA, mA, σA, ιA, hA⟩ := hφA
  obtain ⟨eB, mB, σB, ιB, hB⟩ := hφB
  -- Bijection on divisor intersections induced by `e.hom`
  let eD : ↥(uA ⁻¹' α.D.carrier) ≃ ↥(uB ⁻¹' α.D.carrier) :=
    { toFun := fun x => ⟨e.hom x.1, by
        have hx : uA x.1 ∈ α.D.carrier := x.2
        rwa [hu x.1] at hx⟩
      invFun := fun y => ⟨e.hom.symm y.1, by
        have hy : uB y.1 ∈ α.D.carrier := y.2
        change uA (e.hom.symm y.1) ∈ α.D.carrier
        rw [hu (e.hom.symm y.1), Equiv.apply_symm_apply]
        exact hy⟩
      left_inv := fun x => Subtype.ext (e.hom.symm_apply_apply x.1)
      right_inv := fun y => Subtype.ext (e.hom.apply_symm_apply y.1) }
  let τ : Equiv.Perm (Fin α.r) := (eA.symm.trans (eD.trans eB)).symm
  have he_mark : ∀ k : Fin (n + α.r),
      e.hom ((α.withIntersections ha eA).mark k) =
        (α.withIntersections hb eB).mark (auxIndex n τ k) := by
    intro k
    obtain ⟨z, rfl⟩ := (finSumFinEquiv (m := n) (n := α.r)).surjective k
    rw [auxIndex_apply]
    cases z with
    | inl i =>
      change e.hom (Fin.append A.mark (α.extra (A := A) (u := uA) eA) (Fin.castAdd α.r i)) =
        Fin.append B.mark (α.extra (A := B) (u := uB) eB) (Fin.castAdd α.r i)
      simp only [Fin.append_left]
      exact e.hom_mark i
    | inr j =>
      change e.hom (Fin.append A.mark (α.extra (A := A) (u := uA) eA) (Fin.natAdd n j)) =
        Fin.append B.mark (α.extra (A := B) (u := uB) eB) (Fin.natAdd n (τ.symm j))
      simp only [Fin.append_right, ThickeningDatum.extra, τ, Equiv.symm_symm,
        Equiv.trans_apply, Equiv.symm_apply_apply]
      rfl
  let ρ : Equiv.Perm (Fin α.r) := σA⁻¹ * τ * σB
  have haux_inv : ∀ i : Fin (n + α.r), auxIndex n σA (auxIndex n σA⁻¹ i) = i := by
    intro i
    have hmul : auxIndex n (σA⁻¹ * σA) = (auxIndex n σA⁻¹).trans (auxIndex n σA) :=
      auxIndex_mul' σA⁻¹ σA
    have h1 : auxIndex n (σA⁻¹ * σA) i = i := by
      rw [inv_mul_cancel, auxIndex_one]; rfl
    rw [hmul] at h1
    exact h1
  let κ : AuxiliaryIso (n := n) (α.family.obj mA) (α.family.obj mB) ρ :=
    { lift := (ιA.lift.symm.trans e.lift).trans ιB.lift
      hom := (ιA.hom.symm.trans e.hom).trans ιB.hom
      hom_ν := fun z => by
        change ιB.hom (e.hom (ιA.hom.symm ((α.family.obj mA).val.curve.ν z))) =
          (α.family.obj mB).val.curve.ν (ιB.lift (e.lift (ιA.lift.symm z)))
        have hν := ιA.symm.hom_ν z
        change ιA.hom.symm ((α.family.obj mA).val.curve.ν z) =
          A.curve.ν (ιA.lift.symm z) at hν
        have hνB := ιB.hom_ν (e.lift (ιA.lift.symm z))
        change ιB.hom (B.curve.ν (e.lift (ιA.lift.symm z))) =
          (α.family.obj mB).val.curve.ν (ιB.lift (e.lift (ιA.lift.symm z))) at hνB
        rw [hν, e.hom_ν, hνB]
      hom_mark := fun i => by
        change ιB.hom (e.hom (ιA.hom.symm ((α.family.obj mA).val.mark i))) =
          (α.family.obj mB).val.mark (auxIndex n ρ i)
        have h1 : ιA.hom.symm ((α.family.obj mA).val.mark i) =
            (α.withIntersections ha eA).mark (auxIndex n σA⁻¹ i) := by
          apply ιA.hom.injective
          rw [Equiv.apply_symm_apply]
          have hm := ιA.hom_mark (auxIndex n σA⁻¹ i)
          change ιA.hom ((α.withIntersections ha eA).mark (auxIndex n σA⁻¹ i)) =
            (α.family.obj mA).val.mark (auxIndex n σA (auxIndex n σA⁻¹ i)) at hm
          rw [haux_inv i] at hm
          exact hm.symm
        rw [h1, he_mark]
        have h2 := ιB.hom_mark (auxIndex n τ (auxIndex n σA⁻¹ i))
        change ιB.hom ((α.withIntersections hb eB).mark (auxIndex n τ (auxIndex n σA⁻¹ i))) =
          (α.family.obj mB).val.mark (auxIndex n σB (auxIndex n τ (auxIndex n σA⁻¹ i))) at h2
        rw [h2]
        congr 1
        have hρ : auxIndex n ρ =
            ((auxIndex n σA⁻¹).trans (auxIndex n τ)).trans (auxIndex n σB) := by
          dsimp [ρ]
          rw [auxIndex_mul', auxIndex_mul']
        rw [hρ]
        rfl }
  obtain ⟨γ, ⟨_, hγ_act⟩, _⟩ := α.family.full mA mB ρ κ
  refine ⟨γ, fun x => ?_⟩
  rw [hA x, hB (e.hom x)]
  have hact := hγ_act (ιA.hom x)
  have hinv : ιA.hom.symm (ιA.hom x) = x := ιA.hom.symm_apply_apply x
  exact hact.trans (congrArg (fun y : A.curve.C => (α.family.realise mB (ιB.hom (e.hom y)) : α.C)) hinv)

end Helpers

/-- Orbit bijection for GW forgetful maps (Pardon §9.2, Def. 9.2.4). -/
theorem proved
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {X : Type} [TopologicalSpace X]
    [ChartedSpace V X] (W : ClosedSymplectic V X) (atlas : ThickeningAtlas) (J : TameJ W)
    (β : H₂ X) (g n : ℕ) (Idx : Type) [DecidableEq Idx] (data : Idx → ThickeningDatum g n atlas J)
    (hst : ForgetStableStatement data β) : ForgetBijection hst := by
  intro I K hIK
  refine ⟨?_, ?_, ?_, ?_⟩
  -- 1. `Γ_{K \ I}` preserves `zeroLocus data β I K`
  · intro y hy γ _
    exact zeroLocus_smul γ hy
  -- 2. `forget` lands in `footprint data β I K`
  · intro y hy
    induction y using Quotient.inductionOn with
    | _ a =>
      have hz : ∀ k : ↥K, k.1 ∉ I → a.1.param k = 0 := hy
      refine ⟨⟨a.1.restrict hIK hz, hst I K hIK a.1 hz a.2⟩,
        (forget_mk (hst I K hIK) a hz hy).symm, ?_⟩
      intro k hkK _
      exact ⟨a.1.incident ⟨k, hkK⟩, a.1.φ ⟨k, hkK⟩, a.1.identifies ⟨k, hkK⟩⟩
  -- 3. Fibres of `forget` are `Γ_{K \ I}`-orbits
  · intro y hy y' hy'
    constructor
    · induction y using Quotient.inductionOn with
      | _ a =>
        induction y' using Quotient.inductionOn with
        | _ b =>
          intro hEq
          have hza : ∀ k : ↥K, k.1 ∉ I → a.1.param k = 0 := hy
          have hzb : ∀ k : ↥K, k.1 ∉ I → b.1.param k = 0 := hy'
          change forget (hst I K hIK) a.classOf hy = forget (hst I K hIK) b.classOf hy' at hEq
          rw [forget_mk (hst I K hIK) a hza hy, forget_mk (hst I K hIK) b hzb hy'] at hEq
          obtain ⟨e⟩ := Quotient.exact hEq
          have hex : ∀ k : ↥K, k.1 ∉ I → ∃ g : (data k.1).Γ, ∀ x, g • a.1.φ k x = b.1.φ k (e.hom.hom x) :=
            fun k _ => exists_gamma_of_iso (data k.1) e.hom e.u_eq (a.1.identifies k) (b.1.identifies k)
          let γ : ThickenedMap.Gamma (FinFam data K) := fun k =>
            if hk : k.1 ∈ I then 1 else (hex k hk).choose
          have hγ_mem : γ ∈ gammaDiff data I K := fun k hk => dif_pos hk
          refine ⟨γ, hγ_mem, ?_⟩
          exact Quotient.sound (s := thickenedSetoid J β (FinFam data K)) ⟨{
            hom := e.hom
            u_eq := e.u_eq
            φ_eq := fun k x => by
              change γ k • a.1.φ k x = b.1.φ k (e.hom.hom x)
              by_cases hk : k.1 ∈ I
              · simp only [γ, dif_pos hk, one_smul]
                exact e.φ_eq ⟨k.1, hk⟩ x
              · simp only [γ, dif_neg hk]
                exact (hex k hk).choose_spec x
            param_eq := fun k => by
              change (data k.1).obstruction.act (γ k) (a.1.param k) = b.1.param k
              by_cases hk : k.1 ∈ I
              · simp only [γ, dif_pos hk, ObstructionModule.act_one]
                exact e.param_eq ⟨k.1, hk⟩
              · rw [hza k hk, hzb k hk]
                exact smul_zero _ }⟩
    · rintro ⟨γ, hγ, rfl⟩
      have hres : gammaRestrict hIK γ = 1 := by
        funext i
        exact hγ (inclEmb hIK i) i.2
      rw [forget_smul (hst I K hIK) γ y hy, hres, one_smul]
  -- 4. Surjectivity onto `footprint data β I K`
  · rintro x ⟨a, rfl, hfoot⟩
    let incK : ∀ k : ↥K, (FinFam data K k).incident a.1.domain a.1.u := fun k =>
      if hk : k.1 ∈ I then a.1.incident ⟨k.1, hk⟩ else (hfoot k.1 k.2 hk).choose
    let φK : ∀ k : ↥K, a.1.domain.curve.C → (FinFam data K k).C := fun k =>
      if hk : k.1 ∈ I then a.1.φ ⟨k.1, hk⟩ else (hfoot k.1 k.2 hk).choose_spec.choose
    let idK : ∀ k : ↥K, (FinFam data K k).IsFibreIdentification a.1.domain a.1.u (incK k) (φK k) :=
      fun k => by
        dsimp only [incK, φK]
        split_ifs with hk
        · exact a.1.identifies ⟨k.1, hk⟩
        · exact (hfoot k.1 k.2 hk).choose_spec.choose_spec
    let paramK : ∀ k : ↥K, (FinFam data K k).E := fun k =>
      if hk : k.1 ∈ I then a.1.param ⟨k.1, hk⟩ else 0
    have hparam_zero : ∀ k : ↥K, k ∉ Set.range (inclEmb hIK) → paramK k = 0 := by
      intro k hk
      have hkI : k.1 ∉ I := fun hI => hk ⟨⟨k.1, hI⟩, Subtype.ext rfl⟩
      exact dif_neg hkI
    have hφK_incl : ∀ i : ↥I, φK (inclEmb hIK i) = a.1.φ i := fun i => dif_pos i.2
    have hparamK_incl : ∀ i : ↥I, paramK (inclEmb hIK i) = a.1.param i := fun i => dif_pos i.2
    let b : ThickenedMap J β (FinFam data K) :=
      { domain := a.1.domain
        u := a.1.u
        smooth := a.1.smooth
        incident := incK
        φ := φK
        identifies := idK
        param := paramK
        equation := by
          have hr := residual_restrict (inclEmb hIK)
            (normalizedDbar J a.1.domain.curve.surface a.1.domain.curve.ν a.1.u)
            (fun k => (FinFam data K k).pulled a.1.domain a.1.u (φK k))
            paramK hparam_zero
          rw [← hr]
          have hcongr : residual
              (normalizedDbar J a.1.domain.curve.surface a.1.domain.curve.ν a.1.u)
              (fun i : ↥I => (FinFam data K (inclEmb hIK i)).pulled a.1.domain a.1.u
                (φK (inclEmb hIK i)))
              (fun i : ↥I => paramK (inclEmb hIK i)) =
            residual
              (normalizedDbar J a.1.domain.curve.surface a.1.domain.curve.ν a.1.u)
              (fun i : ↥I => (FinFam data I i).pulled a.1.domain a.1.u (a.1.φ i))
              a.1.param :=
            residual_congr _ _ _ _ _ (fun i => by rw [hφK_incl i, hparamK_incl i]; rfl)
          exact hcongr.trans a.1.equation
        represents := a.1.represents }
    have hb_stable : b.IsStable := by
      refine Set.Finite.subset a.2 ?_
      rintro τ ⟨h1, h2, h3, h4⟩
      refine ⟨h1, h2, h3, fun i z => ?_⟩
      have h := h4 (inclEmb hIK i) z
      simpa [b, hφK_incl i] using h
    let bS : StableThickened J β (FinFam data K) := ⟨b, hb_stable⟩
    have hy : bS.classOf ∈ zeroLocus data β I K := fun k hk => dif_neg hk
    refine ⟨bS.classOf, hy, ?_⟩
    rw [forget_mk (hst I K hIK) bS hy hy]
    exact Quotient.sound (s := thickenedSetoid J β (FinFam data I)) ⟨{
      hom := MarkedCurve.Iso.refl _
      u_eq := fun _ => rfl
      φ_eq := fun i x => congrFun (hφK_incl i) x
      param_eq := fun i => hparamK_incl i }⟩

end ImplicitAtlas.Impl.Full.GW.ForgetBijection.Main
end

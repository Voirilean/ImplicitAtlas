import ImplicitAtlas.Impl.Full.GW.AtlasLaws.Compatible

/-!
Freeness of the added group factors over the regular locus (Pardon, §9.2).
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.GW.AtlasLaws

open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.DM
open scoped Manifold ContDiff

section Component

variable {g n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace V X]
  {W : ClosedSymplectic V X} {atlas : ThickeningAtlas} {J : TameJ W} {β : H₂ X}
  {ι : Type} [Fintype ι] {α : ι → ThickeningDatum g n atlas J}

/-- An element of `Γ_α` fixing every point of the image of `φ_α` is trivial. -/
theorem component_eq_one (b : ThickenedMap J β α) (γ : ThickenedMap.Gamma α) (i : ι)
    (hfix : ∀ z, γ i • b.φ i z = b.φ i z) : γ i = 1 := by
  obtain ⟨e, m, σ, κ, hx⟩ := b.identifies i
  have hfib : ∀ p, γ i • (((α i).family.realise m) p).val
      = (((α i).family.realise m) p).val := by
    intro p
    obtain ⟨z, rfl⟩ := κ.hom.surjective p
    have h1 := hfix z
    rw [hx z] at h1
    exact h1
  have hm : γ i • m = m := by
    haveI := b.domain.curve.connected
    obtain ⟨z⟩ := (inferInstance : Nonempty b.domain.curve.C)
    have h1 := (α i).family.equivariant (γ i) (((α i).family.realise m) (κ.hom z)).val
    rw [hfib (κ.hom z)] at h1
    have h2 : (α i).family.F.proj (((α i).family.realise m) (κ.hom z)).val = m :=
      (((α i).family.realise m) (κ.hom z)).2
    rw [h2] at h1
    exact h1.symm
  have hidx : ∀ j, auxIndex n (1 : Equiv.Perm (Fin (α i).r)) j = j := by
    intro j
    obtain ⟨z, rfl⟩ := (finSumFinEquiv (m := n) (n := (α i).r)).surjective j
    rw [auxIndex_apply]
    cases z <;> rfl
  let e₀ : MarkedCurve.Iso ((α i).family.obj m).val
      (reindex (n := n) ((α i).family.obj m).val 1) :=
    { lift := (MarkedCurve.Iso.refl ((α i).family.obj m).val).lift
      hom := Equiv.refl _
      hom_ν := fun _ => rfl
      hom_mark := fun j => (congrArg ((α i).family.obj m).val.mark (hidx j)).symm }
  have huniq := (α i).family.full m m 1 e₀
  exact huniq.unique ⟨hm, hfib⟩ ⟨one_smul _ _, fun _ => one_smul _ _⟩

end Component

section Free

variable {g n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace V X]
  {W : ClosedSymplectic V X} {atlas : ThickeningAtlas} {J : TameJ W} {β : H₂ X}
  {Idx : Type} [DecidableEq Idx] {data : Idx → ThickeningDatum g n atlas J}

omit [DecidableEq Idx] in
/-- The factors of `Γ_{K \ I}` act freely over the points whose image in `M_I` is regular. -/
theorem free_of_regular {I K : Finset Idx} (hIK : I ⊆ K)
    (hst : ForgetStable (data := data) β I K hIK)
    (x : ThickenedMapSpace J β (FinFam data K)) (hz : x ∈ zeroLocus data β I K)
    (hreg : forget hst x hz ∈ Vertical.locus J β (FinFam data I))
    (γ : ThickenedMap.Gamma (FinFam data K))
    (hγ : ∀ k : ↥K, k.1 ∈ I → γ k = 1) (hfix : γ • x = x) : γ = 1 := by
  obtain ⟨b, rfl⟩ := Quotient.exists_rep x
  have h1 : (StableThickened.act γ b).classOf = b.classOf := hfix
  obtain ⟨w⟩ := Quotient.exact h1
  let wh : MarkedCurve.Iso b.1.domain b.1.domain := w.hom
  have hid : ∀ z : b.1.domain.curve.C, wh.hom z = z := by
    rcases I.eq_empty_or_nonempty with hI | ⟨i, hi⟩
    · haveI : IsEmpty ↥I := ⟨fun j => Finset.eq_empty_iff_forall_not_mem.1 hI j.1 j.2⟩
      have hzk : ∀ k : ↥K, k.1 ∉ I → b.1.param k = 0 := hz
      have hreg' : StableThickened.classOf ⟨b.1.restrict hIK hzk, hst b.1 hzk b.2⟩
          ∈ Vertical.locus J β (FinFam data I) :=
        Eq.mp (congrArg (· ∈ Vertical.locus J β (FinFam data I)) (forget_mk hst b hzk hz)) hreg
      obtain ⟨a, ha, hr⟩ := hreg'
      obtain ⟨k, p, M, c, hc⟩ := hr
      have htriv := (c.criterion.1 hc).2
      obtain ⟨v⟩ := Quotient.exact ha
      let vh : MarkedCurve.Iso a.1.domain b.1.domain := v.hom
      let t : MarkedCurve.Iso a.1.domain a.1.domain := (vh.trans wh).trans vh.symm
      have ht : ∀ z, vh.hom (t.hom z) = wh.hom (vh.hom z) := fun z =>
        vh.hom.apply_symm_apply (wh.hom (vh.hom z))
      have hu : ∀ z, a.1.u (t.hom z) = a.1.u z := by
        intro z
        have h3 : ∀ y, a.1.u y = b.1.u (vh.hom y) := v.u_eq
        have h4 : ∀ q, b.1.u q = b.1.u (wh.hom q) := w.u_eq
        exact (h3 _).trans ((congrArg b.1.u (ht z)).trans ((h4 _).symm.trans (h3 z).symm))
      have hmem : t.hom ∈ thickAut a.1 :=
        ⟨⟨t.lift, t.hom_ν⟩, t.hom_mark, hu, fun j => isEmptyElim j⟩
      have ht1 := htriv _ hmem
      intro z
      obtain ⟨y, rfl⟩ := vh.hom.surjective z
      have h5 : t.hom y = y := by
        rw [ht1]
        rfl
      exact (ht y).symm.trans (congrArg vh.hom h5)
    · intro z
      have h2 := w.φ_eq ⟨i, hIK hi⟩ z
      change γ ⟨i, hIK hi⟩ • b.1.φ ⟨i, hIK hi⟩ z = b.1.φ ⟨i, hIK hi⟩ (wh.hom z) at h2
      rw [hγ ⟨i, hIK hi⟩ hi, one_smul] at h2
      exact (b.φ_injective _ h2).symm
  funext k
  refine component_eq_one b.1 γ k fun z => ?_
  have h2 := w.φ_eq k z
  change γ k • b.1.φ k z = b.1.φ k (wh.hom z) at h2
  rwa [hid z] at h2

end Free

end ImplicitAtlas.Impl.Full.GW.AtlasLaws

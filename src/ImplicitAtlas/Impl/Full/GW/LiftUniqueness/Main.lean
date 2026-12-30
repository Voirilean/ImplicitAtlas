import ImplicitAtlas.Impl.Full.GW.VerticalRegularity.Charts

/-!
# Uniqueness of thickened lifts near the origin

Two continuous lifts of the varied maps that agree with the given lift at `0` agree on a
neighbourhood of `0`: at each parameter the two lifts differ by an element of the finite
covering group, and only the identity can do so arbitrarily close to `0`.
-/

namespace ImplicitAtlas.Full.GW.LiftUniqueness

open Filter Topology
open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.DM

variable {g n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace V X] {W : ClosedSymplectic V X}
  {atlas : ThickeningAtlas} {J : TameJ W} {β : H₂ X}
  {ι : Type} [Fintype ι] {α : ι → ThickeningDatum g n atlas J}

/-- Two lifts of the same map differ by an element of the covering group: the auxiliary
points are the preimage of the divisor, so the two identifications of the domain differ by
a relabelling of them, and the family is full. -/
theorem exists_smul_eq (d : ThickeningDatum g n atlas J) (A : MarkedCurve g n)
    (u : A.curve.C → X) (φ ψ : A.curve.C → d.C)
    (hφ : movingIdentification d A u φ)
    (hψ : movingIdentification d A u ψ) :
    ∃ γ : d.family.Γ, ∀ z, γ • φ z = ψ z := by
  obtain ⟨_, _, m, f, hf, hcar⟩ := hφ
  obtain ⟨_, _, m', f', hf', hcar'⟩ := hψ
  -- the change of identification, respecting the original marks
  let h : MarkedCurve.Iso (dropAux (n := n) (r := d.r) (d.family.obj m).val)
      (dropAux (n := n) (r := d.r) (d.family.obj m').val) := f.symm.trans f'
  have hh : ∀ z, h.hom (f.hom z) = f'.hom z := fun z =>
    congrArg f'.hom (f.hom.symm_apply_apply z)
  -- the auxiliary marks are permuted
  have haux : ∀ j : Fin d.r, ∃ k : Fin d.r,
      h.hom ((d.family.obj m).val.mark (Fin.natAdd n j)) =
        (d.family.obj m').val.mark (Fin.natAdd n k) := by
    intro j
    have hfz : f.hom (f.hom.symm ((d.family.obj m).val.mark (Fin.natAdd n j))) =
        (d.family.obj m).val.mark (Fin.natAdd n j) := f.hom.apply_symm_apply _
    have hu := (hcar _).mpr ⟨j, hfz⟩
    obtain ⟨k, hk⟩ := (hcar' _).mp hu
    refine ⟨k, ?_⟩
    rw [← hfz, hh]
    exact hk
  choose τ hτ using haux
  have hτinj : Function.Injective τ := by
    intro j₁ j₂ e
    have h12 : h.hom ((d.family.obj m).val.mark (Fin.natAdd n j₁)) =
        h.hom ((d.family.obj m).val.mark (Fin.natAdd n j₂)) := by
      rw [hτ j₁, hτ j₂, e]
    have hv := congrArg Fin.val ((d.family.obj m).val.legal.1 (h.hom.injective h12))
    simp only [Fin.coe_natAdd] at hv
    exact Fin.ext (by omega)
  let σ : Equiv.Perm (Fin d.r) :=
    (Equiv.ofBijective τ (Finite.injective_iff_bijective.mp hτinj)).symm
  have hc : ∀ i : Fin n, auxIndex n σ (Fin.castAdd d.r i) = Fin.castAdd d.r i := by
    intro i
    rw [← finSumFinEquiv_apply_left, auxIndex_apply]
    rfl
  have hn : ∀ j : Fin d.r, auxIndex n σ (Fin.natAdd n j) = Fin.natAdd n (τ j) := by
    intro j
    rw [← finSumFinEquiv_apply_right, auxIndex_apply]
    rfl
  let e : AuxiliaryIso (n := n) (d.family.obj m) (d.family.obj m') σ :=
    { lift := h.lift
      hom := h.hom
      hom_ν := h.hom_ν
      hom_mark := by
        intro i
        change h.hom ((d.family.obj m).val.mark i) =
          (d.family.obj m').val.mark (auxIndex n σ i)
        induction i using Fin.addCases with
        | left i =>
          rw [hc i]
          exact h.hom_mark i
        | right j =>
          rw [hn j]
          exact hτ j }
  obtain ⟨γ, ⟨_, hγ⟩, _⟩ := d.family.full m m' σ e
  refine ⟨γ, fun z => ?_⟩
  have h1 := hγ (f.hom z)
  change γ • (d.family.realise m (f.hom z)).val =
    (d.family.realise m' (h.hom (f.hom z))).val at h1
  rw [hf z, h1, hh, ← hf' z]

/-- An element of the covering group fixing a lift pointwise is trivial. -/
theorem eq_one_of_smul_lift (d : ThickeningDatum g n atlas J) (A : MarkedCurve g n)
    (u : A.curve.C → X) (φ : A.curve.C → d.C) [Nonempty A.curve.C]
    (hφ : movingIdentification d A u φ)
    (γ : d.family.Γ) (hγ : ∀ z, γ • φ z = φ z) : γ = 1 := by
  obtain ⟨_, _, m, f, hf, _⟩ := hφ
  have hfix : ∀ x, γ • (d.family.realise m x).val = (d.family.realise m x).val := by
    intro x
    have hx : f.hom (f.hom.symm x) = x := f.hom.apply_symm_apply x
    have h1 := hγ (f.hom.symm x)
    rwa [hf, hx] at h1
  have hm : γ • m = m := by
    let z₀ : A.curve.C := Classical.arbitrary _
    have hp : d.family.F.proj (d.family.realise m (f.hom z₀)).val = m :=
      (d.family.realise m (f.hom z₀)).property
    have h1 := d.family.equivariant γ (d.family.realise m (f.hom z₀)).val
    rw [hfix, hp] at h1
    exact h1.symm
  let e : AuxiliaryIso (n := n) (d.family.obj m) (d.family.obj m) 1 :=
    { lift := (MarkedCurve.Iso.refl (d.family.obj m).val).lift
      hom := Equiv.refl _
      hom_ν := fun _ => rfl
      hom_mark := by
        intro i
        change (d.family.obj m).val.mark i = (d.family.obj m).val.mark (auxIndex n 1 i)
        have h1 : auxIndex n (1 : Equiv.Perm (Fin d.r)) i = i := by
          induction i using Fin.addCases with
          | left i => rw [← finSumFinEquiv_apply_left, auxIndex_apply]; rfl
          | right j => rw [← finSumFinEquiv_apply_right, auxIndex_apply]; rfl
        rw [h1] }
  have hu := d.family.full m m 1 e
  refine hu.unique ⟨hm, fun x => ?_⟩ ⟨one_smul _ _, fun x => ?_⟩
  · exact hfix x
  · exact one_smul _ _

/-- Two continuous lifts through the given lift agree near the origin. -/
theorem extendsOn_eventuallyEq {a : ThickenedMap J β α} {k : ℕ} {p : ℝ}
    {M : Vertical.Model a k p} (c : Vertical.Coordinates M) {U₁ U₂ : Set M.U}
    (h₁ : U₁ ∈ 𝓝 (0 : M.U)) (h₂ : U₂ ∈ 𝓝 (0 : M.U)) {φ ψ : M.U → Vertical.Lifts a}
    (hφ : Vertical.ExtendsOn c U₁ φ) (hψ : Vertical.ExtendsOn c U₂ ψ) :
    φ =ᶠ[𝓝 (0 : M.U)] ψ := by
  have each : ∀ i, ∀ᶠ t in 𝓝 (0 : M.U), φ t i = ψ t i := by
    intro i
    by_cases hC : Nonempty a.domain.curve.C
    swap
    · exact Eventually.of_forall fun t => funext fun z => absurd ⟨z⟩ hC
    haveI : T2Space (α i).C := (α i).family.geom.total_hausdorff
    have key : ∀ γ : (α i).family.Γ, γ ≠ 1 →
        ∀ᶠ t in 𝓝 (0 : M.U), ¬ ∀ z, γ • φ t i z = ψ t i z := by
      intro γ hγ
      by_contra hfreq
      rw [Filter.not_eventually] at hfreq
      have hfreq' : ∃ᶠ t in 𝓝 (0 : M.U), ∀ z, γ • φ t i z = ψ t i z :=
        hfreq.mono fun _ h => not_not.mp h
      have h0 : ∀ z, γ • a.φ i z = a.φ i z := by
        intro z
        have hpair : Continuous (fun t : M.U => ((z, t) : a.domain.curve.C × M.U)) :=
          continuous_const.prod_mk continuous_id
        have hcφ : ContinuousAt (fun t => φ t i z) (0 : M.U) := by
          have h1 : ContinuousAt (fun w : a.domain.curve.C × M.U => φ w.2 i w.1) (z, 0) :=
            (hφ.2 i).1.continuousAt (prod_mem_nhds univ_mem h₁)
          exact h1.comp (f := fun t : M.U => (z, t)) hpair.continuousAt
        have hcψ : ContinuousAt (fun t => ψ t i z) (0 : M.U) := by
          have h1 : ContinuousAt (fun w : a.domain.curve.C × M.U => ψ w.2 i w.1) (z, 0) :=
            (hψ.2 i).1.continuousAt (prod_mem_nhds univ_mem h₂)
          exact h1.comp (f := fun t : M.U => (z, t)) hpair.continuousAt
        have hcγ : ContinuousAt (fun t => γ • φ t i z) (0 : M.U) :=
          ((α i).family.actC γ).continuous.continuousAt.comp hcφ
        have hlim := tendsto_nhds_unique_of_frequently_eq hcγ.tendsto hcψ.tendsto
          (hfreq'.mono fun _ h => h z)
        rwa [hφ.1, hψ.1] at hlim
      have hm := (hφ.2 i).2 0 (mem_of_mem_nhds h₁)
      rw [hφ.1] at hm
      haveI := hC
      exact hγ (eq_one_of_smul_lift (α i) a.domain _ (a.φ i) hm γ h0)
    have hall : ∀ᶠ t in 𝓝 (0 : M.U), ∀ γ : (α i).family.Γ, γ ≠ 1 →
        ¬ ∀ z, γ • φ t i z = ψ t i z := by
      rw [Filter.eventually_all]
      intro γ
      by_cases hγ : γ = 1
      · exact Eventually.of_forall fun _ h => absurd hγ h
      · exact (key γ hγ).mono fun _ h _ => h
    filter_upwards [hall, h₁, h₂] with t ht ht₁ ht₂
    obtain ⟨γ, hγ⟩ := exists_smul_eq (α i) a.domain (Vertical.vary c t) (φ t i) (ψ t i)
      ((hφ.2 i).2 t ht₁) ((hψ.2 i).2 t ht₂)
    have h1 : γ = 1 := by
      by_contra hne
      exact ht γ hne hγ
    funext z
    have h2 := hγ z
    rwa [h1, one_smul] at h2
  filter_upwards [Filter.eventually_all.mpr each] with t ht
  exact funext ht

/-- Existence of one extension on the chart radius already gives unique lifting. -/
theorem uniqueLift_of_extends {a : ThickenedMap J β α} {k : ℕ} {p : ℝ}
    {M : Vertical.Model a k p} (c : Vertical.Coordinates M)
    (h : ∃ φ, Vertical.Extends c φ) : Vertical.UniqueLift c := by
  obtain ⟨φ, hφ⟩ := h
  refine ⟨φ, hφ, fun U hU ψ hψ => ?_⟩
  exact extendsOn_eventuallyEq c (c.isOpen.mem_nhds c.zero_mem) hU hφ hψ

end ImplicitAtlas.Full.GW.LiftUniqueness

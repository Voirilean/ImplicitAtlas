import ImplicitAtlas.Specs.Full.GW.SliceComparisonStages
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Build.Metric
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Build.Relabel
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Build.Perturbation

/-!
# Pardon (B.1.9) slice, relabellings, and assembled perturbation construction

Proves `ImplicitAtlas.Full.GW.SliceComparisonStages.SliceBuild`: from any stable thickened map
and minimal stabilizer, constructs a B.1 slice `S : Vertical.Slice a.val` satisfying `S.Assembled`.
-/

noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
open ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Build.Basic

section Helper

variable {V X : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [TopologicalSpace X] [ChartedSpace V X] {W : ClosedSymplectic V X}
  {atlas : ThickeningAtlas} {J : TameJ W} {g n ℓ : ℕ}

/-- Transfer legality and build the marked-curve isomorphism from `Label.marked ⟨s, y⟩`
to `d.withIntersections h e` along an isomorphism `addMarks A ℓ y_stab legal ≃ P.obj s`. -/
private lemma label_marked_iso
    {A : MarkedCurve g n} {u : A.curve.C → X} {d : ThickeningDatum g n atlas J}
    (hinc : d.incident A u) (enum : ↥(u ⁻¹' d.D.carrier) ≃ Fin d.r)
    {y_stab : Fin ℓ → A.curve.C}
    {hstab_legal : legalMarks A.curve.ν (Sum.elim A.mark y_stab ∘ finSumFinEquiv.symm)}
    {P : CurvePatch g (n + ℓ)} {s : P.B}
    (iso : MarkedCurve.Iso (addMarks A ℓ y_stab hstab_legal) (P.obj s).val) :
    let y : Fin d.r → (P.obj s).val.curve.C := fun j => iso.hom (enum.symm j).val
    ∃ hval : Label.valid (n := n) (ℓ := ℓ) (⟨s, y⟩ : PatchLabels P d.r),
      ∃ e : MarkedCurve.Iso
        (Label.marked (n := n) (ℓ := ℓ) (⟨s, y⟩ : PatchLabels P d.r) hval)
        (d.withIntersections hinc enum),
        ∀ c, e.hom (iso.hom c) = c := by
  intro y
  have hmark : ∀ k : Fin (n + d.r),
      newLabels (n := n) (ℓ := ℓ) (P.obj s).val y k =
        iso.hom ((d.withIntersections hinc enum).mark k) := by
    intro k
    obtain ⟨sk, rfl⟩ := (finSumFinEquiv (m := n) (n := d.r)).surjective k
    cases sk with
    | inl i =>
      have h1 : newLabels (n := n) (ℓ := ℓ) (P.obj s).val y (finSumFinEquiv (Sum.inl i)) =
          (P.obj s).val.mark (Fin.castAdd ℓ i) := by
        simp [newLabels, dropAux]
      have h2 : (addMarks A ℓ y_stab hstab_legal).mark (Fin.castAdd ℓ i) = A.mark i := by
        have hcast : Fin.castAdd ℓ i = finSumFinEquiv (Sum.inl i : Fin n ⊕ Fin ℓ) := rfl
        rw [hcast]
        simp [addMarks]
      have h3 : (d.withIntersections hinc enum).mark (finSumFinEquiv (Sum.inl i)) = A.mark i := by
        have hcast : finSumFinEquiv (Sum.inl i : Fin n ⊕ Fin d.r) = Fin.castAdd d.r i := rfl
        rw [hcast]
        simp [ThickeningDatum.withIntersections]
      rw [h1, h3, ← h2, iso.hom_mark]
    | inr j =>
      have h1 : newLabels (n := n) (ℓ := ℓ) (P.obj s).val y (finSumFinEquiv (Sum.inr j)) = y j := by
        simp [newLabels]
      have h2 : (d.withIntersections hinc enum).mark (finSumFinEquiv (Sum.inr j)) =
          (enum.symm j).val := by
        have hnat : finSumFinEquiv (Sum.inr j : Fin n ⊕ Fin d.r) = Fin.natAdd n j := rfl
        rw [hnat]
        simp [ThickeningDatum.withIntersections, ThickeningDatum.extra]
      rw [h1, h2]
  have hval : Label.valid (n := n) (ℓ := ℓ) (⟨s, y⟩ : PatchLabels P d.r) := by
    have hleg := (d.withIntersections hinc enum).legal
    refine ⟨fun i j hij => ?_, fun i hi => ?_⟩
    · rw [hmark i, hmark j] at hij
      exact hleg.1 (iso.hom.injective hij)
    · rw [hmark i] at hi
      rcases hi with ⟨z₁, z₂, hne, hz₁, hz₂⟩
      have h1 : A.curve.ν (iso.lift.symm z₁) = (d.withIntersections hinc enum).mark i := by
        apply iso.hom.injective
        have hν := iso.hom_ν (iso.lift.symm z₁)
        rw [iso.lift.apply_symm_apply] at hν
        exact hν.trans hz₁
      have h2 : A.curve.ν (iso.lift.symm z₂) = (d.withIntersections hinc enum).mark i := by
        apply iso.hom.injective
        have hν := iso.hom_ν (iso.lift.symm z₂)
        rw [iso.lift.apply_symm_apply] at hν
        exact hν.trans hz₂
      exact hleg.2 i ⟨iso.lift.symm z₁, iso.lift.symm z₂,
        fun h => hne (iso.lift.symm.injective h), h1, h2⟩
  refine ⟨hval,
    { lift := iso.symm.lift
      hom := iso.symm.hom
      hom_ν := iso.symm.hom_ν
      hom_mark := fun k => by
        change iso.hom.symm (newLabels (n := n) (ℓ := ℓ) (P.obj s).val y k) =
          (d.withIntersections hinc enum).mark k
        rw [hmark k, iso.hom.symm_apply_apply] },
    fun c => iso.hom.symm_apply_apply c⟩

end Helper

/-- Main theorem for `XT3_GW_REG_SLICE_BUILD`: every stable thickened map with a minimal
stabilizer admits an assembled B.1 slice. -/
theorem proved : ImplicitAtlas.Full.GW.SliceComparisonStages.SliceBuild := by
  classical
  intro V X _ _ _ _ W atlas J β D g n hDM hatlas Idx _ data B a stab
  let α := FinFam data B
  let A_stab : StableMarked g (n + stab.ℓ) :=
    ⟨addMarks a.val.domain stab.ℓ stab.y stab.legal, stab.stable⟩
  let x₀ : StableClasses g (n + stab.ℓ) :=
    DMcoarsePoint (markedRelation g (n + stab.ℓ)) A_stab
  let P : CurvePatch g (n + stab.ℓ) := atlas.charts g (n + stab.ℓ) stab.range_ok x₀
  obtain ⟨s, hs⟩ := atlas.covers g (n + stab.ℓ) stab.range_ok x₀
  obtain ⟨iso⟩ := markedIso_iff_nonemptyIso.mp ((DMcoarsePoint_eq _ _ _).mp hs.symm)
  -- Unpack fibre identifications from `a.val.identifies`
  choose enum m₀ σ₀ ι_i hφ_i using fun i => a.val.identifies i
  let y_i : ∀ i : B, Fin (α i).r → (P.obj s).val.curve.C :=
    fun i j => iso.hom ((enum i).symm j).val
  -- Build smooth relabellings for each `i : B`
  have hrelabel : ∀ i : B,
      ∃ L : Relabelling P (α i),
        ((s, listPoints P s (y_i i)) ∈ L.domain ∧
          ∀ c, L.lift (listPoints P s (y_i i)) (P.realise s (iso.hom c)).val = a.val.φ i c) ∧
        ContMDiffOn
          ((ModelWithCorners.pi (fun _ : Fin (α i).r => 𝓘(ℝ, TotalModel g (n + stab.ℓ)))).prod
            𝓘(ℝ, TotalModel g (n + stab.ℓ)))
          𝓘(ℝ, TotalModel g (n + (α i).r)) ∞
          (fun q : (Fin (α i).r → P.T) × P.T => L.lift q.1 q.2)
          {q | (P.F.proj q.2, q.1) ∈ L.domain} := by
    intro i
    obtain ⟨hval, e_to, he_to⟩ := label_marked_iso (a.val.incident i) (enum i) iso
    obtain ⟨L, ⟨hdom, hcent⟩, hsm⟩ := build_relabelling hatlas stab.range_ok P
      (hatlas g (n + stab.ℓ) stab.range_ok x₀) (α i) s (y_i i) hval (m₀ i) (σ₀ i)
      (e_to.trans (ι_i i))
    refine ⟨L, ⟨hdom, fun c => ?_⟩, hsm⟩
    rw [hcent (iso.hom c)]
    show ((α i).family.realise (m₀ i) ((ι_i i).hom (e_to.hom (iso.hom c)))).val = a.val.φ i c
    rw [he_to c, ← hφ_i i c]
  choose lift hcentral hlift_open using hrelabel
  -- Concatenation equivalence `index : Labels α ≃ Fin (∑ i, (α i).r)`
  let index : Labels α ≃ Fin (∑ i, (α i).r) :=
    Fintype.equivFinOfCardEq (by simp [Labels, Fintype.card_sigma])
  -- Finite-dimensional normed obstruction space `E ≃ₗ[ℝ] Coeff α`
  letI : ∀ i : B, FiniteDimensional ℝ (α i).E := fun i => (α i).perturbation.form.finite
  let d : ℕ := Module.finrank ℝ (Coeff α)
  let E_obs : Type := EuclideanSpace ℝ (Fin d)
  let coeff : E_obs ≃ₗ[ℝ] Coeff α :=
    (EuclideanSpace.equiv (Fin d) ℝ).toLinearEquiv.trans
      (Module.finBasis ℝ (Coeff α)).equivFun.symm
  -- Central tuple of auxiliary points in `P.T`
  let t₀ : Fin (∑ i, (α i).r) → P.T := fun j =>
    let t := index.symm j
    (P.realise s (iso.hom ((enum t.1).symm t.2).val)).val
  have hsel₀ : ∀ i : B, selPts index i t₀ = listPoints P s (y_i i) := by
    intro i; funext j
    dsimp only [selPts, t₀, listPoints, y_i]
    rw [Equiv.symm_apply_apply]
  have hdom₀ : ∀ i : B, (s, selPts index i t₀) ∈ (lift i).domain := fun i =>
    (hsel₀ i).symm ▸ (hcentral i).1
  -- Build assembled perturbation and cutoff `χ`
  obtain ⟨lam, χ, hχ_one, hχ_dom, hpull⟩ :=
    build_assembled_perturbation P α index s t₀ lift hdom₀ hlift_open E_obs coeff
  -- Package the slice `S` and verify `S.Assembled`
  let S : Slice a.val :=
    { stab := stab
      P := P
      fromAtlas := ⟨x₀, rfl⟩
      s := s
      iso := iso
      enumerate := enum
      index := index
      lift := lift
      central := hcentral
      E := E_obs
      coeff := coeff
      lam := lam
      metric := Classical.choice
        (graphMetric_patch W D hDM stab.range_ok P (hatlas g (n + stab.ℓ) stab.range_ok x₀)) }
  refine ⟨S, χ, hχ_one, hχ_dom, fun e b t ht z x v => ?_⟩
  exact hpull e b t ht z x v

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Build.Basic

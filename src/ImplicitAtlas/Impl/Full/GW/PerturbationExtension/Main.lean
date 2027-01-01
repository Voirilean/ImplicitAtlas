import ImplicitAtlas.Impl.Full.GW.PerturbationExtension.Equivariant

/-!
# Pardon Lemma 9.2.9 · Equivariant perturbation extension (`XT3_GW_ATLAS_PERT_EXTEND`)

Assembles `isClosed_markedLocus`, `exists_single_extension`, and `exists_equivariant_extension`
to construct the `Γ`-equivariant perturbation `lamF` on `freeObstruction F.Γ m` whose pullback
along `φ` on `freeObstructionIncl F.Γ m` equals `lam`.
-/

noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter Topology

namespace ImplicitAtlas.Impl.Full.GW.PerturbationExtension.Main

open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.DM

/-- Pardon Lemma 9.2.9 · Equivariant extension of a perturbation along a fibre identification. -/
theorem proved :
    ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {X : Type} [TopologicalSpace X]
      [ChartedSpace V X] (W : ClosedSymplectic V X) (atlas : ThickeningAtlas) (J : TameJ W)
      (β : H₂ X) (g n : ℕ) (a : StableMap J β g n)
      (D : IncidenceDivisor V X) (r : ℕ) (hr : markedRange g n r) (F : ThickeningFamily g n r)
      (hp : F.openPresentation (atlas.charts g (n + r) (markedRange_iff.mp hr)))
      (φ : a.domain.curve.C → F.C),
      MeetsExactly D a.domain a.u r →
      (∃ (e : ↥(a.u ⁻¹' D.carrier) ≃ Fin r)
          (hl : legalMarks a.domain.curve.ν (Fin.append a.domain.mark fun i => (e.symm i).val))
          (m₁ : F.M)
          (ι : MarkedCurve.Iso
            (MarkedCurve.mk (g := g) (n := n + r) a.domain.curve
              (Fin.append a.domain.mark fun i => (e.symm i).val) hl a.domain.genus_eq)
            (F.obj m₁).val),
          ∀ x, φ x = (F.realise m₁ (ι.hom x)).val) →
      ∀ (m : ℕ) (lam : (Fin m → ℝ) →ₗ[ℝ] NormalizedSections J a.domain a.u),
        IsPerturbation (unthickened (atlas := atlas) a) lam →
        (∃ O : Set a.domain.curve.N, IsOpen O ∧
          a.domain.curve.ν ⁻¹' (a.u ⁻¹' D.carrier) ⊆ O ∧ ∀ e, ∀ z ∈ O, lam e z = 0) →
        ∃ lamF : EquivariantPerturbation F J (freeObstruction F.Γ m),
          ∀ e, (datumOfExtension D hr F hp lamF).pulled a.domain a.u φ
            (freeObstructionIncl F.Γ m e) = lam e := by
  classical
  intro V _ _ X _ _ W atlas J β g n a D r hr F hp φ _hmeets hφ_ex m lam hpert hOD
  obtain ⟨e, hl, m₁, ι, hφ⟩ := hφ_ex
  let fd : FibreData a D F φ := ⟨e, hl, m₁, ι, hφ⟩
  obtain ⟨hsmooth, ⟨O₁, hO₁_open, hO₁_sp, hO₁_zero⟩⟩ := hpert
  obtain ⟨O₂, hO₂_open, hO₂_D, hO₂_zero⟩ := hOD
  let O : Set a.domain.curve.N := O₁ ∪ O₂
  have hO_open : IsOpen O := hO₁_open.union hO₂_open
  have hO_sp : a.domain.curve.ν ⁻¹' specialPoints a.domain ⊆ O :=
    hO₁_sp.trans subset_union_left
  have hO_D : a.domain.curve.ν ⁻¹' (a.u ⁻¹' D.carrier) ⊆ O :=
    hO₂_D.trans subset_union_right
  have hO_zero : ∀ v, ∀ z ∈ O, lam v z = 0 := by
    intro v z hz
    rcases hz with h1 | h2
    · exact hO₁_zero v z h1
    · exact hO₂_zero v z h2
  have hmarked_closed : IsClosed F.markedLocus := isClosed_markedLocus atlas hr F hp
  have hexts : ∀ k : Fin m, Nonempty (SingleExtension fd (lam (Pi.single k 1))) := fun k =>
    exists_single_extension (atlas := atlas) fd hmarked_closed (hsmooth (Pi.single k 1))
      hO_open hO_sp hO_D (hO_zero (Pi.single k 1))
  let exts : ∀ k : Fin m, SingleExtension fd (lam (Pi.single k 1)) := fun k => (hexts k).some
  obtain ⟨lamF, hpull⟩ := exists_equivariant_extension fd lam exts
  refine ⟨lamF, fun v => ?_⟩
  funext z w
  show (datumOfExtension D hr F hp lamF).pulledForm a.domain a.u φ
    (freeObstructionIncl F.Γ m v) z w = lam v z w
  dsimp only [ThickeningDatum.pulledForm, ThickeningDatum.lam, datumOfExtension]
  have hfun : (fun z : a.domain.curve.surface.carrier => φ (a.domain.curve.ν z)) = fd.liftMap :=
    funext fun q => (fd.liftMap_apply q).symm
  by_cases hreg : fd.liftMap z ∈ F.regular
  · have hc : φ (a.domain.curve.ν z) ∈ F.regular := by rw [← fd.liftMap_apply]; exact hreg
    have hv : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, TotalModel g (n + r))
        (fun z : a.domain.curve.surface.carrier => φ (a.domain.curve.ν z)) z w ∈
        F.vertical (φ (a.domain.curve.ν z)) := by
      rw [hfun, ← fd.liftMap_apply]
      exact fd.liftMap_deriv_vertical z w
    rw [dif_pos ⟨hc, hv⟩]
    have hEq : lamF.form.value (freeObstructionIncl F.Γ m v)
        (F.atRegular (φ (a.domain.curve.ν z)) hc) (a.u (a.domain.curve.ν z)) ⟨_, hv⟩ =
      lamF.form.value (freeObstructionIncl F.Γ m v)
        (F.atRegular (fd.liftMap z) hreg) (a.u (a.domain.curve.ν z))
        ⟨mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, TotalModel g (n + r)) fd.liftMap z w,
          fd.liftMap_deriv_vertical z w⟩ := by
      have haux : ∀ (f₁ f₂ : a.domain.curve.N → F.C) (hf : f₁ = f₂)
          (hc₁ : f₁ z ∈ F.regular) (hc₂ : f₂ z ∈ F.regular)
          (hv₁ : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, TotalModel g (n + r)) f₁ z w ∈ F.vertical (f₁ z))
          (hv₂ : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, TotalModel g (n + r)) f₂ z w ∈ F.vertical (f₂ z)),
          lamF.form.value (freeObstructionIncl F.Γ m v) (F.atRegular (f₁ z) hc₁)
            (a.u (a.domain.curve.ν z)) ⟨_, hv₁⟩ =
          lamF.form.value (freeObstructionIncl F.Γ m v) (F.atRegular (f₂ z) hc₂)
            (a.u (a.domain.curve.ν z)) ⟨_, hv₂⟩ := by
        rintro _ _ rfl _ _ _ _; rfl
      exact haux _ _ hfun hc hreg hv (fd.liftMap_deriv_vertical z w)
    rw [hEq]
    exact hpull v z hreg w
  · have hnc : φ (a.domain.curve.ν z) ∉ F.regular := by rw [← fd.liftMap_apply]; exact hreg
    rw [dif_neg fun h => hnc h.1]
    have hnode : a.domain.curve.ν z ∈ a.domain.curve.nodes := by
      by_contra hnot
      exact hreg ((fd.liftMap_mem_regular_iff z).mpr hnot)
    have hzO : z ∈ O₁ := hO₁_sp (Or.inl hnode)
    exact (congrFun (hO₁_zero v z hzO) w).symm

end ImplicitAtlas.Impl.Full.GW.PerturbationExtension.Main

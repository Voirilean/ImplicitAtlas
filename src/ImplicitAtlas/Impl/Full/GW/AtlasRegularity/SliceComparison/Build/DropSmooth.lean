import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.OrdinaryDrop

/-!
# Smooth mark-dropping helper for Pardon (B.1.9)

Real-smooth versions of `classify_as` and `drop_locally` for holomorphic curve families.
-/

noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter TopologicalSpace
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
open ImplicitAtlas.Full.DM.Impl.Deformation
open ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies
open ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Move
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily.Assembly
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.IsomProper.Assembly
open Pad

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Build

theorem contMDiffOn_real_of_complex {E F : Type}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
    {M N : Type} [TopologicalSpace M] [ChartedSpace E M] [TopologicalSpace N] [ChartedSpace F N]
    {f : M → N} {s : Set M}
    (hf : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, F) ω f s) :
    ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ f s := by
  intro x hx
  have h := hf x hx
  rw [contMDiffWithinAt_iff] at h ⊢
  exact ⟨h.1, (h.2.restrict_scalars ℝ).of_le le_top⟩

theorem contMDiff_real_of_complex' {E F : Type}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
    {M N : Type} [TopologicalSpace M] [ChartedSpace E M] [TopologicalSpace N] [ChartedSpace F N]
    {f : M → N} (hf : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, F) ω f) :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ f := by
  rw [← contMDiffOn_univ] at hf ⊢
  exact contMDiffOn_real_of_complex hf

def unreindexIso {g n r : ℕ} {A B : MarkedCurve g (n + r)} {σ : Equiv.Perm (Fin r)}
    (e : MarkedCurve.Iso A (reindex (n := n) B σ)) :
    MarkedCurve.Iso B (reindex (n := n) A σ⁻¹) where
  lift := e.lift.symm
  hom := e.hom.symm
  hom_ν z := by
    apply e.hom.injective
    calc e.hom (e.hom.symm (B.curve.ν z))
        = B.curve.ν z := e.hom.apply_symm_apply _
      _ = B.curve.ν (e.lift (e.lift.symm z)) := congrArg B.curve.ν (e.lift.apply_symm_apply z).symm
      _ = e.hom (A.curve.ν (e.lift.symm z)) := (e.hom_ν (e.lift.symm z)).symm
  hom_mark k := by
    apply e.hom.injective
    have h := e.hom_mark (auxIndex n σ⁻¹ k)
    change e.hom (A.mark (auxIndex n σ⁻¹ k)) = B.mark (auxIndex n σ (auxIndex n σ⁻¹ k)) at h
    have haux : auxIndex n σ (auxIndex n σ⁻¹ k) = k := by
      obtain ⟨a, rfl⟩ := (finSumFinEquiv (m := n) (n := r)).surjective k
      rw [auxIndex_apply, auxIndex_apply]
      cases a with
      | inl => rfl
      | inr t => exact congrArg (Fin.natAdd n) (σ.symm_apply_apply t)
    rw [haux] at h
    exact (e.hom.apply_symm_apply _).trans h.symm

theorem classify_as_smooth {g m k : ℕ} (h : m = k) (hg : stableRange g k)
    (P : CurveFamilyData g k) (b : P.B) (hk : KSInjective P b)
    (Q : CurveFamilyData g m) (c : Q.B)
    (e : MarkedCurve.Iso (castCurve (Q.obj c).val h) (P.obj b).val) :
    ∃ (S : Set Q.B) (f : Q.B → P.B) (u : Q.T → P.T), IsOpen S ∧ c ∈ S ∧
      ContMDiffOn 𝓘(ℝ, BaseModel g m) 𝓘(ℝ, BaseModel g k) ∞ f S ∧
      ContMDiffOn 𝓘(ℝ, TotalModel g m) 𝓘(ℝ, TotalModel g k) ∞ u (Q.F.proj ⁻¹' S) ∧
      ∀ y ∈ S, ∃ i : MarkedCurve.Iso (castCurve (Q.obj y).val h) (P.obj (f y)).val,
        ∀ x, u (Q.realise y x).val = (P.realise (f y) (i.hom x)).val := by
  subst m
  obtain ⟨L⟩ := KSChart.classify g k hg P b hk Q c e.symm
  exact ⟨L.U, L.f, L.u, L.isOpen, L.mem,
    contMDiffOn_real_of_complex L.holBase,
    contMDiffOn_real_of_complex L.holTotal, L.fibre⟩

theorem drop_locally_smooth {g n k m : ℕ} (h : m = n + k) (hg : stableRange g n)
    (Q : CurveFamilyData g m) (c : Q.B)
    (hs : IsStable (markedRelation g n) (dropAux (n := n) (r := k) (castCurve (Q.obj c).val h))) :
    ∃ (P : CurvePatch g n), VersalPatch P ∧ ∃ (S : Set Q.B) (f : Q.B → P.B) (u : Q.T → P.T),
      IsOpen S ∧ c ∈ S ∧
      ContMDiffOn 𝓘(ℝ, BaseModel g m) 𝓘(ℝ, BaseModel g n) ∞ f S ∧
      ContMDiffOn 𝓘(ℝ, TotalModel g m) 𝓘(ℝ, TotalModel g n) ∞ u (Q.F.proj ⁻¹' S) ∧
      ∀ y ∈ S, ∃ i : MarkedCurve.Iso (dropAux (n := n) (r := k) (castCurve (Q.obj y).val h))
          (P.obj (f y)).val,
        ∀ x, u (Q.realise y x).val = (P.realise (f y) (i.hom x)).val := by
  let A := castCurve (Q.obj c).val h
  obtain ⟨P, hP, a, hk, ⟨i⟩⟩ := KSChart.exists_chart g n hg ⟨dropAux A, hs⟩
  obtain ⟨V, U, φ, ha, h0, hφ, hcompat⟩ := plain_window (P.toData hP.1) a
    (last (P.toData hP.1) A i.symm)
    (extra_valid (P.toData hP.1) A i.symm)
    (extra_inj (P.toData hP.1) A i.symm)
    (extra_disjoint (P.toData hP.1) A i.symm)
  let G := expanded (P.toData hP.1) hg V U hcompat
  let b := center (P.toData hP.1) hg V U a ha h0
  let e := extend_iso (P.toData hP.1) hg V U hcompat A i.symm ha h0 hφ
  have hG : KSInjective G b := moving_KS (P.toData hP.1) hg V U finSumFinEquiv hcompat b hk
  obtain ⟨S, f, u, ho, hc, hf, hu, he⟩ :=
    classify_as_smooth h (by unfold stableRange at *; omega) G b hG Q c e
  have hd := contMDiff_real_of_complex' (loc_hol (P.toData hP.1) hg V U)
  have hq := contMDiff_real_of_complex' (forget_hol (P.toData hP.1) hg V U)
  refine ⟨P, hP, S, loc (P.toData hP.1) hg V U ∘ f, forget (P.toData hP.1) hg V U ∘ u,
    ho, hc, hd.comp_contMDiffOn hf, hq.comp_contMDiffOn hu, ?_⟩
  intro y hy
  obtain ⟨p, hp⟩ := he y hy
  exact ⟨(restrictIso (n := n) (k := k) p).trans (restore (P.toData hP.1) hg V U hcompat (f y)),
    fun x => (congrArg (forget (P.toData hP.1) hg V U) (hp x)).trans
      (forget_realise (P.toData hP.1) hg V U hcompat (f y) (p.hom x))⟩

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Build

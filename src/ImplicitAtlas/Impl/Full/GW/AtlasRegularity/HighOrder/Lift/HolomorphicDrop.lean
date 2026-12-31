import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.OrdinaryDrop

/-!
# Holomorphic local drop of auxiliary markings

Refines `Move.enlarge`, `Move.classify_as`, and `Move.drop_locally` so that the base and total
space maps retain their `ω`-holomorphicity (and hence `C^∞` real smoothness) rather than being
weakened to `ContinuousOn`.
-/

noncomputable section

open scoped Manifold ContDiff ENNReal Topology
open scoped ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Pad

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.HighOrder.Lift

open Set
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
open ImplicitAtlas.Full.DM.Impl.Deformation
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily.Assembly
open ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies
open ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Move

/-- Restricting scalars from `ℂ` to `ℝ` turns an `ω`-holomorphic map between complex manifolds
into a `C^∞` real smooth map. -/
theorem contMDiffOn_real_of_complex
    {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] [NormedSpace ℝ E₁]
    [IsScalarTower ℝ ℂ E₁] [NormedAddCommGroup E₂] [NormedSpace ℂ E₂] [NormedSpace ℝ E₂]
    [IsScalarTower ℝ ℂ E₂]
    {M₁ M₂ : Type*} [TopologicalSpace M₁] [ChartedSpace E₁ M₁]
    [TopologicalSpace M₂] [ChartedSpace E₂ M₂]
    {f : M₁ → M₂} {s : Set M₁}
    (hf : ContMDiffOn 𝓘(ℂ, E₁) 𝓘(ℂ, E₂) ω f s) :
    ContMDiffOn 𝓘(ℝ, E₁) 𝓘(ℝ, E₂) ∞ f s := by
  intro x hx
  have h : ContMDiffWithinAt 𝓘(ℂ, E₁) 𝓘(ℂ, E₂) ∞ f s x := (hf x hx).of_le le_top
  rw [contMDiffWithinAt_iff] at h ⊢
  exact ⟨h.1, h.2.restrict_scalars ℝ⟩

theorem enlarge_hol {g n r : ℕ} (F : CurveFamilyData g n) (hg : stableRange g n)
    (a : F.B) (A : MarkedCurve g (n + r))
    (e : MarkedCurve.Iso (dropAux (n := n) (r := r) A) (F.obj a).val)
    (hk : KSInjective F a) :
    ∃ (G : CurveFamilyData g (n + r)) (b : G.B)
      (_ : MarkedCurve.Iso A (G.obj b).val) (d : G.B → F.B) (q : G.T → F.T),
      KSInjective G b ∧
      ContMDiff 𝓘(ℂ, BaseModel g (n + r)) 𝓘(ℂ, BaseModel g n) ω d ∧
      ContMDiff 𝓘(ℂ, TotalModel g (n + r)) 𝓘(ℂ, TotalModel g n) ω q ∧
      ∀ t, ∃ i : MarkedCurve.Iso (dropAux (n := n) (r := r) (G.obj t).val) (F.obj (d t)).val,
        ∀ x, q (G.realise t x).val = (F.realise (d t) (i.hom x)).val := by
  obtain ⟨V, U, φ, ha, h0, hφ, h⟩ := plain_window F a (last F A e)
    (extra_valid F A e) (extra_inj F A e) (extra_disjoint F A e)
  let t := center F hg V U a ha h0
  exact ⟨expanded F hg V U h, t, extend_iso F hg V U h A e ha h0 hφ,
    loc F hg V U, forget F hg V U, moving_KS F hg V U finSumFinEquiv h t hk,
    loc_hol F hg V U, forget_hol F hg V U,
    fun b => ⟨restore F hg V U h b, forget_realise F hg V U h b⟩⟩

theorem classify_as_hol {g m n : ℕ} (h : m = n) (hg : stableRange g n)
    (P : CurveFamilyData g n) (b : P.B) (hk : KSInjective P b)
    (Q : CurveFamilyData g m) (c : Q.B)
    (e : MarkedCurve.Iso (castCurve (Q.obj c).val h) (P.obj b).val) :
    ∃ (S : Set Q.B) (f : Q.B → P.B) (u : Q.T → P.T), IsOpen S ∧ c ∈ S ∧
      ContMDiffOn 𝓘(ℂ, BaseModel g m) 𝓘(ℂ, BaseModel g n) ω f S ∧
      ContMDiffOn 𝓘(ℂ, TotalModel g m) 𝓘(ℂ, TotalModel g n) ω u (Q.F.proj ⁻¹' S) ∧
      ∀ y ∈ S, ∃ i : MarkedCurve.Iso (castCurve (Q.obj y).val h) (P.obj (f y)).val,
        ∀ x, u (Q.realise y x).val = (P.realise (f y) (i.hom x)).val := by
  subst m
  obtain ⟨L⟩ := KSChart.classify g n hg P b hk Q c e.symm
  exact ⟨L.U, L.f, L.u, L.isOpen, L.mem, L.holBase, L.holTotal, L.fibre⟩

theorem drop_locally_hol {g n k m : ℕ} (h : m = n + k) (hg : stableRange g n)
    (Q : CurveFamilyData g m) (c : Q.B)
    (hs : IsStable (markedRelation g n)
      (dropAux (n := n) (r := k) (castCurve (Q.obj c).val h))) :
    ∃ (P : CurvePatch g n), VersalPatch P ∧
      ∃ (S : Set Q.B) (f : Q.B → P.B) (u : Q.T → P.T),
        IsOpen S ∧ c ∈ S ∧
        ContMDiffOn 𝓘(ℂ, BaseModel g m) 𝓘(ℂ, BaseModel g n) ω f S ∧
        ContMDiffOn 𝓘(ℂ, TotalModel g m) 𝓘(ℂ, TotalModel g n) ω u (Q.F.proj ⁻¹' S) ∧
        ∀ y ∈ S, ∃ i : MarkedCurve.Iso
            (dropAux (n := n) (r := k) (castCurve (Q.obj y).val h)) (P.obj (f y)).val,
          ∀ x, u (Q.realise y x).val = (P.realise (f y) (i.hom x)).val := by
  let A := castCurve (Q.obj c).val h
  obtain ⟨P, hP, a, hk, ⟨i⟩⟩ := KSChart.exists_chart g n hg ⟨dropAux A, hs⟩
  obtain ⟨G, b, e, d, q, hG, hd, hq, hr⟩ := enlarge_hol (P.toData hP.1) hg a A i.symm hk
  obtain ⟨S, f, u, ho, hc, hf, hu, he⟩ :=
    classify_as_hol h (by unfold stableRange at *; omega) G b hG Q c e
  refine ⟨P, hP, S, d ∘ f, q ∘ u, ho, hc,
    (hd.contMDiffOn (s := univ)).comp hf (fun _ _ => mem_univ _),
    (hq.contMDiffOn (s := univ)).comp hu (fun _ _ => mem_univ _), ?_⟩
  intro y hy
  obtain ⟨p, hp⟩ := he y hy
  obtain ⟨r, hrr⟩ := hr (f y)
  exact ⟨(restrictIso (n := n) (k := k) p).trans r,
    fun x => (congrArg q (hp x)).trans (hrr (p.hom x))⟩

/-- Real `C^∞` smoothness of `Pad.join` on the product manifold `M × U`. -/
theorem join_smooth {E H W M : Type}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup H] [NormedSpace ℂ H]
    [NormedAddCommGroup W] [NormedSpace ℂ W]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ω M]
    (Λ : (E × W) ≃L[ℂ] H) (U : TopologicalSpace.Opens W) :
    ContMDiff (𝓘(ℝ, E).prod 𝓘(ℝ, W)) 𝓘(ℝ, H) ∞
      (fun p : M × U => Pad.join Λ U p.1 p.2) := by
  have h : ContMDiff 𝓘(ℝ, E × W) 𝓘(ℝ, H) ∞ (fun p : M × U => Pad.join Λ U p.1 p.2) :=
    contMDiff_real (toRe_hol Λ (M × U))
  rwa [modelWithCornersSelf_prod] at h

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.HighOrder.Lift

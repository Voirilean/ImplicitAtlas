import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Compat.Biholo.Basic

/-!
# A chart that locally classifies every family is versal

Deligne–Mumford 1969 §1, Proposition (1.5); Pardon (B.1.3), Def. 9.2.1 (iv) with footnotes 31–32.
A holomorphic chart `P` is *versal* (`VersalPatch`) if every holomorphic chart `Q` of a curve
isomorphic to one of its fibres is locally pulled back from `P`, with the lift prescribed by the
given isomorphism of that fibre (`CurvePatch.compatible`).  We show that a chart which admits a
local classification (`LocalClassification`) of every holomorphic family into itself, near every
fibre and for every isomorphism of that fibre, is versal.

Given a classification `(f, u)` of `Q` into `P` centred at `(b, c, e)`, the classifying map `f` is
injective near `c` (Deligne–Mumford Prop. (1.5), via the uniqueness of the group action) hence a
local biholomorphism by Osgood's theorem, and its lift `u` to the total spaces is a biholomorphism
over the same open set: this is `local_inverse` (card `PR_ANALYSIS_DM2-CHARTS-COMPAT-BIHOLO`).
Inverting the resulting partial homeomorphisms `(gb, w)` gives the transition maps from `P` to `Q`
required by `CurvePatch.compatible`; the central-fibre condition is the inverse of
`LocalClassification.central` and the fibre condition the inverse of `LocalClassification.fibre`.
-/

noncomputable section
open scoped Manifold ContDiff

namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Compat.Basic

open ImplicitAtlas.Full.DM (BaseModel TotalModel CurvePatch CurveFamilyData LocalClassification
  VersalPatch)
open ImplicitAtlas.Full.GW (MarkedCurve)
open ImplicitAtlas.Full.WT (HolomorphicPatch)
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Compat.Biholo.Basic
  (local_inverse)

/-- `CurvePatch.compatible P Q` at `(b, c, e)`, from a classification of `Q` into `P` centred at
`(b, c, e)`: invert the partial biholomorphisms supplied by `local_inverse`. -/
theorem compatible_pt_of_classification (g n : ℕ) (P : CurvePatch g n)
    (hP : HolomorphicPatch P) (Q : CurvePatch g n) (hQ : HolomorphicPatch Q)
    (b : P.B) (c : Q.B) (e : MarkedCurve.Iso (P.obj b).val (Q.obj c).val)
    (L : LocalClassification (P.toData hP) (Q.toData hQ) b c e) :
    ∃ (f : PartialHomeomorph P.B Q.B) (u : PartialHomeomorph P.T Q.T),
      b ∈ f.source ∧ f b = c ∧ u.source = P.F.proj ⁻¹' f.source ∧
      u.target = Q.F.proj ⁻¹' f.target ∧
      ContMDiffOn 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, BaseModel g n) ω f f.source ∧
      ContMDiffOn 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, BaseModel g n) ω f.symm f.target ∧
      ContMDiffOn 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, TotalModel g n) ω u u.source ∧
      ContMDiffOn 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, TotalModel g n) ω u.symm u.target ∧
      (∀ x, u (P.realise b x).val = (Q.realise c (e.hom x)).val) ∧
      (∀ a ∈ f.source, ∃ i : MarkedCurve.Iso (P.obj a).val (Q.obj (f a)).val,
        ∀ x, u (P.realise a x).val = (Q.realise (f a) (i.hom x)).val) := by
  obtain ⟨gb, w, hcs, hsub, heqf, hwsrc, hwtgt, hequ, hgb, hgbs, hw, hws⟩ :=
    local_inverse g n (P.toData hP) Q hQ b c e L
  have hwtgt : w.target = P.F.proj ⁻¹' gb.target := hwtgt
  have hbc : gb c = b := (heqf hcs).trans L.base_eq
  refine ⟨gb.symm, w.symm, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [gb.symm_source, ← hbc]
    exact gb.map_source hcs
  · rw [← hbc]
    exact gb.left_inv hcs
  · rw [w.symm_source, hwtgt, gb.symm_source]
  · rw [w.symm_target, hwsrc, gb.symm_target]
  · rw [gb.symm_source]
    exact hgbs
  · rw [gb.symm_target, PartialHomeomorph.symm_symm]
    exact hgb
  · rw [w.symm_source]
    exact hws
  · rw [w.symm_target, PartialHomeomorph.symm_symm]
    exact hw
  · intro x
    have hp : Q.F.proj (Q.realise c (e.hom x)).val = c := (Q.realise c (e.hom x)).2
    have hz : (Q.realise c (e.hom x)).val ∈ w.source := by
      rw [hwsrc, Set.mem_preimage, hp]
      exact hcs
    have hwz : w ((Q.realise c (e.hom x)).val) = (P.realise b x).val := by
      rw [hequ hz]
      exact L.central x
    rw [← hwz]
    exact w.left_inv hz
  · intro a ha
    rw [gb.symm_source] at ha
    obtain ⟨a', ha', rfl⟩ : ∃ a' ∈ gb.source, gb a' = a :=
      ⟨gb.symm a, gb.map_target ha, gb.right_inv ha⟩
    rw [gb.left_inv ha', heqf ha']
    obtain ⟨i, hi⟩ := L.fibre a' (hsub ha')
    have hi' : ∀ y : (Q.obj a').val.curve.C,
        L.u (Q.realise a' y).val = (P.realise (L.f a') (i.hom y)).val := hi
    refine ⟨i.symm, fun x => ?_⟩
    have hp : Q.F.proj (Q.realise a' (i.symm.hom x)).val = a' := (Q.realise a' (i.symm.hom x)).2
    have hz : (Q.realise a' (i.symm.hom x)).val ∈ w.source := by
      rw [hwsrc, Set.mem_preimage, hp]
      exact ha'
    have hix : i.hom (i.symm.hom x) = x := i.hom.apply_symm_apply x
    have hwz : w ((Q.realise a' (i.symm.hom x)).val) = (P.realise (L.f a') x).val := by
      rw [hequ hz, hi' (i.symm.hom x), hix]
    rw [← hwz]
    exact w.left_inv hz

/-- Deligne–Mumford 1969 §1 Prop. (1.5); Pardon Def. 9.2.1 (iv): a chart into which every
holomorphic chart of a curve isomorphic to one of its fibres admits a local classification, near
every fibre and for every isomorphism of that fibre, is compatible with every such chart. -/
theorem compatible_of_classification (g n : ℕ) (P : CurvePatch g n)
    (hP : HolomorphicPatch P) (Q : CurvePatch g n) (hQ : HolomorphicPatch Q)
    (hcls : ∀ (b : P.B) (c : Q.B) (e : MarkedCurve.Iso (P.obj b).val (Q.obj c).val),
      Nonempty (LocalClassification (P.toData hP) (Q.toData hQ) b c e)) :
    P.compatible Q := by
  intro b c e
  obtain ⟨L⟩ := hcls b c e
  exact compatible_pt_of_classification g n P hP Q hQ b c e L

/-- Deligne–Mumford 1969 §1 Prop. (1.5); Pardon (B.1.3), Def. 9.2.1 (iv): a holomorphic chart
which admits a local classification of every holomorphic family of stable curves into itself,
near every fibre and for every isomorphism of that fibre, is versal. -/
theorem versalPatch_of_classification (g n : ℕ) (P : CurvePatch g n)
    (hP : HolomorphicPatch P)
    (huniv : ∀ (Q : CurveFamilyData g n) (b : P.B) (c : Q.B)
      (e : MarkedCurve.Iso (P.obj b).val (Q.obj c).val),
      Nonempty (LocalClassification (P.toData hP) Q b c e)) :
    VersalPatch P := by
  refine ⟨hP, fun Q hQ => ?_⟩
  exact compatible_of_classification g n P hP Q hQ fun b c e => huniv (Q.toData hQ) b c e

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Compat.Basic

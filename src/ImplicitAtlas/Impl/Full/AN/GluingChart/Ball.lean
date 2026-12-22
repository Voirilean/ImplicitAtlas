import Mathlib
import ImplicitAtlas.Specs.Full.AN.GluingChart

/-!
# AN07-A · Lemma B.12.1 / C.12 (topological part): the hypotheses of B.10–B.11 / C.10–C.11 give the chart

* `gluingChart_of_hypotheses`: from the hypotheses in the compact form (`g` continuous and injective on a
  compact neighborhood `K` of `q₀`, every neighborhood of `q₀` has a neighborhood whose `g`-image contains
  an open neighborhood of `g q₀`, regular image and projection compatibility on open neighborhoods) one gets
  the projected chart of `g` at `q₀`: `U := int K ∩ O ∩ O' ∩ g ⁻¹' W`, and `g` restricted to `↥U` is a
  homeomorphism `↥U ≃ₜ ↥W` (a continuous bijection from a subset of the compact `K` into a Hausdorff
  space is open onto its image, and `g '' U` is open in `X`).  Only a homeomorphism is obtained, exactly
  as in B.12.1.
* `gluingChart_of_hypotheses'`: the same from the hypotheses in the form of the paper on a locally compact
  Hausdorff parameter space (`Q = ℂ^d × ℝ^{dim M} × K`, resp. the parameter space of (C.2.1)): continuity
  on a neighborhood (B.10.4 / C.10.4), injectivity (B.10.3 / C.10.3), covering (B.11.5 / C.11.3),
  regular image and projection compatibility.
-/

noncomputable section
namespace ImplicitAtlas.Full.AN
open Set

/-- **Lemma B.12.1 / C.12** (topological part): the hypotheses `GluingChartHypotheses g q₀ reg a b`
yield the projected chart `projectedChart g q₀ (g q₀) reg a b`. -/
theorem gluingChart_of_hypotheses {Q M Z : Type} [TopologicalSpace Q] [TopologicalSpace M] [T2Space M]
    {g : Q → M} {q₀ : Q} {reg : Set M} {a : Q → Z} {b : M → Z}
    (h : GluingChartHypotheses g q₀ reg a b) : projectedChart g q₀ (g q₀) reg a b := by
  obtain ⟨⟨K, hK, hqK, hcont, hinj⟩, hcover, ⟨O, hOo, hqO, hOreg⟩, ⟨O', hO'o, hqO', hOproj⟩⟩ := h
  -- the open neighborhood `V₀ ⊆ O ∩ O'` of `q₀` on which the image is regular and the projection commutes
  have hV₀o : IsOpen (interior K ∩ O ∩ O') := IsOpen.inter (IsOpen.inter isOpen_interior hOo) hO'o
  have hqV₀ : q₀ ∈ interior K ∩ O ∩ O' := ⟨⟨hqK, hqO⟩, hqO'⟩
  have hV₀K : interior K ∩ O ∩ O' ⊆ K := fun q hq => interior_subset hq.1.1
  -- the open set `W ∋ g q₀` with `W ⊆ g '' V₀` (B.11.5 / C.11.3)
  obtain ⟨W, hWo, hWq, hWsub⟩ := hcover _ hV₀o hqV₀
  -- the chart domain `U := V₀ ∩ g ⁻¹' W`
  have hUo : IsOpen (interior K ∩ O ∩ O' ∩ g ⁻¹' W) :=
    (hcont.mono hV₀K).isOpen_inter_preimage hV₀o hWo
  have hqU : q₀ ∈ interior K ∩ O ∩ O' ∩ g ⁻¹' W := ⟨⟨⟨hqK, hqO⟩, hqO'⟩, hWq⟩
  have hUK : interior K ∩ O ∩ O' ∩ g ⁻¹' W ⊆ K := fun q hq => hV₀K hq.1
  have himg : g '' (interior K ∩ O ∩ O' ∩ g ⁻¹' W) = W := by
    apply subset_antisymm
    · rintro _ ⟨q, hq, rfl⟩; exact hq.2
    · intro w hw
      obtain ⟨q, hq, rfl⟩ := hWsub hw
      exact ⟨q, ⟨hq, hw⟩, rfl⟩
  -- the bijection `φ : ↥U → ↥(g '' U)` induced by `g`
  set φ : ↥(interior K ∩ O ∩ O' ∩ g ⁻¹' W) ≃ ↥(g '' (interior K ∩ O ∩ O' ∩ g ⁻¹' W)) :=
    Equiv.ofBijective
      (fun q : ↥(interior K ∩ O ∩ O' ∩ g ⁻¹' W) =>
        (⟨g q.1, ⟨q.1, q.2, rfl⟩⟩ : ↥(g '' (interior K ∩ O ∩ O' ∩ g ⁻¹' W))))
      ⟨by
        rintro ⟨q, hq⟩ ⟨q', hq'⟩ h
        exact Subtype.ext (hinj (hUK hq) (hUK hq') (congrArg (fun v : ↥(g '' _) => (v : M)) h)),
       by
        rintro ⟨w, q, hq, rfl⟩
        exact ⟨⟨q, hq⟩, rfl⟩⟩ with hφdef
  have hgc : Continuous (fun q : ↥(interior K ∩ O ∩ O' ∩ g ⁻¹' W) => g q.1) :=
    hcont.comp_continuous continuous_subtype_val (fun q => hUK q.2)
  have hφcont : Continuous ⇑φ := by
    rw [hφdef]
    exact hgc.subtype_mk (fun q => ⟨q.1, q.2, rfl⟩)
  -- the inverse is continuous: `g` is open onto its image on the compact `K`
  have hψcont : Continuous φ.symm := by
    rw [continuous_def]
    intro O_U hO_Uo
    have hA : IsOpen (Subtype.val '' O_U) := IsOpen.trans hO_Uo hUo
    have hAK : Subtype.val '' O_U ⊆ K := by
      rintro q ⟨q', hq', rfl⟩; exact hUK q'.2
    have hFclosed : IsClosed ((fun x : ↥K => (x : Q)) ⁻¹' (Subtype.val '' O_U)ᶜ) :=
      (isClosed_compl_iff.mpr hA).preimage continuous_subtype_val
    have hF : IsCompact ((fun x : ↥K => (x : Q)) ⁻¹' (Subtype.val '' O_U)ᶜ) :=
      by
        haveI : CompactSpace ↥K := isCompact_iff_compactSpace.mp hK
        exact IsCompact.of_isClosed_subset isCompact_univ hFclosed (subset_univ _)
    have hgKcont : ContinuousOn (fun x : ↥K => g (x : Q))
        ((fun x : ↥K => (x : Q)) ⁻¹' (Subtype.val '' O_U)ᶜ) :=
      (hcont.comp_continuous continuous_subtype_val (fun x : ↥K => x.2)).continuousOn
    have himgF : IsClosed ((fun x : ↥K => g (x : Q)) ''
        ((fun x : ↥K => (x : Q)) ⁻¹' (Subtype.val '' O_U)ᶜ)) :=
      (hF.image_of_continuousOn hgKcont).isClosed
    have hopen : IsOpen (g '' (Subtype.val '' O_U)) := by
      have key : g '' (Subtype.val '' O_U) =
          ((fun x : ↥K => g (x : Q)) '' ((fun x : ↥K => (x : Q)) ⁻¹' (Subtype.val '' O_U)ᶜ))ᶜ ∩ W := by
        ext w
        constructor
        · rintro ⟨q, ⟨q', hq', rfl⟩, rfl⟩
          refine ⟨?_, q'.2.2⟩
          rintro ⟨x, hxF, hxg⟩
          have hxeq : (x : Q) = (q' : Q) := hinj x.2 (hUK q'.2) hxg
          have hxF' : (x : Q) ∈ (Subtype.val '' O_U)ᶜ := hxF
          rw [hxeq] at hxF'
          exact hxF' ⟨q', hq', rfl⟩
        · rintro ⟨hwF, hwW⟩
          obtain ⟨q, hq, rfl⟩ := hWsub hwW
          have hqA : q ∈ Subtype.val '' O_U := by
            by_contra hqA
            exact hwF ⟨⟨q, hV₀K hq⟩, hqA, rfl⟩
          exact ⟨q, hqA, rfl⟩
      rw [key]
      exact himgF.isOpen_compl.inter hWo
    have hpre : φ.symm ⁻¹' O_U =
        (fun w : ↥(g '' (interior K ∩ O ∩ O' ∩ g ⁻¹' W)) => (w : M)) ⁻¹' (g '' (Subtype.val '' O_U)) := by
      ext w
      constructor
      · intro h
        have hwg : g (φ.symm w).1 = (w : M) :=
          congrArg (fun v : ↥(g '' _) => (v : M)) (φ.apply_symm_apply w)
        exact ⟨(φ.symm w).1, ⟨φ.symm w, h, rfl⟩, hwg⟩
      · rintro ⟨q, hq, hqg⟩
        obtain ⟨q', hq', rfl⟩ := hq
        have hwq : φ q' = w := Subtype.ext hqg
        have hmem : φ.symm w ∈ O_U := by
          rw [← hwq, φ.symm_apply_apply]
          exact hq'
        exact hmem
    rw [hpre]
    exact hopen.preimage continuous_subtype_val
  refine ⟨rfl, _, hUo, hqU, by rw [himg]; exact hWo, ?_, ?_, ?_⟩
  · intro w hw
    have hwW : w ∈ W := by rw [← himg]; exact hw
    obtain ⟨q, hq, rfl⟩ := hWsub hwW
    exact hOreg q hq.1.2
  · intro q hq
    exact hOproj q hq.1.2
  · exact ⟨{ toEquiv := φ, continuous_toFun := hφcont, continuous_invFun := hψcont }, fun _ => rfl⟩

/-- Lemma B.12.1 / C.12 from the hypotheses in the form of the paper, on a locally compact Hausdorff
parameter space: the open neighborhood of continuity and injectivity is shrunk to a compact neighborhood
`K` (for `Q = ℝⁿ`: the closed unit ball), and `gluingChart_of_hypotheses` applies. -/
theorem gluingChart_of_hypotheses' {Q M Z : Type} [TopologicalSpace Q] [TopologicalSpace M] [T2Space Q]
    [T2Space M] [LocallyCompactSpace Q] {g : Q → M} {q₀ : Q} {reg : Set M} {a : Q → Z} {b : M → Z}
    (h : GluingChartHypotheses' g q₀ reg a b) : projectedChart g q₀ (g q₀) reg a b := by
  obtain ⟨⟨O, hOo, hqO, hcontO⟩, ⟨O₁, hO₁o, hqO₁, hinjO₁⟩, hcover, hreg, hproj⟩ := h
  obtain ⟨K, hKc, hqK, hKsub⟩ := exists_compact_subset (IsOpen.inter hOo hO₁o) ⟨hqO, hqO₁⟩
  refine gluingChart_of_hypotheses ⟨⟨K, hKc, hqK,
    hcontO.mono (hKsub.trans inter_subset_left),
    hinjO₁.mono (hKsub.trans inter_subset_right)⟩, hcover, hreg, hproj⟩

end ImplicitAtlas.Full.AN
end

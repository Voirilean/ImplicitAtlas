import ImplicitAtlas.Specs.Full.XP.Completion.SectionMatchAgreeParts
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Match.Core.Agreement.Perturbation.Port.All

open CategoryTheory TopologicalSpace Opposite Bundle
open scoped Manifold ContDiff Topology TensorProduct
open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.SA

noncomputable section
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 400000

namespace ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Match.Core.Agreement.Perturbation

open VFC

/-- Independence of the localized perturbation: two localized perturbations in the same window,
with fundamental classes of their perturbed zero sets and a collared family between them, push
their fundamental classes to the same class in the window. This is the general-Hausdorff version
(only `zeros s` compact) of McDuff–Wehrheim (8.2.5)–(8.2.6). -/
theorem localized_independence_gen
    {B : Type} [TopologicalSpace B] [T2Space B] {n r : ℕ} [ChartedSpace (VFC.Rn n) B]
    [IsManifold 𝓘(ℝ, VFC.Rn n) ∞ B] {E : B → Type} [∀ x, AddCommGroup (E x)]
    [∀ x, Module ℝ (E x)] [TopologicalSpace (TotalSpace (VFC.Rn r) E)]
    [∀ x, TopologicalSpace (E x)] [FiberBundle (VFC.Rn r) E] [VectorBundle ℝ (VFC.Rn r) E]
    [ContMDiffVectorBundle ∞ (VFC.Rn r) E 𝓘(ℝ, VFC.Rn n)]
    (oB : ∀ x : B, Orientation ℝ (TangentSpace 𝓘(ℝ, VFC.Rn n) x) (Fin n))
    (oE : ∀ x : B, Orientation ℝ (E x) (Fin r)) (ho : VFC.orientedPair oB oE)
    (s : VFC.Sec n r E) (d : ℕ) (hd : d + r = n) (hcs : IsCompact (VFC.zeros s))
    (W : VFC.Windows (VFC.zeros s)) (p q : VFC.Sec n r E)
    (hp : VFC.localized s p W.val) (hq : VFC.localized s q W.val)
    (c₀ : VFC.HQ d ↥(VFC.zeros (s + p))) (c₁ : VFC.HQ d ↥(VFC.zeros (s + q)))
    (hc₀ : VFC.fundamental oB oE (s + p) c₀) (hc₁ : VFC.fundamental oB oE (s + q) c₁)
    (P : ℝ → VFC.Sec n r E) (hP : VFC.Collared s p q W.val P) :
    VFC.rep d s p W hp c₀ = VFC.rep d s q W hq c₁ := by
  obtain ⟨-, -, j₀, j₁, z₀, z₁, b, hj₀, hj₁, hr₀, hr₁, hdb, -⟩ :=
    XT3PertGen.collared_track_bounds oB oE ho s d hd hcs W p q hp hq c₀ c₁ hc₀ hc₁ P hP
  let f : C(↥(VFC.track s P), ↥W.val) :=
    ⟨fun x => ⟨x.val.2, VFC.family_subset s p q W P hP x.val.1 x.property.2⟩,
      (continuous_snd.comp continuous_subtype_val).subtype_mk _⟩
  have key := VFC.mapped_boundary d _ _ _ _ j₀ j₁ f c₀ c₁ z₀ z₁ b hr₀ hr₁ hdb
  have e₀ : f.comp j₀ = VFC.incl (VFC.localized_subset s p W.property.2 hp) := by
    ext x
    exact congrArg Prod.snd (hj₀ x)
  have e₁ : f.comp j₁ = VFC.incl (VFC.localized_subset s q W.property.2 hq) := by
    ext x
    exact congrArg Prod.snd (hj₁ x)
  rw [e₀, e₁] at key
  exact key

/-- Prop. 5.3.4, perturbation virtual class existence and uniqueness, for a general Hausdorff
smooth manifold with compact zero set (neither compactness nor second countability of the base
is assumed). -/
theorem proved :
    ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Match.Core.AgreementParts.PerturbationClassUnique := by
  intro B _ _ n r _ _ E _ _ _ _ _ _ _ oB oE ι _ _ s _ A _ hor hcompact hpert d hdr
  classical
  -- Produce, for each window, one localized perturbation and one fundamental class.
  have hex : ∀ W : VFC.Windows (VFC.zeros s), ∃ p : VFC.Sec n r E,
      VFC.localized s p W.val ∧ ∃ c : VFC.HQ d ↥(VFC.zeros (s + p)),
        VFC.fundamental oB oE (s + p) c := by
    intro W
    obtain ⟨p, -, hp⟩ := hpert.1 W
    have hloc : VFC.localized s (p 0) W.val := hp 0
    have hcomp : IsCompact (VFC.zeros (s + p 0)) :=
      XT3PertGen.isCompact_zeros_add (n := n) (r := r) hcompact hloc
    obtain ⟨-, c, hc, -⟩ :=
      XT3PertGen.regular_fundamental oB oE hor (s + p 0) d hdr hcomp hloc.2.2
    exact ⟨p 0, hloc, c, hc⟩
  choose p hp c hc using hex
  -- Every other localized perturbation in the window gives the same class by the cobordism.
  have indep : ∀ (W : VFC.Windows (VFC.zeros s)) (q : VFC.Sec n r E)
      (hq : VFC.localized s q W.val) (c' : VFC.HQ d ↥(VFC.zeros (s + q))),
      VFC.fundamental oB oE (s + q) c' →
      VFC.rep d s q W hq c' = VFC.rep d s (p W) W (hp W) (c W) := by
    intro W q hq c' hc'
    obtain ⟨P, hP⟩ := hpert.2 W q (p W) hq (hp W)
    exact localized_independence_gen oB oE hor s d hdr hcompact W q (p W) hq (hp W)
      c' (c W) hc' (hc W) P hP
  refine ⟨⟨fun W => VFC.rep d s (p W) W (hp W) (c W), ?_⟩, ?_, ?_⟩
  · intro U W h
    have hw : VFC.localized s (p U) W.val := VFC.localized_mono s (p U) h (hp U)
    show VFC.push d (VFC.incl h) (VFC.rep d s (p U) U (hp U) (c U)) =
      VFC.rep d s (p W) W (hp W) (c W)
    rw [VFC.rep_natural d s (p U) U W h (hp U) hw (c U)]
    exact indep W (p U) hw (c U) (hc U)
  · intro W q hq c' hc'
    exact (indep W q hq c' hc').symm
  · intro v' hv'
    apply Subtype.ext
    funext W
    exact hv' W (p W) (hp W) (c W) (hc W)

end ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Match.Core.Agreement.Perturbation

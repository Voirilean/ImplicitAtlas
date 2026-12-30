import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Contractions

/-! The actual family-level quotient, before taking coarse isomorphism classes.
A closed fibre of a quotient over the base retains its own quotient topology. -/
noncomputable section
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.DM
open ImplicitAtlas.Impl.Full.GW.GromovSeparated
open Topology Set
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies

variable {g n r : ℕ} {S : Type} [TopologicalSpace S]

private theorem closed_fibre [T1Space S] {m : ℕ} (A : CurveFamily g m S) (a : S) :
    letI := A.space
    IsClosedEmbedding (Sigma.mk (β := fun s => (A.obj s).curve.C) a) := by
  letI := A.space
  refine ⟨A.fibre_top a, ?_⟩
  have he : Set.range (Sigma.mk (β := fun s => (A.obj s).curve.C) a) =
      Sigma.fst ⁻¹' {a} := by
    ext ⟨b, x⟩
    constructor
    · rintro ⟨y, h⟩
      exact (congrArg Sigma.fst h).symm
    · intro h
      change b = a at h
      subst b
      exact ⟨x, rfl⟩
  rw [he]
  exact isClosed_singleton.preimage A.proj_cont

theorem family [T1Space S] (A : CurveFamily g (n+r) S)
    (s : ∀ a, Stabilization (n := n) (r := r) (A.obj a)) :
    ∃ F : FamilyStabilization (n := n) (r := r) A, F.stab = s := by
  let X := fun a => (A.obj a).curve.C
  let Y := fun a => (s a).target.val.curve.C
  let p : (Σ a, X a) → (Σ a, Y a) := fun z => ⟨z.1, (s z.1).contract z.2⟩
  letI : TopologicalSpace (Σ a, X a) := A.space
  letI : TopologicalSpace (Σ a, Y a) := TopologicalSpace.coinduced p A.space
  have hp : IsQuotientMap p := by
    refine ⟨?_, rfl⟩
    rintro ⟨a, y⟩
    obtain ⟨x, rfl⟩ := (s a).contracts.onto y
    exact ⟨⟨a, x⟩, rfl⟩
  have hf : ∀ a, IsEmbedding (Sigma.mk (β := Y) a) := by
    intro a
    have hq := (contr_of_contraction (s a).contracts).quot
    have hc : Continuous (Sigma.mk (β := Y) a) :=
      hq.continuous_iff.mpr (hp.continuous.comp (A.fibre_top a).continuous)
    have hi : Function.Injective (Sigma.mk (β := Y) a) := by
      intro x y h
      cases h
      rfl
    have hcl : IsClosedMap (Sigma.mk (β := Y) a) := by
      intro U hU
      apply hp.isClosed_preimage.mp
      have he : p ⁻¹' (Sigma.mk (β := Y) a '' U) =
          Sigma.mk (β := X) a '' ((s a).contract ⁻¹' U) := by
        ext ⟨b, x⟩
        constructor
        · rintro ⟨y, hy, h⟩
          have hab : a = b := congrArg Sigma.fst h
          subst b
          refine ⟨x, ?_, rfl⟩
          change (s a).contract x ∈ U
          exact (hi h) ▸ hy
        · rintro ⟨y, hy, h⟩
          exact ⟨(s a).contract y, hy, congrArg p h⟩
      rw [he]
      exact (closed_fibre A a).isClosedMap _ (hU.preimage hq.continuous)
    refine ⟨⟨le_antisymm hc.le_induced ?_⟩, hi⟩
    intro U hU
    refine ⟨(Sigma.mk (β := Y) a '' Uᶜ)ᶜ, (hcl _ hU.isClosed_compl).isOpen_compl, ?_⟩
    rw [preimage_compl, preimage_image_eq _ hi, compl_compl]
  refine ⟨⟨s, ⟨fun a => (s a).target.val, inferInstance,
    hp.continuous_iff.mpr A.proj_cont, hf, ?_⟩, fun _ => rfl, ?_⟩, rfl⟩
  case refine_2 =>
    simpa only [Equiv.cast_refl, Equiv.refl_apply] using hp.continuous
  intro i
  have hc := hp.continuous.comp (A.sections (Fin.castAdd r i))
  convert hc using 1
  funext a
  exact congrArg (Sigma.mk (β := Y) a) ((s a).contracts.marks i).symm

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies

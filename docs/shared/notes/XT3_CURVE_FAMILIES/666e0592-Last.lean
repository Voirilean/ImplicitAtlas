import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Bases
import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.SetLevel

/-! Pardon Definition 9.1.1. For compact Hausdorff coarse moduli, continuity
in both directions reduces to a single closedness question about contraction
of the last mark. The graph includes rational tails and rational bridges. -/
noncomputable section
open Set TopologicalSpace
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.DM
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies

variable {g n : ℕ}

def contractionGraph (g n : ℕ) : Set (StableClasses g (n+1) × PointedClasses g n) :=
  {z | ∃ (B : StableMarked g (n+1)) (s : Stabilization (n := n) (r := 1) B.val),
    DMcoarsePoint _ B = z.1 ∧ Quotient.mk _ (lastImage B s) = z.2}

theorem graph_homeo {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [CompactSpace X] [CompactSpace Y] [T2Space X] [T2Space Y]
    (e : X ≃ Y) (hg : IsClosed {z : X × Y | e z.1 = z.2}) :
    ∃ h : X ≃ₜ Y, h.toEquiv = e := by
  let G := {z : X × Y | e z.1 = z.2}
  refine ⟨⟨e, ?_, ?_⟩, rfl⟩
  · apply continuous_iff_isClosed.mpr
    intro U hU
    have he : e ⁻¹' U = Prod.fst '' (G ∩ Prod.snd ⁻¹' U) := by
      ext x
      constructor
      · intro h
        exact ⟨(x, e x), ⟨rfl, h⟩, rfl⟩
      · rintro ⟨⟨x, y⟩, ⟨h, hy⟩, rfl⟩
        change e x ∈ U
        rw [show e x = y from h]
        exact hy
    change IsClosed (e ⁻¹' U)
    rw [he]
    exact ((hg.inter (hU.preimage continuous_snd)).isCompact.image continuous_fst).isClosed
  · apply continuous_iff_isClosed.mpr
    intro U hU
    have he : e.symm ⁻¹' U = Prod.snd '' (G ∩ Prod.fst ⁻¹' U) := by
      ext y
      constructor
      · intro h
        exact ⟨(e.symm y, y), ⟨e.apply_symm_apply y, h⟩, rfl⟩
      · rintro ⟨⟨x, y⟩, ⟨h, hx⟩, rfl⟩
        have heq : e.symm y = x := (Equiv.symm_apply_eq _).mpr (show e x = y from h).symm
        change e.symm y ∈ U
        rw [heq]
        exact hx
    change IsClosed (e.symm ⁻¹' U)
    rw [he]
    exact ((hg.inter (hU.preimage continuous_fst)).isCompact.image continuous_snd).isClosed

theorem last_homeo (h : stableRange g n)
    (hk : @CompactSpace _ (WT.dmTopology g n))
    (ht : @T2Space _ (WT.dmTopology g n))
    (hk' : @CompactSpace _ (WT.dmTopology g (n+1)))
    (ht' : @T2Space _ (WT.dmTopology g (n+1)))
    (hc : ∀ x : StableClasses g n, ∃ P : CurvePatch g n, VersalPatch P ∧ x ∈ range P.base)
    (hg : letI := WT.dmTopology g (n+1); letI := pointedTopology g n
          IsClosed (contractionGraph g n)) :
    letI := WT.dmTopology g (n+1)
    letI := pointedTopology g n
    ∃ e : StableClasses g (n+1) ≃ₜ PointedClasses g n, ∀ B : StableMarked g (n+1),
      ∀ t : Stabilization (n := n) (r := 1) B.val,
        e (DMcoarsePoint _ B) = Quotient.mk _ (lastImage B t) ∧
        UniversalCurve.coarseProjQuot _ (e (DMcoarsePoint _ B)) = DMcoarsePoint _ t.target := by
  letI := WT.dmTopology g (n+1)
  letI := pointedTopology g n
  haveI := pointed_compact hk hc
  haveI := pointed_t2 ht hc
  obtain ⟨e, he⟩ := universalSet g n h
  have heq : contractionGraph g n = {z : StableClasses g (n+1) × PointedClasses g n |
      e z.1 = z.2} := by
    ext ⟨x, y⟩
    constructor
    · rintro ⟨B, t, hx, hy⟩
      exact (congrArg e hx.symm).trans (((he B).2 t).1.trans hy)
    · intro hy
      obtain ⟨B, rfl⟩ := Quotient.exists_rep x
      obtain ⟨t⟩ := (he B).1
      exact ⟨B, t, rfl, ((he B).2 t).1.symm.trans hy⟩
  change IsClosed (contractionGraph g n) at hg
  rw [heq] at hg
  obtain ⟨f, hf⟩ := graph_homeo e hg
  subst e
  exact ⟨f, fun B => (he B).2⟩

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies

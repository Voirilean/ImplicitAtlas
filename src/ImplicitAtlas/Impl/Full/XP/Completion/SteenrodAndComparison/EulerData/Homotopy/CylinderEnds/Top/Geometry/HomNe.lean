import Mathlib

/-!
# A homotopy with a single possible zero avoids it away from that point

The pure logic of the statement, kept apart from the geometric types.
-/

namespace ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.CylinderEnds.Top.Geometry

theorem ne_of_unique_zero {D J O V W C L : Type*} [Zero V] (f0 : D → V) (f1 : D → W)
    (f2 : D → L) (g : W → C)
    (hinj : ∀ q q' : D, f0 q = f0 q' → f1 q = f1 q' → f2 q = f2 q' → q = q')
    (hg : ∀ y z : W, g y = g z → y = z) (H : D × J → O) (o : O) (c : C) (μ : L)
    (hz : ∀ q s, H (q, s) = o → f0 q = 0 ∧ g (f1 q) = c ∧ f2 q = μ)
    (q0 : D) (h0 : f0 q0 = 0) (h1 : g (f1 q0) = c) (h2 : f2 q0 = μ) :
    ∀ (q : D) (s : J), q ≠ q0 → H (q, s) ≠ o := by
  intro q s hq h
  obtain ⟨a, b, e⟩ := hz q s h
  exact hq (hinj q q0 (a.trans h0.symm) (hg _ _ (b.trans h1.symm)) (e.trans h2.symm))

end ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.CylinderEnds.Top.Geometry

import ImplicitAtlas.Impl.Full.GW.TamePath.Fiber

set_option maxHeartbeats 800000

/-!
# Smoothness of the tame path in a model space

Pardon §9.1 and the proof of Lemma 9.3.2: for smooth families `y ↦ A y, B y` of endomorphisms of a
finite-dimensional space, the path `(t, y, c) ↦ J_t(y) c` is `C^∞` on `[0,1] × U × E` as long as
`A + B` and `1 + t S` stay invertible there.
-/

noncomputable section
open scoped ContDiff
namespace ImplicitAtlas.Impl.Full.GW.TamePath.Chart

open ImplicitAtlas.Impl.Full.GW.TamePath.Fiber

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Pointwise inversion of a smooth family of invertible endomorphisms is smooth. -/
theorem contDiffOn_ring_inverse {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D] {s : Set D}
    {G : D → E →L[ℝ] E} (hG : ContDiffOn ℝ ∞ G s) (hu : ∀ q ∈ s, IsUnit (G q)) :
    ContDiffOn ℝ ∞ (fun q => Ring.inverse (G q)) s := by
  haveI : CompleteSpace E := FiniteDimensional.complete ℝ E
  intro q hq
  obtain ⟨u, hu'⟩ := hu q hq
  have h : ContDiffAt ℝ ∞ Ring.inverse (G q) := by
    rw [← hu']
    exact contDiffAt_ring_inverse ℝ u
  exact h.comp_contDiffWithinAt q (hG q hq)

/-- `(t, y) ↦ J_t(y)` is smooth on `[0,1] × U`. -/
theorem contDiffOn_Jt {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D] {U : Set D}
    {A B : D → E →L[ℝ] E} (hA : ContDiffOn ℝ ∞ A U) (hB : ContDiffOn ℝ ∞ B U)
    (hAB : ∀ y ∈ U, IsUnit (A y + B y))
    (hS : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ U, IsUnit (1 + t • S (A y) (B y))) :
    ContDiffOn ℝ ∞ (fun q : ℝ × D => Jt (A q.2) (B q.2) q.1) (Set.Icc 0 1 ×ˢ U) := by
  have hSU : ContDiffOn ℝ ∞ (fun y => S (A y) (B y)) U := by
    unfold S
    exact (contDiffOn_ring_inverse (hA.add hB) hAB).mul (hA.sub hB)
  have hsnd : Set.MapsTo (fun q : ℝ × D => q.2) (Set.Icc (0 : ℝ) 1 ×ˢ U) U := fun _ hq => hq.2
  have h2 : ContDiffOn ℝ ∞ (fun q : ℝ × D => q.2) (Set.Icc (0 : ℝ) 1 ×ˢ U) :=
    contDiff_snd.contDiffOn
  have h1 : ContDiffOn ℝ ∞ (fun q : ℝ × D => q.1) (Set.Icc (0 : ℝ) 1 ×ˢ U) :=
    contDiff_fst.contDiffOn
  have hT : ContDiffOn ℝ ∞ (fun q : ℝ × D => (1 : E →L[ℝ] E) + q.1 • S (A q.2) (B q.2))
      (Set.Icc 0 1 ×ˢ U) :=
    contDiffOn_const.add (h1.smul (hSU.comp h2 hsnd))
  have hinv := contDiffOn_ring_inverse hT (fun q hq => hS q.1 hq.1 q.2 hq.2)
  unfold Jt
  exact (hT.mul (hA.comp h2 hsnd)).mul hinv

/-- `(t, y, c) ↦ J_t(y) c` is smooth on `[0,1] × U × E`. -/
theorem contDiffOn_Jt_apply {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D] {U : Set D}
    {A B : D → E →L[ℝ] E} (hA : ContDiffOn ℝ ∞ A U) (hB : ContDiffOn ℝ ∞ B U)
    (hAB : ∀ y ∈ U, IsUnit (A y + B y))
    (hS : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ U, IsUnit (1 + t • S (A y) (B y))) :
    ContDiffOn ℝ ∞ (fun q : ℝ × D × E => Jt (A q.2.1) (B q.2.1) q.1 q.2.2)
      (Set.Icc 0 1 ×ˢ U ×ˢ Set.univ) := by
  have h := contDiffOn_Jt hA hB hAB hS
  have hg : ContDiffOn ℝ ∞ (fun q : ℝ × D × E => (q.1, q.2.1))
      (Set.Icc (0 : ℝ) 1 ×ˢ U ×ˢ Set.univ) :=
    (contDiff_fst.prod (contDiff_fst.comp contDiff_snd)).contDiffOn
  have hc : ContDiffOn ℝ ∞ (fun q : ℝ × D × E => q.2.2) (Set.Icc (0 : ℝ) 1 ×ˢ U ×ˢ Set.univ) :=
    (contDiff_snd.comp contDiff_snd).contDiffOn
  exact (h.comp hg (fun _ hq => ⟨hq.1, hq.2.1⟩)).clm_apply hc

/-- For fixed `t ∈ [0,1]`, `y ↦ J_t(y)` is smooth on `U`. -/
theorem contDiffOn_Jt_fixed {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D] {U : Set D}
    {A B : D → E →L[ℝ] E} (hA : ContDiffOn ℝ ∞ A U) (hB : ContDiffOn ℝ ∞ B U)
    (hAB : ∀ y ∈ U, IsUnit (A y + B y))
    (hS : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ U, IsUnit (1 + t • S (A y) (B y)))
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ContDiffOn ℝ ∞ (fun y => Jt (A y) (B y) t) U :=
  (contDiffOn_Jt hA hB hAB hS).comp (contDiff_const.prod contDiff_id).contDiffOn
    (fun _ hy => ⟨ht, hy⟩)

end ImplicitAtlas.Impl.Full.GW.TamePath.Chart

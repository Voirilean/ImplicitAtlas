import ImplicitAtlas.Impl.Full.GW.TamePath.Chart

open scoped ContDiff
open ImplicitAtlas.Impl.Full.GW.TamePath.Fiber

theorem verify_GW_TAME_PATH_CHART {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] :
    (∀ {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D] {s : Set D} {G : D → E →L[ℝ] E},
        ContDiffOn ℝ ∞ G s → (∀ q ∈ s, IsUnit (G q)) →
        ContDiffOn ℝ ∞ (fun q => Ring.inverse (G q)) s) ∧
    (∀ {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D] {U : Set D} {A B : D → E →L[ℝ] E},
        ContDiffOn ℝ ∞ A U → ContDiffOn ℝ ∞ B U → (∀ y ∈ U, IsUnit (A y + B y)) →
        (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ U, IsUnit (1 + t • S (A y) (B y))) →
        ContDiffOn ℝ ∞ (fun q : ℝ × D => Jt (A q.2) (B q.2) q.1) (Set.Icc 0 1 ×ˢ U)) ∧
    (∀ {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D] {U : Set D} {A B : D → E →L[ℝ] E},
        ContDiffOn ℝ ∞ A U → ContDiffOn ℝ ∞ B U → (∀ y ∈ U, IsUnit (A y + B y)) →
        (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ U, IsUnit (1 + t • S (A y) (B y))) →
        ContDiffOn ℝ ∞ (fun q : ℝ × D × E => Jt (A q.2.1) (B q.2.1) q.1 q.2.2)
          (Set.Icc 0 1 ×ˢ U ×ˢ Set.univ)) ∧
    (∀ {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D] {U : Set D} {A B : D → E →L[ℝ] E},
        ContDiffOn ℝ ∞ A U → ContDiffOn ℝ ∞ B U → (∀ y ∈ U, IsUnit (A y + B y)) →
        (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ U, IsUnit (1 + t • S (A y) (B y))) →
        ∀ {t : ℝ}, t ∈ Set.Icc (0 : ℝ) 1 → ContDiffOn ℝ ∞ (fun y => Jt (A y) (B y) t) U) :=
  ⟨ImplicitAtlas.Impl.Full.GW.TamePath.Chart.contDiffOn_ring_inverse, ImplicitAtlas.Impl.Full.GW.TamePath.Chart.contDiffOn_Jt, ImplicitAtlas.Impl.Full.GW.TamePath.Chart.contDiffOn_Jt_apply,
    ImplicitAtlas.Impl.Full.GW.TamePath.Chart.contDiffOn_Jt_fixed⟩

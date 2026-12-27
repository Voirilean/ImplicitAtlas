/-
XT3_GWGB_CHOICE_FORGET_DENSE: smooth unmarked points are dense on a marked nodal curve.

Pardon, arXiv:1309.2370v6, Definition 9.1.1 and Appendix B.1.  A nodal curve is presented by its
normalization `ν : C̃ → C`.  Only finitely many points of `C̃` lie over nodes or marks, the compact
complex one-manifold `C̃` has no isolated points, and `ν` is a continuous surjection; hence the
points of `C` which are neither nodes nor marks are dense.  Consequently continuous maps from `C`
to a Hausdorff space are determined by their values there.
-/
import ImplicitAtlas.Specs.Full.GW.MarkedNodes

open scoped Manifold ContDiff Topology

noncomputable section

namespace ImplicitAtlas.Impl.Full.GW.GromovBasisLaws.ChoiceForget.Dense

open ImplicitAtlas.Full ImplicitAtlas.Full.GW

/-- The points of a marked nodal curve which are neither nodes nor marks. -/
def smoothUnmarked {g n : ℕ} (A : MarkedCurve g n) : Set A.curve.C :=
  {c | c ∉ A.curve.nodes ∧ c ∉ Set.range A.mark}

/-- Density of the smooth unmarked points, and the resulting uniqueness of continuous maps into
Hausdorff spaces. -/
def Statement : Prop :=
  ∀ (g n : ℕ) (A : MarkedCurve g n),
    Dense {c : A.curve.C | c ∉ A.curve.nodes ∧ c ∉ Set.range A.mark} ∧
    ∀ (X : Type) [TopologicalSpace X] [T2Space X] (u v : A.curve.C → X),
      Continuous u → Continuous v →
      Set.EqOn u v {c : A.curve.C | c ∉ A.curve.nodes ∧ c ∉ Set.range A.mark} → u = v

/-- A complex one-manifold has no isolated points. -/
theorem neBot_punctured {N : Type*} [TopologicalSpace N] [ChartedSpace ℂ N] (x : N) :
    (𝓝[≠] x).NeBot := by
  refine ⟨fun h => ?_⟩
  have hx : IsOpen ({x} : Set N) := isOpen_singleton_iff_punctured_nhds x |>.2 h
  have himg : IsOpen (chartAt ℂ x '' {x}) :=
    (chartAt ℂ x).isOpen_image_of_subset_source hx
      (Set.singleton_subset_iff.2 (mem_chart_source ℂ x))
  rw [Set.image_singleton] at himg
  exact not_isOpen_singleton _ himg

/-- Only finitely many points of the normalization lie over nodes. -/
theorem branchPoints_finite (Γ : NodalCurve) : Γ.branchPoints.Finite := by
  have h : Γ.branchPoints ⊆ Γ.ν ⁻¹' Γ.nodes := by
    rintro a ⟨b, hne, hab⟩
    exact ⟨a, b, hne, rfl, hab.symm⟩
  refine Set.Finite.subset (Set.Finite.preimage' Γ.nodes_finite fun c hc => ?_) h
  exact Set.finite_of_ncard_ne_zero (by rw [Γ.fibre_ncard_of_mem_nodes hc]; norm_num)

/-- Only finitely many points of the normalization lie over marks. -/
theorem markPreimage_finite {g n : ℕ} (A : MarkedCurve g n) :
    (A.curve.ν ⁻¹' Set.range A.mark).Finite := by
  refine Set.Finite.preimage' (Set.finite_range A.mark) ?_
  rintro _ ⟨i, rfl⟩
  exact Set.finite_of_ncard_ne_zero (by rw [A.mark_fibre_ncard i]; norm_num)

/-- The smooth unmarked points of a marked nodal curve are dense. -/
theorem dense_smoothUnmarked {g n : ℕ} (A : MarkedCurve g n) : Dense (smoothUnmarked A) := by
  haveI : ∀ x : A.curve.N, (𝓝[≠] x).NeBot := fun x => neBot_punctured x
  have hN : Dense ((A.curve.branchPoints ∪ A.curve.ν ⁻¹' Set.range A.mark)ᶜ) := by
    rw [Set.compl_eq_univ_diff]
    exact dense_univ.diff_finite
      ((branchPoints_finite A.curve).union (markPreimage_finite A))
  have himg := (A.curve.ν_surjective.denseRange).dense_image
    A.curve.isQuotientMap.continuous hN
  refine himg.mono ?_
  rintro _ ⟨a, ha, rfl⟩
  refine ⟨?_, fun hm => ha (Or.inr hm)⟩
  rintro ⟨b, c, hbc, hb, hc⟩
  apply ha
  refine Or.inl ?_
  by_cases hab : a = b
  · exact ⟨c, hab ▸ hbc, by rw [hc]⟩
  · exact ⟨b, hab, by rw [hb]⟩

theorem proved : Statement := fun g n A =>
  ⟨dense_smoothUnmarked A, fun _ _ _ _ _ hu hv h =>
    Continuous.ext_on (dense_smoothUnmarked A) hu hv h⟩

end ImplicitAtlas.Impl.Full.GW.GromovBasisLaws.ChoiceForget.Dense

end

import ImplicitAtlas.Impl.Full.HF.ArnoldFlow.Coordinates

/-! Isolation by the inverse function theorem and compactness of the actual
time-one fixed set; the argument is valid in virtual dimension zero too. -/
noncomputable section
open scoped Classical Manifold Topology ContDiff
open Filter
namespace ImplicitAtlas.Full.HF
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] {M : GW.ClosedSymplectic E X}

theorem timeOne_chart_smooth {H : Hamiltonian M} (F : Flow H) (x : X)
    (hx : timeOne F x = x) :
    ContDiffAt ℝ ∞ (fun v : E => chartAt E x (timeOne F ((chartAt E x).symm v))) (chartAt E x x) := by
  have h := (contMDiffAt_iff.mp ((F.slice 1 (by simp)).contMDiffAt (x := x))).2
  have hx' : F.evolution 1 x = x := hx
  simpa [timeOne, hx', extChartAt, Function.comp_def, contDiffWithinAt_univ] using h

/-- Nondegeneracy of F1 at its actual fixed point makes the derivative
of the local fixed-point equation F1(y)-y invertible. -/
theorem local_fixed_discrete {H : Hamiltonian M} (F : Flow H) (hreg : Regular F)
    (x : X) (hx : timeOne F x = x) :
    ∀ᶠ y in 𝓝 x, timeOne F y = y → y = x := by
  let φ : PartialHomeomorph X E := chartAt E x
  have hxs : x ∈ φ.source := mem_chart_source E x
  let f : E → E := fun y => φ (timeOne F (φ.symm y))
  let y₀ := φ x
  let g : E → E := fun y => f y - y
  let D := fderiv ℝ f y₀
  let L : E →L[ℝ] E := D - ContinuousLinearMap.id ℝ E
  have hD : ∀ v : E, D v = v → v = 0 := (coordinateRegular F).mp hreg x hx
  have hLi : Function.Injective L := by
    intro a b hab
    have h0 : L (a-b) = 0 := by rw [map_sub, hab, sub_self]
    have h1 : D (a-b) = a-b := sub_eq_zero.mp h0
    exact sub_eq_zero.mp (hD _ h1)
  have hLs : Function.Surjective L := LinearMap.injective_iff_surjective.mp hLi
  let A := (LinearEquiv.ofBijective L.toLinearMap ⟨hLi,hLs⟩).toContinuousLinearEquiv
  have hA : (A : E →L[ℝ] E) = L := by ext v; rfl
  letI : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hdf : HasStrictFDerivAt f D y₀ :=
    (timeOne_chart_smooth F x hx).hasStrictFDerivAt (by simp)
  have hdg : HasStrictFDerivAt g (A : E →L[ℝ] E) y₀ := by
    rw [hA]
    exact hdf.sub (hasStrictFDerivAt_id y₀)
  have hnear : ∀ᶠ y in 𝓝 y₀, g y = g y₀ → y = y₀ := by
    have hn := hdg.eventually_left_inverse
    have h0 : HasStrictFDerivAt.localInverse g A y₀ hdg (g y₀) = y₀ :=
      hn.self_of_nhds
    filter_upwards [hn] with y hy he
    rw [← hy, he, h0]
  have hnear' : ∀ᶠ y in 𝓝 x, g (φ y) = g (φ x) → φ y = φ x :=
    (φ.continuousAt hxs).eventually hnear
  filter_upwards [hnear', φ.eventually_left_inverse hxs] with y hy hleft hyfix
  have hz : g (φ y) = g (φ x) := by
    dsimp [g, f]
    rw [hleft, hyfix, φ.left_inv hxs, hx, sub_self, sub_self]
  have he := congrArg (fun z => φ.symm z) (hy hz)
  change φ.symm (φ y) = φ.symm (φ x) at he
  rwa [hleft, φ.left_inv hxs] at he

theorem timeOne_fixed_finite {H : Hamiltonian M} (F : Flow H) (hreg : Regular F) :
    {x : X | timeOne F x = x}.Finite := by
  letI := M.compact
  letI := M.hausdorff
  let S := {x : X | timeOne F x = x}
  have hclosed : IsClosed S := isClosed_eq (F.slice 1 (by simp)).continuous continuous_id
  have hdisc : DiscreteTopology S := by
    rw [discreteTopology_iff_singleton_mem_nhds]
    intro x
    have hu := local_fixed_discrete F hreg x.val x.property
    apply (mem_nhds_subtype S x {x}).2
    refine ⟨{y : X | timeOne F y = y → y = x.val}, hu, ?_⟩
    intro y hy
    simp only [Set.mem_preimage, Set.mem_setOf_eq] at hy
    exact Set.mem_singleton_iff.mpr (Subtype.ext (hy y.property))
  exact hclosed.isCompact.finite hdisc

theorem contractibleFixed_subset {H : Hamiltonian M} (F : Flow H) :
    fixedSet F ⊆ {x : X | timeOne F x = x} :=
  fun _ hx => hx.1

theorem contractibleFixed_finite {H : Hamiltonian M} (F : Flow H) (hreg : Regular F) :
    (fixedSet F).Finite :=
  (timeOne_fixed_finite F hreg).subset (contractibleFixed_subset F)

theorem contractibleFixed_card_le {H : Hamiltonian M} (F : Flow H) (hreg : Regular F) :
    (fixedSet F).ncard ≤ {x : X | timeOne F x = x}.ncard :=
  Set.ncard_le_ncard (contractibleFixed_subset F) (timeOne_fixed_finite F hreg)

end ImplicitAtlas.Full.HF
end


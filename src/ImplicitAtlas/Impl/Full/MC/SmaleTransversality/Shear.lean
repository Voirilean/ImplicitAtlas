import ImplicitAtlas.Impl.Full.MC.GradientFlowExistence.Proof

/-!
# Symplectic shear of a compatible almost complex structure

For a smooth vector field `Y` tangent to the levels of `f` and vanishing near the critical
points, conjugation of `J` by an explicit symplectic shear gives a compatible `J'` with
`gradient J' f = gradient J f + Y`.
-/

noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter Bundle

set_option maxHeartbeats 1600000

namespace ImplicitAtlas.Impl.Full.MC.SmaleTransversality

open ImplicitAtlas.Full ImplicitAtlas.Full.MC
open ImplicitAtlas.Impl.Full.MC.GradientFlowExistence

attribute [local instance 2000] t2_normed

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]

section Sections

variable {EN : Type} [NormedAddCommGroup EN] [NormedSpace ℝ EN] {HN : Type} [TopologicalSpace HN]
  {IN : ModelWithCorners ℝ EN HN} {N : Type} [TopologicalSpace N] [ChartedSpace HN N]

/-- Adding a multiple of a smooth vector field to a smooth map into the tangent bundle. -/
theorem contMDiffAt_add_smul {P : N → TangentBundle 𝓘(ℝ, E) X} {s : N → ℝ}
    {Z : ∀ x : X, TangentSpace 𝓘(ℝ, E) x}
    (hZ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞ (fun x => (⟨x, Z x⟩ : TangentBundle 𝓘(ℝ, E) X)))
    {n0 : N} (hP : ContMDiffAt IN 𝓘(ℝ, E).tangent ∞ P n0)
    (hs : ContMDiffAt IN 𝓘(ℝ, ℝ) ∞ s n0) :
    ContMDiffAt IN 𝓘(ℝ, E).tangent ∞
      (fun n => (⟨(P n).1, (P n).2 + s n • Z (P n).1⟩ : TangentBundle 𝓘(ℝ, E) X)) n0 := by
  have hP' := (Bundle.contMDiffAt_totalSpace (IB := 𝓘(ℝ, E)) (F := E)
    (E := (TangentSpace 𝓘(ℝ, E) : X → Type _)) P n0).mp hP
  refine (Bundle.contMDiffAt_totalSpace (IB := 𝓘(ℝ, E)) (F := E)
    (E := (TangentSpace 𝓘(ℝ, E) : X → Type _)) _ n0).mpr ⟨hP'.1, ?_⟩
  set e := trivializationAt E (TangentSpace 𝓘(ℝ, E) : X → Type _) (P n0).1 with he
  have hb : ∀ᶠ n in 𝓝 n0, (P n).1 ∈ e.baseSet :=
    hP'.1.continuousAt.preimage_mem_nhds (e.open_baseSet.mem_nhds
      (mem_baseSet_trivializationAt E _ _))
  have hZ' : ContMDiffAt IN 𝓘(ℝ, E) ∞
      (fun n => (e ⟨(P n).1, Z (P n).1⟩).2) n0 := by
    have h : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (fun x => (e ⟨x, Z x⟩).2) (P n0).1 :=
      (Bundle.contMDiffAt_section (IB := 𝓘(ℝ, E)) (F := E)
        (E := (TangentSpace 𝓘(ℝ, E) : X → Type _)) Z (P n0).1).mp (hZ (P n0).1)
    exact ContMDiffAt.comp (f := fun n => (P n).1) (g := fun x => (e ⟨x, Z x⟩).2) n0 h hP'.1
  refine (hP'.2.add (hs.smul hZ')).congr_of_eventuallyEq ?_
  filter_upwards [hb] with n hn
  have h1 := (e.linear ℝ hn).map_add (P n).2 (s n • Z (P n).1)
  have h2 := (e.linear ℝ hn).map_smul (s n) (Z (P n).1)
  exact h1.trans (congrArg ((e ⟨(P n).1, (P n).2⟩).2 + ·) h2)

end Sections

variable (M : GW.ClosedSymplectic E X) [FiniteDimensional ℝ E]

/-- The symplectic form evaluated on two smooth maps into the tangent bundle over the same
base map is smooth. -/
theorem contMDiffAt_omega {EN : Type} [NormedAddCommGroup EN] [NormedSpace ℝ EN] {HN : Type}
    [TopologicalSpace HN] {IN : ModelWithCorners ℝ EN HN} {N : Type}
    [TopologicalSpace N] [ChartedSpace HN N] {P : N → TangentBundle 𝓘(ℝ, E) X}
    {Q : ∀ n, TangentSpace 𝓘(ℝ, E) (P n).1} {n0 : N}
    (hP : ContMDiffAt IN 𝓘(ℝ, E).tangent ∞ P n0)
    (hQ : ContMDiffAt IN 𝓘(ℝ, E).tangent ∞
      (fun n => (⟨(P n).1, Q n⟩ : TangentBundle 𝓘(ℝ, E) X)) n0) :
    ContMDiffAt IN 𝓘(ℝ, ℝ) ∞ (fun n => M.symp.omega (P n).1 (P n).2 (Q n)) n0 := by
  have hP' := (Bundle.contMDiffAt_totalSpace (IB := 𝓘(ℝ, E)) (F := E)
    (E := (TangentSpace 𝓘(ℝ, E) : X → Type _)) P n0).mp hP
  have hQ' := (Bundle.contMDiffAt_totalSpace (IB := 𝓘(ℝ, E)) (F := E)
    (E := (TangentSpace 𝓘(ℝ, E) : X → Type _)) _ n0).mp hQ
  set p0 := (P n0).1 with hp0
  set c := extChartAt 𝓘(ℝ, E) p0 with hc
  set e := trivializationAt E (TangentSpace 𝓘(ℝ, E) : X → Type _) p0 with he
  set b := Module.finBasis ℝ E with hb
  set z : N → E := fun n => (e (P n)).2 with hz
  set w : N → E := fun n => (e ⟨(P n).1, Q n⟩).2 with hw
  have hzs : ContMDiffAt IN 𝓘(ℝ, E) ∞ z n0 := hP'.2
  have hws : ContMDiffAt IN 𝓘(ℝ, E) ∞ w n0 := hQ'.2
  have hco : ∀ (i : Fin (Module.finrank ℝ E)) (u : N → E),
      ContMDiffAt IN 𝓘(ℝ, E) ∞ u n0 →
      ContMDiffAt IN 𝓘(ℝ, ℝ) ∞ (fun n => b.coord i (u n)) n0 := by
    intro i u hu
    exact (LinearMap.toContinuousLinearMap (b.coord i)).contMDiff.contMDiffAt.comp n0 hu
  have hform : ∀ i j : Fin (Module.finrank ℝ E), ContMDiffAt IN 𝓘(ℝ, ℝ) ∞
      (fun n => AN.chartTwoForm 𝓘(ℝ, E) X M.symp.omega p0 (c (P n).1) (b i) (b j)) n0 := by
    intro i j
    have h1 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞
        (fun y => AN.chartTwoForm 𝓘(ℝ, E) X M.symp.omega p0 y (b i) (b j)) (c p0) := by
      have h := contMDiffOn_iff_contDiffOn.mpr (M.symp.smooth p0 (b i) (b j))
      exact h.contMDiffAt ((isOpen_extChartAt_target p0).mem_nhds (mem_extChartAt_target p0))
    have h2 : ContMDiffAt IN 𝓘(ℝ, E) ∞ (fun n => c (P n).1) n0 := by
      have h3 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ c p0 := contMDiffAt_extChartAt
      exact h3.comp n0 hP'.1
    exact h1.comp n0 h2
  have hsum : ContMDiffAt IN 𝓘(ℝ, ℝ) ∞
      (fun n => ∑ i, ∑ j, b.coord i (z n) * (b.coord j (w n) *
        AN.chartTwoForm 𝓘(ℝ, E) X M.symp.omega p0 (c (P n).1) (b i) (b j))) n0 := by
    refine contMDiffAt_finset_sum fun i _ => contMDiffAt_finset_sum fun j _ => ?_
    exact (hco i z hzs).mul ((hco j w hws).mul (hform i j))
  refine hsum.congr_of_eventuallyEq ?_
  have hsrc : ∀ᶠ n in 𝓝 n0, (P n).1 ∈ (chartAt E p0).source :=
    hP'.1.continuousAt.preimage_mem_nhds ((chartAt E p0).open_source.mem_nhds
      (mem_chart_source E p0))
  filter_upwards [hsrc] with n hn
  have hxs : (P n).1 ∈ c.source := by
    rw [hc, extChartAt_source]; exact hn
  have hy : c (P n).1 ∈ c.target := c.map_source hxs
  have hli : c.symm (c (P n).1) = (P n).1 := c.left_inv hxs
  have key : ∀ H : E, psi p0 (c (P n).1) (tangentCoordChange 𝓘(ℝ, E) (P n).1 p0 (P n).1 H) = H := by
    intro H
    have h := psi_coord p0 (c (P n).1) hy H
    rw [← hc, hli] at h
    exact h
  have hzn : psi p0 (c (P n).1) (z n) = (P n).2 := key (P n).2
  have hwn : psi p0 (c (P n).1) (w n) = Q n := key (Q n)
  have hform' : ∀ u v : E, AN.chartTwoForm 𝓘(ℝ, E) X M.symp.omega p0 (c (P n).1) u v =
      M.symp.omega (P n).1 (psi p0 (c (P n).1) u) (psi p0 (c (P n).1) v) := by
    intro u v
    have h := chart_form_eq M p0 (c (P n).1) hy u v
    rw [← hc, hli] at h
    exact h
  set B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ :=
    LinearMap.mk₂ ℝ (fun u v => AN.chartTwoForm 𝓘(ℝ, E) X M.symp.omega p0 (c (P n).1) u v)
      (fun u u' v => by simp [hform', map_add])
      (fun r u v => by simp [hform', _root_.map_smul])
      (fun u v v' => by simp [hform', map_add])
      (fun r u v => by simp [hform', _root_.map_smul]) with hBdef
  have hB : ∀ u v, B u v = AN.chartTwoForm 𝓘(ℝ, E) X M.symp.omega p0 (c (P n).1) u v :=
    fun u v => rfl
  have hex : B (z n) (w n) = ∑ i, ∑ j, b.coord i (z n) * (b.coord j (w n) * B (b i) (b j)) := by
    conv_lhs => rw [← b.sum_repr (z n), ← b.sum_repr (w n)]
    simp only [map_sum, _root_.map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
      Finset.mul_sum, Basis.coord_apply]
    first
      | (rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring)
      | exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have h1 : M.symp.omega (P n).1 (P n).2 (Q n) = B (z n) (w n) := by
    rw [hB, hform', hzn, hwn]
  rw [h1, hex]
  simp only [hB]

/-- **Shear perturbation.** A smooth vector field `Y` tangent to the levels of `f` which
vanishes near the critical points can be added to the gradient by changing `J`. -/
theorem exists_shear (J : CompatibleJ M) (f : X → ℝ)
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f) (Y : ∀ x : X, TangentSpace 𝓘(ℝ, E) x)
    (hY : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞ (fun x => (⟨x, Y x⟩ : TangentBundle 𝓘(ℝ, E) X)))
    (hdf : ∀ x, (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f x (Y x) : ℝ) = 0)
    (U : Set X) (hU : IsOpen U) (hcrit : criticalLocus E f ⊆ U) (hYU : ∀ x ∈ U, Y x = 0) :
    ∃ J' : CompatibleJ M, (∀ x, (MC.gradient J' f x : E) = (MC.gradient J f x : E) + (Y x : E)) ∧
      ∀ x, (Y x : E) = 0 → ∀ v : TangentSpace 𝓘(ℝ, E) x,
        (J'.val.ac.endo x v : E) = J.val.ac.endo x v := by
  haveI : CompleteSpace E := FiniteDimensional.complete ℝ E
  obtain ⟨Ω, hΩ⟩ : ∃ Ω : X → LinearMap.BilinForm ℝ E, Ω = fun x => M.symp.omega x := ⟨_, rfl⟩
  obtain ⟨Jx, hJx⟩ : ∃ Jx : X → (E →L[ℝ] E), Jx = fun x => J.val.ac.endo x := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a : X → E, a = fun x => AN.hamiltonianField M.symp f x := ⟨_, rfl⟩
  obtain ⟨Y', hY'⟩ : ∃ Y' : X → E, Y' = fun x => Y x := ⟨_, rfl⟩
  have hJsq : ∀ x v, Jx x (Jx x v) = -v := fun x v => by
    rw [hJx]; exact J.val.ac.sq x v
  have hΩadd : ∀ x u v w, Ω x (u + v) w = Ω x u w + Ω x v w := fun x u v w => by
    rw [map_add]; rfl
  have hΩadd' : ∀ x u v w, Ω x u (v + w) = Ω x u v + Ω x u w := fun x u v w => map_add _ _ _
  have hΩsmul : ∀ x (r : ℝ) u w, Ω x (r • u) w = r * Ω x u w := fun x r u w => by
    rw [_root_.map_smul]; rfl
  have hΩsmul' : ∀ x (r : ℝ) u w, Ω x u (r • w) = r * Ω x u w := fun x r u w =>
    _root_.map_smul _ _ _
  have hskew : ∀ x v w, Ω x v w = -Ω x w v := fun x v w => by
    rw [hΩ]; exact M.symp.skew x v w
  have hself : ∀ x v, Ω x v v = 0 := fun x v => by
    have := hskew x v v; linarith
  have haY : ∀ x, Ω x (a x) (Y' x) = 0 := fun x => by
    rw [hΩ, ha, hY']
    exact (AN.hamiltonianField_spec M.symp f x (Y x)).trans (hdf x)
  have hYa : ∀ x, Ω x (Y' x) (a x) = 0 := fun x => by
    rw [hskew, haY, neg_zero]
  obtain ⟨Nf, hNf⟩ : ∃ Nf : X → ℝ, Nf = fun x => Ω x (a x) (Jx x (a x)) := ⟨_, rfl⟩
  have hgrad : ∀ x, (MC.gradient J f x : E) = Jx x (a x) := fun x => by
    rw [hJx, ha]; rfl
  have haU : ∀ x, a x = 0 → x ∈ U := by
    intro x hx
    refine hcrit ((mem_criticalLocus_iff M J f hf x).mpr ?_)
    have h : (MC.gradient J f x : E) = 0 := by rw [hgrad, hx, map_zero]
    exact h
  have hNpos : ∀ x, a x ≠ 0 → 0 < Nf x := by
    intro x hx
    rw [hNf, hΩ, hJx]
    exact J.property.1 x (a x) hx
  have hYU' : ∀ x ∈ U, Y' x = 0 := fun x hx => by rw [hY']; exact hYU x hx
  have hN0 : ∀ x, Y' x ≠ 0 → Nf x ≠ 0 := by
    intro x hx
    exact (hNpos x fun h => hx (hYU' x (haU x h))).ne'
  obtain ⟨cf, hcf⟩ : ∃ cf : X → E →ₗ[ℝ] ℝ, cf = fun x => (Nf x)⁻¹ • Ω x (a x) := ⟨_, rfl⟩
  obtain ⟨αf, hαf⟩ : ∃ αf : X → E →ₗ[ℝ] ℝ, αf = fun x => (Nf x)⁻¹ • Ω x (Y' x) -
      (Ω x (Y' x) (Jx x (a x)) / Nf x ^ 2) • Ω x (a x) := ⟨_, rfl⟩
  have hcfv : ∀ x v, cf x v = (Nf x)⁻¹ * Ω x (a x) v := fun x v => by rw [hcf]; rfl
  have hαfv : ∀ x v, αf x v = (Nf x)⁻¹ * Ω x (Y' x) v -
      (Ω x (Y' x) (Jx x (a x)) / Nf x ^ 2) * Ω x (a x) v := fun x v => by rw [hαf]; rfl
  obtain ⟨B, hBdef⟩ : ∃ B : X → E →ₗ[ℝ] E,
      B = fun x => (cf x).smulRight (Y' x) + (αf x).smulRight (a x) := ⟨_, rfl⟩
  have hB : ∀ x v, B x v = cf x v • Y' x + αf x v • a x := fun x v => by rw [hBdef]; rfl
  have hB0 : ∀ x, Y' x = 0 → ∀ v, B x v = 0 := by
    intro x hx v
    have h1 : αf x v = 0 := by
      rw [hαfv, hx]
      simp
    rw [hB, hx, h1, smul_zero, zero_smul, add_zero]
  have hBa : ∀ x, B x (a x) = 0 := by
    intro x
    have h1 : cf x (a x) = 0 := by rw [hcfv, hself, mul_zero]
    have h2 : αf x (a x) = 0 := by rw [hαfv, hYa, hself, mul_zero, mul_zero, sub_zero]
    rw [hB, h1, h2, zero_smul, zero_smul, add_zero]
  have hBY : ∀ x, B x (Y' x) = 0 := by
    intro x
    have h1 : cf x (Y' x) = 0 := by rw [hcfv, haY, mul_zero]
    have h2 : αf x (Y' x) = 0 := by rw [hαfv, hself, haY, mul_zero, mul_zero, sub_zero]
    rw [hB, h1, h2, zero_smul, zero_smul, add_zero]
  have hBB : ∀ x v, B x (B x v) = 0 := by
    intro x v
    rw [hB x v, map_add, _root_.map_smul, _root_.map_smul, hBY, hBa, smul_zero, smul_zero,
      add_zero]
  have hAAi : ∀ x v, (v - B x v) + B x (v - B x v) = v := by
    intro x v
    rw [map_sub, hBB, sub_zero, sub_add_cancel]
  have hsymp : ∀ x v w, Ω x (v + B x v) (w + B x w) = Ω x v w := by
    intro x v w
    by_cases hx : Y' x = 0
    · rw [hB0 x hx, hB0 x hx, add_zero, add_zero]
    have hN : Nf x ≠ 0 := hN0 x hx
    have e1 : Ω x v (Y' x) = -Ω x (Y' x) v := hskew _ _ _
    have e2 : Ω x v (a x) = -Ω x (a x) v := hskew _ _ _
    rw [hB x v, hB x w]
    simp only [hΩadd, hΩadd', hΩsmul, hΩsmul', hself, haY, hYa, e1, e2, mul_zero, add_zero,
      zero_add]
    rw [hcfv x v, hcfv x w, hαfv x v, hαfv x w]
    field_simp
    ring
  obtain ⟨J2, hJ2⟩ : ∃ J2 : X → E →ₗ[ℝ] E, ∀ x v,
      J2 x v = Jx x (v - B x v) + B x (Jx x (v - B x v)) :=
    ⟨fun x => (LinearMap.id + B x) ∘ₗ (Jx x).toLinearMap ∘ₗ (LinearMap.id - B x),
      fun x v => rfl⟩
  have hsq : ∀ x v, J2 x (J2 x v) = -v := by
    intro x v
    have h1 : J2 x v - B x (J2 x v) = Jx x (v - B x v) := by
      rw [hJ2 x v, map_add, hBB, add_zero, add_sub_cancel_right]
    rw [hJ2 x (J2 x v), h1, hJsq, map_neg, ← neg_add]
    rw [neg_inj]
    have h2 := hAAi x v
    rwa [map_sub, hBB, sub_zero] at h2 ⊢
  have hsymp' : ∀ x v w, Ω x (v - B x v) (w - B x w) = Ω x v w := by
    intro x v w
    have h := hsymp x (v - B x v) (w - B x w)
    rw [hAAi, hAAi] at h
    exact h.symm
  have hcompat : ∀ x v w, Ω x (J2 x v) (J2 x w) = Ω x v w := by
    intro x v w
    rw [hJ2, hJ2, hsymp]
    have h : Ω x (Jx x (v - B x v)) (Jx x (w - B x w)) = Ω x (v - B x v) (w - B x w) := by
      rw [hΩ, hJx]
      exact J.property.2 x _ _
    rw [h, hsymp']
  have htame : ∀ x v, v ≠ 0 → 0 < Ω x v (J2 x v) := by
    intro x v hv
    have h0 : v - B x v ≠ 0 := by
      intro h
      apply hv
      have h2 := hAAi x v
      rw [h, map_zero, add_zero] at h2
      exact h2.symm
    have h := hsymp x (v - B x v) (Jx x (v - B x v))
    rw [hAAi] at h
    rw [hJ2, h, hΩ, hJx]
    exact J.property.1 x _ h0
  -- smoothness of the shear and its inverse
  have haS : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞
      (fun x => (⟨x, a x⟩ : TangentBundle 𝓘(ℝ, E) X)) := by
    rw [ha]; exact contMDiff_hamiltonian M f hf
  have hYS : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞
      (fun x => (⟨x, Y' x⟩ : TangentBundle 𝓘(ℝ, E) X)) := by
    rw [hY']; exact hY
  have hJaS : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞
      (fun x => (⟨x, Jx x (a x)⟩ : TangentBundle 𝓘(ℝ, E) X)) := by
    rw [hJx, ha]
    exact J.val.ac.smooth (fun x => AN.hamiltonianField M.symp f x)
      (contMDiff_hamiltonian M f hf)
  have hNs : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ Nf := by
    intro x
    rw [hNf, hΩ]
    exact contMDiffAt_omega M (P := fun x => (⟨x, a x⟩ : TangentBundle 𝓘(ℝ, E) X))
      (Q := fun x => Jx x (a x)) (haS x) (hJaS x)
  have hYJs : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (fun x => Ω x (Y' x) (Jx x (a x))) := by
    intro x
    rw [hΩ]
    exact contMDiffAt_omega M (P := fun x => (⟨x, Y' x⟩ : TangentBundle 𝓘(ℝ, E) X))
      (Q := fun x => Jx x (a x)) (hYS x) (hJaS x)
  have hproj : ContMDiff 𝓘(ℝ, E).tangent 𝓘(ℝ, E) ∞
      (fun v : TangentBundle 𝓘(ℝ, E) X => v.1) :=
    Bundle.contMDiff_proj (TangentSpace 𝓘(ℝ, E) : X → Type _)
  have hΦ : ∀ s : ℝ, ContMDiff 𝓘(ℝ, E).tangent 𝓘(ℝ, E).tangent ∞
      (fun v : TangentBundle 𝓘(ℝ, E) X =>
        (⟨v.1, (show E from v.2) + s • B v.1 v.2⟩ : TangentBundle 𝓘(ℝ, E) X)) := by
    intro s v0
    by_cases h0 : v0.1 ∈ U
    · refine contMDiffAt_id.congr_of_eventuallyEq ?_
      filter_upwards [hproj.continuous.continuousAt.preimage_mem_nhds (hU.mem_nhds h0)] with v hv
      have h1 : B v.1 v.2 = 0 := hB0 v.1 (hYU' _ hv) v.2
      show (⟨v.1, (show E from v.2) + s • B v.1 v.2⟩ : TangentBundle 𝓘(ℝ, E) X) = v
      rw [h1, smul_zero]
      exact congrArg (fun w => (⟨v.1, w⟩ : TangentBundle 𝓘(ℝ, E) X)) (add_zero (M := E) v.2)
    have hN : Nf v0.1 ≠ 0 := (hNpos _ fun h => h0 (haU _ h)).ne'
    have hω1 : ContMDiffAt 𝓘(ℝ, E).tangent 𝓘(ℝ, ℝ) ∞ (fun v : TangentBundle 𝓘(ℝ, E) X =>
        Ω v.1 (a v.1) v.2) v0 := by
      rw [hΩ]
      exact contMDiffAt_omega M (IN := 𝓘(ℝ, E).tangent)
        (P := fun v : TangentBundle 𝓘(ℝ, E) X => (⟨v.1, a v.1⟩ : TangentBundle 𝓘(ℝ, E) X))
        (Q := fun v => v.2) ((haS v0.1).comp v0 (hproj v0)) contMDiffAt_id
    have hω2 : ContMDiffAt 𝓘(ℝ, E).tangent 𝓘(ℝ, ℝ) ∞ (fun v : TangentBundle 𝓘(ℝ, E) X =>
        Ω v.1 (Y' v.1) v.2) v0 := by
      rw [hΩ]
      exact contMDiffAt_omega M (IN := 𝓘(ℝ, E).tangent)
        (P := fun v : TangentBundle 𝓘(ℝ, E) X => (⟨v.1, Y' v.1⟩ : TangentBundle 𝓘(ℝ, E) X))
        (Q := fun v => v.2) ((hYS v0.1).comp v0 (hproj v0)) contMDiffAt_id
    have hNi : ContMDiffAt 𝓘(ℝ, E).tangent 𝓘(ℝ, ℝ) ∞
        (fun v : TangentBundle 𝓘(ℝ, E) X => (Nf v.1)⁻¹) v0 :=
      ((hNs v0.1).comp v0 (hproj v0)).inv₀ hN
    have hc1 : ContMDiffAt 𝓘(ℝ, E).tangent 𝓘(ℝ, ℝ) ∞
        (fun v : TangentBundle 𝓘(ℝ, E) X => s * cf v.1 v.2) v0 := by
      have h := (contMDiffAt_const (c := s)).mul (hNi.mul hω1)
      refine h.congr_of_eventuallyEq (Eventually.of_forall fun v => ?_)
      exact congrArg (s * ·) (hcfv v.1 v.2)
    have hα1 : ContMDiffAt 𝓘(ℝ, E).tangent 𝓘(ℝ, ℝ) ∞
        (fun v : TangentBundle 𝓘(ℝ, E) X => s * αf v.1 v.2) v0 := by
      have h := (contMDiffAt_const (c := s)).mul ((hNi.mul hω2).sub
        ((((hYJs v0.1).comp v0 (hproj v0)).mul (hNi.mul hNi)).mul hω1))
      refine h.congr_of_eventuallyEq (Eventually.of_forall fun v => ?_)
      refine congrArg (s * ·) ((hαfv v.1 v.2).trans ?_)
      simp only [Function.comp_apply, Pi.mul_apply, Pi.sub_apply, div_eq_mul_inv, sq, mul_inv]
    have h1 := contMDiffAt_add_smul (IN := 𝓘(ℝ, E).tangent) hYS
      (P := fun v : TangentBundle 𝓘(ℝ, E) X => v) contMDiffAt_id hc1
    have h2 := contMDiffAt_add_smul (IN := 𝓘(ℝ, E).tangent) haS h1 hα1
    refine h2.congr_of_eventuallyEq (Eventually.of_forall fun v => ?_)
    refine congrArg (fun w => (⟨v.1, w⟩ : TangentBundle 𝓘(ℝ, E) X)) ?_
    show (show E from v.2) + s • B v.1 v.2 =
      ((show E from v.2) + (s * cf v.1 v.2) • Y' v.1) + (s * αf v.1 v.2) • a v.1
    rw [hB, smul_add, smul_smul, smul_smul, add_assoc]
  have hJm : ContMDiff 𝓘(ℝ, E).tangent 𝓘(ℝ, E).tangent ∞
      (fun v : TangentBundle 𝓘(ℝ, E) X =>
        (⟨v.1, Jx v.1 v.2⟩ : TangentBundle 𝓘(ℝ, E) X)) := by
    rw [hJx]; exact J.val.smooth
  have hbundle : ContMDiff 𝓘(ℝ, E).tangent 𝓘(ℝ, E).tangent ∞
      (fun v : TangentBundle 𝓘(ℝ, E) X =>
        (⟨v.1, J2 v.1 v.2⟩ : TangentBundle 𝓘(ℝ, E) X)) := by
    have h := (hΦ 1).comp (hJm.comp (hΦ (-1)))
    have e : (fun v : TangentBundle 𝓘(ℝ, E) X =>
        (⟨v.1, J2 v.1 v.2⟩ : TangentBundle 𝓘(ℝ, E) X)) =
        (fun v : TangentBundle 𝓘(ℝ, E) X =>
          (⟨v.1, (show E from v.2) + (1 : ℝ) • B v.1 v.2⟩ : TangentBundle 𝓘(ℝ, E) X)) ∘
        (fun v : TangentBundle 𝓘(ℝ, E) X =>
          (⟨v.1, Jx v.1 v.2⟩ : TangentBundle 𝓘(ℝ, E) X)) ∘
        (fun v : TangentBundle 𝓘(ℝ, E) X =>
          (⟨v.1, (show E from v.2) + (-1 : ℝ) • B v.1 v.2⟩ : TangentBundle 𝓘(ℝ, E) X)) := by
      funext v
      refine congrArg (fun w => (⟨v.1, w⟩ : TangentBundle 𝓘(ℝ, E) X)) ?_
      show J2 v.1 v.2 = Jx v.1 ((show E from v.2) + (-1 : ℝ) • B v.1 v.2) +
        (1 : ℝ) • B v.1 (Jx v.1 ((show E from v.2) + (-1 : ℝ) • B v.1 v.2))
      rw [hJ2, one_smul, neg_one_smul, ← sub_eq_add_neg]
    rw [e]
    exact h
  obtain ⟨ac, hac⟩ : ∃ ac : AN.AlmostComplexStructure 𝓘(ℝ, E) X,
      ∀ x v, (ac.endo x v : E) = J2 x v := by
    refine ⟨{ manifold := inferInstance
              finite := inferInstance
              endo := fun x => (LinearMap.toContinuousLinearMap (J2 x) : E →L[ℝ] E)
              sq := fun x v => hsq x v
              smooth := fun Z hZ => ?_ }, fun x v => rfl⟩
    exact hbundle.comp hZ
  have hsm : GW.SmoothOnTangent ac := by
    have e : (fun v : TangentBundle 𝓘(ℝ, E) X =>
        (⟨v.1, ac.endo v.1 v.2⟩ : TangentBundle 𝓘(ℝ, E) X)) =
        fun v => (⟨v.1, J2 v.1 v.2⟩ : TangentBundle 𝓘(ℝ, E) X) := by
      funext v
      exact congrArg (fun w => (⟨v.1, w⟩ : TangentBundle 𝓘(ℝ, E) X)) (hac v.1 v.2)
    show ContMDiff 𝓘(ℝ, E).tangent 𝓘(ℝ, E).tangent ∞ _
    rw [e]
    exact hbundle
  have htm : M.symp.IsTamedBy ac := by
    intro x v hv
    have h := htame x v hv
    rw [hΩ] at h
    change 0 < M.symp.omega x v (ac.endo x v)
    have e : (ac.endo x v : E) = J2 x v := hac x v
    exact lt_of_lt_of_eq h (congrArg (M.symp.omega x v) e.symm)
  have hcp : M.symp.IsCompatibleWith ac := by
    refine ⟨htm, fun x v w => ?_⟩
    have h := hcompat x v w
    rw [hΩ] at h
    have e1 : (ac.endo x v : E) = J2 x v := hac x v
    have e2 : (ac.endo x w : E) = J2 x w := hac x w
    change M.symp.omega x (ac.endo x v) (ac.endo x w) = M.symp.omega x v w
    have e1' : ac.endo x v = (J2 x v : TangentSpace 𝓘(ℝ, E) x) := e1
    have e2' : ac.endo x w = (J2 x w : TangentSpace 𝓘(ℝ, E) x) := e2
    rw [e1', e2']
    exact h
  refine ⟨⟨⟨ac, hsm, htm⟩, hcp⟩, fun x => ?_, fun x hx v => ?_⟩
  · have h1 : (MC.gradient (⟨⟨ac, hsm, htm⟩, hcp⟩ : CompatibleJ M) f x : E) = J2 x (a x) := by
      have h : (MC.gradient (⟨⟨ac, hsm, htm⟩, hcp⟩ : CompatibleJ M) f x : E) =
          (ac.endo x (a x) : E) := by rw [ha]; rfl
      rw [h, hac]
    have hYx : (Y x : E) = Y' x := by rw [hY']
    rw [h1, hgrad, hYx, hJ2, hBa, sub_zero]
    congr 1
    by_cases hx : a x = 0
    · have hY0 : Y' x = 0 := hYU' x (haU x hx)
      rw [hB0 x hY0, hY0]
    have hN : Nf x ≠ 0 := (hNpos x hx).ne'
    have hNx : Ω x (a x) (Jx x (a x)) = Nf x := by rw [hNf]
    have h2 : cf x (Jx x (a x)) = 1 := by
      rw [hcfv, hNx, inv_mul_cancel₀ hN]
    have h3 : αf x (Jx x (a x)) = 0 := by
      rw [hαfv, hNx]
      field_simp
      ring
    rw [hB, h2, h3, one_smul, zero_smul, add_zero]
  · have hY0 : Y' x = 0 := by rw [hY']; exact hx
    change (ac.endo x v : E) = J.val.ac.endo x v
    rw [hac, hJ2, hB0 x hY0, hB0 x hY0, sub_zero, add_zero, hJx]
    rfl

end ImplicitAtlas.Impl.Full.MC.SmaleTransversality

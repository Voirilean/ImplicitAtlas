import ImplicitAtlas.Impl.Full.MC.BrokenPairAtlas.Slice.Local
import ImplicitAtlas.Specs.Full.MC.MorseSmale

/-!
# Index monotonicity and the level slices of Morse–Smale trajectory spaces

For a Morse–Smale pair the index drops strictly along a nonconstant gradient line from `d` to `c`
(Weber, Thm. 3.4), and the level slice of the space of points on such lines is locally
homeomorphic to Euclidean space of dimension `ind c - ind d - 1`.
-/

noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter

set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1600000

namespace ImplicitAtlas.Impl.Full.MC.BrokenPairAtlas.Slice

open ImplicitAtlas.Full ImplicitAtlas.Full.MC
open ImplicitAtlas.Impl.Full.MC.GradientFlowExistence

attribute [local instance 2000] GradientFlowExistence.t2_normed

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] {M : GW.ClosedSymplectic E X} {J : CompatibleJ M} {f : X → ℝ}

/-- The time-`T` map of the flow is a submersion. -/
theorem surj_act (F : GradientFlow J f) (T : ℝ) (x : X) (v : E) :
    ∃ u : E, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (F.act T) x u = v := by
  haveI := M.symp.manifold
  have hd1 : (1 : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top
  have e : F.act T ∘ F.act (-T) = id := funext fun y => by
    show F.act T (F.act (-T) y) = y
    rw [← F.compose, add_neg_cancel, F.initial]
  obtain ⟨y, hy⟩ : ∃ y, y = F.act T x := ⟨_, rfl⟩
  have hx : F.act (-T) y = x := by rw [hy, ← F.compose, neg_add_cancel, F.initial]
  have h := mfderiv_comp (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ, E)) (I'' := 𝓘(ℝ, E)) y
    ((contMDiff_act F T (F.act (-T) y)).mdifferentiableAt hd1)
    ((contMDiff_act F (-T) y).mdifferentiableAt hd1)
  rw [e, mfderiv_id, hx] at h
  exact ⟨_, (DFunLike.congr_fun h v).symm⟩

/-- Rank–nullity bookkeeping for a surjection onto `Fin m → ℝ`. -/
theorem finrank_ker_of_surj [FiniteDimensional ℝ E] {m : ℕ} (A : E →L[ℝ] (Fin m → ℝ))
    (hA : ∀ w, ∃ v, A v = w) :
    Module.finrank ℝ (LinearMap.ker (A : E →ₗ[ℝ] (Fin m → ℝ))) + m = Module.finrank ℝ E := by
  have h := LinearMap.finrank_range_add_finrank_ker (A : E →ₗ[ℝ] (Fin m → ℝ))
  have h1 : LinearMap.range (A : E →ₗ[ℝ] (Fin m → ℝ)) = ⊤ := LinearMap.range_eq_top.2 hA
  rw [h1, finrank_top, Module.finrank_fin_fun] at h
  omega

/-- A smooth map vanishing on a set kills the tangents of parametrisations of that set. -/
theorem comp_eq_zero_deriv {F' : Type} [NormedAddCommGroup F'] [NormedSpace ℝ F']
    {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [IsManifold 𝓘(ℝ, E) ∞ X]
    (G : X → F') (ι : P → X) (a : P)
    (hG : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, F') G (ι a))
    (hι : MDifferentiableAt 𝓘(ℝ, P) 𝓘(ℝ, E) ι a) (h0 : ∀ᶠ b in 𝓝 a, G (ι b) = 0) (u : P) :
    (show F' from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F') G (ι a) (mfderiv 𝓘(ℝ, P) 𝓘(ℝ, E) ι a u)) = 0 := by
  have h := mfderiv_comp a hG hι
  have e : G ∘ ι =ᶠ[𝓝 a] fun _ => (0 : F') := h0
  rw [e.mfderiv_eq, mfderiv_const] at h
  exact (DFunLike.congr_fun h u).symm

theorem proved :
    ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (X : Type) [TopologicalSpace X]
      [ChartedSpace E X] (M : GW.ClosedSymplectic E X) (J : CompatibleJ M) (f : X → ℝ)
      (F : GradientFlow J f), IsMorseSmale F →
      ∀ c ∈ criticalLocus E f, ∀ d ∈ criticalLocus E f, ∀ x0 : X,
        x0 ∈ stable F c → x0 ∈ unstable F d → x0 ∉ criticalLocus E f →
        morseIndex E f d < morseIndex E f c ∧
        ∃ e : PartialHomeomorph {z : X // z ∈ stable F c ∧ z ∈ unstable F d ∧ f z = f x0}
            (Fin (morseIndex E f c - morseIndex E f d - 1) → ℝ),
          ∀ h : x0 ∈ stable F c ∧ x0 ∈ unstable F d ∧ f x0 = f x0, ⟨x0, h⟩ ∈ e.source := by
  intro E _ _ X _ _ M J f F hMS c hc d hd x0 hx0c hx0d hx0
  haveI := M.compact
  haveI := M.hausdorff
  haveI := M.symp.manifold
  haveI := M.symp.finite
  haveI : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hM : IsMorse E f := hMS.1
  have hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f := hM.1
  have hd1 : (1 : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top
  haveI : IsManifold 𝓘(ℝ, E) 1 X := IsManifold.of_le (n := ∞) hd1
  -- the time reversed flow is a gradient flow of `-f`
  obtain ⟨Gf, hGf⟩ : ∃ G : GradientFlow J (fun x => -f x), G.act = fun t x => F.act (-t) x := by
    refine ⟨{ act := fun t x => F.act (-t) x
              initial := fun x => by
                show F.act (-0) x = x
                rw [neg_zero]
                exact F.initial x
              compose := fun s t x => by
                show F.act (-(s + t)) x = F.act (-s) (F.act (-t) x)
                rw [neg_add]
                exact F.compose _ _ _
              smooth := ?_
              solves := ?_ }, rfl⟩
    · have h1 : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) ∞
          (fun z : ℝ × X => (-z.1, z.2)) := (contMDiff_fst.neg).prod_mk contMDiff_snd
      exact F.smooth.comp h1
    · intro x
      have h1 : descentLine J f (fun s => F.act (-s) x) := by
        refine (descent_iff M J f _).mpr ?_
        have e : (fun t => F.act (- -t) x) = fun t => F.act t x := by
          funext t
          rw [neg_neg]
        rw [e]
        exact F.solves x
      intro s
      refine ⟨(h1 s).1, (h1 s).2.trans ?_⟩
      exact (StableManifold.gradient_neg (J := J) (f := f) _).symm
  have hncrit : d ∈ criticalLocus E (fun x => -f x) := by
    show fderiv ℝ (fun v : E => -f ((chartAt E d).symm v)) (chartAt E d d) = 0
    rw [fderiv_neg]
    have h1 : fderiv ℝ (fun v : E => f ((chartAt E d).symm v)) (chartAt E d d) = 0 := hd
    rw [h1, neg_zero]
  have hhess : ∀ p, hessian E (fun x => -f x) p = -hessian E f p := fun p => by
    unfold hessian
    have e : fderiv ℝ (fun v : E => -f ((chartAt E p).symm v)) =
        fun y => -fderiv ℝ (fun v : E => f ((chartAt E p).symm v)) y := by
      funext y
      rw [fderiv_neg]
    rw [e]
    exact fderiv_neg
  have hM' : IsMorse E (fun x => -f x) := by
    refine ⟨hf.neg, fun p hp => ?_⟩
    have hp' : p ∈ criticalLocus E f := by
      have h1 : fderiv ℝ (fun v : E => -f ((chartAt E p).symm v)) (chartAt E p p) = 0 := hp
      rw [fderiv_neg, neg_eq_zero] at h1
      exact h1
    rw [hhess]
    intro v w h
    exact hM.2 p hp' (neg_injective h)
  have hstG : ∀ y, y ∈ stable Gf d ↔ y ∈ unstable F d := fun y => by
    show Tendsto (fun t => Gf.act t y) atTop (𝓝 d) ↔ Tendsto (fun t => F.act t y) atBot (𝓝 d)
    rw [hGf]
    exact StableManifold.tendsto_reverse (fun t => F.act t y) _
  -- dimensions
  obtain ⟨hkc, hSc, -, -, -⟩ := (StableManifold.proved E X M f hM).2 J F c hc
  obtain ⟨hkd, -, hUd, -, -⟩ := (StableManifold.proved E X M f hM).2 J F d hd
  have hic : morseIndex E f c ≤ Module.finrank ℝ E := by
    obtain ⟨W, hW, -⟩ := hkc
    rw [← hW]
    exact Submodule.finrank_le W
  have hid : morseIndex E f d ≤ Module.finrank ℝ E := by
    obtain ⟨W, hW, -⟩ := hkd
    rw [← hW]
    exact Submodule.finrank_le W
  have hrev : morseIndex E (fun x => -f x) d + morseIndex E f d = Module.finrank ℝ E := by
    obtain ⟨k, m, hkm, hk, -, hm, -, -⟩ := StableManifold.half hf d hd (hM.2 d hd) F
    have h1 : morseIndex E (fun x => -f x) d = m := by
      unfold morseIndex negativeDimensions
      rw [hhess]
      exact hm
    omega
  obtain ⟨mc, hmc, Nc, Gc, hNc, hcNc, hGcs, hGciff, hGcsurj⟩ :=
    local_defining (M := M) (J := J) hM c hc F
  obtain ⟨md, hmd, Nd, Gd, hNd, hdNd, hGds, hGdiff, hGdsurj⟩ :=
    local_defining (M := M) (J := J) hM' d hncrit Gf
  have hmd' : md = morseIndex E f d := by omega
  -- times at which the trajectory is close to its ends
  obtain ⟨T, hT⟩ : ∃ T, F.act T x0 ∈ Nc := (hx0c.eventually (hNc.mem_nhds hcNc)).exists
  obtain ⟨T', hT'⟩ : ∃ T', Gf.act T' x0 ∈ Nd :=
    (((hstG x0).2 hx0d).eventually (hNd.mem_nhds hdNd)).exists
  obtain ⟨N, hNdef⟩ : ∃ N : Set X, N = F.act T ⁻¹' Nc ∩ Gf.act T' ⁻¹' Nd := ⟨_, rfl⟩
  have hNo : IsOpen N := hNdef ▸ (hNc.preimage (contMDiff_act F T).continuous).inter
    (hNd.preimage (contMDiff_act Gf T').continuous)
  have hx0N : x0 ∈ N := by
    rw [hNdef]
    exact ⟨hT, hT'⟩
  have hN1 : N ⊆ F.act T ⁻¹' Nc := hNdef ▸ inter_subset_left
  have hN2 : N ⊆ Gf.act T' ⁻¹' Nd := hNdef ▸ inter_subset_right
  obtain ⟨P1, hP1⟩ : ∃ P : X → (Fin mc → ℝ), P = Gc ∘ F.act T := ⟨_, rfl⟩
  obtain ⟨P2, hP2⟩ : ∃ P : X → (Fin md → ℝ), P = Gd ∘ Gf.act T' := ⟨_, rfl⟩
  have hiff1 : ∀ y ∈ N, y ∈ stable F c ↔ P1 y = 0 := fun y hy => by
    rw [hP1, ← stable_act F c y T]
    exact hGciff _ (hN1 hy)
  have hiff2 : ∀ y ∈ N, y ∈ unstable F d ↔ P2 y = 0 := fun y hy => by
    rw [hP2, ← hstG y, ← stable_act Gf d y T']
    exact hGdiff _ (hN2 hy)
  have hP1s : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, Fin mc → ℝ) ∞ P1 N := by
    rw [hP1]
    exact hGcs.comp (contMDiff_act F T).contMDiffOn hN1
  have hP2s : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, Fin md → ℝ) ∞ P2 N := by
    rw [hP2]
    exact hGds.comp (contMDiff_act Gf T').contMDiffOn hN2
  have hP1d : ∀ y ∈ N, MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, Fin mc → ℝ) P1 y := fun y hy =>
    (hP1s.contMDiffAt (hNo.mem_nhds hy)).mdifferentiableAt hd1
  have hP2d : ∀ y ∈ N, MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, Fin md → ℝ) P2 y := fun y hy =>
    (hP2s.contMDiffAt (hNo.mem_nhds hy)).mdifferentiableAt hd1
  have hfd : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f x0 := (hf x0).mdifferentiableAt hd1
  obtain ⟨A1, hA1⟩ : ∃ A : E →L[ℝ] (Fin mc → ℝ),
      A = mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Fin mc → ℝ) P1 x0 := ⟨_, rfl⟩
  obtain ⟨A2, hA2⟩ : ∃ A : E →L[ℝ] (Fin md → ℝ),
      A = mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Fin md → ℝ) P2 x0 := ⟨_, rfl⟩
  obtain ⟨A3, hA3⟩ : ∃ A : E →L[ℝ] ℝ, A = mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f x0 := ⟨_, rfl⟩
  have hA1s : ∀ w, ∃ v, A1 v = w := by
    intro w
    have hz : F.act T x0 ∈ Nc := hT
    have hGd' : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, Fin mc → ℝ) Gc (F.act T x0) :=
      (hGcs.contMDiffAt (hNc.mem_nhds hz)).mdifferentiableAt hd1
    obtain ⟨u', hu'⟩ := hGcsurj _ hz w
    obtain ⟨u, hu⟩ := surj_act F T x0 (show E from u')
    have h := mfderiv_comp x0 hGd' ((contMDiff_act F T x0).mdifferentiableAt hd1)
    rw [← hP1] at h
    refine ⟨u, ?_⟩
    rw [hA1, h]
    show mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Fin mc → ℝ) Gc (F.act T x0)
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (F.act T) x0 u) = w
    rw [hu]
    exact hu'
  have hA2s : ∀ w, ∃ v, A2 v = w := by
    intro w
    have hz : Gf.act T' x0 ∈ Nd := hT'
    have hGd' : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, Fin md → ℝ) Gd (Gf.act T' x0) :=
      (hGds.contMDiffAt (hNd.mem_nhds hz)).mdifferentiableAt hd1
    obtain ⟨u', hu'⟩ := hGdsurj _ hz w
    obtain ⟨u, hu⟩ := surj_act Gf T' x0 (show E from u')
    have h := mfderiv_comp x0 hGd' ((contMDiff_act Gf T' x0).mdifferentiableAt hd1)
    rw [← hP2] at h
    refine ⟨u, ?_⟩
    rw [hA2, h]
    show mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Fin md → ℝ) Gd (Gf.act T' x0)
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (Gf.act T') x0 u) = w
    rw [hu]
    exact hu'
  have hker1 := finrank_ker_of_surj A1 hA1s
  have hker2 := finrank_ker_of_surj A2 hA2s
  obtain ⟨S, hSdef⟩ : ∃ S : Submodule ℝ E, S = LinearMap.ker (A1 : E →ₗ[ℝ] (Fin mc → ℝ)) :=
    ⟨_, rfl⟩
  obtain ⟨U, hUdef⟩ : ∃ U : Submodule ℝ E, U = LinearMap.ker (A2 : E →ₗ[ℝ] (Fin md → ℝ)) :=
    ⟨_, rfl⟩
  have hSdim : Module.finrank ℝ S = morseIndex E f c := by
    rw [hSdef]
    omega
  have hUdim : Module.finrank ℝ U = Module.finrank ℝ E - morseIndex E f d := by
    rw [hUdef]
    omega
  -- the kernels are the tangent spaces of the leaves
  have hStan : (leafTangent F atTop x0 : Submodule ℝ E) = S := by
    obtain ⟨ι, hιs, -, hιr, hι⟩ := hSc
    obtain ⟨a0, ha0⟩ : x0 ∈ Set.range ι := by
      rw [hιr]
      exact hx0c
    have h := hι a0
    change Function.Injective (mfderiv 𝓘(ℝ, Fin (morseIndex E f c) → ℝ) 𝓘(ℝ, E) ι a0).toLinearMap ∧
      LinearMap.range (mfderiv 𝓘(ℝ, Fin (morseIndex E f c) → ℝ) 𝓘(ℝ, E) ι a0).toLinearMap =
        leafTangent F atTop (ι a0) ∧ _ at h
    obtain ⟨hinj, hran, -⟩ := h
    obtain ⟨D, hD⟩ : ∃ D : (Fin (morseIndex E f c) → ℝ) →ₗ[ℝ] E,
        D = (mfderiv 𝓘(ℝ, Fin (morseIndex E f c) → ℝ) 𝓘(ℝ, E) ι a0).toLinearMap := ⟨_, rfl⟩
    have hDinj : Function.Injective D := hD ▸ hinj
    have h1 : (leafTangent F atTop x0 : Submodule ℝ E) = LinearMap.range D := by
      rw [← ha0, hD]
      exact hran.symm
    have h2 : LinearMap.range D ≤ S := by
      rintro _ ⟨u, rfl⟩
      rw [hSdef]
      show A1 (D u) = 0
      have h3 : ∀ᶠ b in 𝓝 a0, P1 (ι b) = 0 := by
        have h4 : ∀ᶠ b in 𝓝 a0, ι b ∈ N :=
          hιs.continuous.continuousAt.eventually_mem (hNo.mem_nhds (ha0.symm ▸ hx0N))
        filter_upwards [h4] with b hb
        exact (hiff1 _ hb).1 (hιr ▸ mem_range_self b)
      have h5 := comp_eq_zero_deriv P1 ι a0 (hP1d _ (ha0.symm ▸ hx0N))
        ((hιs a0).mdifferentiableAt hd1) h3 u
      rw [ha0] at h5
      rw [hA1, hD]
      exact h5
    rw [h1]
    refine Submodule.eq_of_le_of_finrank_eq h2 ?_
    rw [LinearMap.finrank_range_of_inj hDinj, Module.finrank_fin_fun, hSdim]
  have hUtan : (leafTangent F atBot x0 : Submodule ℝ E) = U := by
    obtain ⟨ι, hιs, -, hιr, hι⟩ := hUd
    obtain ⟨a0, ha0⟩ : x0 ∈ Set.range ι := by
      rw [hιr]
      exact hx0d
    have h := hι a0
    change Function.Injective (mfderiv
        𝓘(ℝ, Fin (Module.finrank ℝ E - morseIndex E f d) → ℝ) 𝓘(ℝ, E) ι a0).toLinearMap ∧
      LinearMap.range (mfderiv
        𝓘(ℝ, Fin (Module.finrank ℝ E - morseIndex E f d) → ℝ) 𝓘(ℝ, E) ι a0).toLinearMap =
        leafTangent F atBot (ι a0) ∧ _ at h
    obtain ⟨hinj, hran, -⟩ := h
    obtain ⟨D, hD⟩ : ∃ D : (Fin (Module.finrank ℝ E - morseIndex E f d) → ℝ) →ₗ[ℝ] E,
        D = (mfderiv 𝓘(ℝ, Fin (Module.finrank ℝ E - morseIndex E f d) → ℝ) 𝓘(ℝ, E)
          ι a0).toLinearMap := ⟨_, rfl⟩
    have hDinj : Function.Injective D := hD ▸ hinj
    have h1 : (leafTangent F atBot x0 : Submodule ℝ E) = LinearMap.range D := by
      rw [← ha0, hD]
      exact hran.symm
    have h2 : LinearMap.range D ≤ U := by
      rintro _ ⟨u, rfl⟩
      rw [hUdef]
      show A2 (D u) = 0
      have h3 : ∀ᶠ b in 𝓝 a0, P2 (ι b) = 0 := by
        have h4 : ∀ᶠ b in 𝓝 a0, ι b ∈ N :=
          hιs.continuous.continuousAt.eventually_mem (hNo.mem_nhds (ha0.symm ▸ hx0N))
        filter_upwards [h4] with b hb
        exact (hiff2 _ hb).1 (hιr ▸ mem_range_self b)
      have h5 := comp_eq_zero_deriv P2 ι a0 (hP2d _ (ha0.symm ▸ hx0N))
        ((hιs a0).mdifferentiableAt hd1) h3 u
      rw [ha0] at h5
      rw [hA2, hD]
      exact h5
    rw [h1]
    refine Submodule.eq_of_le_of_finrank_eq h2 ?_
    rw [LinearMap.finrank_range_of_inj hDinj, Module.finrank_fin_fun, hUdim]
  have htrans : U ⊔ S = ⊤ := by
    have h : (leafTangent F atBot x0 : Submodule ℝ E) ⊔ (leafTangent F atTop x0 : Submodule ℝ E)
        = ⊤ := hMS.2 d hd c hc x0 ⟨hx0d, hx0c⟩
    rwa [hUtan, hStan] at h
  -- the velocity of the trajectory
  obtain ⟨v0, hv0⟩ : ∃ v : E, v = MC.gradient J f x0 := ⟨_, rfl⟩
  have hv0ne : v0 ≠ 0 := fun h =>
    hx0 ((mem_criticalLocus_iff M J f hf x0).2 (hv0.symm.trans h))
  have hcurve : ∀ {F' : Type} [NormedAddCommGroup F'] [NormedSpace ℝ F'] (P : X → F'),
      MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, F') P x0 → (∀ᶠ s in 𝓝 (0 : ℝ), P (F.act s x0) = 0) →
      (show F' from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F') P x0 v0) = 0 := by
    intro F' _ _ P hP h0
    have h1 := F.solves x0 0
    have hP' : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, F') P (F.act 0 x0) := by rwa [F.initial]
    have h2 := comp_eq_zero_deriv P (fun s => F.act s x0) 0 hP' h1.1 h0 (1 : ℝ)
    rw [h1.2] at h2
    have key : ∀ q : X, q = x0 →
        (show F' from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F') P q (MC.gradient J f q)) =
          (show F' from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F') P x0 v0) := by
      rintro q rfl
      rw [hv0]
    exact (key _ (F.initial x0)).symm.trans h2
  have hflow : ∀ᶠ s in 𝓝 (0 : ℝ), F.act s x0 ∈ N := by
    refine (continuous_curve F x0).continuousAt.eventually_mem (hNo.mem_nhds ?_)
    rw [F.initial]
    exact hx0N
  have hv1 : A1 v0 = 0 := by
    rw [hA1]
    refine hcurve P1 (hP1d _ hx0N) ?_
    filter_upwards [hflow] with s hs
    exact (hiff1 _ hs).1 ((stable_act F c x0 s).2 hx0c)
  have hv2 : A2 v0 = 0 := by
    rw [hA2]
    refine hcurve P2 (hP2d _ hx0N) ?_
    filter_upwards [hflow] with s hs
    refine (hiff2 _ hs).1 ((hstG _).1 ?_)
    have h1 : F.act s x0 = Gf.act (-s) x0 := by
      rw [hGf]
      show F.act s x0 = F.act (- -s) x0
      rw [neg_neg]
    rw [h1]
    exact (stable_act Gf d x0 (-s)).2 ((hstG x0).2 hx0d)
  have hv3 : 0 < A3 v0 := by
    have h1 : metric J x0 (MC.gradient J f x0) v0 = A3 v0 := by
      rw [hA3]
      exact gradient_spec J f x0 v0
    have h2 : 0 < metric J x0 v0 v0 := metric_pos J x0 v0 hv0ne
    have h3 : metric J x0 v0 v0 = A3 v0 := by
      rw [← h1, ← hv0]
    linarith
  have hv0m : v0 ∈ S ⊓ U := by
    refine ⟨?_, ?_⟩
    · rw [hSdef]
      exact hv1
    · rw [hUdef]
      exact hv2
  have hinf : Module.finrank ℝ ↥(S ⊓ U) + morseIndex E f d = morseIndex E f c := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq S U
    rw [sup_comm, htrans, finrank_top, hSdim, hUdim] at h
    omega
  have hpos : 0 < Module.finrank ℝ ↥(S ⊓ U) := by
    refine Module.finrank_pos_iff_exists_ne_zero.2 ⟨⟨v0, hv0m⟩, fun h => hv0ne ?_⟩
    exact congrArg Subtype.val h
  have hlt : morseIndex E f d < morseIndex E f c := by omega
  refine ⟨hlt, ?_⟩
  -- the defining map of the level slice
  obtain ⟨L, hLdef⟩ : ∃ L : E →L[ℝ] (Fin mc → ℝ) × (Fin md → ℝ) × ℝ, L = A1.prod (A2.prod A3) :=
    ⟨_, rfl⟩
  have hkerL : Module.finrank ℝ (LinearMap.ker (L : E →ₗ[ℝ] (Fin mc → ℝ) × (Fin md → ℝ) × ℝ)) =
      morseIndex E f c - morseIndex E f d - 1 := by
    obtain ⟨B, hB⟩ : ∃ B : ↥(S ⊓ U) →ₗ[ℝ] ℝ, B = (A3 : E →ₗ[ℝ] ℝ).domRestrict (S ⊓ U) :=
      ⟨_, rfl⟩
    have hBs : LinearMap.range B = ⊤ := by
      refine LinearMap.range_eq_top.2 fun r => ⟨(r / A3 v0) • ⟨v0, hv0m⟩, ?_⟩
      rw [map_smul, hB]
      show (r / A3 v0) * A3 v0 = r
      exact div_mul_cancel₀ r hv3.ne'
    have h := LinearMap.finrank_range_add_finrank_ker B
    rw [hBs, finrank_top, Module.finrank_self] at h
    have e : (LinearMap.ker B).map (S ⊓ U).subtype =
        LinearMap.ker (L : E →ₗ[ℝ] (Fin mc → ℝ) × (Fin md → ℝ) × ℝ) := by
      ext v
      constructor
      · rintro ⟨⟨u, hu⟩, hu3, rfl⟩
        have hu1 : A1 u = 0 := by
          have := hu.1
          rw [hSdef] at this
          exact this
        have hu2 : A2 u = 0 := by
          have := hu.2
          rw [hUdef] at this
          exact this
        have hu3' : A3 u = 0 := by
          rw [hB] at hu3
          exact hu3
        show L u = 0
        rw [hLdef]
        show (A1 u, A2 u, A3 u) = 0
        rw [hu1, hu2, hu3']
        rfl
      · intro hv
        have hv' : (A1 v, A2 v, A3 v) = (0 : (Fin mc → ℝ) × (Fin md → ℝ) × ℝ) := by
          have : L v = 0 := hv
          rw [hLdef] at this
          exact this
        have h1 : A1 v = 0 := congrArg Prod.fst hv'
        have h2 : A2 v = 0 := congrArg (fun z => z.2.1) hv'
        have h3 : A3 v = 0 := congrArg (fun z => z.2.2) hv'
        have hmem : v ∈ S ⊓ U := by
          refine ⟨?_, ?_⟩
          · rw [hSdef]
            exact h1
          · rw [hUdef]
            exact h2
        refine ⟨⟨v, hmem⟩, ?_, rfl⟩
        show B ⟨v, hmem⟩ = 0
        rw [hB]
        exact h3
    rw [← e, Submodule.finrank_map_subtype_eq]
    omega
  have hLs : LinearMap.range (L : E →ₗ[ℝ] (Fin mc → ℝ) × (Fin md → ℝ) × ℝ) = ⊤ := by
    refine Submodule.eq_top_of_finrank_eq ?_
    have h := LinearMap.finrank_range_add_finrank_ker
      (L : E →ₗ[ℝ] (Fin mc → ℝ) × (Fin md → ℝ) × ℝ)
    rw [hkerL] at h
    rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_fin_fun, Module.finrank_fin_fun,
      Module.finrank_self]
    omega
  -- in the chart at `x0`
  obtain ⟨y0, hy0def⟩ : ∃ y0, y0 = extChartAt 𝓘(ℝ, E) x0 x0 := ⟨_, rfl⟩
  have hopen : IsOpen (extChartAt 𝓘(ℝ, E) x0).target := isOpen_extChartAt_target x0
  have hsrc : ∀ x, x ∈ (chartAt E x0).source → x ∈ (extChartAt 𝓘(ℝ, E) x0).source := fun x hx => by
    rwa [extChartAt_source]
  obtain ⟨V, hVdef⟩ : ∃ V : Set E, V = (extChartAt 𝓘(ℝ, E) x0).target ∩
      (extChartAt 𝓘(ℝ, E) x0).symm ⁻¹' N := ⟨_, rfl⟩
  have hVo : IsOpen V := hVdef ▸
    (continuousOn_extChartAt_symm x0).isOpen_inter_preimage hopen hNo
  have hφ0 : (extChartAt 𝓘(ℝ, E) x0).symm y0 = x0 := by
    rw [hy0def]
    exact (extChartAt 𝓘(ℝ, E) x0).left_inv (mem_extChartAt_source x0)
  have hy0V : y0 ∈ V := by
    rw [hVdef]
    refine ⟨?_, ?_⟩
    · rw [hy0def]
      exact mem_extChartAt_target x0
    · show (extChartAt 𝓘(ℝ, E) x0).symm y0 ∈ N
      rw [hφ0]
      exact hx0N
  have hchart : ∀ {F' : Type} [NormedAddCommGroup F'] [NormedSpace ℝ F'] (P : X → F'),
      ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, F') ∞ P N →
      HasStrictFDerivAt (fun y => P ((extChartAt 𝓘(ℝ, E) x0).symm y))
        (show E →L[ℝ] F' from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F') P x0) y0 := by
    intro F' _ _ P hP
    have h1 : ContDiffOn ℝ ∞ (P ∘ (extChartAt 𝓘(ℝ, E) x0).symm) V := by
      refine contMDiffOn_iff_contDiffOn.mp (hP.comp
        ((contMDiffOn_extChartAt_symm (n := ∞) x0).mono (hVdef ▸ inter_subset_left)) ?_)
      intro y hy
      rw [hVdef] at hy
      exact hy.2
    have h2 := (h1.contDiffAt (hVo.mem_nhds hy0V)).hasStrictFDerivAt hd1
    have h3 : (show E →L[ℝ] F' from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F') P x0) =
        fderiv ℝ (P ∘ (extChartAt 𝓘(ℝ, E) x0).symm) y0 := by
      have h4 : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, F') P x0 :=
        (hP.contMDiffAt (hNo.mem_nhds hx0N)).mdifferentiableAt hd1
      rw [h4.mfderiv, ModelWithCorners.range_eq_univ, fderivWithin_univ, hy0def]
      rfl
    rw [h3]
    exact h2
  obtain ⟨Ψ, hΨdef⟩ : ∃ Ψ : E → (Fin mc → ℝ) × (Fin md → ℝ) × ℝ,
      Ψ = fun y => (P1 ((extChartAt 𝓘(ℝ, E) x0).symm y), P2 ((extChartAt 𝓘(ℝ, E) x0).symm y),
        f ((extChartAt 𝓘(ℝ, E) x0).symm y) - f x0) := ⟨_, rfl⟩
  have hΨ : HasStrictFDerivAt Ψ L y0 := by
    have h1 := hchart P1 hP1s
    have h2 := hchart P2 hP2s
    have h3 := hchart f hf.contMDiffOn
    have h1' : HasStrictFDerivAt (fun y => P1 ((extChartAt 𝓘(ℝ, E) x0).symm y)) A1 y0 :=
      hA1 ▸ h1
    have h2' : HasStrictFDerivAt (fun y => P2 ((extChartAt 𝓘(ℝ, E) x0).symm y)) A2 y0 :=
      hA2 ▸ h2
    have h3' : HasStrictFDerivAt (fun y => f ((extChartAt 𝓘(ℝ, E) x0).symm y)) A3 y0 :=
      hA3 ▸ h3
    rw [hΨdef, hLdef]
    exact h1'.prod (h2'.prod (h3'.sub_const (f x0)))
  -- the implicit function theorem
  obtain ⟨H, hHfst, hHsrc⟩ : ∃ H : PartialHomeomorph E
      (((Fin mc → ℝ) × (Fin md → ℝ) × ℝ) ×
        ↥(LinearMap.ker (L : E →ₗ[ℝ] (Fin mc → ℝ) × (Fin md → ℝ) × ℝ))),
      (∀ y, (H y).1 = Ψ y) ∧ y0 ∈ H.source :=
    ⟨hΨ.implicitToPartialHomeomorph Ψ L hLs,
      fun y => hΨ.implicitToPartialHomeomorph_fst hLs y,
      hΨ.mem_implicitToPartialHomeomorph_source hLs⟩
  obtain ⟨K⟩ : Nonempty (↥(LinearMap.ker (L : E →ₗ[ℝ] (Fin mc → ℝ) × (Fin md → ℝ) × ℝ))
      ≃L[ℝ] (Fin (morseIndex E f c - morseIndex E f d - 1) → ℝ)) :=
    ⟨ContinuousLinearEquiv.ofFinrankEq (by rw [hkerL, Module.finrank_fin_fun])⟩
  have hzero : ∀ z : {z : X // z ∈ stable F c ∧ z ∈ unstable F d ∧ f z = f x0},
      z.1 ∈ (chartAt E x0).source → z.1 ∈ N →
      H (extChartAt 𝓘(ℝ, E) x0 z.1) = (0, (H (extChartAt 𝓘(ℝ, E) x0 z.1)).2) ∧
        extChartAt 𝓘(ℝ, E) x0 z.1 ∈ V ∧
        (extChartAt 𝓘(ℝ, E) x0).symm (extChartAt 𝓘(ℝ, E) x0 z.1) = z.1 := by
    intro z hz hzN
    have hback := (extChartAt 𝓘(ℝ, E) x0).left_inv (hsrc _ hz)
    refine ⟨Prod.ext ?_ rfl, ?_, hback⟩
    · show (H (extChartAt 𝓘(ℝ, E) x0 z.1)).1 = 0
      rw [hHfst, hΨdef]
      show (P1 _, P2 _, f _ - f x0) = 0
      rw [hback, (hiff1 _ hzN).1 z.2.1, (hiff2 _ hzN).1 z.2.2.1, z.2.2.2, sub_self]
      rfl
    · rw [hVdef]
      refine ⟨(extChartAt 𝓘(ℝ, E) x0).map_source (hsrc _ hz), ?_⟩
      show (extChartAt 𝓘(ℝ, E) x0).symm (extChartAt 𝓘(ℝ, E) x0 z.1) ∈ N
      rw [hback]
      exact hzN
  obtain ⟨g, hg⟩ : ∃ g : (Fin (morseIndex E f c - morseIndex E f d - 1) → ℝ) →
      ((Fin mc → ℝ) × (Fin md → ℝ) × ℝ) ×
        ↥(LinearMap.ker (L : E →ₗ[ℝ] (Fin mc → ℝ) × (Fin md → ℝ) × ℝ)),
      g = fun w => (0, K.symm w) := ⟨_, rfl⟩
  have hgc : Continuous g := hg ▸ continuous_const.prod_mk K.symm.continuous
  obtain ⟨Tg, hTg⟩ : ∃ Tg : Set (Fin (morseIndex E f c - morseIndex E f d - 1) → ℝ),
      Tg = g ⁻¹' (H.target ∩ H.symm ⁻¹' V) := ⟨_, rfl⟩
  have hTmem : ∀ w ∈ Tg,
      (extChartAt 𝓘(ℝ, E) x0).symm (H.symm (g w)) ∈ (chartAt E x0).source ∧
      (extChartAt 𝓘(ℝ, E) x0).symm (H.symm (g w)) ∈ N ∧
      extChartAt 𝓘(ℝ, E) x0 ((extChartAt 𝓘(ℝ, E) x0).symm (H.symm (g w))) = H.symm (g w) ∧
      (extChartAt 𝓘(ℝ, E) x0).symm (H.symm (g w)) ∈ stable F c ∧
      (extChartAt 𝓘(ℝ, E) x0).symm (H.symm (g w)) ∈ unstable F d ∧
      f ((extChartAt 𝓘(ℝ, E) x0).symm (H.symm (g w))) = f x0 := by
    intro w hw
    rw [hTg] at hw
    obtain ⟨hw1, hw2⟩ := hw
    have hyV : H.symm (g w) ∈ V := hw2
    rw [hVdef] at hyV
    obtain ⟨hyt, hyN⟩ := hyV
    have hyN' : (extChartAt 𝓘(ℝ, E) x0).symm (H.symm (g w)) ∈ N := hyN
    have hΨ0 : Ψ (H.symm (g w)) = 0 := by
      rw [← hHfst, H.right_inv hw1, hg]
    rw [hΨdef] at hΨ0
    have h1 : P1 ((extChartAt 𝓘(ℝ, E) x0).symm (H.symm (g w))) = 0 := congrArg Prod.fst hΨ0
    have h2 : P2 ((extChartAt 𝓘(ℝ, E) x0).symm (H.symm (g w))) = 0 :=
      congrArg (fun z => z.2.1) hΨ0
    have h3 : f ((extChartAt 𝓘(ℝ, E) x0).symm (H.symm (g w))) - f x0 = 0 :=
      congrArg (fun z => z.2.2) hΨ0
    refine ⟨?_, hyN', (extChartAt 𝓘(ℝ, E) x0).right_inv hyt, (hiff1 _ hyN').2 h1,
      (hiff2 _ hyN').2 h2, sub_eq_zero.1 h3⟩
    rw [← extChartAt_source 𝓘(ℝ, E)]
    exact (extChartAt 𝓘(ℝ, E) x0).map_target hyt
  classical
  obtain ⟨inv, hinv⟩ : ∃ inv : (Fin (morseIndex E f c - morseIndex E f d - 1) → ℝ) →
      {z : X // z ∈ stable F c ∧ z ∈ unstable F d ∧ f z = f x0},
      ∀ w, w ∈ Tg → (inv w).1 = (extChartAt 𝓘(ℝ, E) x0).symm (H.symm (g w)) := by
    refine ⟨fun w => if h : w ∈ Tg then
      ⟨(extChartAt 𝓘(ℝ, E) x0).symm (H.symm (g w)), (hTmem w h).2.2.2⟩
      else ⟨x0, hx0c, hx0d, rfl⟩, fun w hw => ?_⟩
    simp only [dif_pos hw]
  obtain ⟨Sr, hSr⟩ : ∃ Sr : Set {z : X // z ∈ stable F c ∧ z ∈ unstable F d ∧ f z = f x0},
      Sr = Subtype.val ⁻¹' (((chartAt E x0).source ∩ extChartAt 𝓘(ℝ, E) x0 ⁻¹' H.source) ∩ N) :=
    ⟨_, rfl⟩
  have hcont : ContinuousOn (extChartAt 𝓘(ℝ, E) x0) (chartAt E x0).source := by
    rw [← extChartAt_source 𝓘(ℝ, E)]
    exact continuousOn_extChartAt x0
  have hSrmem : ∀ z ∈ Sr, z.1 ∈ (chartAt E x0).source ∧
      extChartAt 𝓘(ℝ, E) x0 z.1 ∈ H.source ∧ z.1 ∈ N := fun z hz => by
    rw [hSr] at hz
    exact ⟨hz.1.1, hz.1.2, hz.2⟩
  have hfwd : ∀ z ∈ Sr, K (H (extChartAt 𝓘(ℝ, E) x0 z.1)).2 ∈ Tg ∧
      g (K (H (extChartAt 𝓘(ℝ, E) x0 z.1)).2) = H (extChartAt 𝓘(ℝ, E) x0 z.1) := by
    intro z hz
    obtain ⟨h1, h2, h3⟩ := hSrmem z hz
    obtain ⟨e0, eV, -⟩ := hzero z h1 h3
    have eg : g (K (H (extChartAt 𝓘(ℝ, E) x0 z.1)).2) = H (extChartAt 𝓘(ℝ, E) x0 z.1) := by
      rw [hg]
      show ((0 : (Fin mc → ℝ) × (Fin md → ℝ) × ℝ), K.symm (K _)) = _
      rw [K.symm_apply_apply]
      exact e0.symm
    refine ⟨?_, eg⟩
    rw [hTg]
    refine ⟨?_, ?_⟩
    · show g (K (H (extChartAt 𝓘(ℝ, E) x0 z.1)).2) ∈ H.target
      rw [eg]
      exact H.map_source h2
    · show H.symm (g (K (H (extChartAt 𝓘(ℝ, E) x0 z.1)).2)) ∈ V
      rw [eg, H.left_inv h2]
      exact eV
  have hbwd : ∀ w ∈ Tg, inv w ∈ Sr := by
    intro w hw
    obtain ⟨h1, h2, h3, -⟩ := hTmem w hw
    rw [hSr, Set.mem_preimage, hinv w hw]
    refine ⟨⟨h1, ?_⟩, h2⟩
    show extChartAt 𝓘(ℝ, E) x0 _ ∈ H.source
    rw [h3]
    rw [hTg] at hw
    exact H.map_target hw.1
  obtain ⟨e, he⟩ : ∃ e : PartialHomeomorph
      {z : X // z ∈ stable F c ∧ z ∈ unstable F d ∧ f z = f x0}
      (Fin (morseIndex E f c - morseIndex E f d - 1) → ℝ), e.source = Sr := by
    refine ⟨
      { toFun := fun z => K (H (extChartAt 𝓘(ℝ, E) x0 z.1)).2
        invFun := inv
        source := Sr
        target := Tg
        map_source' := fun z hz => (hfwd z hz).1
        map_target' := fun w hw => hbwd w hw
        left_inv' := fun z hz => by
          obtain ⟨h1, h2, h3⟩ := hSrmem z hz
          apply Subtype.ext
          rw [hinv _ (hfwd z hz).1, (hfwd z hz).2, H.left_inv h2]
          exact (hzero z h1 h3).2.2
        right_inv' := fun w hw => by
          show K (H (extChartAt 𝓘(ℝ, E) x0 (inv w).1)).2 = w
          rw [hinv w hw, (hTmem w hw).2.2.1]
          rw [hTg] at hw
          rw [H.right_inv hw.1, hg]
          exact K.apply_symm_apply w
        open_source := by
          show IsOpen Sr
          rw [hSr]
          exact ((hcont.isOpen_inter_preimage (chartAt E x0).open_source H.open_source).inter
            hNo).preimage continuous_subtype_val
        open_target := by
          show IsOpen Tg
          rw [hTg]
          exact (H.isOpen_inter_preimage_symm hVo).preimage hgc
        continuousOn_toFun := by
          have h1 : ContinuousOn (fun z : {z : X // z ∈ stable F c ∧ z ∈ unstable F d ∧
              f z = f x0} => extChartAt 𝓘(ℝ, E) x0 z.1) Sr :=
            hcont.comp continuous_subtype_val.continuousOn fun z hz => (hSrmem z hz).1
          have h2 : ContinuousOn (fun z : {z : X // z ∈ stable F c ∧ z ∈ unstable F d ∧
              f z = f x0} => H (extChartAt 𝓘(ℝ, E) x0 z.1)) Sr :=
            H.continuousOn.comp h1 fun z hz => (hSrmem z hz).2.1
          exact K.continuous.comp_continuousOn (continuous_snd.comp_continuousOn h2)
        continuousOn_invFun := by
          rw [Topology.IsEmbedding.subtypeVal.continuousOn_iff]
          have h1 : ContinuousOn (fun w => H.symm (g w)) Tg :=
            H.continuousOn_symm.comp hgc.continuousOn fun w hw => by
              rw [hTg] at hw
              exact hw.1
          have h2 : ContinuousOn (fun w => (extChartAt 𝓘(ℝ, E) x0).symm (H.symm (g w))) Tg :=
            (continuousOn_extChartAt_symm x0).comp h1 fun w hw => by
              rw [hTg] at hw
              have h3 : H.symm (g w) ∈ V := hw.2
              rw [hVdef] at h3
              exact h3.1
          exact h2.congr fun w hw => hinv w hw }, rfl⟩
  refine ⟨e, fun h => ?_⟩
  rw [he, hSr]
  show x0 ∈ ((chartAt E x0).source ∩ extChartAt 𝓘(ℝ, E) x0 ⁻¹' H.source) ∩ N
  refine ⟨⟨mem_chart_source E x0, ?_⟩, hx0N⟩
  show extChartAt 𝓘(ℝ, E) x0 x0 ∈ H.source
  rw [← hy0def]
  exact hHsrc

end ImplicitAtlas.Impl.Full.MC.BrokenPairAtlas.Slice
end

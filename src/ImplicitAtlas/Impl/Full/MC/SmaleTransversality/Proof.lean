import ImplicitAtlas.Impl.Full.MC.SmaleTransversality.Sard
import ImplicitAtlas.Impl.Full.MC.StableManifold.Proof

/-!
# Existence of a Morse–Smale pair

A Morse function with distinct critical values is kept fixed and the compatible almost
complex structure is perturbed once for every critical point, from the top critical value
downwards.
-/

noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter Bundle

set_option maxHeartbeats 2000000

namespace ImplicitAtlas.Impl.Full.MC.SmaleTransversality

open ImplicitAtlas.Full ImplicitAtlas.Full.MC
open ImplicitAtlas.Impl.Full.MC.GradientFlowExistence
open ImplicitAtlas.Impl.Full.MC.StableManifold

attribute [local instance 2000] t2_normed

section Local

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] [FiniteDimensional ℝ E] [CompactSpace X]
  [T2Space X] {M : GW.ClosedSymplectic E X}

/-- The Hessian eigendirections of the two signs span at a nondegenerate critical point. -/
theorem hessianDirections_sup (J : CompatibleJ M) (f : X → ℝ) (hf : IsMorse E f) (p : X)
    (hp : p ∈ criticalLocus E f) :
    hessianDirections J f p (Set.Iio 0) ⊔ hessianDirections J f p (Set.Ioi 0) = ⊤ := by
  haveI : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hd1 : (1 : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top
  obtain ⟨y0, hy0def⟩ : ∃ y0, y0 = extChartAt 𝓘(ℝ, E) p p := ⟨_, rfl⟩
  have hopen : IsOpen (extChartAt 𝓘(ℝ, E) p).target := isOpen_extChartAt_target p
  have hy0 : y0 ∈ (extChartAt 𝓘(ℝ, E) p).target := by
    rw [hy0def]
    exact mem_extChartAt_target p
  obtain ⟨g, hg⟩ : ∃ g : E →ₗ[ℝ] E →ₗ[ℝ] ℝ, ∀ v w, g v w = metric J p v w := by
    refine ⟨LinearMap.mk₂ ℝ (fun v w => metric J p v w) ?_ ?_ ?_ ?_, fun _ _ => rfl⟩
    · intro a b c
      exact LinearMap.BilinForm.add_left _ _ _
    · intro r a b
      exact LinearMap.BilinForm.smul_left _ _ _
    · intro a b c
      change M.symp.omega p a ((show E →L[ℝ] E from J.val.ac.endo p) (b + c)) = _
      rw [map_add]
      exact LinearMap.BilinForm.add_right _ _ _
    · intro r a b
      change M.symp.omega p a ((show E →L[ℝ] E from J.val.ac.endo p) (r • b)) = _
      rw [map_smul]
      exact LinearMap.BilinForm.smul_right _ _ _
  obtain ⟨A, hAdef⟩ : ∃ A : E →L[ℝ] E, A = fderiv ℝ (chartField (MC.gradient J f) p) y0 :=
    ⟨_, rfl⟩
  have hgA : ∀ v w, g (A v) w = hessian E f p v w := by
    intro v w
    rw [hg, hAdef, hy0def]
    exact metric_fderiv_gradient M J f hf.1 p hp v w
  have hHsym : ∀ v w, hessian E f p v w = hessian E f p w v := by
    intro v w
    have hgs : ContDiffOn ℝ ∞ (f ∘ (extChartAt 𝓘(ℝ, E) p).symm)
        (extChartAt 𝓘(ℝ, E) p).target :=
      contMDiffOn_iff_contDiffOn.mp (hf.1.comp_contMDiffOn (contMDiffOn_extChartAt_symm p))
    have hg2 : DifferentiableAt ℝ (fderiv ℝ (f ∘ (extChartAt 𝓘(ℝ, E) p).symm)) y0 :=
      ((hgs.contDiffAt (hopen.mem_nhds hy0)).fderiv_right (m := ∞)
        (by exact_mod_cast le_refl _)).differentiableAt hd1
    have h1 : ∀ᶠ y in 𝓝 y0, HasFDerivAt (f ∘ (extChartAt 𝓘(ℝ, E) p).symm)
        (fderiv ℝ (f ∘ (extChartAt 𝓘(ℝ, E) p).symm) y) y := by
      filter_upwards [hopen.mem_nhds hy0] with y hy
      exact ((hgs.contDiffAt (hopen.mem_nhds hy)).differentiableAt hd1).hasFDerivAt
    have h2 := second_derivative_symmetric_of_eventually h1 hg2.hasFDerivAt v w
    rw [hy0def] at h2
    exact h2
  have hgsym : ∀ v w, g v w = g w v := fun v w => by
    rw [hg, hg]
    exact metric_symm J p v w
  have hgpos : ∀ v, v ≠ 0 → 0 < g v v := fun v hv => by
    rw [hg]
    exact metric_pos J p v hv
  obtain ⟨k, m, a, b, L, ha, hb, hAL, -⟩ := exists_eigenframe g hgsym hgpos A.toLinearMap
    (fun v w => by
      change g (A v) w = g v (A w)
      rw [hgA, hgsym v, hgA, hHsym])
    (fun v v' h => by
      have h1 : hessian E f p v = hessian E f p v' := by
        refine ContinuousLinearMap.ext fun w => ?_
        rw [← hgA, ← hgA]
        exact congrArg (fun z => g z w) h
      exact hf.2 p hp h1)
  let ι : E →ₗ[ℝ] TangentSpace 𝓘(ℝ, E) p := LinearMap.id
  have hdir : ∀ (z : Ph k m) (lam : ℝ) (s : Set ℝ), lam ∈ s → A (L z) = lam • L z →
      L z ∈ (hessianDirections J f p s).comap ι := by
    intro z lam s hs hz
    refine Submodule.subset_span ⟨lam, hs, fun w => ?_⟩
    show hessian E f p (L z) w = lam * metric J p (L z) w
    rw [← hgA, hz, ← hg, map_smul, LinearMap.smul_apply, smul_eq_mul]
  have hneg : ∀ u : Fin k → ℝ, L (u, 0) ∈ (hessianDirections J f p (Set.Iio 0)).comap ι := by
    intro u
    have e : ((u, 0) : Ph k m) = ∑ i, u i • ((Pi.single i 1, 0) : Ph k m) := by
      refine Prod.ext ?_ ?_
      · rw [Prod.fst_sum]
        simp only [Prod.smul_fst]
        refine funext fun j => ?_
        simp [Finset.sum_apply, Pi.single_apply]
      · rw [Prod.snd_sum]
        simp
    rw [e, map_sum]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [map_smul]
    refine Submodule.smul_mem _ _ (hdir _ (-(a i)) _ (by simpa using ha i) ?_)
    change A.toLinearMap (L _) = _
    rw [hAL, ← map_smul]
    congr 1
    refine Prod.ext (funext fun j => ?_) (funext fun j => ?_)
    · by_cases h : j = i
      · subst h; simp
      · simp [h]
    · simp
  have hpos : ∀ u : Fin m → ℝ, L (0, u) ∈ (hessianDirections J f p (Set.Ioi 0)).comap ι := by
    intro u
    have e : ((0, u) : Ph k m) = ∑ i, u i • ((0, Pi.single i 1) : Ph k m) := by
      refine Prod.ext ?_ ?_
      · rw [Prod.fst_sum]
        simp
      · rw [Prod.snd_sum]
        simp only [Prod.smul_snd]
        refine funext fun j => ?_
        simp [Finset.sum_apply, Pi.single_apply]
    rw [e, map_sum]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [map_smul]
    refine Submodule.smul_mem _ _ (hdir _ (b i) _ (hb i) ?_)
    change A.toLinearMap (L _) = _
    rw [hAL, ← map_smul]
    congr 1
    refine Prod.ext (funext fun j => ?_) (funext fun j => ?_)
    · simp
    · by_cases h : j = i
      · subst h; simp
      · simp [h]
  refine eq_top_iff.mpr fun v _ => ?_
  obtain ⟨z, hz⟩ := L.surjective (show E from v)
  have hsum : L (z.1, 0) + L (0, z.2) = (show E from v) := by
    rw [← map_add, ← hz]
    congr 1
    refine Prod.ext ?_ ?_ <;> simp
  have h := Submodule.add_mem_sup (S := hessianDirections J f p (Set.Iio 0))
    (T := hessianDirections J f p (Set.Ioi 0)) (hneg z.1) (hpos z.2)
  exact Eq.mp (congrArg (fun w : E => (show TangentSpace 𝓘(ℝ, E) p from w) ∈
    hessianDirections J f p (Set.Iio 0) ⊔ hessianDirections J f p (Set.Ioi 0)) hsum) h

/-- Transversality of the decaying directions propagates backwards along the flow. -/
theorem transverse_of_flow (J : CompatibleJ M) (f : X → ℝ) (F : GradientFlow J f) (T : ℝ) (x : X)
    (h : decSub M J f F atBot (F.act T x) ⊔ decSub M J f F atTop (F.act T x) = ⊤) :
    decSub M J f F atBot x ⊔ decSub M J f F atTop x = ⊤ := by
  refine eq_top_iff.mpr fun v _ => ?_
  set w : TangentSpace 𝓘(ℝ, E) (F.act T x) := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (F.act T) x v with hw
  have hwm : w ∈ decSub M J f F atBot (F.act T x) ⊔ decSub M J f F atTop (F.act T x) :=
    h ▸ Submodule.mem_top
  obtain ⟨w1, h1, w2, h2, hsum⟩ := Submodule.mem_sup.mp hwm
  have p1 := decaying_push M J f F (-T) (tendsto_atBot_add_const_right atBot (-T) tendsto_id)
    (F.act T x) w1 h1
  have p2 := decaying_push M J f F (-T) (tendsto_atTop_add_const_right atTop (-T) tendsto_id)
    (F.act T x) w2 h2
  have hy : F.act (-T) (F.act T x) = x := (gflow M J f F).neg_act T x
  have key : ∀ z : X, z = x → ∀ (l : Filter ℝ) (u : E),
      (show TangentSpace 𝓘(ℝ, E) z from u) ∈ decaying F l z →
      (show TangentSpace 𝓘(ℝ, E) x from u) ∈ decaying F l x := by
    intro z hz l u hu
    subst hz
    exact hu
  have q1 := key _ hy atBot _ p1
  have q2 := key _ hy atTop _ p2
  set d1 : E := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (F.act (-T)) (F.act T x) w1 with hd1
  set d2 : E := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (F.act (-T)) (F.act T x) w2 with hd2
  have hv : d1 + d2 = (show E from v) := by
    have h3 := (gflow M J f F).inv_deriv T x v
    have h4 : (show E from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (F.act (-T)) (F.act T x) w) = d1 + d2 := by
      rw [← hsum]
      exact map_add _ _ _
    exact h4.symm.trans h3
  have h5 := Submodule.add_mem_sup (S := decSub M J f F atBot x) (T := decSub M J f F atTop x)
    (s := (show TangentSpace 𝓘(ℝ, E) x from d1)) (t := (show TangentSpace 𝓘(ℝ, E) x from d2)) q1 q2
  exact Eq.mp (congrArg (fun z : E => (show TangentSpace 𝓘(ℝ, E) x from z) ∈
    decSub M J f F atBot x ⊔ decSub M J f F atTop x) hv) h5

end Local

theorem proved :
    ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (X : Type) [TopologicalSpace X]
      [ChartedSpace E X] (M : GW.ClosedSymplectic E X)
      (J₀ : CompatibleJ M) (f₀ : X → ℝ), IsMorse E f₀ → Set.InjOn f₀ (criticalLocus E f₀) →
      GoodPairStatement M := by
  intro E _ _ X _ _ M J0 f0 hf0 hinj
  classical
  haveI := M.compact
  haveI := M.hausdorff
  haveI := M.symp.manifold
  haveI := M.symp.finite
  have hSM := ImplicitAtlas.Impl.Full.MC.StableManifold.proved E X M f0 hf0
  have hfin := hSM.1
  have hT : ∀ (J : CompatibleJ M) (F : GradientFlow J f0), TangentStatement F := hSM.2
  have key : ∀ s : Finset X, (∀ p ∈ s, p ∈ criticalLocus E f0) →
      ∃ (J : CompatibleJ M) (F : GradientFlow J f0), ∀ p ∈ s, ∀ q ∈ criticalLocus E f0,
        ∀ x ∈ unstable F p, x ∈ stable F q →
          decSub M J f0 F atBot x ⊔ decSub M J f0 F atTop x = ⊤ := by
    intro s
    refine Finset.induction_on_min_value f0 s ?_ ?_
    · intro _
      obtain ⟨F⟩ := exists_gradientFlow M J0 f0 hf0.1
      exact ⟨J0, F, fun p hp => absurd hp (Finset.not_mem_empty p)⟩
    intro a s ha hmin ih hs
    have hac : a ∈ criticalLocus E f0 := hs a (Finset.mem_insert_self _ _)
    obtain ⟨J, F, hJF⟩ := ih (fun p hp => hs p (Finset.mem_insert_of_mem hp))
    obtain ⟨ε, hε, hgap⟩ : ∃ ε : ℝ, 0 < ε ∧ ∀ q ∈ criticalLocus E f0,
        f0 q ≤ f0 a ∨ f0 a + 4 * ε < f0 q := by
      set T := hfin.toFinset.filter (fun q => f0 a < f0 q) with hTd
      by_cases h : T.Nonempty
      · obtain ⟨m, hm, hmin'⟩ := T.exists_min_image f0 h
        have hcm : f0 a < f0 m := (Finset.mem_filter.mp hm).2
        refine ⟨(f0 m - f0 a) / 8, by linarith, fun q hq => ?_⟩
        rcases le_or_lt (f0 q) (f0 a) with h1 | h1
        · exact Or.inl h1
        · have := hmin' q (Finset.mem_filter.mpr ⟨hfin.mem_toFinset.mpr hq, h1⟩)
          exact Or.inr (by linarith)
      · refine ⟨1, one_pos, fun q hq => Or.inl ?_⟩
        by_contra h1
        exact h ⟨q, Finset.mem_filter.mpr ⟨hfin.mem_toFinset.mpr hq, not_le.mp h1⟩⟩
    obtain ⟨m, W, hW, hspan⟩ := exists_spanning (E := E) (X := X)
    let D : Band M :=
      { J := J, f := f0, hf := hf0.1, F := F, c := f0 a, ε := ε, hε := hε, gap := hgap,
        m := m, W := W, hW := hW, span := hspan }
    have hp : LeafChartStatement F (unstable F a) atBot
        (Module.finrank ℝ E - morseIndex E f0 a) := (hT J F a hac).2.2.1
    have hq : ∀ q ∈ criticalLocus E f0, ∃ k, LeafChartStatement F (stable F q) atTop k :=
      fun q hq => ⟨_, (hT J F q hq).2.1⟩
    obtain ⟨B, hBsub, hBo, hB0⟩ := eventually_nhds_iff.mp D.submersive_Ψ
    obtain ⟨t, -, htr⟩ := D.exists_good_param (p := a) hp hq hfin B hBo ⟨0, hB0⟩
      (fun t ht => hBsub t ht)
    obtain ⟨J', F', agree, agree', hJU, hper⟩ := D.perturbed t
    refine ⟨J', F', fun p hp q hqc x hxu hxs => ?_⟩
    have hmono := monotone_flow M J' f0 hf0.1 F' x
    have hlim : ∀ (l : Filter ℝ) (r : X), Tendsto (fun τ => F'.act τ x) l (𝓝 r) →
        Tendsto (fun τ => f0 (F'.act τ x)) l (𝓝 (f0 r)) := fun l r h =>
      (hf0.1.continuous.tendsto r).comp h
    have h1 := hlim atBot p hxu
    have h2 := hlim atTop q hxs
    have hlo : ∀ τ, f0 p ≤ f0 (F'.act τ x) := fun τ => hmono.le_of_tendsto h1 τ
    have hhi : ∀ τ, f0 (F'.act τ x) ≤ f0 q := fun τ => hmono.ge_of_tendsto h2 τ
    rcases Finset.mem_insert.mp hp with hpa | hps
    swap
    · -- the orbit stays above the band, where nothing changed
      have hpc : p ∈ criticalLocus E f0 := hs p (Finset.mem_insert_of_mem hps)
      have hap : f0 a < f0 p :=
        lt_of_le_of_ne (hmin p hps) fun h => ha (by rw [hinj hac hpc h]; exact hps)
      have hfp : f0 a + 4 * ε < f0 p := by
        rcases hgap p hpc with h | h
        · exact absurd h (not_le.mpr hap)
        · exact h
      have hU : ∀ τ, F'.act τ x ∈ D.U := fun τ =>
        Or.inr (show f0 a + 11 * ε / 4 < f0 (F'.act τ x) by linarith [hlo τ])
      have heq : ∀ τ, ∀ᶠ z in 𝓝 x, F.act τ z = F'.act τ z := fun τ =>
        agree' x τ fun s _ => hU s
      have horb : (fun τ => F.act τ x) = fun τ => F'.act τ x :=
        funext fun τ => (heq τ).self_of_nhds
      have hdec : ∀ l : Filter ℝ, decSub M J' f0 F' l x = decSub M J f0 F l x := by
        intro l
        have h : decaying F l x = decaying F' l x := by
          refine decaying_congr M J' f0 F' J F l x
            (Eventually.of_forall fun τ => ⟨heq τ, fun v => ?_⟩)
          exact (hJU _ (hU τ) v).symm
        exact SetLike.coe_injective h.symm
      rw [hdec atBot, hdec atTop]
      refine hJF p hps q hqc x ?_ ?_
      · show Tendsto (fun τ => F.act τ x) atBot (𝓝 p)
        rw [horb]; exact hxu
      · show Tendsto (fun τ => F.act τ x) atTop (𝓝 q)
        rw [horb]; exact hxs
    · subst hpa
      by_cases hqa : f0 q ≤ f0 p
      · -- the orbit is constant at the critical point
        have hqp : q = p := hinj hqc hac (le_antisymm hqa ((hlo 0).trans (hhi 0)))
        have hconst : ∀ τ, f0 (F'.act τ x) = f0 p := fun τ =>
          le_antisymm ((hhi τ).trans hqa) (hlo τ)
        have hx0 : f0 x = f0 p := by
          have h := hconst 0
          rwa [F'.initial] at h
        have hsq : gsq M J' f0 x = 0 := by
          have hd := (gflow M J' f0 F').hasDerivAt_comp hf0.1 x 0
          have hc : HasDerivAt (fun τ => f0 (F'.act τ x)) 0 0 := by
            have e : (fun τ => f0 (F'.act τ x)) = fun _ => f0 p := funext hconst
            rw [e]
            exact hasDerivAt_const _ _
          have h := hd.unique hc
          have e : (gflow M J' f0 F').act 0 x = x := F'.initial x
          rwa [e] at h
        have hxc : x ∈ criticalLocus E f0 := (gsq_eq_zero_iff M J' f0 hf0.1 x).mp hsq
        have hxp : x = p := hinj hxc hac hx0
        subst hxp
        have hT' := hT J' F' x hac
        have hb : leafTangent F' atBot x = hessianDirections J' f0 x (Set.Ioi 0) := hT'.2.2.2.2
        have ht : leafTangent F' atTop x = hessianDirections J' f0 x (Set.Iio 0) := hT'.2.2.2.1
        rw [← leafTangent_eq M J' f0 F' atBot x, ← leafTangent_eq M J' f0 F' atTop x, hb, ht,
          sup_comm]
        exact hessianDirections_sup J' f0 hf0 x hac
      · -- the orbit crosses the level on which the flow was perturbed
        have hfq : f0 p + 4 * ε < f0 q := (hgap q hqc).resolve_left hqa
        have hcont : Continuous fun τ => f0 (F'.act τ x) :=
          hf0.1.continuous.comp (F'.smooth.continuous.comp
            (continuous_id.prod_mk continuous_const))
        obtain ⟨T, hTx⟩ : f0 p + 3 * ε ∈ range fun τ => f0 (F'.act τ x) := by
          refine mem_range_of_exists_le_of_exists_ge hcont ?_ ?_
          · obtain ⟨τ, hτ⟩ := (h1.eventually_lt_const
              (show f0 p < f0 p + 3 * ε by linarith)).exists
            exact ⟨τ, hτ.le⟩
          · obtain ⟨τ, hτ⟩ := (h2.eventually_const_lt
              (show f0 p + 3 * ε < f0 q by linarith)).exists
            exact ⟨τ, hτ.le⟩
        refine transverse_of_flow J' f0 F' T x ?_
        set y := F'.act T x with hy
        have hfy : f0 y = f0 p + 3 * ε := hTx
        have hyu : y ∈ unstable F' p := by
          have h := hxu.comp (tendsto_atBot_add_const_right atBot T tendsto_id)
          exact h.congr fun τ => F'.compose τ T x
        have hys : y ∈ stable F' q := by
          have h := hxs.comp (tendsto_atTop_add_const_right atTop T tendsto_id)
          exact h.congr fun τ => F'.compose τ T x
        -- the preimage of `y` under the holonomy change
        set x0 := D.φ.act (f0 p + 3 * ε - D.c') (D.Θi t (D.proj y)) with hx0d
        have hDf : D.f = f0 := rfl
        have hDc : D.c = f0 p := rfl
        have hDε : D.ε = ε := rfl
        have hyw : D.f y ∈ Icc (D.c + D.ε / 2) (D.c + 7 * D.ε / 2) := by
          rw [hDf, hDc, hDε, hfy]
          exact ⟨by linarith, by linarith⟩
        have hfΘ : D.f (D.Θi t (D.proj y)) = D.c' := by rw [D.f_Θi, D.f_proj hyw]
        have hc' : D.c' = f0 p + 2 * ε := rfl
        have hfx0 : D.f x0 = D.c + 3 * D.ε := by
          have h := D.f_shift (x := D.Θi t (D.proj y)) (r := f0 p + 3 * ε - D.c')
            (by rw [hfΘ]; exact D.c'_mem)
            (by
              rw [hfΘ, add_sub_cancel, hDc, hDε]
              exact ⟨by linarith, by linarith⟩)
          rw [hfΘ, add_sub_cancel] at h
          exact h
        have hπ : D.proj x0 = D.Θi t (D.proj y) := by
          unfold Band.proj
          rw [hfx0, hx0d, ← D.φ.compose]
          have e : D.c' - (D.c + 3 * D.ε) + (f0 p + 3 * ε - D.c') = 0 := by
            rw [hDc, hDε]; ring
          rw [e, D.φ.initial]
          rfl
        have hΨ : D.Ψ t x0 = y := by
          unfold Band.Ψ
          rw [hfx0, beta_one _ _ D.hε (by linarith [D.hε]), one_smul, hπ, D.Θ_Θi]
          unfold Band.proj
          rw [← D.φ.compose]
          have e : D.c + 3 * D.ε - D.c' + (D.c' - D.f y) = 0 := by
            rw [hDf, hfy, hDc, hDε]; ring
          rw [e, D.φ.initial]
        obtain ⟨hmem, hder⟩ := hper x0 hfx0 p hac
        rw [hΨ] at hmem
        have hx0u : x0 ∈ unstable F p := hmem.mpr hyu
        -- above the band the two flows agree forward in time
        have hUf : ∀ τ : ℝ, 0 ≤ τ → F'.act τ y ∈ D.U := by
          intro τ hτ
          have hm := monotone_flow M J' f0 hf0.1 F' y hτ
          simp only [F'.initial] at hm
          exact Or.inr (show f0 p + 11 * ε / 4 < f0 (F'.act τ y) by linarith)
        have heq : ∀ τ : ℝ, 0 ≤ τ → ∀ᶠ z in 𝓝 y, F.act τ z = F'.act τ z := by
          intro τ hτ
          refine agree' y τ fun s hs => hUf s ?_
          rw [uIcc_of_le hτ] at hs
          exact hs.1
        have hys0 : y ∈ stable F q := by
          refine (show Tendsto (fun τ => F'.act τ y) atTop (𝓝 q) from hys).congr' ?_
          filter_upwards [eventually_ge_atTop (0 : ℝ)] with τ hτ
          exact ((heq τ hτ).self_of_nhds).symm
        have hdec : decaying F atTop y = decaying F' atTop y := by
          refine decaying_congr M J' f0 F' J F atTop y ?_
          filter_upwards [eventually_ge_atTop (0 : ℝ)] with τ hτ
          refine ⟨heq τ hτ, fun v => ?_⟩
          exact (hJU _ (hUf τ hτ) v).symm
        have htr' := htr q hqc x0 hx0u
          (show D.f x0 ∈ Ioo (D.c + 11 * D.ε / 4) (D.c + 13 * D.ε / 4) by
            rw [hfx0]; exact ⟨by linarith [D.hε], by linarith [D.hε]⟩)
          (show D.Ψ t x0 ∈ stable F q by rw [hΨ]; exact hys0)
        have hmap : Submodule.map (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (D.Ψ t) x0).toLinearMap
            (decSub M J f0 F atBot x0) ≤
            (show Submodule ℝ (TangentSpace 𝓘(ℝ, E) (D.Ψ t x0)) from
              decSub M J' f0 F' atBot (D.Ψ t x0)) := by
          rintro _ ⟨v, hv, rfl⟩
          exact hder hx0u v hv
        have hsup : decSub M J' f0 F' atBot (D.Ψ t x0) ⊔ decSub M J f0 F atTop (D.Ψ t x0) = ⊤ :=
          eq_top_iff.mpr (htr' ▸ sup_le_sup_right hmap _)
        have hgoal : ∀ z : X, z = y →
            decSub M J' f0 F' atBot z ⊔ decSub M J f0 F atTop z = ⊤ →
            decSub M J' f0 F' atBot y ⊔ decSub M J' f0 F' atTop y = ⊤ := by
          intro z hz h
          subst hz
          have e : decSub M J f0 F atTop y = decSub M J' f0 F' atTop y :=
            SetLike.coe_injective hdec
          rwa [e] at h
        exact hgoal _ hΨ hsup
  obtain ⟨J, F, h⟩ := key hfin.toFinset (fun p hp => hfin.mem_toFinset.mp hp)
  refine ⟨J, f0, F, hf0, fun p hp q hq x hx => ?_⟩
  show leafTangent F atBot x ⊔ leafTangent F atTop x = ⊤
  rw [leafTangent_eq M J f0 F atBot x, leafTangent_eq M J f0 F atTop x]
  exact h p (hfin.mem_toFinset.mpr hp) q hq x hx.1 hx.2

end ImplicitAtlas.Impl.Full.MC.SmaleTransversality

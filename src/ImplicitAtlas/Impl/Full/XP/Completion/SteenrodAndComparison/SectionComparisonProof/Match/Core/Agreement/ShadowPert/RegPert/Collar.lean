import VirtualFundamentalClass.Specs.VirtualFundamentalClass

open Bundle
open scoped Manifold ContDiff

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Match.Core.Agreement.ShadowPert.RegPert

theorem smooth_collar_extension_gen
    {B : Type} [TopologicalSpace B] [T2Space B] {n r : ℕ}
    [ChartedSpace (VFC.Rn n) B] [IsManifold 𝓘(ℝ, VFC.Rn n) ∞ B]
    {E : B → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [TopologicalSpace (TotalSpace (VFC.Rn r) E)] [∀ x, TopologicalSpace (E x)]
    [FiberBundle (VFC.Rn r) E] [VectorBundle ℝ (VFC.Rn r) E]
    [ContMDiffVectorBundle ∞ (VFC.Rn r) E 𝓘(ℝ, VFC.Rn n)]
    (s : VFC.Sec n r E) (hs : IsCompact (VFC.zeros s))
    (W : VFC.Windows (VFC.zeros s)) (p q : VFC.Sec n r E)
    (hp : VFC.localized s p W.val) (hq : VFC.localized s q W.val) :
    ∃ (Q : ℝ → VFC.Sec n r E) (K : Set B),
      IsCompact K ∧
      K ⊆ W.val ∧
      VFC.zeros s ⊆ K ∧
      (∀ t : ℝ, ∀ x ∉ K, Q t x = 0) ∧
      (∀ t ≤ (1 / 4 : ℝ), Q t = p) ∧
      (∀ t ≥ (3 / 4 : ℝ), Q t = q) ∧
      ContMDiff ((𝓘(ℝ, ℝ)).prod 𝓘(ℝ, VFC.Rn n)) ((𝓘(ℝ, VFC.Rn n)).prod 𝓘(ℝ, VFC.Rn r)) ∞
          (fun z : ℝ × B => TotalSpace.mk' (VFC.Rn r) z.2 (Q z.1 z.2)) := by
  let χ : ℝ → ℝ := fun t => Real.smoothTransition (2 * t - 1 / 2)
  have hχ : ContDiff ℝ ∞ χ :=
    Real.smoothTransition.contDiff.comp
      ((contDiff_const.mul contDiff_id).sub contDiff_const)
  let Q : ℝ → VFC.Sec n r E := fun t => (1 - χ t) • p + χ t • q
  refine ⟨Q, VFC.zeros s ∪ (closure {x | p x ≠ 0} ∪ closure {x | q x ≠ 0}),
    hs.union (hp.1.union hq.1),
    Set.union_subset W.property.2 (Set.union_subset hp.2.1 hq.2.1),
    Set.subset_union_left, ?_, ?_, ?_, ?_⟩
  · intro t x hx
    have hpx : p x = 0 := by
      by_contra h
      exact hx (Or.inr (Or.inl (subset_closure h)))
    have hqx : q x = 0 := by
      by_contra h
      exact hx (Or.inr (Or.inr (subset_closure h)))
    change (1 - χ t) • p x + χ t • q x = 0
    rw [hpx, hqx, smul_zero, smul_zero, add_zero]
  · intro t ht
    have e : χ t = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
    simp [Q, e]
  · intro t ht
    have e : χ t = 1 := Real.smoothTransition.one_of_one_le (by linarith)
    simp [Q, e]
  · intro z
    refine (Bundle.contMDiffAt_totalSpace _ z).2 ⟨contMDiff_snd.contMDiffAt, ?_⟩
    have hc : ContMDiff ((𝓘(ℝ, ℝ)).prod 𝓘(ℝ, VFC.Rn n)) 𝓘(ℝ, ℝ) ∞
        (fun y : ℝ × B => χ y.1) := hχ.contMDiff.comp contMDiff_fst
    have hP := (Bundle.contMDiffAt_section p z.2).1 (p.contMDiff_toFun z.2)
    have hQ := (Bundle.contMDiffAt_section q z.2).1 (q.contMDiff_toFun z.2)
    refine (((contMDiff_const (c := (1 : ℝ)) |>.sub hc).contMDiffAt.smul
      (hP.comp z contMDiff_snd.contMDiffAt)).add
      (hc.contMDiffAt.smul (hQ.comp z contMDiff_snd.contMDiffAt))).congr_of_eventuallyEq ?_
    let e := trivializationAt (VFC.Rn r) E z.2
    have hz : ∀ᶠ y : ℝ × B in nhds z, y.2 ∈ e.baseSet :=
      continuous_snd.continuousAt.eventually
        (e.open_baseSet.eventually_mem (FiberBundle.mem_baseSet_trivializationAt (VFC.Rn r) E z.2))
    filter_upwards [hz] with y hy
    let L := e.linearEquivAt ℝ y.2 hy
    change L ((1 - χ y.1) • p y.2 + χ y.1 • q y.2) =
      (1 - χ y.1) • L (p y.2) + χ y.1 • L (q y.2)
    rw [map_add, map_smul, map_smul]

theorem transverse_off_cylinder_core_gen
    {B : Type} [TopologicalSpace B] {n r : ℕ}
    [ChartedSpace (VFC.Rn n) B] [IsManifold 𝓘(ℝ, VFC.Rn n) ∞ B]
    {E : B → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [TopologicalSpace (TotalSpace (VFC.Rn r) E)] [∀ x, TopologicalSpace (E x)]
    [FiberBundle (VFC.Rn r) E] [VectorBundle ℝ (VFC.Rn r) E]
    [ContMDiffVectorBundle ∞ (VFC.Rn r) E 𝓘(ℝ, VFC.Rn n)]
    (s : VFC.Sec n r E) (W : VFC.Windows (VFC.zeros s)) (p q : VFC.Sec n r E)
    (hp : VFC.localized s p W.val) (hq : VFC.localized s q W.val)
    (Q : ℝ → VFC.Sec n r E) (K : Set B)
    (hZ : VFC.zeros s ⊆ K)
    (hK : ∀ t : ℝ, ∀ x ∉ K, Q t x = 0)
    (hL : ∀ t ≤ (1 / 4 : ℝ), Q t = p)
    (hR : ∀ t ≥ (3 / 4 : ℝ), Q t = q) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ VFC.zeros (s + Q t),
      (t, x) ∉ Set.Icc (1 / 4 : ℝ) (3 / 4) ×ˢ K →
      Function.Surjective (VFC.familyD s Q t x) := by
  intro t _ x hx hout
  have hxK : x ∈ K := by
    by_contra hn
    have hzero : s x + Q t x = 0 := hx
    rw [hK t x hn, add_zero] at hzero
    exact hn (hZ hzero)
  have hcollar : ∃ a : VFC.Sec n r E, VFC.regular (s + a) ∧ ∀ᶠ u in nhds t, Q u = a := by
    by_cases h : t < 1 / 4
    · exact ⟨p, hp.2.2, (gt_mem_nhds h).mono fun u hu => hL u hu.le⟩
    · have h' : 3 / 4 < t :=
        lt_of_not_ge fun ht => hout ⟨⟨le_of_not_gt h, ht⟩, hxK⟩
      exact ⟨q, hq.2.2, (lt_mem_nhds h').mono fun u hu => hR u hu.le⟩
  obtain ⟨a, ha, he⟩ := hcollar
  rw [he.self_of_nhds] at hx
  let z := chartAt (VFC.Rn n) x x
  let f := fun u : VFC.Rn n =>
    let y := (chartAt (VFC.Rn n) x).symm u
    (trivializationAt (VFC.Rn r) E x (TotalSpace.mk' (VFC.Rn r) y ((s + a) y))).2
  let π₂ := ContinuousLinearMap.snd ℝ ℝ (VFC.Rn n)
  have hsurj : Function.Surjective (fderiv ℝ f z) := ha x hx
  have hD : VFC.familyD s Q t x = fderiv ℝ (f ∘ π₂) (t, z) := by
    unfold VFC.familyD
    apply Filter.EventuallyEq.fderiv_eq
    have ht : ∀ᶠ u : ℝ × VFC.Rn n in nhds (t, z), Q u.1 = a :=
      (continuousAt_fst (p := (t, z))).tendsto.eventually he
    filter_upwards [ht] with u hu
    dsimp only
    rw [hu]
    rfl
  rw [hD]
  intro w
  obtain ⟨v, hv⟩ := hsurj w
  by_cases h : DifferentiableAt ℝ f z
  · have hf : HasFDerivAt f (fderiv ℝ f z) (π₂ (t, z)) := h.hasFDerivAt
    rw [(hf.comp (t, z) π₂.hasFDerivAt).fderiv]
    exact ⟨(0, v), hv⟩
  · rw [fderiv_zero_of_not_differentiableAt h] at hv
    exact ⟨0, (map_zero _).trans hv⟩

set_option maxHeartbeats 1800000 in
theorem cylinder_affine_family_gen
    {B : Type} [TopologicalSpace B] {n r : ℕ}
    [ChartedSpace (VFC.Rn n) B] [IsManifold 𝓘(ℝ, VFC.Rn n) ∞ B]
    {E : B → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [TopologicalSpace (TotalSpace (VFC.Rn r) E)] [∀ x, TopologicalSpace (E x)]
    [FiberBundle (VFC.Rn r) E] [VectorBundle ℝ (VFC.Rn r) E]
    [ContMDiffVectorBundle ∞ (VFC.Rn r) E 𝓘(ℝ, VFC.Rn n)]
    (s : VFC.Sec n r E) (Q : ℝ → VFC.Sec n r E)
    (hQ : ContMDiff ((𝓘(ℝ, ℝ)).prod 𝓘(ℝ, VFC.Rn n)) ((𝓘(ℝ, VFC.Rn n)).prod 𝓘(ℝ, VFC.Rn r)) ∞
        (fun z : ℝ × B => TotalSpace.mk' (VFC.Rn r) z.2 (Q z.1 z.2)))
    (β : ℝ × B → ℝ)
    (hβsm : ContMDiff ((𝓘(ℝ, ℝ)).prod 𝓘(ℝ, VFC.Rn n)) 𝓘(ℝ, ℝ) ∞ β)
    (hβnn : ∀ z, 0 ≤ β z)
    (N : ℕ) (G : VFC.Rn N →ₗ[ℝ] VFC.Sec n r E) :
    ∃ F : VFC.Rn N → ℝ → VFC.Sec n r E,
      (∀ (a : VFC.Rn N) (t : ℝ) (x : B),
        F a t x = Q t x + β (t, x) • G a x) ∧
      ContMDiff ((𝓘(ℝ, VFC.Rn N)).prod ((𝓘(ℝ, ℝ)).prod 𝓘(ℝ, VFC.Rn n)))
        ((𝓘(ℝ, VFC.Rn n)).prod 𝓘(ℝ, VFC.Rn r)) ∞
        (fun z : VFC.Rn N × (ℝ × B) => TotalSpace.mk' (VFC.Rn r) z.2.2 (F z.1 z.2.1 z.2.2)) ∧
      (∀ a : VFC.Rn N,
        ContMDiff ((𝓘(ℝ, ℝ)).prod 𝓘(ℝ, VFC.Rn n)) ((𝓘(ℝ, VFC.Rn n)).prod 𝓘(ℝ, VFC.Rn r)) ∞
        (fun z : ℝ × B => TotalSpace.mk' (VFC.Rn r) z.2 (F a z.1 z.2))) ∧
      ∀ (a : VFC.Rn N) (t : ℝ) (x : B), β (t, x) = 0 →
        F a t x = Q t x ∧ VFC.familyD s (F a) t x = VFC.familyD s Q t x := by
  let A := (𝓘(ℝ, ℝ)).prod 𝓘(ℝ, VFC.Rn n)
  let I := (𝓘(ℝ, VFC.Rn N)).prod A
  let J := (𝓘(ℝ, VFC.Rn n)).prod 𝓘(ℝ, VFC.Rn r)
  let U (a : VFC.Rn N) (t : ℝ) (x : B) : E x := Q t x + β (t, x) • G a x
  have joint : ContMDiff I J ∞ (fun z : VFC.Rn N × (ℝ × B) =>
      TotalSpace.mk' (VFC.Rn r) z.2.2 (U z.1 z.2.1 z.2.2)) := by
    intro z
    have hπ : ContMDiff I A ∞ (fun y : VFC.Rn N × (ℝ × B) => y.2) := contMDiff_snd
    have hX : ContMDiff I 𝓘(ℝ, VFC.Rn n) ∞ (fun y : VFC.Rn N × (ℝ × B) => y.2.2) :=
      contMDiff_snd.comp hπ
    refine (Bundle.contMDiffAt_totalSpace _ z).2 ⟨hX z, ?_⟩
    let e := trivializationAt (VFC.Rn r) E z.2.2
    have hz : ∀ᶠ y : VFC.Rn N × (ℝ × B) in nhds z, y.2.2 ∈ e.baseSet :=
      (hX z).continuousAt.eventually
        (e.open_baseSet.eventually_mem (FiberBundle.mem_baseSet_trivializationAt (VFC.Rn r) E z.2.2))
    have hg : ContMDiffAt I 𝓘(ℝ, VFC.Rn r) ∞ (fun y : VFC.Rn N × (ℝ × B) =>
        (e (TotalSpace.mk' (VFC.Rn r) y.2.2 (G y.1 y.2.2))).2) z := by
      let b := (EuclideanSpace.basisFun (Fin N) ℝ).toBasis
      let H (i : Fin N) (y : VFC.Rn N × (ℝ × B)) :=
        b.coord i y.1 • (e (TotalSpace.mk' (VFC.Rn r) y.2.2 (G (b i) y.2.2))).2
      have hi (i : Fin N) (_ : i ∈ Finset.univ) : ContMDiffAt I 𝓘(ℝ, VFC.Rn r) ∞ (H i) z := by
        have hcoord : ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun y : VFC.Rn N × (ℝ × B) => b.coord i y.1) :=
          (b.coord i).toContinuousLinearMap.contDiff.contMDiff.comp contMDiff_fst
        have hsec := (Bundle.contMDiffAt_section (G (b i)) z.2.2).1 ((G (b i)).contMDiff z.2.2)
        exact (hcoord z).smul (hsec.comp (f := fun y : VFC.Rn N × (ℝ × B) => y.2.2) z (hX z))
      apply (ContMDiffAt.sum hi).congr_of_eventuallyEq
      filter_upwards [hz] with y hy
      let ev : VFC.Sec n r E →ₗ[ℝ] E y.2.2 :=
        { toFun := fun u => u y.2.2, map_add' := by intros; rfl, map_smul' := by intros; rfl }
      let D := (e.linearEquivAt ℝ y.2.2 hy).toLinearMap.comp (ev.comp G)
      have h := congrArg (fun a => D a) (b.sum_repr y.1)
      simp only [map_sum, map_smul] at h
      exact h.symm
    have hq := (Bundle.contMDiffAt_totalSpace _ z.2).1 (hQ z.2)
    refine ((hq.2.comp z (hπ z)).add ((hβsm.comp hπ z).smul hg)).congr_of_eventuallyEq ?_
    filter_upwards [hz] with y hy
    let D := e.linearEquivAt ℝ y.2.2 hy
    change D (Q y.2.1 y.2.2 + β y.2 • G y.1 y.2.2) =
      D (Q y.2.1 y.2.2) + β y.2 • D (G y.1 y.2.2)
    rw [map_add, map_smul]
  have slice (a : VFC.Rn N) : ContMDiff A J ∞ (fun z : ℝ × B =>
      TotalSpace.mk' (VFC.Rn r) z.2 (U a z.1 z.2)) := by
    have h : ContMDiff A I ∞ (fun z : ℝ × B => (a, z)) :=
      (contMDiff_prod_iff _).2 ⟨contMDiff_const, contMDiff_id⟩
    exact joint.comp h
  let F (a : VFC.Rn N) (t : ℝ) : VFC.Sec n r E :=
    ⟨U a t, (slice a).comp (show ContMDiff 𝓘(ℝ, VFC.Rn n) A ∞ (fun x : B => (t, x)) from
      (contMDiff_prod_iff _).2 ⟨contMDiff_const, contMDiff_id⟩)⟩
  refine ⟨F, fun _ _ _ => rfl, joint, slice, ?_⟩
  intro a t x hx
  refine ⟨?_, ?_⟩
  · change Q t x + β (t, x) • G a x = Q t x
    rw [hx, zero_smul, add_zero]
  let φ := chartAt (VFC.Rn n) x
  let z := (t, φ x)
  let e := trivializationAt (VFC.Rn r) E x
  let m := fun u : ℝ × VFC.Rn n => (u.1, φ.symm u.2)
  have hmz : m z = (t, x) := Prod.ext rfl (φ.left_inv (mem_chart_source _ _))
  have hm : ContMDiffAt 𝓘(ℝ, ℝ × VFC.Rn n) A ∞ m z := by
    have hc := (contMDiffOn_chart_symm (I := 𝓘(ℝ, VFC.Rn n)) (n := ∞) (x := x)).contMDiffAt
      (φ.open_target.mem_nhds (φ.map_source (mem_chart_source _ _)))
    have hsnd : ContMDiffAt 𝓘(ℝ, ℝ × VFC.Rn n) 𝓘(ℝ, VFC.Rn n) ∞ Prod.snd z :=
      contDiff_snd.contMDiff.contMDiffAt
    have h₂ := hc.comp (f := Prod.snd) z hsnd
    exact (contMDiffAt_prod_iff m).2 ⟨contDiff_fst.contMDiff.contMDiffAt, h₂⟩
  let b := β ∘ m
  have hb : b z = 0 := by simp only [b, Function.comp_apply, hmz, hx]
  have hbmin : IsLocalMin b z := Filter.Eventually.of_forall fun y =>
    hb.le.trans (hβnn (m y))
  have hbd := ((hβsm _).comp z hm).contDiffAt.differentiableAt (by simp)
  let g := fun u : ℝ × VFC.Rn n => (e (TotalSpace.mk' (VFC.Rn r) (m u).2 (G a (m u).2))).2
  have hg : DifferentiableAt ℝ g z := by
    have hsec := (Bundle.contMDiffAt_section (G a) x).1 ((G a).contMDiff x)
    have hc : ContMDiffAt 𝓘(ℝ, ℝ × VFC.Rn n) 𝓘(ℝ, VFC.Rn n) ∞ (fun u => (m u).2) z :=
      contMDiff_snd.contMDiffAt.comp z hm
    have hsec' : ContMDiffAt 𝓘(ℝ, VFC.Rn n) 𝓘(ℝ, VFC.Rn r) ∞
        (fun y => (e (TotalSpace.mk' (VFC.Rn r) y (G a y))).2) (m z).2 := by
      rw [hmz]; exact hsec
    exact (hsec'.comp z hc).contDiffAt.differentiableAt (by simp)
  have hprod : HasFDerivAt (fun u => b u • g u) (0 : (ℝ × VFC.Rn n) →L[ℝ] VFC.Rn r) z := by
    have hd : HasFDerivAt b (fderiv ℝ b z) z := hbd.hasFDerivAt
    have hzero : (0 : (ℝ × VFC.Rn n) →L[ℝ] ℝ).smulRight (g z) = 0 := by
      apply ContinuousLinearMap.ext; intro v; exact zero_smul ℝ (g z)
    simpa [hb, hbmin.fderiv_eq_zero, hzero] using hd.smul hg.hasFDerivAt
  let f := fun u : ℝ × VFC.Rn n =>
    (e (TotalSpace.mk' (VFC.Rn r) (m u).2 ((s + Q u.1) (m u).2))).2
  have hu : ∀ᶠ u in nhds z, (m u).2 ∈ e.baseSet :=
    (continuous_snd.continuousAt.comp hm.continuousAt).eventually
      (e.open_baseSet.eventually_mem (by rw [Function.comp_apply, hmz]
                                         exact FiberBundle.mem_baseSet_trivializationAt (VFC.Rn r) E x))
  unfold VFC.familyD
  trans fderiv ℝ (fun u => f u + b u • g u) z
  · apply Filter.EventuallyEq.fderiv_eq
    filter_upwards [hu] with u hu
    let D := e.linearEquivAt ℝ (m u).2 hu
    let y := (m u).2
    change D (s y + (Q u.1 y + b u • G a y)) =
      D (s y + Q u.1 y) + b u • D (G a y)
    rw [← add_assoc, map_add, map_smul]
  · change _ = fderiv ℝ f z
    by_cases hf : DifferentiableAt ℝ f z
    · rw [(hf.hasFDerivAt.add hprod).fderiv, add_zero]
    · rw [fderiv_zero_of_not_differentiableAt hf]
      apply fderiv_zero_of_not_differentiableAt
      intro hd
      exact hf (by simpa using hd.sub hprod.differentiableAt)

end ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Match.Core.Agreement.ShadowPert.RegPert
end

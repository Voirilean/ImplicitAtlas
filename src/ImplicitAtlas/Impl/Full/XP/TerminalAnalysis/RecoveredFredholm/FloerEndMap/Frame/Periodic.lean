import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Spectral.Geometry.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Frame.Flow
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Frame.Path

/-! A smooth periodic unitary frame along the orbit of a nondegenerate endpoint. The frame is
the linearized flow applied to the Gram-Schmidt orthonormalization of a path of frames which
closes up with the monodromy. -/

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap

open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL Set Filter
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Transport
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Spectral
open scoped ContDiff Manifold Topology RealInnerProductSpace

section Gram

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Gram-Schmidt orthonormalization with respect to a bilinear form. -/
def gsVec (B : E →L[ℝ] E →L[ℝ] ℝ) (a : ℕ → E) (k : ℕ) : E :=
  (Real.sqrt (B (a k - ∑ j : Fin k, B (gsVec B a j) (a k) • gsVec B a j)
      (a k - ∑ j : Fin k, B (gsVec B a j) (a k) • gsVec B a j)))⁻¹ •
    (a k - ∑ j : Fin k, B (gsVec B a j) (a k) • gsVec B a j)
termination_by k
decreasing_by all_goals exact j.isLt

/-- The part of the `k`-th vector orthogonal to the previous ones. -/
def gsRem (B : E →L[ℝ] E →L[ℝ] ℝ) (a : ℕ → E) (k : ℕ) : E :=
  a k - ∑ j : Fin k, B (gsVec B a j) (a k) • gsVec B a j

theorem gsVec_eq (B : E →L[ℝ] E →L[ℝ] ℝ) (a : ℕ → E) (k : ℕ) :
    gsVec B a k = (Real.sqrt (B (gsRem B a k) (gsRem B a k)))⁻¹ • gsRem B a k := by
  rw [gsVec]
  rfl

theorem gs_ortho (B : E →L[ℝ] E →L[ℝ] ℝ) (hsym : ∀ u w, B u w = B w u)
    (hpos : ∀ u, u ≠ 0 → 0 < B u u) (a : ℕ → E) (n : ℕ)
    (hli : LinearIndependent ℝ (fun i : Fin n => a i)) (k : ℕ) (hk : k < n) :
    (∀ j ≤ k, B (gsVec B a j) (gsVec B a k) = if j = k then 1 else 0) ∧
      gsVec B a k ∈ Submodule.span ℝ (a '' Iic k) ∧ gsRem B a k ≠ 0 := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    have hprev : ∀ i < k, ∀ j < k, B (gsVec B a i) (gsVec B a j) = if i = j then 1 else 0 := by
      intro i hi j hj
      rcases le_total i j with h | h
      · exact (ih j hj (hj.trans hk)).1 i h
      · rw [hsym, (ih i hi (hi.trans hk)).1 j h]
        simp only [eq_comm]
    have hsum : (∑ j : Fin k, B (gsVec B a j) (a k) • gsVec B a j) ∈
        Submodule.span ℝ (a '' Iio k) := by
      refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ ?_
      refine Submodule.span_mono (image_subset _ fun i hi => ?_) (ih j j.isLt (j.isLt.trans hk)).2.1
      exact lt_of_le_of_lt hi j.isLt
    have hrem : gsRem B a k ≠ 0 := by
      intro h
      have h1 : a k ∈ Submodule.span ℝ (a '' Iio k) := by
        have h2 : a k = ∑ j : Fin k, B (gsVec B a j) (a k) • gsVec B a j := sub_eq_zero.1 h
        rw [← h2] at hsum
        exact hsum
      have h3 := hli.not_mem_span_image (s := Iio (⟨k, hk⟩ : Fin n)) (x := ⟨k, hk⟩)
        (fun h => lt_irrefl _ (Set.mem_Iio.1 h))
      apply h3
      refine Submodule.span_mono ?_ h1
      rintro _ ⟨i, hi, rfl⟩
      exact ⟨⟨i, lt_trans hi hk⟩, hi, rfl⟩
    have hBpos := hpos _ hrem
    have hs : Real.sqrt (B (gsRem B a k) (gsRem B a k)) ≠ 0 :=
      (Real.sqrt_pos.2 hBpos).ne'
    have horth : ∀ j < k, B (gsVec B a j) (gsRem B a k) = 0 := by
      intro j hj
      unfold gsRem
      rw [map_sub, map_sum]
      simp only [map_smul, smul_eq_mul]
      rw [Finset.sum_eq_single (⟨j, hj⟩ : Fin k)]
      · rw [hprev j hj j hj, if_pos rfl, mul_one, sub_self]
      · intro i _ hi
        rw [hprev j hj i i.isLt, if_neg (fun h => hi (Fin.ext h.symm)), mul_zero]
      · exact fun h => absurd (Finset.mem_univ _) h
    refine ⟨fun j hj => ?_, ?_, hrem⟩
    · rcases lt_or_eq_of_le hj with h | h
      · rw [if_neg h.ne, gsVec_eq B a k, map_smul, horth j h, smul_zero]
      · subst h
        rw [if_pos rfl, gsVec_eq, map_smul, map_smul, ContinuousLinearMap.smul_apply,
          smul_eq_mul, smul_eq_mul]
        have h1 := Real.mul_self_sqrt hBpos.le
        field_simp
    · rw [gsVec_eq]
      refine Submodule.smul_mem _ _ (Submodule.sub_mem _ (Submodule.subset_span
        (mem_image_of_mem a (le_refl k))) ?_)
      exact Submodule.span_mono (image_subset _ Iio_subset_Iic_self) hsum

theorem gs_map (B B' : E →L[ℝ] E →L[ℝ] ℝ) (L : E →L[ℝ] E)
    (h : ∀ u w, B' (L u) (L w) = B u w) (a a' : ℕ → E) (n : ℕ)
    (ha : ∀ k < n, a' k = L (a k)) (k : ℕ) (hk : k < n) : gsVec B' a' k = L (gsVec B a k) := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    have hrem : gsRem B' a' k = L (gsRem B a k) := by
      unfold gsRem
      rw [map_sub, map_sum, ha k hk]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [ih j j.isLt (j.isLt.trans hk), map_smul, h]
    rw [gsVec_eq, gsVec_eq, hrem, h, map_smul]

theorem contDiff_gs (B : ℝ → E →L[ℝ] E →L[ℝ] ℝ) (hB : ContDiff ℝ ∞ B)
    (hsym : ∀ t u w, B t u w = B t w u) (hpos : ∀ t u, u ≠ 0 → 0 < B t u u)
    (a : ℝ → ℕ → E) (n : ℕ) (ha : ∀ k < n, ContDiff ℝ ∞ (fun t => a t k))
    (hli : ∀ t, LinearIndependent ℝ (fun i : Fin n => a t i)) (k : ℕ) (hk : k < n) :
    ContDiff ℝ ∞ (fun t => gsVec (B t) (a t) k) := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    have hrem : ContDiff ℝ ∞ (fun t => gsRem (B t) (a t) k) := by
      unfold gsRem
      refine (ha k hk).sub (ContDiff.sum fun j _ => ?_)
      have hj := ih j j.isLt (j.isLt.trans hk)
      exact ((hB.clm_apply hj).clm_apply (ha k hk)).smul hj
    have hp : ∀ t, 0 < B t (gsRem (B t) (a t) k) (gsRem (B t) (a t) k) := fun t =>
      hpos t _ (gs_ortho (B t) (hsym t) (hpos t) (a t) n (hli t) k hk).2.2
    have h : (fun t => gsVec (B t) (a t) k) = fun t =>
        (Real.sqrt (B t (gsRem (B t) (a t) k) (gsRem (B t) (a t) k)))⁻¹ • gsRem (B t) (a t) k :=
      funext fun t => gsVec_eq _ _ _
    rw [h]
    exact ((((hB.clm_apply hrem).clm_apply hrem).sqrt fun t => (hp t).ne').inv
      fun t => (Real.sqrt_pos.2 (hp t)).ne').smul hrem

end Gram

set_option maxHeartbeats 1600000 in
theorem exists_frame (T : FloerTarget) (p : FloerEnd T) (J : AlmostComplexStructure T.I T.M)
    (hJ : T.σ.IsCompatibleWith J) (G : Germ T p) :
    ∃ Fr : p.Frame J (Module.finrank ℝ T.E), Fr.flow = G.flow := by
  haveI : T.I.Boundaryless := ⟨T.boundaryless⟩
  haveI := T.σ.manifold
  haveI := T.σ.finite
  haveI : CompleteSpace T.E := FiniteDimensional.complete ℝ T.E
  set x0 := p.loop 0 with hx0
  set γ : ℝ → T.M := fun t => p.loop (t : FloerTime) with hγdef
  have hγ : ContMDiff 𝓘(ℝ, ℝ) T.I ∞ γ := p.smooth
  have hγper : Function.Periodic γ 1 := fun t => by
    simp only [hγdef, AddCircle.coe_add_period]
  have htr : ∀ t, G.flow t x0 = γ t := G.trajectory
  set P : ℝ → T.E →L[ℝ] T.E := fun t => mfderiv T.I T.I (G.flow t) x0 with hPdef
  have hflow : ∀ a : ℝ × T.M, a ∈ G.region →
      ContMDiffAt (𝓘(ℝ, ℝ).prod T.I) T.I ∞ (Function.uncurry G.flow) a := fun a ha =>
    G.smooth.contMDiffAt (G.opened.mem_nhds ha)
  have hmd : ∀ t, MDifferentiableAt T.I T.I (G.flow t) x0 := fun t =>
    (ContMDiffAt.comp (f := fun x => (t, x)) x0 (hflow _ (G.along t))
      (contMDiffAt_const.prod_mk contMDiffAt_id)).mdifferentiableAt (by exact_mod_cast le_top)
  have hPinj : ∀ t, Function.Injective (P t) := fun t => by
    rw [injective_iff_map_eq_zero]
    exact G.injective t
  set Pe : ℝ → T.E ≃L[ℝ] T.E := fun t =>
    (LinearEquiv.ofInjectiveEndo (P t : T.E →ₗ[ℝ] T.E) (hPinj t)).toContinuousLinearEquiv
    with hPedef
  have hPe : ∀ t v, Pe t v = P t v := fun t v => rfl
  have hPes : ∀ t v, P t ((Pe t).symm v) = v := fun t v => (Pe t).apply_symm_apply v
  have hPsP : ∀ t v, (Pe t).symm (P t v) = v := fun t v => (Pe t).symm_apply_apply v
  have hP0 : ∀ v, P 0 v = v := by
    have hev : (G.flow 0) =ᶠ[𝓝 x0] id := by
      have h1 : ContinuousAt (fun x : T.M => ((0 : ℝ), x)) x0 :=
        continuousAt_const.prod continuousAt_id
      filter_upwards [h1.preimage_mem_nhds (G.opened.mem_nhds (G.along 0))] with x hx
      exact G.start x hx
    intro v
    have h := hev.mfderiv_eq (I := T.I) (I' := T.I)
    rw [mfderiv_id] at h
    exact DFunLike.congr_fun h v
  have hpoint : ∀ (t : ℝ) (y : T.M), y = x0 → ∀ w : T.E,
      (mfderiv T.I T.I (G.flow t) y w : T.E) = P t w := by
    rintro t y rfl w
    rfl
  have h10 : γ 1 = γ 0 := by
    have h := hγper 0
    rwa [zero_add] at h
  have hf1 : G.flow 1 x0 = x0 := by
    rw [htr, h10]
    rfl
  have hPadd : ∀ t v, P (t + 1) v = P t (P 1 v) := by
    intro t v
    have h0 : G.flow (t + 1) =ᶠ[𝓝 x0] fun x => G.flow t (G.flow 1 x) := G.period t
    have h1 := h0.mfderiv_eq (I := T.I) (I' := T.I)
    have h2 : MDifferentiableAt T.I T.I (G.flow t) (G.flow 1 x0) := by
      rw [hf1]; exact hmd t
    have h3 := mfderiv_comp x0 h2 (hmd 1)
    have h4 := DFunLike.congr_fun (h1.trans h3) v
    exact h4.trans (hpoint t _ hf1 _)
  -- coordinates near one time
  have hsrc : ∀ s0 : ℝ, ∀ᶠ s in 𝓝 s0, γ s ∈ (extChartAt T.I (γ s0)).source := fun s0 =>
    (hγ.continuous.continuousAt (x := s0)).preimage_mem_nhds
      ((isOpen_extChartAt_source (γ s0)).mem_nhds (mem_extChartAt_source (γ s0)))
  set Φ : ℝ → ℝ → T.E →L[ℝ] T.E := fun s0 s =>
    (mfderiv T.I 𝓘(ℝ, T.E) (extChartAt T.I (γ s0)) (γ s) : T.E →L[ℝ] T.E).comp (P s)
    with hΦdef
  have hΦ : ∀ s0, ContDiffAt ℝ ∞ (Φ s0) s0 := by
    intro s0
    set q := γ s0 with hq
    set e0 := extChartAt T.I x0 with he0
    set y0 := e0 x0 with hy0
    have hy0t : y0 ∈ e0.target := mem_extChartAt_target x0
    have hψ0 : e0.symm y0 = x0 := e0.left_inv (mem_extChartAt_source x0)
    set g := fun b : ℝ × T.E => extChartAt T.I q (G.flow b.1 (e0.symm b.2)) with hgdef
    have hg : ContDiffAt ℝ ∞ g (s0, y0) := by
      have hm : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, T.E)) (𝓘(ℝ, ℝ).prod T.I) ∞
          (fun b : ℝ × T.E => (b.1, e0.symm b.2)) (s0, y0) :=
        contMDiffAt_fst.prod_mk (ContMDiffAt.comp (f := Prod.snd) (s0, y0)
          (contMDiffAt_chart_symm (I := T.I) x0 hy0t) contMDiffAt_snd)
      have hf : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, T.E)) T.I ∞
          (fun b : ℝ × T.E => G.flow b.1 (e0.symm b.2)) (s0, y0) :=
        ContMDiffAt.comp (f := fun b : ℝ × T.E => (b.1, e0.symm b.2)) (s0, y0)
          (hflow _ (show (s0, e0.symm y0) ∈ G.region by rw [hψ0]; exact G.along s0)) hm
      have hc : ContMDiffAt T.I 𝓘(ℝ, T.E) ∞ (extChartAt T.I q) (G.flow s0 (e0.symm y0)) := by
        have h : G.flow s0 (e0.symm y0) ∈ (chartAt T.B q).source := by
          rw [hψ0, htr s0]
          exact mem_chart_source T.B q
        exact (contMDiffOn_extChartAt (I := T.I) (n := ∞) (x := q)).contMDiffAt
          ((chartAt T.B q).open_source.mem_nhds h)
      have hcomp := ContMDiffAt.comp (f := fun b : ℝ × T.E => G.flow b.1 (e0.symm b.2)) (s0, y0)
        hc hf
      rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at hcomp
      exact hcomp.contDiffAt
    set W : ℝ → T.E →L[ℝ] T.E := fun t =>
      (fderiv ℝ g (t, y0)).comp (ContinuousLinearMap.inr ℝ ℝ T.E) with hWdef
    have hW : ContDiffAt ℝ ∞ W s0 := by
      have h1 : ContDiffAt ℝ ∞ (fderiv ℝ g) (s0, y0) := hg.fderiv_right (m := ∞) (by simp)
      have h2 : ContDiffAt ℝ ∞ (fun t : ℝ => fderiv ℝ g (t, y0)) s0 :=
        h1.comp s0 (contDiffAt_id.prod contDiffAt_const)
      exact h2.clm_comp contDiffAt_const
    refine hW.congr_of_eventuallyEq ?_
    have hd : ∀ᶠ b in 𝓝 (s0, y0), DifferentiableAt ℝ g b := by
      have h1 : ContDiffAt ℝ 1 g (s0, y0) := hg.of_le (by exact_mod_cast le_top)
      filter_upwards [h1.eventually (by simp)] with b hb
      exact hb.differentiableAt le_rfl
    have hd' : ∀ᶠ t in 𝓝 s0, DifferentiableAt ℝ g (t, y0) :=
      (continuousAt_id.prod continuousAt_const : ContinuousAt (fun t : ℝ => (t, y0)) s0).eventually
        hd
    filter_upwards [hd', hsrc s0] with t ht hts
    apply ContinuousLinearMap.ext
    intro w
    have hfl : MDifferentiableAt T.I T.I (G.flow t) x0 := hmd t
    have hec : MDifferentiableAt T.I 𝓘(ℝ, T.E) (extChartAt T.I q) (G.flow t x0) :=
      mdifferentiableAt_chart q (by rw [htr t]; exact hts)
    have hcomp := mfderiv_comp x0 hec hfl
    have hm := (hec.comp x0 hfl).mfderiv
    rw [T.I.range_eq_univ, fderivWithin_univ] at hm
    have hslice : fderiv ℝ (fun y => g (t, y)) y0 = W t :=
      (ht.hasFDerivAt.comp y0 (hasFDerivAt_prod_mk_right t y0)).fderiv
    symm
    calc W t w = fderiv ℝ (fun y => g (t, y)) y0 w := by rw [hslice]
      _ = mfderiv T.I 𝓘(ℝ, T.E) (extChartAt T.I q ∘ G.flow t) x0 w :=
        (DFunLike.congr_fun hm w).symm
      _ = mfderiv T.I 𝓘(ℝ, T.E) (extChartAt T.I q) (G.flow t x0)
            (mfderiv T.I T.I (G.flow t) x0 w) := DFunLike.congr_fun hcomp w
      _ = _ := mfderiv_point T.I q (htr t) _
  -- the almost complex structure read through the linearized flow
  set K : ℝ → ℝ → T.E →L[ℝ] T.E := fun s0 t =>
    (mfderiv T.I 𝓘(ℝ, T.E) (extChartAt T.I (γ s0)) (γ t) : T.E →L[ℝ] T.E).comp
      ((J.endo (γ t) : T.E →L[ℝ] T.E).comp
        (mfderiv 𝓘(ℝ, T.E) T.I (extChartAt T.I (γ s0)).symm
          (extChartAt T.I (γ s0) (γ t)) : T.E →L[ℝ] T.E)) with hKdef
  have hK : ∀ s0, ContDiffAt ℝ ∞ (K s0) s0 := fun s0 =>
    contDiffAt_clm_of_apply (K s0) s0 fun u => smooth_complexCoord T.I J γ hγ s0 u
  set Jt : ℝ → T.E →L[ℝ] T.E := fun t =>
    ((Pe t).symm : T.E →L[ℝ] T.E).comp ((J.endo (γ t) : T.E →L[ℝ] T.E).comp (P t)) with hJtdef
  have hJtv : ∀ t v, Jt t v = (Pe t).symm (J.endo (γ t) (P t v)) := fun t v => rfl
  have hcancel : ∀ s0 t, γ t ∈ (extChartAt T.I (γ s0)).source → ∀ w : T.E,
      (mfderiv 𝓘(ℝ, T.E) T.I (extChartAt T.I (γ s0)).symm (extChartAt T.I (γ s0) (γ t))
        (mfderiv T.I 𝓘(ℝ, T.E) (extChartAt T.I (γ s0)) (γ t) w) : T.E) = w :=
    fun s0 t ht w => (chartEquiv T.I (γ s0) ht).symm_apply_apply w
  have hKΦ : ∀ s0 t, γ t ∈ (extChartAt T.I (γ s0)).source → ∀ w : T.E,
      K s0 t (Φ s0 t w) = mfderiv T.I 𝓘(ℝ, T.E) (extChartAt T.I (γ s0)) (γ t)
        (J.endo (γ t) (P t w)) := by
    intro s0 t ht w
    have h := hcancel s0 t ht (P t w)
    exact congrArg (fun z : T.E =>
      (mfderiv T.I 𝓘(ℝ, T.E) (extChartAt T.I (γ s0)) (γ t) (J.endo (γ t) z) : T.E)) h
  have hJtsm : ContDiff ℝ ∞ Jt := by
    refine contDiff_iff_contDiffAt.2 fun s0 => ?_
    have hΨ : ∀ t, γ t ∈ (extChartAt T.I (γ s0)).source →
        ∃ Ψ : T.E ≃L[ℝ] T.E, (Ψ : T.E →L[ℝ] T.E) = Φ s0 t := by
      intro t ht
      refine ⟨(Pe t).trans (chartEquiv T.I (γ s0) ht), ?_⟩
      apply ContinuousLinearMap.ext
      intro v
      rfl
    have hinv : ContDiffAt ℝ ∞ (fun t => (Φ s0 t).inverse) s0 := by
      obtain ⟨Ψ, hΨ0⟩ := hΨ s0 (mem_extChartAt_source (γ s0))
      have h : ContDiffAt ℝ ∞ (ContinuousLinearMap.inverse (R := ℝ) (M := T.E) (M₂ := T.E))
          (Φ s0 s0) := by
        rw [← hΨ0]
        exact contDiffAt_map_inverse Ψ
      exact h.comp s0 (hΦ s0)
    have h : ContDiffAt ℝ ∞ (fun t => (Φ s0 t).inverse.comp ((K s0 t).comp (Φ s0 t))) s0 :=
      hinv.clm_comp ((hK s0).clm_comp (hΦ s0))
    refine h.congr_of_eventuallyEq ?_
    filter_upwards [hsrc s0] with t ht
    apply ContinuousLinearMap.ext
    intro v
    obtain ⟨Ψ, hΨt⟩ := hΨ t ht
    have h1 : K s0 t (Φ s0 t v) = Φ s0 t (Jt t v) := by
      rw [hKΦ s0 t ht v]
      exact congrArg (fun z : T.E =>
        (mfderiv T.I 𝓘(ℝ, T.E) (extChartAt T.I (γ s0)) (γ t) z : T.E))
        (hPes t (J.endo (γ t) (P t v))).symm
    change Jt t v = (Φ s0 t).inverse (K s0 t (Φ s0 t v))
    rw [h1, ← hΨt, ContinuousLinearMap.inverse_equiv]
    exact (Ψ.symm_apply_apply _).symm
  have hJsq : ∀ t v, Jt t (Jt t v) = -v := by
    intro t v
    rw [hJtv, hJtv, hPes]
    have h : (J.endo (γ t) (J.endo (γ t) (P t v)) : T.E) = -(P t v) := J.sq (γ t) (P t v)
    rw [h, map_neg, hPsP]
  -- the metric
  set Ω : ℝ → T.E →L[ℝ] T.E →L[ℝ] ℝ := fun t =>
    LinearMap.toContinuousLinearMap
      ((LinearMap.toContinuousLinearMap : (T.E →ₗ[ℝ] ℝ) ≃ₗ[ℝ] (T.E →L[ℝ] ℝ)).toLinearMap ∘ₗ
        (T.σ.omega (γ t) : T.E →ₗ[ℝ] T.E →ₗ[ℝ] ℝ)) with hΩdef
  set B : ℝ → T.E →L[ℝ] T.E →L[ℝ] ℝ := fun t =>
    (Ω t).bilinearComp (P t) ((J.endo (γ t) : T.E →L[ℝ] T.E).comp (P t)) with hBdef
  have hBv : ∀ t u w, B t u w = T.σ.omega (γ t) (P t u) (J.endo (γ t) (P t w)) :=
    fun t u w => rfl
  have hbase : ∀ y z : T.M, y = z → ∀ a b : T.E,
      T.σ.omega y a (J.endo y b) = T.σ.omega z a (J.endo z b) := by
    rintro y z rfl a b
    rfl
  have hsym : ∀ t u w, B t u w = B t w u := by
    intro t u w
    rw [hBv, hBv]
    have h1 := hJ.2 (γ t) (P t u) (J.endo (γ t) (P t w))
    rw [J.sq (γ t) (P t w), map_neg] at h1
    rw [← h1, T.σ.skew (γ t) (J.endo (γ t) (P t u)) (P t w), neg_neg]
  have hpos : ∀ t u, u ≠ 0 → 0 < B t u u := by
    intro t u hu
    rw [hBv]
    exact hJ.1 (γ t) (P t u) fun h => hu (hPinj t (h.trans (map_zero (P t)).symm))
  have hBper : ∀ t u w, B (t + 1) u w = B t (P 1 u) (P 1 w) := by
    intro t u w
    rw [hBv, hBv, hPadd, hPadd]
    exact hbase _ _ (hγper t) _ _
  have hBsm : ContDiff ℝ ∞ B := by
    refine contDiff_iff_contDiffAt.2 fun s0 => ?_
    refine contDiffAt_clm_of_apply B s0 fun u => ?_
    refine contDiffAt_clm_of_apply (fun t => B t u) s0 fun w => ?_
    have heγ : ContDiffAt ℝ ∞ (fun t => extChartAt T.I (γ s0) (γ t)) s0 := by
      have h : γ s0 ∈ (chartAt T.B (γ s0)).source := mem_chart_source T.B (γ s0)
      exact (((contMDiffOn_extChartAt (I := T.I) (n := ∞) (x := γ s0)).contMDiffAt
        ((chartAt T.B (γ s0)).open_source.mem_nhds h)).comp s0 (hγ s0)).contDiffAt
    have hform : ContDiffAt ℝ ∞ (fun t => formCLM T.σ (γ s0) (extChartAt T.I (γ s0) (γ t)))
        s0 := by
      have h := (contDiffOn_formCLM T.σ (γ s0)).contDiffAt
        ((isOpen_extChartAt_target (γ s0)).mem_nhds
          ((extChartAt T.I (γ s0)).map_source (mem_extChartAt_source (γ s0))))
      exact ContDiffAt.comp (g := formCLM T.σ (γ s0))
        (f := fun t => extChartAt T.I (γ s0) (γ t)) s0 h heγ
    have h : ContDiffAt ℝ ∞ (fun t => formCLM T.σ (γ s0) (extChartAt T.I (γ s0) (γ t))
        (Φ s0 t u) (K s0 t (Φ s0 t w))) s0 :=
      (hform.clm_apply ((hΦ s0).clm_apply contDiffAt_const)).clm_apply
        ((hK s0).clm_apply ((hΦ s0).clm_apply contDiffAt_const))
    refine h.congr_of_eventuallyEq ?_
    filter_upwards [hsrc s0] with t ht
    set e := extChartAt T.I (γ s0) with he
    have hz : e (γ t) ∈ e.target := e.map_source ht
    have hl : e.symm (e (γ t)) = γ t := e.left_inv ht
    have hgen : ∀ (y : T.M), y = γ t → ∀ a b : T.E,
        T.σ.omega y a b = T.σ.omega (γ t) a b := by
      rintro y rfl a b
      rfl
    have hw : mfderivWithin 𝓘(ℝ, T.E) T.I e.symm e.target (e (γ t)) =
        mfderiv 𝓘(ℝ, T.E) T.I e.symm (e (γ t)) :=
      mfderivWithin_of_isOpen (isOpen_extChartAt_target (γ s0)) hz
    have h1 : (mfderiv 𝓘(ℝ, T.E) T.I e.symm (e (γ t)) (Φ s0 t u) : T.E) = P t u :=
      hcancel s0 t ht (P t u)
    have h2 : (mfderiv 𝓘(ℝ, T.E) T.I e.symm (e (γ t)) (K s0 t (Φ s0 t w)) : T.E) =
        J.endo (γ t) (P t w) := by
      rw [hKΦ s0 t ht w]
      exact hcancel s0 t ht _
    rw [formCLM_apply]
    unfold chartTwoForm
    dsimp only
    rw [← he, hw, hBv]
    refine Eq.symm ((hgen _ hl _ _).trans ?_)
    exact congr_arg₂ (fun a b : T.E => T.σ.omega (γ t) a b) h1 h2
  -- the path of frames
  set n := Module.finrank ℝ T.E with hn
  set A : EuclideanSpace ℝ (Fin n) ≃L[ℝ] T.E := (toEuclidean (E := T.E)).symm with hA
  set C : ℝ → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) := fun t =>
    (A.symm : T.E →L[ℝ] EuclideanSpace ℝ (Fin n)).comp
      ((Jt t).comp (A : EuclideanSpace ℝ (Fin n) →L[ℝ] T.E)) with hCdef
  set R : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    (A.symm : T.E →L[ℝ] EuclideanSpace ℝ (Fin n)).comp
      ((P 1).comp (A : EuclideanSpace ℝ (Fin n) →L[ℝ] T.E)) with hRdef
  have hCv : ∀ t v, C t v = A.symm (Jt t (A v)) := fun t v => rfl
  have hRv : ∀ v, R v = A.symm (P 1 (A v)) := fun v => rfl
  have hCsm : ContDiff ℝ ∞ C := contDiff_const.clm_comp (hJtsm.clm_comp contDiff_const)
  have hCsq : ∀ t, C t * C t = -1 := by
    intro t
    apply ContinuousLinearMap.ext
    intro v
    change C t (C t v) = -v
    rw [hCv, hCv, A.apply_symm_apply, hJsq, map_neg, A.symm_apply_apply]
  have hRu : IsUnit R := by
    refine isUnit_of_injective R fun a b h => ?_
    rw [hRv, hRv] at h
    exact A.injective (hPinj 1 (A.symm.injective h))
  have hRC : R * C 1 = C 0 * R := by
    apply ContinuousLinearMap.ext
    intro v
    change R (C 1 v) = C 0 (R v)
    rw [hRv, hCv, hCv, hRv, A.apply_symm_apply, A.apply_symm_apply]
    congr 1
    have h1 : P 1 (Jt 1 (A v)) = J.endo (γ 1) (P 1 (A v)) := by
      rw [hJtv]; exact hPes 1 _
    have h2 : ∀ w : T.E, Jt 0 w = J.endo (γ 0) w := by
      intro w
      have h3 : P 0 (Jt 0 w) = J.endo (γ 0) (P 0 w) := by rw [hJtv]; exact hPes 0 _
      rw [hP0, hP0] at h3
      exact h3
    rw [h1, h2]
    exact congrArg (fun q => (show T.E from J.endo q (P 1 (A v)))) h10
  obtain ⟨N, hN, hNu, hN0, hN1⟩ := (hasPath_of_conj C hCsm hCsq R hRu hRC).inverse
  set e : ℕ → EuclideanSpace ℝ (Fin n) := fun i =>
    if h : i < n then EuclideanSpace.single (⟨i, h⟩ : Fin n) (1 : ℝ) else 0 with hedef
  set a : ℝ → ℕ → T.E := fun t i => A (N t (e i)) with hadef
  have hasm : ∀ k < n, ContDiff ℝ ∞ (fun t => a t k) := fun k _ =>
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] T.E).contDiff.comp (hN.clm_apply contDiff_const)
  have hli : ∀ t, LinearIndependent ℝ (fun i : Fin n => a t i) := by
    intro t
    have h1 : LinearIndependent ℝ (fun i : Fin n => EuclideanSpace.single i (1 : ℝ)) := by
      have h := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.linearIndependent
      have he : ⇑(EuclideanSpace.basisFun (Fin n) ℝ).toBasis =
          fun i : Fin n => EuclideanSpace.single i (1 : ℝ) := by
        funext i
        simp
      rwa [he] at h
    have hinj : Function.Injective (N t) := by
      obtain ⟨u, hu⟩ := hNu t
      intro x y h
      have h' : ∀ w, (↑u⁻¹ : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
          (N t w) = w := by
        intro w
        have h2 := DFunLike.congr_fun u.inv_mul w
        rw [← hu]
        exact h2
      rw [← h' x, ← h' y, h]
    have h2 := h1.map' (((A : EuclideanSpace ℝ (Fin n) →L[ℝ] T.E).comp (N t) :
        EuclideanSpace ℝ (Fin n) →L[ℝ] T.E) : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] T.E)
      (LinearMap.ker_eq_bot.2 (A.injective.comp hinj))
    have h3 : (fun i : Fin n => a t i) =
        (((A : EuclideanSpace ℝ (Fin n) →L[ℝ] T.E).comp (N t) :
          EuclideanSpace ℝ (Fin n) →L[ℝ] T.E) : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] T.E) ∘
          fun i : Fin n => EuclideanSpace.single i (1 : ℝ) := by
      funext i
      simp only [hadef, hedef, dif_pos i.isLt, Fin.eta]
      rfl
    rw [h3]
    exact h2
  set b : ℝ → ℕ → T.E := fun t i => gsVec (B t) (a t) i with hbdef
  have hbsm : ∀ i < n, ContDiff ℝ ∞ (fun t => b t i) := fun i hi =>
    contDiff_gs B hBsm hsym hpos a n hasm hli i hi
  have hbo : ∀ t (i j : Fin n), B t (b t i) (b t j) = if i = j then 1 else 0 := by
    intro t i j
    rcases le_total (i : ℕ) j with h | h
    · have h1 := (gs_ortho (B t) (hsym t) (hpos t) (a t) n (hli t) j j.isLt).1 i h
      simp only [hbdef, h1, Fin.ext_iff]
    · have h1 := (gs_ortho (B t) (hsym t) (hpos t) (a t) n (hli t) i i.isLt).1 j h
      rw [hsym]
      simp only [hbdef, h1, Fin.ext_iff, eq_comm]
  set L : ℝ → EuclideanSpace ℝ (Fin n) →L[ℝ] T.E := fun t =>
    ∑ i : Fin n, (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).smulRight (b t i)
    with hLdef
  have hLv : ∀ t v, L t v = ∑ i : Fin n, v i • b t i := by
    intro t v
    simp only [hLdef, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smulRight_apply]
    rfl
  have hLsm : ContDiff ℝ ∞ L :=
    ContDiff.sum fun i _ => contDiff_const.smulRight (hbsm i i.isLt)
  have hLB : ∀ t v w, B t (L t v) (L t w) = ⟪v, w⟫ := by
    intro t v w
    rw [hLv, hLv]
    simp only [map_sum, map_smul, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply,
      smul_eq_mul, hbo, mul_ite, mul_one, mul_zero]
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_ite_eq' Finset.univ i, if_pos (Finset.mem_univ i)]
    simp [mul_comm]
  have hLeq : ∀ t ∈ Ioo (3 / 4 : ℝ) (5 / 4), ∀ v, L t v = (Pe 1).symm (L (t - 1) v) := by
    intro t ht v
    have ha : ∀ k < n, a t k = ((Pe 1).symm : T.E →L[ℝ] T.E) (a (t - 1) k) := by
      intro k _
      have h1 : N t = Ring.inverse R := hN1 t (le_of_lt ht.1)
      have h2 : N (t - 1) = 1 := hN0 (t - 1) (by linarith [ht.2])
      change A (N t (e k)) = (Pe 1).symm (A (N (t - 1) (e k)))
      rw [h1, h2, ContinuousLinearMap.one_apply]
      have h3 : R (Ring.inverse R (e k)) = e k :=
        DFunLike.congr_fun (Ring.mul_inverse_cancel R hRu) (e k)
      rw [hRv] at h3
      have h4 : P 1 (A (Ring.inverse R (e k))) = A (e k) := by
        have h5 := congrArg A h3
        rwa [A.apply_symm_apply] at h5
      rw [← h4, hPsP]
    have hiso : ∀ u w, B t (((Pe 1).symm : T.E →L[ℝ] T.E) u) (((Pe 1).symm : T.E →L[ℝ] T.E) w) =
        B (t - 1) u w := by
      intro u w
      have h := hBper (t - 1) ((Pe 1).symm u) ((Pe 1).symm w)
      rw [sub_add_cancel, hPes, hPes] at h
      exact h
    have hb : ∀ i : Fin n, b t i = (Pe 1).symm (b (t - 1) i) := fun i =>
      gs_map (B (t - 1)) (B t) _ hiso (a (t - 1)) (a t) n ha i i.isLt
    rw [hLv, hLv, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, hb i]
  set F : ℝ → EuclideanSpace ℝ (Fin n) →L[ℝ] T.E := fun t => (P t).comp (L t) with hFdef
  have hFv : ∀ t v, F t v = P t (L t v) := fun t v => rfl
  have hFeq : ∀ t ∈ Ioo (3 / 4 : ℝ) (5 / 4), ∀ v, F t v = F (t - 1) v := by
    intro t ht v
    rw [hFv, hFv, hLeq t ht v]
    have h := hPadd (t - 1) ((Pe 1).symm (L (t - 1) v))
    rw [sub_add_cancel, hPes] at h
    exact h
  have hFinj : ∀ t, Function.Injective (F t) := by
    intro t
    rw [injective_iff_map_eq_zero]
    intro v hv
    have h1 : L t v = 0 := hPinj t (hv.trans (map_zero (P t)).symm)
    have h2 := hLB t v v
    rw [h1, map_zero] at h2
    exact inner_self_eq_zero.1 h2.symm
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = Module.finrank ℝ T.E := by
    rw [finrank_euclideanSpace_fin]
  set Fr : ℝ → EuclideanSpace ℝ (Fin n) ≃L[ℝ] T.E := fun t =>
    (LinearMap.linearEquivOfInjective (F (Int.fract t) : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] T.E)
      (hFinj (Int.fract t)) hdim).toContinuousLinearEquiv with hFrdef
  have hFrv : ∀ t v, Fr t v = F (Int.fract t) v := fun t v => rfl
  have hγfr : ∀ t, γ (Int.fract t) = γ t := by
    intro t
    have h := hγper.sub_int_mul_eq ⌊t⌋ (x := t)
    rwa [mul_one] at h
  have hnear : ∀ t0 : ℝ, ∀ v, ∀ᶠ t in 𝓝 t0,
      Fr t v = F (t - ⌊t0⌋) v ∧ γ t = γ (t - ⌊t0⌋) := by
    intro t0 v
    set k := ⌊t0⌋ with hk
    have hγk : ∀ t, γ t = γ (t - k) := by
      intro t
      have h := hγper.sub_int_mul_eq k (x := t)
      rw [mul_one] at h
      exact h.symm
    by_cases hint : (k : ℝ) = t0
    · have hn' : Ioo ((k : ℝ) - 1 / 4) ((k : ℝ) + 1 / 4) ∈ 𝓝 t0 :=
        Ioo_mem_nhds (by linarith) (by linarith)
      filter_upwards [hn'] with t ht
      refine ⟨?_, hγk t⟩
      rw [hFrv]
      rcases lt_or_le t k with h | h
      · have hfl : ⌊t⌋ = k - 1 := by
          rw [Int.floor_eq_iff]
          push_cast
          exact ⟨by linarith [ht.1], by linarith⟩
        have hfr : Int.fract t = t - k + 1 := by
          rw [Int.fract, hfl]; push_cast; ring
        rw [hfr, hFeq (t - k + 1) ⟨by linarith [ht.1], by linarith⟩ v, add_sub_cancel_right]
      · have hfl : ⌊t⌋ = k := by
          rw [Int.floor_eq_iff]
          exact ⟨h, by linarith [ht.2]⟩
        rw [Int.fract, hfl]
    · have h1 : (k : ℝ) < t0 := lt_of_le_of_ne (Int.floor_le t0) hint
      have h2 : t0 < (k : ℝ) + 1 := Int.lt_floor_add_one t0
      filter_upwards [Ioo_mem_nhds h1 h2] with t ht
      refine ⟨?_, hγk t⟩
      have hfl : ⌊t⌋ = k := by
        rw [Int.floor_eq_iff]
        exact ⟨le_of_lt ht.1, ht.2⟩
      rw [hFrv, Int.fract, hfl]
  have hmk : ∀ y z : T.M, y = z → ∀ c d : T.E, c = d →
      (⟨y, c⟩ : TangentBundle T.I T.M) = ⟨z, d⟩ := by
    rintro y z rfl c d rfl
    rfl
  have hsmF : ∀ v, ∀ s0, ContMDiffAt 𝓘(ℝ, ℝ) T.I.tangent ∞
      (fun s => (⟨γ s, F s v⟩ : TangentBundle T.I T.M)) s0 := by
    intro v s0
    rw [Bundle.contMDiffAt_totalSpace]
    refine ⟨hγ s0, ?_⟩
    have h : ContDiffAt ℝ ∞ (fun s => Φ s0 s (L s v)) s0 :=
      (hΦ s0).clm_apply (hLsm.contDiffAt.clm_apply contDiffAt_const)
    refine h.contMDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [hsrc s0] with s hs
    exact triv_snd T.I (γ s0) hs (F s v)
  refine ⟨{
    compatible := hJ
    hSmooth := p.smoothH
    hPeriodic := fun s => by
      funext x
      simp only [AddCircle.coe_add_period]
    periodic := hγper
    frame := fun t => Fr t
    framePeriodic := fun t v => by
      refine hmk _ _ (hγper t) _ _ ?_
      change F (Int.fract (t + 1)) v = F (Int.fract t) v
      rw [Int.fract_add_one]
    frameSmooth := fun v t0 => by
      have h1 := hsmF v (t0 - ⌊t0⌋)
      have h2 : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (fun t : ℝ => t - ⌊t0⌋) t0 :=
        (contDiff_id.sub contDiff_const).contMDiff.contMDiffAt
      refine (h1.comp t0 h2).congr_of_eventuallyEq ?_
      filter_upwards [hnear t0 v] with t ht
      exact hmk _ _ ht.2 _ _ ht.1
    metric := fun t v w => by
      change ⟪v, w⟫ = T.σ.omega (γ t) (F (Int.fract t) v) (J.endo (γ t) (F (Int.fract t) w))
      rw [← hLB (Int.fract t) v w, hBv, hFv, hFv]
      exact hbase _ _ (hγfr t) _ _
    flow := G.flow
    region := G.region
    opened := G.opened
    along := G.along
    smooth := G.smooth
    start := G.start
    trajectory := G.trajectory
    ode := fun t x h => (G.ode t x h).2
    segment := G.segment }, rfl⟩

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap

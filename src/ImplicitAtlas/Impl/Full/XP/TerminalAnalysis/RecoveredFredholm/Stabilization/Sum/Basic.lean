import ImplicitAtlas.Specs.Full.EL.StabilizationCharts
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Stabilization.Core.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Stabilization.Chart.Basic

/-!
# Stabilization charts are compatible with direct sums

Pardon, Appendix B.13 and (C.13.2), (C.13.21). The auxiliary directions come first,
so the two block permutations produced by the direct sum of the two exact sequences
are cancelled by the ratio of the Koszul signs of `DetFrame.pair`.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Stabilization.Sum

open ImplicitAtlas.Full.EL DetFrame
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Stabilization.Core
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Stabilization.Chart

set_option synthInstance.maxHeartbeats 80000
set_option maxHeartbeats 1600000

theorem det_frame_mul {V : Type} [AddCommGroup V] [Module ℝ V] (p q r : Frame V) :
    p.det r = p.det q * q.det r := by
  have h := AlternatingMap.eq_smul_basis_det q p.det
  exact congrArg (fun g => g r) h

theorem push_append_refl {X Y K : Type} [AddCommGroup X] [Module ℝ X] [AddCommGroup Y]
    [Module ℝ Y] [AddCommGroup K] [Module ℝ K] [FiniteDimensional ℝ X]
    [FiniteDimensional ℝ Y] [FiniteDimensional ℝ K] (e : (X × Y) ≃ₗ[ℝ] K) (x : Frame X)
    (y : Frame Y) :
    push (append x y (LinearEquiv.refl ℝ (X × Y))) e = append x y e := by
  have h := push_append_compat (LinearEquiv.refl ℝ (X × Y)) e (LinearEquiv.refl ℝ X)
    (LinearEquiv.refl ℝ Y) e x y (fun p => rfl)
  rwa [push_refl_frame, push_refl_frame] at h

theorem append_eq_of_compat {X Y X' Y' K : Type} [AddCommGroup X] [Module ℝ X]
    [AddCommGroup Y] [Module ℝ Y] [AddCommGroup X'] [Module ℝ X'] [AddCommGroup Y']
    [Module ℝ Y'] [AddCommGroup K] [Module ℝ K] [FiniteDimensional ℝ X]
    [FiniteDimensional ℝ Y] [FiniteDimensional ℝ X'] [FiniteDimensional ℝ Y']
    [FiniteDimensional ℝ K] (e : (X × Y) ≃ₗ[ℝ] K) (e' : (X' × Y') ≃ₗ[ℝ] K) (ξ : X ≃ₗ[ℝ] X')
    (η : Y ≃ₗ[ℝ] Y') (x : Frame X) (y : Frame Y) (h : ∀ p, e p = e' (ξ p.1, η p.2)) :
    append x y e = append (push x ξ) (push y η) e' := by
  have h' := push_append_compat e e' ξ η (LinearEquiv.refl ℝ K) x y h
  rwa [push_refl_frame] at h'

theorem det_append_same {X Y K : Type} [AddCommGroup X] [Module ℝ X] [AddCommGroup Y]
    [Module ℝ Y] [AddCommGroup K] [Module ℝ K] [FiniteDimensional ℝ X]
    [FiniteDimensional ℝ Y] [FiniteDimensional ℝ K] (v : (X × Y) ≃ₗ[ℝ] K) (x x' : Frame X)
    (y y' : Frame Y) :
    (append x' y' v).det (append x y v) = x'.det x * y'.det y :=
  det_append_block ((LinearMap.fst ℝ X Y).comp v.symm.toLinearMap) v v (fun p => by simp)
    (fun p => by simp) (fun _ => rfl) x x' y y'

section Sides

variable {B A B' A' K K' K'' B'' A'' : Type} [AddCommGroup B] [Module ℝ B] [AddCommGroup A]
  [Module ℝ A] [AddCommGroup B'] [Module ℝ B'] [AddCommGroup A'] [Module ℝ A'] [AddCommGroup K]
  [Module ℝ K] [AddCommGroup K'] [Module ℝ K'] [AddCommGroup K''] [Module ℝ K'']
  [AddCommGroup B''] [Module ℝ B''] [AddCommGroup A''] [Module ℝ A''] [FiniteDimensional ℝ B]
  [FiniteDimensional ℝ A] [FiniteDimensional ℝ B'] [FiniteDimensional ℝ A']
  [FiniteDimensional ℝ K] [FiniteDimensional ℝ K'] [FiniteDimensional ℝ K'']
  [FiniteDimensional ℝ B''] [FiniteDimensional ℝ A'']

/-- Direct sum of two split sequences: the block permutation `(B A)(B' A') → (B B')(A A')`. -/
theorem det_block_sum (b : Frame B) (a : Frame A) (b' : Frame B') (a' : Frame A')
    (E : (B × A) ≃ₗ[ℝ] K) (E' : (B' × A') ≃ₗ[ℝ] K') (v : (K × K') ≃ₗ[ℝ] K'')
    (wB : (B × B') ≃ₗ[ℝ] B'') (u : (A × A') ≃ₗ[ℝ] A'') (E'' : (B'' × A'') ≃ₗ[ℝ] K'')
    (hc : ∀ β α β' α', v (E (β, α), E' (β', α')) = E'' (wB (β, β'), u (α, α'))) :
    (append (append b a E) (append b' a' E') v).det
        (append (append b b' wB) (append a a' u) E'')
      = (-1) ^ (Module.finrank ℝ B' * Module.finrank ℝ A) := by
  let E₁ : ((B × B') × (A × A')) ≃ₗ[ℝ] K'' := (wB.prod u).trans E''
  have h1 : append (append b b' (LinearEquiv.refl ℝ (B × B')))
      (append a a' (LinearEquiv.refl ℝ (A × A'))) E₁
      = append (append b b' wB) (append a a' u) E'' := by
    rw [append_eq_of_compat E₁ E'' wB u _ _ (fun p => rfl), push_append_refl, push_append_refl]
  have h2 : append (append b a (LinearEquiv.refl ℝ (B × A)))
      (append b' a' (LinearEquiv.refl ℝ (B' × A'))) ((middleSwap B B' A A').trans E₁)
      = append (append b a E) (append b' a' E') v := by
    rw [append_eq_of_compat ((middleSwap B B' A A').trans E₁) v E E' _ _
      (fun p => (hc p.1.1 p.1.2 p.2.1 p.2.2).symm), push_append_refl, push_append_refl]
  have h3 := det_append_middle_swap b b' a a' E₁
  rw [h1, h2] at h3
  exact h3

theorem det_sum_frame (b : Frame B) (a : Frame A) (b' : Frame B') (a' : Frame A')
    (E : (B × A) ≃ₗ[ℝ] K) (E' : (B' × A') ≃ₗ[ℝ] K') (v : (K × K') ≃ₗ[ℝ] K'')
    (wB : (B × B') ≃ₗ[ℝ] B'') (u : (A × A') ≃ₗ[ℝ] A'') (E'' : (B'' × A'') ≃ₗ[ℝ] K'')
    (hc : ∀ β α β' α', v (E (β, α), E' (β', α')) = E'' (wB (β, β'), u (α, α')))
    (k : Frame K) (k' : Frame K') :
    (append k k' v).det (append (append b b' wB) (append a a' u) E'')
      = k.det (append b a E) * k'.det (append b' a' E')
        * (-1) ^ (Module.finrank ℝ B' * Module.finrank ℝ A) := by
  rw [det_frame_mul (append k k' v) (append (append b a E) (append b' a' E') v),
    det_append_same, det_block_sum b a b' a' E E' v wB u E'' hc]

theorem det_frame_sum (b : Frame B) (a : Frame A) (b' : Frame B') (a' : Frame A')
    (E : (B × A) ≃ₗ[ℝ] K) (E' : (B' × A') ≃ₗ[ℝ] K') (v : (K × K') ≃ₗ[ℝ] K'')
    (wB : (B × B') ≃ₗ[ℝ] B'') (u : (A × A') ≃ₗ[ℝ] A'') (E'' : (B'' × A'') ≃ₗ[ℝ] K'')
    (hc : ∀ β α β' α', v (E (β, α), E' (β', α')) = E'' (wB (β, β'), u (α, α')))
    (k : Frame K) (k' : Frame K') :
    (append (append b b' wB) (append a a' u) E'').det (append k k' v)
      = (append b a E).det k * (append b' a' E').det k'
        * (-1) ^ (Module.finrank ℝ B' * Module.finrank ℝ A) := by
  have hinv : (append (append b b' wB) (append a a' u) E'').det
      (append (append b a E) (append b' a' E') v)
      = (-1) ^ (Module.finrank ℝ B' * Module.finrank ℝ A) := by
    have h1 := det_frame_swap (append (append b a E) (append b' a' E') v)
      (append (append b b' wB) (append a a' u) E'')
    rw [det_block_sum b a b' a' E E' v wB u E'' hc] at h1
    have h2 : ((-1 : ℝ) ^ (Module.finrank ℝ B' * Module.finrank ℝ A))
        * (-1) ^ (Module.finrank ℝ B' * Module.finrank ℝ A) = 1 := by
      rw [← mul_pow]; norm_num
    linear_combination ((-1 : ℝ) ^ (Module.finrank ℝ B' * Module.finrank ℝ A)) * h1
      - ((append (append b b' wB) (append a a' u) E'').det
          (append (append b a E) (append b' a' E') v)) * h2
  rw [det_frame_mul (append (append b b' wB) (append a a' u) E'')
    (append (append b a E) (append b' a' E') v), hinv, det_append_same]
  ring

end Sides

theorem chartSum_spec {W Y V Z U T : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup T] [NormedSpace ℝ T] {F G H : Type} [AddCommGroup F] [Module ℝ F]
    [FiniteDimensional ℝ F] [AddCommGroup G] [Module ℝ G] [FiniteDimensional ℝ G]
    [AddCommGroup H] [Module ℝ H] [FiniteDimensional ℝ H]
    (D : W →L[ℝ] Y) (L : F →ₗ[ℝ] Y) (h : fredholmCondition D)
    (hs : Function.Surjective (stabilizedValue D L))
    (D' : V →L[ℝ] Z) (M : G →ₗ[ℝ] Z) (h' : fredholmCondition D')
    (ht : Function.Surjective (stabilizedValue D' M))
    (D'' : U →L[ℝ] T) (N : H →ₗ[ℝ] T) (h'' : fredholmCondition D'')
    (hu : Function.Surjective (stabilizedValue D'' N)) :
    chartSum D L D' M D'' N h h' h'' hs ht hu := by
  unfold chartSum
  intro u v w z hincl hproj hbd a k f c a' k' f' c' x y
  letI : FiniteDimensional ℝ (operatorKernel D) := h.2.1
  letI : FiniteDimensional ℝ (operatorKernel D') := h'.2.1
  letI : FiniteDimensional ℝ (operatorKernel D'') := h''.2.1
  letI : FiniteDimensional ℝ (operatorCokernel D) := h.2.2
  letI : FiniteDimensional ℝ (operatorCokernel D') := h'.2.2
  letI : FiniteDimensional ℝ (operatorCokernel D'') := h''.2.2
  letI := stabilized_finite D L h
  letI := stabilized_finite D' M h'
  letI := stabilized_finite D'' N h''
  let s := projectionLift D L
  let s' := projectionLift D' M
  let t := boundaryLift D L hs
  let t' := boundaryLift D' M ht
  let b : Frame (stabilizationImage D L) := Module.finBasis ℝ _
  let b' : Frame (stabilizationImage D' M) := Module.finBasis ℝ _
  have hmem : ∀ p : stabilizationImage D L × stabilizationImage D' M,
      (w.toLinearMap ∘ₗ LinearMap.prodMap
        (LinearMap.range (stabilizationProjection D L)).subtype
        (LinearMap.range (stabilizationProjection D' M)).subtype) p
        ∈ LinearMap.range (stabilizationProjection D'' N) := by
    rintro ⟨⟨_, κ, rfl⟩, ⟨_, κ', rfl⟩⟩
    exact ⟨v (κ, κ'), (hproj κ κ').symm⟩
  let wB0 : (stabilizationImage D L × stabilizationImage D' M) →ₗ[ℝ]
      stabilizationImage D'' N :=
    LinearMap.codRestrict (LinearMap.range (stabilizationProjection D'' N)) _ hmem
  have hwB : Function.Bijective wB0 := by
    constructor
    · intro p q hpq
      have h1 := w.injective (congrArg Subtype.val hpq)
      exact Prod.ext (Subtype.ext (congrArg Prod.fst h1)) (Subtype.ext (congrArg Prod.snd h1))
    · rintro ⟨_, κ'', rfl⟩
      obtain ⟨⟨κ, κ'⟩, rfl⟩ := v.surjective κ''
      refine ⟨(⟨_, κ, rfl⟩, ⟨_, κ', rfl⟩), Subtype.ext ?_⟩
      exact hproj κ κ'
  let wB := LinearEquiv.ofBijective wB0 hwB
  have hs1 : ∀ β, stabilizationProjection D L (s.val β) = β.val := fun β =>
    congrArg Subtype.val (LinearMap.congr_fun s.property β)
  have hs2 : ∀ β, stabilizationProjection D' M (s'.val β) = β.val := fun β =>
    congrArg Subtype.val (LinearMap.congr_fun s'.property β)
  have ht1 : ∀ γ, stabilizationBoundary D L (t.val γ) = γ := fun γ =>
    LinearMap.congr_fun t.property γ
  have ht2 : ∀ γ, stabilizationBoundary D' M (t'.val γ) = γ := fun γ =>
    LinearMap.congr_fun t'.property γ
  let s'' : Lift (projectImage D'' N) :=
    ⟨v.toLinearMap ∘ₗ LinearMap.prodMap s.val s'.val ∘ₗ wB.symm.toLinearMap, by
      apply LinearMap.ext
      intro β''
      obtain ⟨⟨β, β'⟩, rfl⟩ := wB.surjective β''
      apply Subtype.ext
      change stabilizationProjection D'' N (v (s.val (wB.symm (wB (β, β'))).1,
        s'.val (wB.symm (wB (β, β'))).2)) = w (β.val, β'.val)
      rw [wB.symm_apply_apply, ← hproj, hs1, hs2]⟩
  let t'' : Lift (stabilizationBoundary D'' N) :=
    ⟨w.toLinearMap ∘ₗ LinearMap.prodMap t.val t'.val ∘ₗ z.symm.toLinearMap, by
      apply LinearMap.ext
      intro γ''
      obtain ⟨⟨γ, γ'⟩, rfl⟩ := z.surjective γ''
      change stabilizationBoundary D'' N (w (t.val (z.symm (z (γ, γ'))).1,
        t'.val (z.symm (z (γ, γ'))).2)) = z (γ, γ')
      rw [z.symm_apply_apply, ← hbd, ht1, ht2]⟩
  have hKc : ∀ β α β' α', v (kernelSplit D L s (β, α), kernelSplit D' M s' (β', α'))
      = kernelSplit D'' N s'' (wB (β, β'), u (α, α')) := by
    intro β α β' α'
    change v (s.val β + stabilizationInclusion D L α,
        s'.val β' + stabilizationInclusion D' M α')
      = v (s.val (wB.symm (wB (β, β'))).1, s'.val (wB.symm (wB (β, β'))).2)
        + stabilizationInclusion D'' N (u (α, α'))
    rw [wB.symm_apply_apply, ← hincl, ← map_add, Prod.mk_add_mk]
  have hFc : ∀ β γ β' γ', w (auxiliarySplit D L t (β, γ), auxiliarySplit D' M t' (β', γ'))
      = auxiliarySplit D'' N t'' (wB (β, β'), z (γ, γ')) := by
    intro β γ β' γ'
    change w (t.val γ + β.val, t'.val γ' + β'.val)
      = w (t.val (z.symm (z (γ, γ'))).1, t'.val (z.symm (z (γ, γ'))).2) + w (β.val, β'.val)
    rw [z.symm_apply_apply, ← map_add, Prod.mk_add_mk]
  have hdK := det_sum_frame b a b' a' (kernelSplit D L s) (kernelSplit D' M s') v wB u
    (kernelSplit D'' N s'') hKc
  have hdF := det_frame_sum b c b' c' (auxiliarySplit D L t) (auxiliarySplit D' M t') w wB z
    (auxiliarySplit D'' N t'') hFc f f'
  rw [chartChoices_spec D'' N h'' hu (append a a' u) (append b b' wB) (append c c' z) s'' t'',
    chartChoices_spec D L h hs a b c s t, chartChoices_spec D' M h' ht a' b' c' s' t']
  apply (coord (append k k' v) (append f f' w)).injective
  rw [coord_frameChange (append (append b b' wB) (append a a' u) (kernelSplit D'' N s''))
      (append k k' v)
      (append (append b b' wB) (append c c' z) (auxiliarySplit D'' N t''))
      (append f f' w),
    adaptedChart_coordinate D'' N h'' (append a a' u) (append b b' wB) (append c c' z) s'' t'']
  simp only [DetFrame.pair, LinearEquiv.apply_symm_apply]
  rw [coord_frameChange (append b a (kernelSplit D L s)) k
      (append b c (auxiliarySplit D L t)) f,
    coord_frameChange (append b' a' (kernelSplit D' M s')) k'
      (append b' c' (auxiliarySplit D' M t')) f',
    adaptedChart_coordinate D L h a b c s t x, adaptedChart_coordinate D' M h' a' b' c' s' t' y,
    hdK k k', hdF]
  have hnK : Module.finrank ℝ (stabilizedKernel D L)
      = Module.finrank ℝ (stabilizationImage D L) + Module.finrank ℝ (operatorKernel D) := by
    rw [← (kernelSplit D L s).finrank_eq, Module.finrank_prod]
  have hnF : Module.finrank ℝ F
      = Module.finrank ℝ (stabilizationImage D L) + Module.finrank ℝ (operatorCokernel D) := by
    rw [← (auxiliarySplit D L t).finrank_eq, Module.finrank_prod]
  have hnG : Module.finrank ℝ G
      = Module.finrank ℝ (stabilizationImage D' M)
        + Module.finrank ℝ (operatorCokernel D') := by
    rw [← (auxiliarySplit D' M t').finrank_eq, Module.finrank_prod]
  have hsign : (-1 : ℝ) ^ ((Module.finrank ℝ (stabilizedKernel D L) + Module.finrank ℝ F)
        * Module.finrank ℝ G)
      = (-1) ^ ((Module.finrank ℝ (operatorKernel D) + Module.finrank ℝ (operatorCokernel D))
          * Module.finrank ℝ (operatorCokernel D'))
        * (-1) ^ (Module.finrank ℝ (stabilizationImage D' M)
          * Module.finrank ℝ (operatorKernel D))
        * (-1) ^ (Module.finrank ℝ (stabilizationImage D' M)
          * Module.finrank ℝ (operatorCokernel D)) := by
    have hexp : (Module.finrank ℝ (stabilizedKernel D L) + Module.finrank ℝ F)
          * Module.finrank ℝ G
        = (Module.finrank ℝ (operatorKernel D) + Module.finrank ℝ (operatorCokernel D))
            * Module.finrank ℝ (operatorCokernel D')
          + Module.finrank ℝ (stabilizationImage D' M) * Module.finrank ℝ (operatorKernel D)
          + Module.finrank ℝ (stabilizationImage D' M)
            * Module.finrank ℝ (operatorCokernel D)
          + 2 * (Module.finrank ℝ (stabilizationImage D L)
            * (Module.finrank ℝ (stabilizationImage D' M)
              + Module.finrank ℝ (operatorCokernel D'))) := by
      rw [hnK, hnF, hnG]; ring
    rw [hexp, pow_add, pow_mul (-1 : ℝ) 2, neg_one_sq, one_pow, mul_one, pow_add, pow_add]
  rw [hsign]
  simp only [smul_eq_mul]
  ring

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Stabilization.Sum

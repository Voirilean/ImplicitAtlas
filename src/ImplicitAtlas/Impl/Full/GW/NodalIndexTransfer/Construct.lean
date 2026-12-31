import ImplicitAtlas.Impl.Full.GW.NodalIndexTransfer.Values
import ImplicitAtlas.Impl.Full.EL.NormalizedElliptic.NodalSubspace

/-! Realize arbitrary data simultaneously, and compute the codimension
by identifying the quotient with the product of the constraint spaces. -/
noncomputable section
namespace ImplicitAtlas.Full.GW.NodalIndex
open ImplicitAtlas.Full.EL

variable {Surf A ι : Type} [Fintype A] [Fintype ι] [DecidableEq ι]
  (B : CompactNormalizedBundle Surf A ι)
  {k : ℕ} {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
  (RW : SobolevRealization B.S B.T k 2 W)

theorem interpolate {I : Type} [Fintype I] (x : I → Surf) (hx : Function.Injective x)
    (a : I → A) (e : I → W →L[ℝ] (ι → ℝ))
    (he : ∀ i, IsPointEvaluation B.S RW.sec (a i) (x i) (e i).toLinearMap)
    (u : I → ι → ℝ) : ∃ w : W, ∀ i, e i w = u i := by
  classical
  choose w hw hv using fun i => isolate_value B RW (Set.range x) (Set.finite_range x)
    (a i) (x i) (e i) (he i) (u i)
  refine ⟨∑ i, w i, fun i => ?_⟩
  rw [map_sum, Finset.sum_eq_single i]
  · exact hw i
  · intro j _ hji
    exact hv j (a i) (x i) (e i) (he i) ⟨i, rfl⟩ (fun h => hji (hx h.symm))
  · exact fun h => (h (Finset.mem_univ i)).elim

theorem injective_sum {I J : Type} {f : I → Surf} {g : J → Surf}
    (hf : Function.Injective f) (hg : Function.Injective g) (h : ∀ i j, f i ≠ g j) :
    Function.Injective (Sum.elim f g) := by
  rintro (i | i) (j | j) he
  · exact congrArg Sum.inl (hf he)
  · exact (h i j he).elim
  · exact (h j i he.symm).elim
  · exact congrArg Sum.inr (hg he)

variable {n ℓ : ℕ} (p : Fin n → NodePair B.S ι) (q : Fin ℓ → MarkedPoint B.S)
  (T : Fin ℓ → Submodule ℝ (ι → ℝ)) (l rgt : Fin n → W →L[ℝ] (ι → ℝ))
  (t : Fin ℓ → W →L[ℝ] (ι → ℝ))

include q RW in
theorem realize_nodes (hd : DistinctIncidence p q T)
    (hl : ∀ i, IsPointEvaluation B.S RW.sec (p i).plusChart (p i).plus (l i).toLinearMap)
    (hr : ∀ i, IsPointEvaluation B.S RW.sec (p i).minusChart (p i).minus (rgt i).toLinearMap)
    (ht : ∀ j, IsPointEvaluation B.S RW.sec (q j).chart (q j).pt (t j).toLinearMap)
    (u : Fin n → ι → ℝ) (v : Fin ℓ → ι → ℝ) :
    ∃ w : W, (∀ i, l i w = 0) ∧ (∀ i, rgt i w = u i) ∧ ∀ j, t j w = v j := by
  obtain ⟨hp, hm, hpm, hq, hpq, hmq, _⟩ := hd
  let x := Sum.elim (fun i => (p i).plus)
    (Sum.elim (fun i => (p i).minus) (fun j => (q j).pt))
  let a := Sum.elim (fun i => (p i).plusChart)
    (Sum.elim (fun i => (p i).minusChart) (fun j => (q j).chart))
  let e := Sum.elim l (Sum.elim rgt t)
  have hx : Function.Injective x := by
    apply injective_sum hp (injective_sum hm hq hmq)
    rintro i (j | j)
    · exact hpm i j
    · exact hpq i j
  have he : ∀ i, IsPointEvaluation B.S RW.sec (a i) (x i) (e i).toLinearMap := by
    rintro (i | i | j)
    · exact hl i
    · exact hr i
    · exact ht j
  obtain ⟨w, hw⟩ := interpolate B RW x hx a e he (Sum.elim (fun _ => 0) (Sum.elim u v))
  exact ⟨w, fun i => hw (.inl i), fun i => hw (.inr (.inl i)), fun j => hw (.inr (.inr j))⟩

theorem exact_codimension (hd : DistinctIncidence p q T)
    (hl : ∀ i, IsPointEvaluation B.S RW.sec (p i).plusChart (p i).plus (l i).toLinearMap)
    (hr : ∀ i, IsPointEvaluation B.S RW.sec (p i).minusChart (p i).minus (rgt i).toLinearMap)
    (ht : ∀ j, IsPointEvaluation B.S RW.sec (q j).chart (q j).pt (t j).toLinearMap) :
    (Module.finrank ℝ (W ⧸ continuousNodalSubspace p l rgt t T) : ℤ) =
      (n : ℤ) * (Module.finrank ℝ (ι → ℝ) : ℤ) + 2 * (ℓ : ℤ) := by
  let Φ : W →ₗ[ℝ] (Fin n → ι → ℝ) × (∀ j, (ι → ℝ) ⧸ T j) :=
    LinearMap.prod
      (LinearMap.pi fun i => (rgt i).toLinearMap -
        (Matrix.mulVecLin (p i).glue).comp (l i).toLinearMap)
      (LinearMap.pi fun j => (T j).mkQ.comp (t j).toLinearMap)
  have e1 (w : W) : (Φ w).1 = fun i => rgt i w - (p i).glue.mulVec (l i w) := rfl
  have e2 (w : W) : (Φ w).2 = fun j => (T j).mkQ (t j w) := rfl
  have hker : LinearMap.ker Φ = continuousNodalSubspace p l rgt t T := by
    ext w
    rw [LinearMap.mem_ker, mem_continuousNodalSubspace, Prod.ext_iff, e1, e2]
    simp only [Prod.fst_zero, Prod.snd_zero, funext_iff, Pi.zero_apply, sub_eq_zero,
      Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact and_congr (forall_congr' fun _ => forall_congr' fun _ => eq_comm) Iff.rfl
  have hsurj : Function.Surjective Φ := by
    rintro ⟨u, c⟩
    choose v hv using fun j => (T j).mkQ_surjective (c j)
    obtain ⟨w, hw, hu, hwv⟩ := realize_nodes B RW p q T l rgt t hd hl hr ht u v
    refine ⟨w, Prod.ext ?_ ?_⟩
    · rw [e1]
      funext i
      rw [hu, hw, Matrix.mulVec_zero, sub_zero]
    · rw [e2]
      funext j
      rw [hwv]
      exact hv j
  have hdim : ∀ j, Module.finrank ℝ ((ι → ℝ) ⧸ T j) = 2 := hd.2.2.2.2.2.2
  have hnodes : Module.finrank ℝ (Fin n → ι → ℝ) = n * Module.finrank ℝ (ι → ℝ) := by
    rw [Module.finrank_pi_fintype]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have hmarks : Module.finrank ℝ (∀ j, (ι → ℝ) ⧸ T j) = ℓ * 2 := by
    rw [Module.finrank_pi_fintype]
    simp only [hdim, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  rw [← hker, (LinearMap.quotKerEquivOfSurjective Φ hsurj).finrank_eq,
    Module.finrank_prod, hnodes, hmarks, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat]
  ring

end ImplicitAtlas.Full.GW.NodalIndex
end

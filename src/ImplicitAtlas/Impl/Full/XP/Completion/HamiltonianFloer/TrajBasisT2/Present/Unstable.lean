import ImplicitAtlas.Impl.Full.HF.StableTrajectories.Gromov
import ImplicitAtlas.Impl.Full.DM.StableComponents.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactLimitGraphTarget.LiftAndHolo

/-!
# A constant bubble with at most two nodal points destroys stability

Such a sphere may be rescaled about its (at most two) nodal points. This changes neither the
cylinder coordinates nor the map, so the trajectory has infinitely many automorphisms.
-/

set_option linter.all false

noncomputable section

open scoped Classical Manifold ContDiff Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.HF
open ImplicitAtlas.Full.DM.Impl.StableComponents

namespace ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajBasisT2.Present.Unstable

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] {M : GW.ClosedSymplectic E X} {n : ℕ}
  {σ : AN.FloerHamiltonianSimplex M.symp n} {γm : σ.Orbit 0} {γp : σ.Orbit (Fin.last n)}

/-- A trajectory with a constant bubble carrying at most two glued points is not stable. -/
theorem not_stable_of_constant_bubble {k : ℕ} (b : FloerTrajectory σ γm γp k)
    (c : b.tree.Branch) (hc : ∀ i, c ≠ b.tree.main i)
    (hu : ∀ x y, b.building.map (b.tree.pieceOf c) c x = b.building.map (b.tree.pieceOf c) c y)
    (S : Set AN.RiemannSphere) (hS : S.Finite) (hS2 : S.ncard ≤ 2)
    (hglue : ∀ (x : AN.RiemannSphere) (p : b.tree.Preimage),
      b.tree.GlueRel (c, x) p ∨ b.tree.GlueRel p (c, x) → x ∈ S) :
    ¬ FloerTrajectory.IsStable b := by
  intro hst
  obtain ⟨p, q, hpq, hsub⟩ := exists_pair S hS hS2
  obtain ⟨ψ, hψp, hψq⟩ := exists_normalize p q hpq
  have hk : ∀ m : ℕ, (m : ℂ) + 1 ≠ 0 := fun m => Nat.cast_add_one_ne_zero m
  let φ : ℕ → (AN.RiemannSphere ≃ₘ^ω⟮𝓘(ℂ, ℂ), 𝓘(ℂ, ℂ)⟯ AN.RiemannSphere) := fun m =>
    ψ.trans ((scaleDiffeo _ (hk m)).trans ψ.symm)
  have hφ : ∀ m x, φ m x = ψ.symm (scaleDiffeo _ (hk m) (ψ x)) := fun _ _ => rfl
  have hfix : ∀ m x, x ∈ S → φ m x = x := by
    intro m x hx
    have h : scaleDiffeo _ (hk m) (ψ x) = ψ x := by
      rcases hsub hx with h | h
      · rw [h, hψp]
        rfl
      · rw [Set.mem_singleton_iff.1 h, hψq]
        show OnePoint.some (((m : ℂ) + 1) * 0) = OnePoint.some 0
        rw [mul_zero]
    rw [hφ, h, ψ.symm_apply_apply]
  let mob : ℕ → b.tree.Branch → AN.RiemannSphere ≃ AN.RiemannSphere := fun m d =>
    if d = c then (φ m).toEquiv else Equiv.refl _
  have hmob_c : ∀ m, mob m c = (φ m).toEquiv := fun m => if_pos rfl
  have hmob_ne : ∀ m d, d ≠ c → mob m d = Equiv.refl _ := fun m d hd => if_neg hd
  have hmob_main : ∀ m i x, mob m (b.tree.main i) x = x := by
    intro m i x
    rw [hmob_ne m _ (fun h => hc i h.symm)]
    rfl
  let pm : ℕ → b.tree.Preimage → b.tree.Preimage := fun m z =>
    preimageMap (Equiv.refl b.tree.Branch) (mob m) z
  have hpm_inj : ∀ m, Function.Injective (pm m) := by
    intro m z w h
    obtain ⟨d, u⟩ := z
    obtain ⟨d', v⟩ := w
    have h1 : d = d' := congrArg Prod.fst h
    subst h1
    have h2 : mob m d u = mob m d v := congrArg Prod.snd h
    rw [(mob m d).injective h2]
  have hpm_fix : ∀ m z, (∃ w, b.tree.GlueRel z w ∨ b.tree.GlueRel w z) → pm m z = z := by
    intro m z ⟨w, hw⟩
    obtain ⟨d, u⟩ := z
    by_cases hd : d = c
    · subst hd
      have huS : u ∈ S := hglue u w hw
      refine Prod.ext rfl ?_
      change mob m d u = u
      rw [hmob_c]
      exact hfix m u huS
    · refine Prod.ext rfl ?_
      change mob m d u = u
      rw [hmob_ne m d hd]
      rfl
  let Φ : ℕ → FloerTrajectory.Aut b := fun m =>
    { branch := Equiv.refl _
      mob := mob m
      shift := fun _ => 0
      piece_eq := fun _ => rfl
      main_eq := fun _ => rfl
      mob_holomorphic := fun d => by
        by_cases hd : d = c
        · rw [hd, hmob_c]
          exact (φ m).contMDiff.mdifferentiable (by simp)
        · rw [hmob_ne m d hd]
          exact mdifferentiable_id
      mob_symm_holomorphic := fun d => by
        by_cases hd : d = c
        · rw [hd, hmob_c]
          exact (φ m).symm.contMDiff.mdifferentiable (by simp)
        · rw [hmob_ne m d hd]
          exact mdifferentiable_id
      negEnd_eq := fun i => hmob_main m i _
      posEnd_eq := fun i => hmob_main m i _
      glue := fun x y hxy => by
        first
        | (have hx : pm m x = x := hpm_fix m x ⟨y, Or.inl hxy⟩
           have hy : pm m y = y := hpm_fix m y ⟨x, Or.inr hxy⟩
           change b.tree.GlueRel (pm m x) (pm m y)
           rw [hx, hy]
           exact hxy)
        | (have hxy' : b.tree.GlueRel x y ∨ b.tree.GlueRel y x := hxy
           have hx : pm m x = x := hpm_fix m x ⟨y, hxy'⟩
           have hy : pm m y = y := hpm_fix m y ⟨x, hxy'.symm⟩
           change b.tree.GlueRel (pm m x) (pm m y) ∨ b.tree.GlueRel (pm m y) (pm m x)
           rw [hx, hy]
           exact hxy')
      glue_symm := fun x y hxy => by
        first
        | (change b.tree.GlueRel (pm m x) (pm m y) at hxy
           have hx : pm m x = x := hpm_inj m (hpm_fix m (pm m x) ⟨pm m y, Or.inl hxy⟩)
           have hy : pm m y = y := hpm_inj m (hpm_fix m (pm m y) ⟨pm m x, Or.inr hxy⟩)
           rwa [hx, hy] at hxy)
        | (have hxy' : b.tree.GlueRel (pm m x) (pm m y) ∨ b.tree.GlueRel (pm m y) (pm m x) := hxy
           have hx : pm m x = x := hpm_inj m (hpm_fix m (pm m x) ⟨pm m y, hxy'⟩)
           have hy : pm m y = y := hpm_inj m (hpm_fix m (pm m y) ⟨pm m x, hxy'.symm⟩)
           rw [hx, hy] at hxy'
           exact hxy')
      cylinder_eq := fun i d hd x _ => by
        have key : b.tree.cylinder i d (mob m d x) = b.tree.cylinder i d x := by
          by_cases h : d = c
          · rw [h] at hd ⊢
            exact Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactLimitGraphTarget.cylinder_bubble_const
              b.tree i c hd (hc i) _ _
          · rw [hmob_ne m d h]
            rfl
        change b.tree.cylinder i d (mob m d x) = _
        rw [key]
        simp
      line_rel := fun i s => by simp
      vertex_rel := fun _ => rfl
      map_eq := fun i d hd x _ => by
        change b.building.map i d (mob m d x) = b.building.map i d x
        by_cases h : d = c
        · rw [h] at hd ⊢
          subst hd
          exact hu _ _
        · rw [hmob_ne m d h]
          rfl
      orbit_rel := fun _ => HEq.rfl }
  have hinj : Function.Injective Φ := by
    intro m l h
    have h1 : mob m c = mob l c := congrArg (fun g : FloerTrajectory.Aut b => g.mob c) h
    rw [hmob_c, hmob_c] at h1
    have h2 : φ m (ψ.symm (OnePoint.some 1)) = φ l (ψ.symm (OnePoint.some 1)) :=
      congrArg (fun e : AN.RiemannSphere ≃ AN.RiemannSphere => e (ψ.symm (OnePoint.some 1))) h1
    rw [hφ, hφ, ψ.apply_symm_apply] at h2
    have h3 := ψ.symm.toEquiv.injective h2
    have h4 : ((m : ℂ) + 1) * 1 = ((l : ℂ) + 1) * 1 := OnePoint.coe_injective h3
    rw [mul_one, mul_one] at h4
    exact Nat.cast_injective (R := ℂ) (add_right_cancel h4)
  haveI : Finite (FloerTrajectory.Aut b) := hst
  have : Finite ℕ := Finite.of_injective Φ hinj
  exact not_finite ℕ

end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajBasisT2.Present.Unstable

end

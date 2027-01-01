import ImplicitAtlas.Impl.Full.GW.PerturbationExtension.SingleExtend
import ImplicitAtlas.Impl.Full.GW.PerturbationExtension.EquivSmooth

/-!
# `Γ`-equivariant extension to the free obstruction module `E₀[Γ]` (Pardon Lemma 9.2.9)

Given `SingleExtension`s for the standard basis of `Fin m → ℝ`, constructs the `Γ`-equivariant
perturbation `EquivariantPerturbation F J (freeObstruction F.Γ m)` via `weightedAvgForm`, and
verifies equivariance and the pullback identity on `freeObstructionIncl`.
-/

noncomputable section
open scoped Manifold ContDiff Topology Bundle
open Set Filter Topology

namespace ImplicitAtlas.Impl.Full.GW.PerturbationExtension

open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.DM

variable {V X : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [TopologicalSpace X] [ChartedSpace V X] {W : ClosedSymplectic V X}
  {atlas : ThickeningAtlas} {J : TameJ W} {β : H₂ X} {g n r : ℕ}

/-- Evaluation of left multiplication by a group element in `MonoidAlgebra ℝ Γ`. -/
private theorem monoidAlgebra_of_mul_apply {Γ : Type} [Group Γ]
    (γ δ : Γ) (f : MonoidAlgebra ℝ Γ) :
    (MonoidAlgebra.of ℝ Γ γ * f) (γ * δ) = f δ := by
  classical
  rw [MonoidAlgebra.of_apply, MonoidAlgebra.mul_apply]
  change (Finsupp.single γ (1 : ℝ)).sum (fun a₁ b₁ =>
    f.sum fun a₂ b₂ => if a₁ * a₂ = γ * δ then b₁ * b₂ else 0) = f δ
  rw [Finsupp.sum_single_index (by simp)]
  simp only [one_mul, mul_left_cancel_iff]
  rw [Finsupp.sum]
  by_cases h : δ ∈ f.support
  · rw [Finset.sum_eq_single δ]
    · simp
    · intro b _ hb; simp [hb]
    · intro h'; exact absurd h h'
  · rw [Finset.sum_eq_zero]
    · exact (Finsupp.not_mem_support_iff.mp h).symm
    · intro b hb; rw [if_neg]; rintro rfl; exact h hb

/-- Vertical action by `(1 : F.Γ)⁻¹` is the identity on tangent vectors. -/
private theorem actVertical_inv_one_val (F : ThickeningFamily g n r)
    (c : F.C) (v : F.vertical c) :
    (F.actVertical (1 : F.Γ)⁻¹ c v).val = v.val := by
  have haux : ∀ (g₁ g₂ : F.Γ), g₁ = g₂ →
      (F.actVertical g₁ c v).val = (F.actVertical g₂ c v).val := by
    rintro _ _ rfl; rfl
  exact (haux _ _ inv_one).trans (actVertical_one_val F c v)

/-- The linear map `(freeObstruction F.Γ m).E →ₗ[ℝ] AN.VerticalForms ...` obtained by
specializing `weightedAvgForm` to group-ring coefficients. -/
def freeAvgForm (F : ThickeningFamily g n r) [Fintype F.Γ] {m : ℕ}
    (forms : Fin m → AN.VerticalForms F.F
      𝓘(ℝ, BaseModel g (n + r)) 𝓘(ℝ, TotalModel g (n + r)) 𝓘(ℝ, V) 0 X) :
    (freeObstruction F.Γ m).E →ₗ[ℝ]
      AN.VerticalForms F.F 𝓘(ℝ, BaseModel g (n + r)) 𝓘(ℝ, TotalModel g (n + r)) 𝓘(ℝ, V) 0 X where
  toFun e := weightedAvgForm F forms (fun γ k => (e k) γ)
  map_add' e₁ e₂ := by
    funext p x; ext v
    have hadd : ∀ γ k, ((e₁ + e₂) k) γ = (e₁ k) γ + (e₂ k) γ := fun _ _ => rfl
    simp only [weightedAvgForm_apply, Pi.add_apply, LinearMap.add_apply, hadd,
      add_smul, Finset.sum_add_distrib]
  map_smul' t e := by
    funext p x; ext v
    have hsmul : ∀ γ k, ((t • e) k) γ = t * (e k) γ := fun _ _ => rfl
    simp only [weightedAvgForm_apply, Pi.smul_apply, LinearMap.smul_apply,
      RingHom.id_apply, hsmul, mul_smul, Finset.smul_sum]

/-- `freeAvgForm` is `Γ`-equivariant under `ObstructionModule.act` and `F.actVertical`. -/
theorem freeAvgForm_equivariant (F : ThickeningFamily g n r) [Fintype F.Γ] {m : ℕ}
    (forms : Fin m → AN.VerticalForms F.F
      𝓘(ℝ, BaseModel g (n + r)) 𝓘(ℝ, TotalModel g (n + r)) 𝓘(ℝ, V) 0 X)
    (γ : F.Γ) (e : (freeObstruction F.Γ m).E) (z : F.C) (hz : z ∈ F.regular)
    (x : X) (v : F.vertical z) :
    freeAvgForm F forms ((freeObstruction F.Γ m).act γ e)
      (F.atRegular (γ • z) (F.act_regular γ z hz)) x (F.actVertical γ z v) =
    freeAvgForm F forms e (F.atRegular z hz) x v := by
  change ∑ δ : F.Γ, ∑ k : Fin m, (((freeObstruction F.Γ m).act γ e) k) δ • _ =
    ∑ δ : F.Γ, ∑ k : Fin m, ((e k) δ) • _
  refine (Fintype.sum_equiv (Equiv.mulLeft γ) _ _ fun δ => ?_).symm
  refine Finset.sum_congr rfl fun k _ => ?_
  have hcoeff : (((freeObstruction F.Γ m).act γ e) k) ((Equiv.mulLeft γ) δ) = (e k) δ :=
    monoidAlgebra_of_mul_apply γ δ (e k)
  rw [hcoeff]
  congr 1
  refine verticalForm_congr_pt (forms k) ?_ x _ _ ?_
  · change δ⁻¹ • z = (γ * δ)⁻¹ • (γ • z)
    rw [mul_inv_rev, mul_smul, inv_smul_smul]
  · change (F.actVertical δ⁻¹ z v).val = (F.actVertical (γ * δ)⁻¹ (γ • z) (F.actVertical γ z v)).val
    rw [← actVertical_mul_val F (γ * δ)⁻¹ γ z v]
    have hmul : (γ * δ)⁻¹ * γ = δ⁻¹ := by
      rw [mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]
    have haux : ∀ (g₁ g₂ : F.Γ), g₁ = g₂ →
        (F.actVertical g₁ z v).val = (F.actVertical g₂ z v).val := by
      rintro _ _ rfl; rfl
    exact (haux _ _ hmul).symm

/-- Build an `EquivariantPerturbation F J (freeObstruction F.Γ m)` from `SingleExtension`s of
each basis element `lam (Pi.single k 1)`. -/
theorem exists_equivariant_extension {a : StableMap J β g n} {D : IncidenceDivisor V X}
    {F : ThickeningFamily g n r} {φ : a.domain.curve.C → F.C}
    (fd : FibreData a D F φ) {m : ℕ}
    (lam : (Fin m → ℝ) →ₗ[ℝ] NormalizedSections J a.domain a.u)
    (exts : ∀ k : Fin m, SingleExtension fd (lam (Pi.single k 1))) :
    ∃ lamF : EquivariantPerturbation F J (freeObstruction F.Γ m),
      ∀ e z (hc : fd.liftMap z ∈ F.regular) v,
        lamF.form.value (freeObstructionIncl F.Γ m e)
          (F.atRegular (fd.liftMap z) hc) (a.u (a.domain.curve.ν z))
          ⟨mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, TotalModel g (n + r)) fd.liftMap z v,
            fd.liftMap_deriv_vertical z v⟩ = lam e z v := by
  classical
  letI : Fintype F.Γ := Fintype.ofFinite F.Γ
  let forms := fun k : Fin m => (exts k).form
  obtain ⟨U, hU_open, hU_sub, hU_zero⟩ :=
    weightedAvgForm_away F forms (fun k => (exts k).away)
  let formNodal : AN.NodalPerturbation F.geom J.ac 0 (freeObstruction F.Γ m).E :=
    { finite := (freeObstruction F.Γ m).finite_real
      value := freeAvgForm F forms
      antilinear := fun e => weightedAvgForm_antilinear F J forms (fun k => (exts k).antilinear) _
      smooth := fun e => weightedAvgForm_smooth F J forms (fun k => (exts k).smooth) _
      zero_near_nodes := ⟨U, hU_open, subset_union_left.trans hU_sub, fun e p hp x => by
        have hEq : p = F.atRegular p.val.2 p.property.1 := by
          apply Subtype.ext; apply Prod.ext
          · funext i; exact Fin.elim0 i
          · rfl
        rw [hEq]
        exact hU_zero _ p.val.2 p.property.1 hp x⟩ }
  refine ⟨⟨formNodal, ⟨U, hU_open, hU_sub, fun e => hU_zero _⟩,
    fun γ e z hz x v => freeAvgForm_equivariant F forms γ e z hz x v⟩, ?_⟩
  intro e z hc v
  let c := fd.liftMap z
  let v_vert : F.vertical c :=
    ⟨mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, TotalModel g (n + r)) fd.liftMap z v, fd.liftMap_deriv_vertical z v⟩
  change ∑ γ : F.Γ, ∑ k : Fin m, ((freeObstructionIncl F.Γ m e) k) γ • _ = lam e z v
  rw [Finset.sum_eq_single (1 : F.Γ)]
  · have hlin : lam e z v = ∑ k : Fin m, e k • lam (Pi.single k 1) z v := by
      have he_eq : e = ∑ k : Fin m, e k • (Pi.single k (1 : ℝ) : Fin m → ℝ) := by
        ext j; simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [he_eq]
      rw [map_sum]
      simp only [Finset.sum_apply, map_smul, Pi.smul_apply]
    rw [hlin]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hc1 : ((freeObstructionIncl F.Γ m e) k) (1 : F.Γ) = e k := by
      change (Algebra.linearMap ℝ (MonoidAlgebra ℝ F.Γ) (e k)) 1 = e k
      simp [Algebra.algebraMap_eq_smul_one, MonoidAlgebra.one_def]
    rw [hc1]
    congr 1
    refine (verticalForm_congr_pt (exts k).form ?_ (a.u (a.domain.curve.ν z)) _ _ ?_).trans
      ((exts k).pullback_eq z hc v)
    · change (1 : F.Γ)⁻¹ • c = c
      rw [inv_one, one_smul]
    · exact actVertical_inv_one_val F c v_vert
  · intro γ _ hγ
    refine Finset.sum_eq_zero fun k _ => ?_
    have hc0 : ((freeObstructionIncl F.Γ m e) k) γ = 0 := by
      change (Algebra.linearMap ℝ (MonoidAlgebra ℝ F.Γ) (e k)) γ = 0
      simp [Algebra.algebraMap_eq_smul_one, MonoidAlgebra.one_def, Finsupp.single_apply,
        Ne.symm hγ]
    rw [hc0, zero_smul]
  · intro h; exact absurd (Finset.mem_univ _) h

end ImplicitAtlas.Impl.Full.GW.PerturbationExtension

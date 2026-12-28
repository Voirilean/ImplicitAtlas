/-
Flags of a homotopy colimit supported on a set of strata, and the support of the
Eilenberg–Zilber arrow.  (XT3_FLOER_AUG_BDRY_PROD)
-/
import ImplicitAtlas.Specs.Full.FA.AugBoundaryInputs

open CategoryTheory
open scoped DirectSum Classical TensorProduct

noncomputable section

namespace ImplicitAtlas.Full.FA.AugBoundaryProd

open ImplicitAtlas.Full.HA

set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 400000

variable {R : Type} [CommRing R]

section Supp

variable {S : Type} [PartialOrder S] [Fintype S] (G : Diagram R S)

/-- The span of the flags all of whose vertices satisfy `U`. -/
noncomputable def Supp (U : S → Prop) (q : ℤ) : Submodule R (flagSum G q) :=
  ⨆ (p : ℕ) (σ : BarFlag S p) (_ : ∀ i, U (σ i)),
    LinearMap.range ((flagSumIn G p q) ∘ₗ (flagIn G p (q + (p : ℤ)) σ))

theorem mem_supp (U : S → Prop) (q : ℤ) (p : ℕ) (σ : BarFlag S p) (h : ∀ i, U (σ i))
    (x : (flagValue G σ).X (q + (p : ℤ))) :
    flagSumIn G p q (flagIn G p (q + (p : ℤ)) σ x) ∈ Supp G U q :=
  Submodule.mem_iSup_of_mem p (Submodule.mem_iSup_of_mem σ
    (Submodule.mem_iSup_of_mem h ⟨x, rfl⟩))

theorem supp_le {U : S → Prop} {q : ℤ} {N : Submodule R (flagSum G q)}
    (h : ∀ (p : ℕ) (σ : BarFlag S p), (∀ i, U (σ i)) → ∀ x : (flagValue G σ).X (q + (p : ℤ)),
      flagSumIn G p q (flagIn G p (q + (p : ℤ)) σ x) ∈ N) : Supp G U q ≤ N := by
  refine iSup_le fun p => iSup_le fun σ => iSup_le fun hσ => ?_
  rintro _ ⟨x, rfl⟩
  exact h p σ hσ x

theorem supp_mono {U V : S → Prop} (h : ∀ a, U a → V a) (q : ℤ) : Supp G U q ≤ Supp G V q :=
  supp_le G fun p σ hσ x => mem_supp G V q p σ (fun i => h _ (hσ i)) x

end Supp

/-! ## Support of the Eilenberg–Zilber arrow -/

section EZ

variable {S T : Type} [PartialOrder S] [Fintype S] [PartialOrder T] [Fintype T]
  (F : Diagram R S) (G : Diagram R T)

theorem biDirectSum_lof {ι ι' : Type} [DecidableEq ι] [DecidableEq ι'] {M : ι → Type}
    {N : ι' → Type} {P : Type} [∀ i, AddCommMonoid (M i)] [∀ j, AddCommMonoid (N j)]
    [AddCommMonoid P] [∀ i, Module R (M i)] [∀ j, Module R (N j)] [Module R P]
    (φ : ∀ i j, M i →ₗ[R] N j →ₗ[R] P) (i : ι) (j : ι') (x : M i) (y : N j) :
    biDirectSum φ (DirectSum.lof R ι M i x) (DirectSum.lof R ι' N j y) = φ i j x y := by
  simp only [biDirectSum, DirectSum.toModule_lof, LinearMap.flip_apply]

theorem ezBilin_gen (n i j : ℤ) (h : i + j = n) (p q : ℕ) (σ : BarFlag S p) (τ : BarFlag T q)
    (a : (flagValue F σ).X (i + (p : ℤ))) (b : (flagValue G τ).X (j + (q : ℤ))) :
    ezBilin F G n i j h (flagSumIn F p i (flagIn F p (i + (p : ℤ)) σ a))
        (flagSumIn G q j (flagIn G q (j + (q : ℤ)) τ b)) =
      flagSumIn (F.tensor G) (p + q) n (ezTerm F G n i j h σ τ (a ⊗ₜ[R] b)) := by
  simp only [ezBilin, flagSumIn, flagIn, biDirectSum_lof, LinearMap.compr₂_apply,
    ezColumn, TensorProduct.curry_apply]

theorem ezTerm_supp (U : S → Prop) (V : T → Prop) (n i j : ℤ) (h : i + j = n) {p q : ℕ}
    (σ : BarFlag S p) (τ : BarFlag T q) (hσ : ∀ a, U (σ a)) (hτ : ∀ b, V (τ b))
    (z : TensorProduct R ↥((flagValue F σ).X (i + (p : ℤ)))
      ↥((flagValue G τ).X (j + (q : ℤ)))) :
    flagSumIn (F.tensor G) (p + q) n (ezTerm F G n i j h σ τ z) ∈
      Supp (F.tensor G) (fun c => U c.1 ∧ V c.2) n := by
  unfold ezTerm
  rw [LinearMap.sum_apply, map_sum]
  refine Submodule.sum_mem _ fun π _ => ?_
  rw [LinearMap.smul_apply, map_smul]
  refine Submodule.smul_mem _ _ ?_
  rw [LinearMap.comp_apply]
  exact mem_supp (F.tensor G) (fun c => U c.1 ∧ V c.2) n (p + q) (π.flag σ τ)
    (fun k => ⟨hσ _, hτ _⟩) _

theorem ezBilin_supp (U : S → Prop) (V : T → Prop) (n i j : ℤ) (h : i + j = n)
    {x : flagSum F i} {y : flagSum G j} (hx : x ∈ Supp F U i) (hy : y ∈ Supp G V j) :
    ezBilin F G n i j h x y ∈ Supp (F.tensor G) (fun c => U c.1 ∧ V c.2) n := by
  have key : Supp F U i ≤ Submodule.comap ((ezBilin F G n i j h).flip y)
      (Supp (F.tensor G) (fun c => U c.1 ∧ V c.2) n) := by
    refine supp_le F fun p σ hσ a => ?_
    rw [Submodule.mem_comap, LinearMap.flip_apply]
    have key2 : Supp G V j ≤ Submodule.comap
        (ezBilin F G n i j h (flagSumIn F p i (flagIn F p (i + (p : ℤ)) σ a)))
        (Supp (F.tensor G) (fun c => U c.1 ∧ V c.2) n) := by
      refine supp_le G fun q τ hτ b => ?_
      rw [Submodule.mem_comap, ezBilin_gen]
      exact ezTerm_supp F G U V n i j h σ τ hσ hτ _
    exact key2 hy
  have := key hx
  rwa [Submodule.mem_comap, LinearMap.flip_apply] at this

theorem ezArrow_tensorIn (h : EZCommutes F G) (n i j : ℤ) (hij : i + j = n)
    (x : flagSum F i) (y : flagSum G j) :
    ((ezArrow h).f n).hom (tensorIn (totalDiagram F) (totalDiagram G) n i j hij (x ⊗ₜ[R] y)) =
      ezBilin F G n i j hij x y := by
  change ezMap F G n _ = _
  unfold ezMap tensorIn
  rw [DirectSum.toModule_lof, TensorProduct.lift.tmul]
  rfl

theorem tensorCx_d_tmul (A B : ComplexOf R) (n i j : ℤ) (h : i + j = n) (a : A.X i) (b : B.X j) :
    ((tensorCx A B).d n (n + 1)).hom (tensorIn A B n i j h (a ⊗ₜ[R] b)) =
      tensorIn A B (n + 1) (i + 1) j (by omega) (A.d i (i + 1) a ⊗ₜ[R] b) +
        shiftSign R i • tensorIn A B (n + 1) i (j + 1) (by omega) (a ⊗ₜ[R] B.d j (j + 1) b) := by
  rw [tensorCx_d]
  exact tensorD_in A B n i j h a b

end EZ

end ImplicitAtlas.Full.FA.AugBoundaryProd
end

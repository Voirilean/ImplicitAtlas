import ImplicitAtlas.Specs.Full.GW.AtlasFamily
import ImplicitAtlas.Specs.Full.GW.AtlasFredholmParts

/-!
# Point Evaluation Family and Real Index Dimension Arithmetic

Constructs the uniformly bounded point-evaluation family `ev` on `g.fixed` from
`w.Embedded`, packages the quotient projection `qLin` with `ker qLin = g.E'`,
and proves the real index dimension formula `2 * N + b + finrank K = d + m`.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.GW.AtlasFamily ImplicitAtlas.Full.GW.AtlasFamily.FredholmParts
open ImplicitAtlas.Full.GW.AtlasRegularityStages
open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL ImplicitAtlas.Full.DM
open Set Filter

namespace ImplicitAtlas.Impl.Full.GW.FamilyFredholmAssemble.EvalFamily

variable {I : Context} {g : G I} {w : W g}

/-- Pointwise evaluation map `ξ ↦ w.fld p ξ (g.c.pos p z.1 z.2)` as a linear map. -/
def evalLin (p : g.D.P) (z : ↥g.fixed) : (w.f p).X →ₗ[ℝ] I.V :=
  (LinearMap.proj (g.c.pos p z.val.1 z.val.2)).comp (w.fld p)

/-- Uniform point-evaluation operators on `g.fixed`, constructed from `w.Embedded`
on a neighbourhood of `0` and extended by `0` outside. -/
lemma exists_ev_family (hg : g.Good) (hw : w.Good) :
    ∃ (ev : ∀ p, ↥g.fixed → (w.f p).X →L[ℝ] I.V) (B : ↥g.fixed → ℝ) (C : ℝ),
      0 < C ∧ (∀ z, 0 ≤ B z) ∧
      ∀ᶠ p in 𝓝 (0 : g.D.P),
        ‖w.coeff p‖ ≤ C ∧
        (∀ z, ‖ev p z‖ ≤ B z) ∧
        ∀ z ξ, ev p z ξ = w.fld p ξ (g.c.pos p z.val.1 z.val.2) := by
  letI : FiniteDimensional ℝ I.V := I.J.ac.finite
  have hk : 0 + 2 ≤ g.D.k := by
    have h6 : 6 ≤ g.D.k := hg.1.2.2.2.2.2.2.2.2.1
    omega
  obtain ⟨C, _, hC, _, hemb⟩ := hw.2.2.2.2.1
  let U : Set g.D.P := {p | ∀ ξ : (w.f p).X, ‖w.coeff p ξ‖ ≤ C * ‖ξ‖ ∧
    ∀ i y, y ∈ disk 1 → ‖iteratedFDeriv ℝ 0 (g.coreField p (w.fld p ξ) i) y‖ ≤ C * ‖ξ‖}
  have hU : U ∈ 𝓝 (0 : g.D.P) := by
    filter_upwards [hemb] with p hp ξ
    exact ⟨(hp ξ).2.1, fun i y hy => (hp ξ).2.2.1 i y hy 0 hk⟩
  let frameInv (z : ↥g.fixed) : I.R →L[ℝ] I.V :=
    LinearMap.toContinuousLinearMap (g.frame z.val.1 z.val.2).symm.toLinearMap
  let B (z : ↥g.fixed) : ℝ := ‖frameInv z‖ * C
  have hB : ∀ z, 0 ≤ B z := fun z => mul_nonneg (norm_nonneg _) hC.le
  have hbound : ∀ p ∈ U, ∀ (z : ↥g.fixed) (ξ : (w.f p).X),
      ‖evalLin p z ξ‖ ≤ B z * ‖ξ‖ := by
    intro p hp z ξ
    have heq : evalLin p z ξ = frameInv z (g.coreField p (w.fld p ξ) z.val.1 z.val.2) := by
      change w.fld p ξ (g.c.pos p z.val.1 z.val.2) =
        (g.frame z.val.1 z.val.2).symm (g.frame z.val.1 z.val.2 (w.fld p ξ (g.c.pos p z.val.1 z.val.2)))
      exact ((g.frame z.val.1 z.val.2).symm_apply_apply _).symm
    have h0 : ‖g.coreField p (w.fld p ξ) z.val.1 z.val.2‖ ≤ C * ‖ξ‖ := by
      have := (hp ξ).2 z.val.1 z.val.2 z.property.1
      rwa [norm_iteratedFDeriv_zero] at this
    calc ‖evalLin p z ξ‖
        = ‖frameInv z (g.coreField p (w.fld p ξ) z.val.1 z.val.2)‖ := congrArg norm heq
      _ ≤ ‖frameInv z‖ * ‖g.coreField p (w.fld p ξ) z.val.1 z.val.2‖ :=
          (frameInv z).le_opNorm _
      _ ≤ ‖frameInv z‖ * (C * ‖ξ‖) :=
          mul_le_mul_of_nonneg_left h0 (norm_nonneg _)
      _ = B z * ‖ξ‖ := (mul_assoc _ _ _).symm
  classical
  let ev : ∀ p, ↥g.fixed → (w.f p).X →L[ℝ] I.V := fun p z =>
    if hp : p ∈ U then LinearMap.mkContinuous (evalLin p z) (B z) (hbound p hp z) else 0
  refine ⟨ev, B, C, hC, hB, ?_⟩
  filter_upwards [hU] with p hp
  refine ⟨?_, ?_, ?_⟩
  · exact ContinuousLinearMap.opNorm_le_bound _ hC.le fun ξ => (hp ξ).1
  · intro z
    change ‖if hp' : p ∈ U then LinearMap.mkContinuous (evalLin p z) (B z) (hbound p hp' z) else 0‖ ≤ B z
    rw [dif_pos hp]
    exact LinearMap.mkContinuous_norm_le _ (hB z) _
  · intro z ξ
    change (if hp' : p ∈ U then LinearMap.mkContinuous (evalLin p z) (B z) (hbound p hp' z) else 0) ξ = _
    rw [dif_pos hp]
    rfl

/-- `g.q` as a linear map `g.D.S.E →ₗ[ℝ] I.Z`. -/
def qLin (g : G I) : g.D.S.E →ₗ[ℝ] I.Z :=
  (remainder I.data I.A I.B).toLinearMap.comp
    ((supported I.data I.A I.B).mkQ.comp g.D.S.coeff.toLinearMap)

lemma ker_qLin (g : G I) : LinearMap.ker (qLin g) = g.E' := by
  ext e
  simp only [LinearMap.mem_ker, qLin, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.map_eq_zero_iff, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
    G.E', Submodule.mem_comap]

/-- `supported I.data I.A I.B` is linearly equivalent to `Coeff (FinFam I.data I.A)`. -/
def supportedEquiv (I : Context) :
    supported I.data I.A I.B ≃ₗ[ℝ] Coeff (FinFam I.data I.A) where
  toFun e i := e.val ⟨i.val, I.ab i.property⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun f := ⟨fun j => if h : j.val ∈ I.A then f ⟨j.val, h⟩ else 0, fun j hj => dif_neg hj⟩
  left_inv e := by
    apply Subtype.ext
    funext j
    by_cases hj : j.val ∈ I.A
    · simp [hj]
    · simp [hj, e.property j hj]
  right_inv f := by
    funext i
    simp [i.property]

/-- Dimension split `finrank g.D.S.E = finrank (Coeff A) + I.d`. -/
lemma finrank_E_eq (g : G I) :
    Module.finrank ℝ g.D.S.E = Module.finrank ℝ (Coeff (FinFam I.data I.A)) + I.d := by
  haveI : FiniteDimensional ℝ (Coeff (FinFam I.data I.B)) :=
    g.D.S.coeff.finiteDimensional
  have h1 : Module.finrank ℝ g.D.S.E = Module.finrank ℝ (Coeff (FinFam I.data I.B)) :=
    g.D.S.coeff.finrank_eq
  have h2 := Submodule.finrank_quotient_add_finrank (supported I.data I.A I.B)
  have hq : Module.finrank ℝ (Coeff (FinFam I.data I.B) ⧸ supported I.data I.A I.B) = I.d :=
    (remainder I.data I.A I.B).finrank_eq
  have hs : Module.finrank ℝ (supported I.data I.A I.B) =
      Module.finrank ℝ (Coeff (FinFam I.data I.A)) :=
    (supportedEquiv I).finrank_eq
  omega

/-- Surjectivity of a bounded linear operator makes its `operatorIndex` equal to `finrank (ker D)`. -/
lemma operatorIndex_eq_finrank_ker_of_surjective
    {X H : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    (D : X →L[ℝ] H) (hsurj : Function.Surjective D) :
    operatorIndex D = (Module.finrank ℝ (LinearMap.ker D.toLinearMap) : ℤ) := by
  unfold operatorIndex
  have htop : LinearMap.range D.toLinearMap = ⊤ := LinearMap.range_eq_top.mpr hsurj
  haveI : Subsingleton (H ⧸ LinearMap.range D.toLinearMap) := by
    rw [htop]
    infer_instance
  have h0 : Module.finrank ℝ (H ⧸ LinearMap.range D.toLinearMap) = 0 :=
    Module.finrank_zero_of_subsingleton
  rw [h0]
  simp

/-- Dimension formula `2 * N + b + finrank K = d + m` in `ℤ`. -/
lemma dim_formula (hg : g.Good)
    (hIdx0 : operatorIndex (w.f 0).D = (1 - (I.g : ℤ)) * Module.finrank ℝ I.V + 2 * I.c +
      Module.finrank ℝ g.D.S.E - 2 * g.D.S.stab.ℓ)
    (hSurjD0 : Function.Surjective (w.f 0).D) :
    2 * (g.D.N : ℤ) + (g.D.b : ℤ) + (Module.finrank ℝ w.K : ℤ) = (I.d : ℤ) + I.m := by
  have hNb_nat : 2 * g.D.N + g.D.b = 2 * (3 * I.g + (I.n + g.D.S.stab.ℓ) - 3) :=
    hg.1.2.2.2.2.2.2.2.2.2.2.2.1
  have hrange : 2 * I.g + (I.n + g.D.S.stab.ℓ) > 2 := g.D.S.stab.range_ok
  have hge3 : 3 ≤ 3 * I.g + (I.n + g.D.S.stab.ℓ) := by omega
  have hNb : 2 * (g.D.N : ℤ) + (g.D.b : ℤ) =
      6 * (I.g : ℤ) + 2 * (I.n : ℤ) + 2 * (g.D.S.stab.ℓ : ℤ) - 6 := by
    have hcast : ((2 * g.D.N + g.D.b : ℕ) : ℤ) =
        ((2 * (3 * I.g + (I.n + g.D.S.stab.ℓ) - 3) : ℕ) : ℤ) :=
      congrArg Int.ofNat hNb_nat
    push_cast [Nat.cast_sub hge3] at hcast
    linarith
  have hK : (Module.finrank ℝ w.K : ℤ) =
      (1 - (I.g : ℤ)) * (Module.finrank ℝ I.V : ℤ) + 2 * I.c +
      (Module.finrank ℝ g.D.S.E : ℤ) - 2 * (g.D.S.stab.ℓ : ℤ) := by
    change (Module.finrank ℝ (LinearMap.ker (w.f 0).D.toLinearMap) : ℤ) = _
    rw [← operatorIndex_eq_finrank_ker_of_surjective (w.f 0).D hSurjD0, hIdx0]
  have hE : (Module.finrank ℝ g.D.S.E : ℤ) =
      (Module.finrank ℝ (Coeff (FinFam I.data I.A)) : ℤ) + (I.d : ℤ) := by
    exact_mod_cast finrank_E_eq g
  unfold Context.m virtualDimension
  linarith

end ImplicitAtlas.Impl.Full.GW.FamilyFredholmAssemble.EvalFamily

import Mathlib
import ImplicitAtlas.Specs.PhaseOne
import ImplicitAtlas.Specs.Full.GW.StableMaps
import ImplicitAtlas.Specs.Full.GW.ThickeningDatum

/-!
# Pulling back thickening data along a fibre identification (card GW05, auxiliary)

Pardon, *Implicit atlases and virtual fundamental cycles*, arXiv:1309.2370v6, pp. 96–97,
Definitions 9.2.3–9.2.4.  Given a thickening datum `α` (GW04) and a marked curve `A` with a map
`u : C → X`, a fibre identification `φ : C → C_α` (a map which, after adding the intersection
points `u⁻¹(D_α)` as marks, becomes an isomorphism of `C` onto an actual fibre of `C_α → M_α`) is
used to pull the linear term `λ_α(e)` back to a section on the normalization of `C`.

* `NormalizedSections`: the target space of the pulled-back linear term (and of `∂̄`).
* `ThickeningDatum.IsFibreIdentification`: the identification of `C` with a fibre.
* `ThickeningDatum.pulledForm`, `ThickeningDatum.pulled`: the pulled-back linear term
  `φ^*λ_α(e)`, `ℝ`-linear in `e`.
* `ThickeningDatum.pulledForm_smul`: `Γ_α`-equivariance, `(γ·φ)^*λ_α(γ·e) = φ^*λ_α(e)`.
* `ThickeningDatum.pulledForm_eq_onBranch`: consistency with the branchwise pullback of GW04.
* `reindexMulIso`: relabelling the auxiliary marks twice is relabelling by the product.
-/

noncomputable section
open scoped Manifold ContDiff
namespace ImplicitAtlas.Full.GW
open DM

section Reindex
variable {g n r : ℕ}

/-- Relabelling the auxiliary points is multiplicative in the permutation. -/
theorem auxIndex_mul' (σ τ : Equiv.Perm (Fin r)) :
    auxIndex n (σ * τ) = (auxIndex n σ).trans (auxIndex n τ) := by
  ext i
  obtain ⟨z, rfl⟩ := (finSumFinEquiv (m := n) (n := r)).surjective i
  rw [auxIndex_apply, Equiv.trans_apply, auxIndex_apply, auxIndex_apply]
  cases z <;> rfl

/-- Relabelling the auxiliary points twice is relabelling once by the product. -/
def reindexMulIso (B : MarkedCurve g (n+r)) (σ τ : Equiv.Perm (Fin r))
    {W : MarkedCurve g (n+r)} (κ : MarkedCurve.Iso W (reindex (reindex B τ) σ)) :
    MarkedCurve.Iso W (reindex B (σ * τ)) where
  lift := κ.lift
  hom := κ.hom
  hom_ν := κ.hom_ν
  hom_mark i := (κ.hom_mark i).trans (by
    show B.mark (auxIndex n τ (auxIndex n σ i)) = B.mark (auxIndex n (σ * τ) i)
    rw [auxIndex_mul']
    rfl)

end Reindex

section Thickened
variable {g n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace V X] {W : ClosedSymplectic V X}
  {atlas : ThickeningAtlas} {J : TameJ W}

/-- Sections of the dual of the pulled-back vertical tangent bundle on the normalization of the
domain: at each point `z` of the normalizing Riemann surface a real-linear map from the tangent
space of `z` to the tangent space of the target at `u (ν z)`.  This is the space in which the
`∂̄`-operator and the pulled-back linear terms of (9.2.1) both take values.  The `TameJ`
argument only fixes the target data (it records which `J` the sections are meant for). -/
abbrev NormalizedSections (_J : TameJ W) (A : MarkedCurve g n) (u : A.curve.C → X) : Type :=
  ∀ z : A.curve.surface.carrier, TangentSpace 𝓘(ℝ, ℂ) z →
    TangentSpace 𝓘(ℝ, V) (u (A.curve.ν z))

namespace ThickeningDatum
variable (α : ThickeningDatum g n atlas J)

open Classical in
/-- The pullback of `λ_α(e)` along `(φ, u)` (Pardon, proof of (9.2.1) after Def. 9.2.3): at
`z` take the derivative of `φ ∘ ν` along `v`; when `φ (ν z)` is a regular point and the derivative
is vertical, feed it into the linear term `λ_α e` evaluated at `u (ν z)`.  Elsewhere the term is
zero (it is supported on the regular locus, which is where `λ_α` is defined). -/
def pulledForm (A : MarkedCurve g n) (u : A.curve.C → X) (φ : A.curve.C → α.C) (e : α.E) :
    NormalizedSections J A u := fun z v =>
  let c := φ (A.curve.ν z)
  let w := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, TotalModel g (n+α.r))
    (fun z : A.curve.surface.carrier => φ (A.curve.ν z)) z v
  if hc : c ∈ α.family.regular ∧ w ∈ α.family.vertical c then
    α.lam e (α.family.atRegular c hc.1) (u (A.curve.ν z)) ⟨w, hc.2⟩ else 0

/-- `pulledForm` as an `ℝ`-linear map in the parameter `e ∈ E_α`. -/
def pulled (A : MarkedCurve g n) (u : A.curve.C → X) (φ : A.curve.C → α.C) :
    α.E →ₗ[ℝ] NormalizedSections J A u where
  toFun := α.pulledForm A u φ
  map_add' e₁ e₂ := by
    funext z v
    simp only [pulledForm, Pi.add_apply]
    split_ifs <;> simp [map_add]
  map_smul' c e := by
    funext z v
    simp only [pulledForm, Pi.smul_apply, RingHom.id_apply]
    split_ifs <;> simp [map_smul]

/-- `φ` identifies the domain with an actual fibre (Def. 9.2.3: "`φ_α` identifies `C` with
`C_α` over a point of `M_α`" after adding the points `u⁻¹(D_α)`).  Concretely: there are an
ordering `e` of the `r_α` intersection points `u⁻¹(D_α)`, a point `m ∈ M_α` of the base, a
relabelling `σ` of the auxiliary points and a marked-curve isomorphism `ι` from the domain with
the intersection points added as extra marks onto the fibre over `m` such that `φ` is the
composite of `ι` with the inclusion of the fibre into the total space `C_α`. -/
def IsFibreIdentification (A : MarkedCurve g n) (u : A.curve.C → X)
    (h : α.incident A u) (φ : A.curve.C → α.C) : Prop :=
  ∃ (e : ↥(u ⁻¹' α.D.carrier) ≃ Fin α.r) (m : α.M) (σ : Equiv.Perm (Fin α.r))
    (ι : MarkedCurve.Iso (α.withIntersections h e) (reindex (n := n) (α.family.obj m).val σ)),
    ∀ x, φ x = (α.family.realise m (ι.hom x)).val


section Identification
variable {α} {A : MarkedCurve g n} {u : A.curve.C → X}
  {h : α.incident A u} {φ : A.curve.C → α.C}

/-- `φ ∘ ν` factors through the normalization of a fibre and a smooth map of Riemann surfaces. -/
theorem IsFibreIdentification.map_eq (hφ : α.IsFibreIdentification A u h φ) :
    ∃ (m : α.M) (ψ : A.curve.surface.carrier → (α.family.geom.norm m).surface.carrier),
      ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ψ ∧
      (fun z : A.curve.surface.carrier => φ (A.curve.ν z)) =
        fun z => ((α.family.geom.norm m).ν (ψ z)).val := by
  obtain ⟨e, m, σ, ι, hx⟩ := hφ
  refine ⟨m, fun z => α.family.norm m (ι.lift z), ?_, ?_⟩
  · exact contMDiff_real_of_complex ((α.family.norm m).contMDiff.comp ι.lift.contMDiff)
  · funext z
    rw [hx]
    have h1 : ι.hom (A.curve.ν z) = (α.family.obj m).val.curve.ν (ι.lift z) := ι.hom_ν z
    rw [h1]
    exact congrArg Subtype.val (α.family.descent m _)

/-- `φ ∘ ν` is smooth. -/
theorem IsFibreIdentification.contMDiff_comp (hφ : α.IsFibreIdentification A u h φ) :
    ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, TotalModel g (n+α.r)) ∞
      (fun z : A.curve.surface.carrier => φ (A.curve.ν z)) := by
  obtain ⟨m, ψ, hψ, hf⟩ := hφ.map_eq
  rw [hf]
  exact (α.family.geom.norm m).smooth.comp hψ

/-- The derivative of `φ ∘ ν` is vertical for the family `C_α → M_α`. -/
theorem IsFibreIdentification.deriv_mem_vertical (hφ : α.IsFibreIdentification A u h φ)
    (z : A.curve.surface.carrier) (v : TangentSpace 𝓘(ℝ, ℂ) z) :
    mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, TotalModel g (n+α.r))
      (fun z : A.curve.surface.carrier => φ (A.curve.ν z)) z v ∈ α.family.vertical (φ (A.curve.ν z)) := by
  obtain ⟨m, ψ, hψ, hf⟩ := hφ.map_eq
  have key : ∀ Ψ : A.curve.surface.carrier → α.C,
      Ψ = (fun z => ((α.family.geom.norm m).ν (ψ z)).val) →
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, TotalModel g (n+α.r)) Ψ z v ∈ α.family.vertical (Ψ z) := by
    intro Ψ hΨ
    subst hΨ
    have h1 := mfderiv_comp (I := 𝓘(ℝ, ℂ)) (I' := 𝓘(ℝ, ℂ)) (I'' := 𝓘(ℝ, TotalModel g (n+α.r))) z
      (g := fun q => ((α.family.geom.norm m).ν q).val) (f := ψ)
      (((α.family.geom.norm m).smooth).mdifferentiableAt (by simp)) (hψ.mdifferentiableAt (by simp))
    change mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, TotalModel g (n+α.r))
      ((fun q => ((α.family.geom.norm m).ν q).val) ∘ ψ) z v ∈ _
    rw [h1]
    exact (α.family.geom.norm m).vertical (ψ z) _
  exact key _ hf

open Classical in
/-- Unfolding `pulledForm` at a regular point. -/
theorem pulledForm_of_regular (hφ : α.IsFibreIdentification A u h φ) (e : α.E)
    (z : A.curve.surface.carrier) (v : TangentSpace 𝓘(ℝ, ℂ) z)
    (hc : φ (A.curve.ν z) ∈ α.family.regular) :
    α.pulledForm A u φ e z v =
      α.lam e (α.family.atRegular _ hc) (u (A.curve.ν z))
        ⟨mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, TotalModel g (n+α.r))
          (fun z : A.curve.surface.carrier => φ (A.curve.ν z)) z v, hφ.deriv_mem_vertical z v⟩ := by
  unfold pulledForm
  exact dif_pos ⟨hc, hφ.deriv_mem_vertical z v⟩

/-- `pulledForm` vanishes away from the regular locus. -/
theorem pulledForm_of_not_regular (e : α.E)
    (z : A.curve.surface.carrier) (v : TangentSpace 𝓘(ℝ, ℂ) z)
    (hc : φ (A.curve.ν z) ∉ α.family.regular) :
    α.pulledForm A u φ e z v = 0 := by
  unfold pulledForm
  exact dif_neg (fun h => hc h.1)

/-- The covering group `Γ_α` preserves fibre identifications: if `φ` identifies `C` with a fibre,
so does `γ · φ` (the action of `Γ_α` on `C_α` maps fibres to fibres by isomorphisms). -/
theorem IsFibreIdentification.smul (hφ : α.IsFibreIdentification A u h φ) (γ : α.Γ) :
    α.IsFibreIdentification A u h (fun x => γ • φ x) := by
  obtain ⟨e, m, σ, ι, hx⟩ := hφ
  obtain ⟨τ, ε, hε⟩ := α.family.actsByIso γ m
  refine ⟨e, γ • m, σ * τ, reindexMulIso _ σ τ (ι.trans (reindexIso σ ε)), fun x => ?_⟩
  show γ • φ x = ((α.family.realise (γ • m)) (ε.hom (ι.hom x))).val
  rw [hx x]
  exact hε (ι.hom x)

/-- The regular locus is `Γ_α`-invariant. -/
theorem smul_mem_regular_iff (γ : α.Γ) (c : α.C) :
    γ • c ∈ α.family.regular ↔ c ∈ α.family.regular :=
  ⟨fun hc => by simpa using α.family.act_regular γ⁻¹ _ hc, α.family.act_regular γ c⟩

/-- Termwise equivariance: `Γ_α` acts simultaneously on `φ_α` and `e_α` and the pulled-back linear
term is unchanged, `(γ·φ)^*λ_α(γ·e) = φ^*λ_α(e)`.  This is the equivariance of the perturbation
`λ_α` (GW04, `EquivariantPerturbation.equivariant`) together with the chain rule for `γ ∘ φ`. -/
theorem pulledForm_smul (hφ : α.IsFibreIdentification A u h φ) (γ : α.Γ) (e : α.E) :
    α.pulledForm A u (fun x => γ • φ x) (α.obstruction.act γ e) = α.pulledForm A u φ e := by
  funext z v
  have hsm := hφ.smul γ
  by_cases hc : φ (A.curve.ν z) ∈ α.family.regular
  · have hc' : γ • φ (A.curve.ν z) ∈ α.family.regular := α.family.act_regular γ _ hc
    rw [pulledForm_of_regular (φ := fun x => γ • φ x) hsm _ _ _ hc',
      pulledForm_of_regular hφ _ _ _ hc]
    have hchain : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, TotalModel g (n+α.r))
          (fun z : A.curve.surface.carrier => γ • φ (A.curve.ν z)) z =
        (mfderiv 𝓘(ℝ, TotalModel g (n+α.r)) 𝓘(ℝ, TotalModel g (n+α.r))
          (fun c : α.C => γ • c) (φ (A.curve.ν z))).comp
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, TotalModel g (n+α.r))
          (fun z : A.curve.surface.carrier => φ (A.curve.ν z)) z) :=
      mfderiv_comp z ((α.family.actC γ).mdifferentiableAt (by simp))
        (hφ.contMDiff_comp.mdifferentiableAt (by simp))
    have hv : (⟨mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, TotalModel g (n+α.r))
          (fun z : A.curve.surface.carrier => γ • φ (A.curve.ν z)) z v,
          hsm.deriv_mem_vertical z v⟩ : α.family.vertical (γ • φ (A.curve.ν z))) =
        α.family.actVertical γ (φ (A.curve.ν z))
          ⟨mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, TotalModel g (n+α.r))
            (fun z : A.curve.surface.carrier => φ (A.curve.ν z)) z v,
            hφ.deriv_mem_vertical z v⟩ := by
      apply Subtype.ext
      change (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, TotalModel g (n+α.r))
          (fun z : A.curve.surface.carrier => γ • φ (A.curve.ν z)) z) v = _
      rw [hchain]
      rfl
    rw [hv]
    exact α.perturbation.equivariant γ e _ hc _ _
  · have hc' : γ • φ (A.curve.ν z) ∉ α.family.regular :=
      fun h' => hc ((smul_mem_regular_iff γ _).1 h')
    rw [pulledForm_of_not_regular (φ := fun x => γ • φ x) _ _ _ hc',
      pulledForm_of_not_regular (φ := φ) _ _ _ hc]


/-- Consistency with GW04: after lifting to the normalization of the fibre, the pulled-back form
is exactly the branchwise pullback `onBranch` of Def. 9.2.2 (a smooth map `ψ` into the normalized
fibre with `φ ∘ ν = ν_fib ∘ ψ`). -/
theorem pulledForm_eq_onBranch (hφ : α.IsFibreIdentification A u h φ) :
    ∃ (m : α.M) (ψ : A.curve.surface.carrier → (α.family.geom.norm m).surface.carrier),
      ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ψ ∧ ∀ (e : α.E) (z : A.curve.surface.carrier)
        (v : TangentSpace 𝓘(ℝ, ℂ) z),
        α.pulledForm A u φ e z v =
          α.onBranch e m (ψ z) (u (A.curve.ν z)) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ψ z v) := by
  obtain ⟨m, ψ, hψ, hf⟩ := hφ.map_eq
  refine ⟨m, ψ, hψ, fun e z v => ?_⟩
  have hd : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, TotalModel g (n+α.r))
      (fun z : A.curve.surface.carrier => φ (A.curve.ν z)) z v =
      ((α.family.geom.norm m).dν (ψ z) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ψ z v)).val := by
    have key : ∀ Ψ : A.curve.surface.carrier → α.C,
        Ψ = (fun z => ((α.family.geom.norm m).ν (ψ z)).val) →
        mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, TotalModel g (n+α.r)) Ψ z v =
          ((α.family.geom.norm m).dν (ψ z) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ψ z v)).val := by
      intro Ψ hΨ
      subst hΨ
      have h1 := mfderiv_comp (I := 𝓘(ℝ, ℂ)) (I' := 𝓘(ℝ, ℂ)) (I'' := 𝓘(ℝ, TotalModel g (n+α.r))) z
        (g := fun q => ((α.family.geom.norm m).ν q).val) (f := ψ)
        (((α.family.geom.norm m).smooth).mdifferentiableAt (by simp)) (hψ.mdifferentiableAt (by simp))
      change mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, TotalModel g (n+α.r))
        ((fun q => ((α.family.geom.norm m).ν q).val) ∘ ψ) z v = _
      rw [h1]
      rfl
    exact key _ hf
  have hc : φ (A.curve.ν z) = ((α.family.geom.norm m).ν (ψ z)).val := congrFun hf z
  have key2 : ∀ (c c' : α.C) (hcc : c = c') (hc1 : c ∈ α.family.regular) (hc2 : c' ∈ α.family.regular)
      (w : α.family.vertical c) (w' : α.family.vertical c'),
      (w.val : TangentSpace 𝓘(ℝ, TotalModel g (n+α.r)) c) =
        (w'.val : TangentSpace 𝓘(ℝ, TotalModel g (n+α.r)) c') →
      α.lam e (α.family.atRegular c hc1) (u (A.curve.ν z)) w =
        α.lam e (α.family.atRegular c' hc2) (u (A.curve.ν z)) w' := by
    intro c c' hcc hc1 hc2 w w' hw
    subst hcc
    rw [Subtype.ext hw]
  by_cases hreg : ((α.family.geom.norm m).ν (ψ z)).val ∈ α.family.regular
  · have hreg' : φ (A.curve.ν z) ∈ α.family.regular := by rw [hc]; exact hreg
    rw [pulledForm_of_regular hφ e z v hreg']
    unfold ThickeningDatum.onBranch AN.NodalPerturbation.pullback
    rw [dif_pos hreg]
    exact key2 _ _ hc hreg' hreg _ _ hd
  · have hreg' : φ (A.curve.ν z) ∉ α.family.regular := by rw [hc]; exact hreg
    rw [pulledForm_of_not_regular e z v hreg']
    unfold ThickeningDatum.onBranch AN.NodalPerturbation.pullback
    rw [dif_neg hreg]

end Identification

end ThickeningDatum

end Thickened

end ImplicitAtlas.Full.GW

end

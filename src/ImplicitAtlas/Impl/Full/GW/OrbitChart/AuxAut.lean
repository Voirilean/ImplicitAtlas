import ImplicitAtlas.Impl.Full.GW.OrbitChart.Reindex

/-!
# Auxiliary automorphism group of a stable `(g, n + r)`-marked curve

For a stable curve `B₀ : DM.StableMarked g (n + r)`, `AuxAut B₀` is the finite group of
automorphisms of `B₀` that fix the first `n` markings and permute the last `r` auxiliary
markings. Multiplication is composition of underlying bijections `hom`, so `AuxAut B₀`
acts naturally on the left on the central fibre `B₀.val.curve.C`.
-/

noncomputable section
open scoped Manifold ContDiff
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW

namespace ImplicitAtlas.Impl.Full.GW.OrbitChart

variable {g n r : ℕ}

/-- Auxiliary automorphisms of `B₀`: bijections of `B₀.val.curve.C` realised by an
`AuxiliaryIso B₀ B₀ perm` for some permutation `perm` of the `r` auxiliary markings. -/
structure AuxAut (B₀ : StableMarked g (n + r)) where
  perm : Equiv.Perm (Fin r)
  hom : Equiv.Perm B₀.val.curve.C
  exists_iso : ∃ e : AuxiliaryIso (n := n) B₀ B₀ perm, e.hom = hom

namespace AuxAut

variable {B₀ : StableMarked g (n + r)}

/-- An auxiliary automorphism is uniquely determined by its underlying bijection `hom`,
since the markings of `B₀` are distinct. -/
@[ext] theorem ext {γ₁ γ₂ : AuxAut B₀} (h : γ₁.hom = γ₂.hom) : γ₁ = γ₂ := by
  have hperm : γ₁.perm = γ₂.perm := by
    apply auxIndex_inj (n := n)
    refine Equiv.ext fun i => ?_
    obtain ⟨e₁, he₁⟩ := γ₁.exists_iso
    obtain ⟨e₂, he₂⟩ := γ₂.exists_iso
    have hm1 : γ₁.hom (B₀.val.mark i) = B₀.val.mark (auxIndex n γ₁.perm i) := by
      rw [← he₁]; exact e₁.hom_mark i
    have hm2 : γ₂.hom (B₀.val.mark i) = B₀.val.mark (auxIndex n γ₂.perm i) := by
      rw [← he₂]; exact e₂.hom_mark i
    rw [h] at hm1
    exact B₀.val.legal.1 (hm1.symm.trans hm2)
  cases γ₁
  cases γ₂
  dsimp only at h hperm
  subst hperm
  subst h
  rfl

/-- Chosen `AuxiliaryIso` witnessing `γ : AuxAut B₀`. -/
def chosenIso (γ : AuxAut B₀) : AuxiliaryIso (n := n) B₀ B₀ γ.perm :=
  γ.exists_iso.choose

theorem chosenIso_hom (γ : AuxAut B₀) : (γ.chosenIso).hom = γ.hom :=
  γ.exists_iso.choose_spec

/-- Identity auxiliary automorphism. -/
def one (B₀ : StableMarked g (n + r)) : AuxAut B₀ where
  perm := 1
  hom := Equiv.refl _
  exists_iso := by
    let e : AuxiliaryIso (n := n) B₀ B₀ 1 :=
      { lift := Diffeomorph.refl 𝓘(ℂ, ℂ) B₀.val.curve.N ω
        hom := Equiv.refl _
        hom_ν := fun _ => rfl
        hom_mark := fun i => by
          show B₀.val.mark i = B₀.val.mark (auxIndex n (1 : Equiv.Perm (Fin r)) i)
          rw [auxIndex_one]
          rfl }
    exact ⟨e, rfl⟩

/-- Composition `γ₁ * γ₂` acts as `γ₁.hom ∘ γ₂.hom` on `B₀.val.curve.C`. -/
def mul (γ₁ γ₂ : AuxAut B₀) : AuxAut B₀ where
  perm := γ₂.perm * γ₁.perm
  hom := γ₂.hom.trans γ₁.hom
  exists_iso := by
    obtain ⟨e₁, he₁⟩ := γ₁.exists_iso
    obtain ⟨e₂, he₂⟩ := γ₂.exists_iso
    let e : AuxiliaryIso (n := n) B₀ B₀ (γ₂.perm * γ₁.perm) :=
      { lift := e₂.lift.trans e₁.lift
        hom := e₂.hom.trans e₁.hom
        hom_ν := fun a => by
          change e₁.hom (e₂.hom (B₀.val.curve.ν a)) = B₀.val.curve.ν (e₁.lift (e₂.lift a))
          rw [e₂.hom_ν]
          exact e₁.hom_ν (e₂.lift a)
        hom_mark := fun i => by
          show e₁.hom (e₂.hom (B₀.val.mark i)) =
            B₀.val.mark (auxIndex n (γ₂.perm * γ₁.perm) i)
          rw [e₂.hom_mark i]
          show e₁.hom (B₀.val.mark (auxIndex n γ₂.perm i)) = _
          rw [e₁.hom_mark (auxIndex n γ₂.perm i)]
          show B₀.val.mark (auxIndex n γ₁.perm (auxIndex n γ₂.perm i)) =
            B₀.val.mark (auxIndex n (γ₂.perm * γ₁.perm) i)
          rw [auxIndex_mul]
          rfl }
    exact ⟨e, by show e₂.hom.trans e₁.hom = γ₂.hom.trans γ₁.hom; rw [he₁, he₂]⟩

/-- Inverse auxiliary automorphism. -/
def inv (γ : AuxAut B₀) : AuxAut B₀ where
  perm := γ.perm⁻¹
  hom := γ.hom.symm
  exists_iso := by
    obtain ⟨e, he⟩ := γ.exists_iso
    let e' : AuxiliaryIso (n := n) B₀ B₀ γ.perm⁻¹ :=
      { lift := e.lift.symm
        hom := e.hom.symm
        hom_ν := fun a => by
          change e.hom.symm (B₀.val.curve.ν a) = B₀.val.curve.ν (e.lift.symm a)
          rw [Equiv.symm_apply_eq]
          have h1 := e.hom_ν (e.lift.symm a)
          rw [Diffeomorph.apply_symm_apply] at h1
          exact h1.symm
        hom_mark := fun i => by
          rw [Equiv.symm_apply_eq]
          show B₀.val.mark i = e.hom (B₀.val.mark (auxIndex n γ.perm⁻¹ i))
          rw [e.hom_mark (auxIndex n γ.perm⁻¹ i)]
          show B₀.val.mark i = B₀.val.mark (auxIndex n γ.perm (auxIndex n γ.perm⁻¹ i))
          have hmul : auxIndex n (γ.perm⁻¹ * γ.perm) = Equiv.refl _ := by
            rw [inv_mul_cancel, auxIndex_one]
          have hpt := Equiv.congr_fun hmul i
          rw [auxIndex_mul, Equiv.trans_apply, Equiv.refl_apply] at hpt
          rw [hpt] }
    exact ⟨e', by show e.hom.symm = γ.hom.symm; rw [he]⟩

instance : Group (AuxAut B₀) where
  mul := mul
  one := one B₀
  inv := inv
  mul_assoc _ _ _ := ext (Equiv.ext fun _ => rfl)
  one_mul _ := ext (Equiv.ext fun _ => rfl)
  mul_one _ := ext (Equiv.ext fun _ => rfl)
  inv_mul_cancel γ := ext (Equiv.ext fun x => γ.hom.symm_apply_apply x)

@[simp] theorem one_perm : (1 : AuxAut B₀).perm = 1 := rfl
@[simp] theorem one_hom : (1 : AuxAut B₀).hom = Equiv.refl _ := rfl
@[simp] theorem mul_perm (γ₁ γ₂ : AuxAut B₀) : (γ₁ * γ₂).perm = γ₂.perm * γ₁.perm := rfl
@[simp] theorem mul_hom (γ₁ γ₂ : AuxAut B₀) : (γ₁ * γ₂).hom = γ₂.hom.trans γ₁.hom := rfl
@[simp] theorem inv_perm (γ : AuxAut B₀) : γ⁻¹.perm = γ.perm⁻¹ := rfl
@[simp] theorem inv_hom (γ : AuxAut B₀) : γ⁻¹.hom = γ.hom.symm := rfl

/-- Construct an element of `AuxAut B₀` directly from an `AuxiliaryIso`. -/
def ofIso (σ : Equiv.Perm (Fin r)) (e : AuxiliaryIso (n := n) B₀ B₀ σ) : AuxAut B₀ :=
  ⟨σ, e.hom, ⟨e, rfl⟩⟩

/-- An element of `AuxAut B₀` with `perm = 1` lies in the ordered automorphism group of `B₀`. -/
def toOrderedAut (γ : AuxAut B₀) (h : γ.perm = 1) :
    automorphismGroup (markedRelation g (n + r)) B₀.val := by
  refine ⟨γ.hom, ?_, ?_⟩
  · rw [iso_mem_iff]
    obtain ⟨e, he⟩ := γ.exists_iso
    let e' : MarkedCurve.Iso B₀.val B₀.val :=
      { lift := e.lift
        hom := e.hom
        hom_ν := e.hom_ν
        hom_mark := fun i => by
          have hi := e.hom_mark i
          refine hi.trans ?_
          show B₀.val.mark (auxIndex n γ.perm i) = B₀.val.mark i
          rw [h, auxIndex_one]
          rfl }
    exact ⟨e', he⟩
  · intro i
    obtain ⟨e, he⟩ := γ.exists_iso
    change γ.hom (B₀.val.mark i) = B₀.val.mark i
    rw [← he]
    have hi := e.hom_mark i
    refine hi.trans ?_
    show B₀.val.mark (auxIndex n γ.perm i) = B₀.val.mark i
    rw [h, auxIndex_one]
    rfl

instance : Finite (AuxAut B₀) := by
  letI : Finite (automorphismGroup (markedRelation g (n + r)) B₀.val) := B₀.property
  let f : AuxAut B₀ → Equiv.Perm (Fin r) × automorphismGroup (markedRelation g (n + r)) B₀.val :=
    fun γ =>
      let h : ∃ δ : AuxAut B₀, δ.perm = γ.perm := ⟨γ, rfl⟩
      let δ₀ : AuxAut B₀ := h.choose
      have hδ₀ : (δ₀⁻¹ * γ).perm = 1 := by
        rw [mul_perm, inv_perm, h.choose_spec, mul_inv_cancel]
      (γ.perm, toOrderedAut (δ₀⁻¹ * γ) hδ₀)
  refine Finite.of_injective f ?_
  intro γ₁ γ₂ hEq
  have hp : γ₁.perm = γ₂.perm := congrArg Prod.fst hEq
  have h1 : ∃ δ : AuxAut B₀, δ.perm = γ₁.perm := ⟨γ₁, rfl⟩
  have h2 : ∃ δ : AuxAut B₀, δ.perm = γ₂.perm := ⟨γ₂, rfl⟩
  have hchoose : h1.choose = h2.choose := by
    congr 1
    funext δ
    rw [hp]
  have hhom : (h1.choose⁻¹ * γ₁).hom = (h2.choose⁻¹ * γ₂).hom :=
    congrArg (fun p => p.2.val) hEq
  have hmulEq : h1.choose⁻¹ * γ₁ = h2.choose⁻¹ * γ₂ := ext hhom
  rw [hchoose] at hmulEq
  exact mul_left_cancel hmulEq

end AuxAut

end ImplicitAtlas.Impl.Full.GW.OrbitChart

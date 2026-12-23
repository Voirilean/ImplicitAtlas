import Mathlib
import ImplicitAtlas.Specs.Full.FA.RegularCounting
import ImplicitAtlas.Impl.Full.FA.DegenerateDescent.Basic

/-!
# Basic lemmas for `RegularCounting` (card FA08-B)

Compilable, zero-`sorry` implementation lemmas accompanying
`Specs/Full/FA/RegularCounting.lean`:
- algebraic and invariance properties of `regularFlowCount` (dimension vanishing, linearity,
  additivity, negation, empty/unique space, bijection invariance, additive-hom base change);
- Novikov-series preservation for `novikovMapBaseChange`;
- category-level identity, inverse, and composition of `H0DiagramIso` together with equivalence
  laws (`H0DiagramIso.refl`, `H0DiagramIso.symm`, `H0DiagramIso.trans`).
-/

noncomputable section
namespace ImplicitAtlas.Full.FA

open scoped Classical

/-! ## Basic lemmas for `regularFlowCount` -/

section RegularFlowCountLemmas

variable {R X Y : Type} [AddCommGroup R] [Fintype X] [Fintype Y]

theorem regularFlowCount_eq_sum {n : ℕ} {gp gq : ℤ} (h : gq - gp = 1 - (n : ℤ))
    (weight : X → R) :
    regularFlowCount n gp gq weight = ∑ x, weight x := by
  simp [regularFlowCount, h]

theorem regularFlowCount_of_ne {n : ℕ} {gp gq : ℤ} (h : gq - gp ≠ 1 - (n : ℤ))
    (weight : X → R) :
    regularFlowCount n gp gq weight = 0 := by
  simp [regularFlowCount, h]

theorem regularFlowCount_zero (n : ℕ) (gp gq : ℤ) :
    regularFlowCount (R := R) (X := X) n gp gq (fun _ => 0) = 0 := by
  by_cases h : gq - gp = 1 - (n : ℤ)
  · simp [regularFlowCount, h]
  · simp [regularFlowCount, h]

theorem regularFlowCount_add (n : ℕ) (gp gq : ℤ) (w₁ w₂ : X → R) :
    regularFlowCount n gp gq (fun x => w₁ x + w₂ x) =
      regularFlowCount n gp gq w₁ + regularFlowCount n gp gq w₂ := by
  by_cases h : gq - gp = 1 - (n : ℤ)
  · simp [regularFlowCount, h, Finset.sum_add_distrib]
  · simp [regularFlowCount, h]

theorem regularFlowCount_neg (n : ℕ) (gp gq : ℤ) (w : X → R) :
    regularFlowCount n gp gq (fun x => -w x) = -regularFlowCount n gp gq w := by
  by_cases h : gq - gp = 1 - (n : ℤ)
  · simp [regularFlowCount, h]
  · simp [regularFlowCount, h]

theorem regularFlowCount_sub (n : ℕ) (gp gq : ℤ) (w₁ w₂ : X → R) :
    regularFlowCount n gp gq (fun x => w₁ x - w₂ x) =
      regularFlowCount n gp gq w₁ - regularFlowCount n gp gq w₂ := by
  by_cases h : gq - gp = 1 - (n : ℤ)
  · simp [regularFlowCount, h, Finset.sum_sub_distrib]
  · simp [regularFlowCount, h]

theorem regularFlowCount_smul {S : Type*} [Semiring S] [Module S R]
    (n : ℕ) (gp gq : ℤ) (s : S) (w : X → R) :
    regularFlowCount n gp gq (fun x => s • w x) = s • regularFlowCount n gp gq w := by
  by_cases h : gq - gp = 1 - (n : ℤ)
  · simp [regularFlowCount, h, Finset.smul_sum]
  · simp [regularFlowCount, h]

theorem regularFlowCount_of_isEmpty [IsEmpty X] (n : ℕ) (gp gq : ℤ) (w : X → R) :
    regularFlowCount n gp gq w = 0 := by
  by_cases h : gq - gp = 1 - (n : ℤ)
  · simp [regularFlowCount, h]
  · simp [regularFlowCount, h]

theorem regularFlowCount_unique [Unique X] (n : ℕ) (gp gq : ℤ) (w : X → R) :
    regularFlowCount n gp gq w = if gq - gp = 1 - (n : ℤ) then w default else 0 := by
  by_cases h : gq - gp = 1 - (n : ℤ)
  · simp [regularFlowCount, h]
  · simp [regularFlowCount, h]

theorem regularFlowCount_congr (e : X ≃ Y) (n : ℕ) (gp gq : ℤ) (w : Y → R) :
    regularFlowCount n gp gq (fun x => w (e x)) = regularFlowCount n gp gq w := by
  by_cases h : gq - gp = 1 - (n : ℤ)
  · simp only [regularFlowCount, h, ↓reduceIte]
    exact Fintype.sum_equiv e (fun x => w (e x)) w (fun _ => rfl)
  · simp [regularFlowCount, h]

theorem regularFlowCount_map {S : Type} [AddCommGroup S] (φ : R →+ S)
    (n : ℕ) (gp gq : ℤ) (w : X → R) :
    φ (regularFlowCount n gp gq w) = regularFlowCount n gp gq (fun x => φ (w x)) := by
  by_cases h : gq - gp = 1 - (n : ℤ)
  · simp [regularFlowCount, h, map_sum]
  · simp [regularFlowCount, h]

end RegularFlowCountLemmas

/-! ## Basic lemmas for `novikovMapBaseChange` -/

section BaseChangeLemmas

variable {R R' R'' T : Type*} [Semiring R] [Semiring R'] [Semiring R'']

theorem novikovMapBaseChange_mem (φ : R →+* R') {gr : T → ℤ} {a : T → ℝ}
    {x : T → R} (hx : x ∈ novikovSeries gr a) :
    novikovMapBaseChange φ x ∈ novikovSeries gr a := by
  refine ⟨hx.1.subset ?_, fun M => (hx.2 M).subset ?_⟩
  · rintro n ⟨t, ht, rfl⟩
    refine ⟨t, fun h0 => ht ?_, rfl⟩
    simp [novikovMapBaseChange, h0]
  · rintro t ⟨ht, hM⟩
    refine ⟨fun h0 => ht ?_, hM⟩
    simp [novikovMapBaseChange, h0]

theorem novikovMapBaseChange_piece_mem (φ : R →+* R') {gr : T → ℤ} {a : T → ℝ} {d : ℤ}
    {x : T → R} (hx : x ∈ novikovPiece R gr a d) :
    novikovMapBaseChange φ x ∈ novikovPiece R' gr a d := by
  refine ⟨novikovMapBaseChange_mem φ hx.1, fun t ht => ?_⟩
  simp [novikovMapBaseChange, hx.2 t ht]

theorem novikovMapBaseChange_filtration_mem (φ : R →+* R') {gr : T → ℤ} {a : T → ℝ} {M : ℝ}
    {x : T → R} (hx : x ∈ novikovFiltration R gr a M) :
    novikovMapBaseChange φ x ∈ novikovFiltration R' gr a M := by
  refine ⟨novikovMapBaseChange_mem φ hx.1, fun t ht => hx.2 t ?_⟩
  intro h0
  exact ht (by simp [novikovMapBaseChange, h0])

theorem novikovMapBaseChange_id (x : T → R) :
    novikovMapBaseChange (RingHom.id R) x = x := rfl

theorem novikovMapBaseChange_comp (ψ : R' →+* R'') (φ : R →+* R') (x : T → R) :
    novikovMapBaseChange (ψ.comp φ) x =
      novikovMapBaseChange ψ (novikovMapBaseChange φ x) := rfl

end BaseChangeLemmas

/-! ## Identity, inverse, and composition of `H0DiagramIso` -/

section H0DiagramIsoOps

variable {Z : SemiBase} {S : Type*} [Ring S] {G : GradedRingStr S}

/-- Identity isomorphism of an `H0Diagram`. -/
def H0DiagramIso.refl (H : H0Diagram Z S G) : H0DiagramIso H H where
  vertexIso v := DgModule.H0Iso.refl (H.obj v)
  edge_comm e := by
    show DgModule.ChainHomotopic
      ((DgModule.ChainMap.id _).comp (H.edge e))
      ((H.edge e).comp (DgModule.ChainMap.id _))
    rw [DgModule.ChainMap.id_comp, DgModule.ChainMap.comp_id]
    exact DgModule.chainHomotopic_refl _

/-- Inverse of an `H0DiagramIso`. -/
def H0DiagramIso.symm {H₁ H₂ : H0Diagram Z S G} (φ : H0DiagramIso H₁ H₂) :
    H0DiagramIso H₂ H₁ where
  vertexIso v := (φ.vertexIso v).symm
  edge_comm e := by
    -- Goal: inv_last ∘ edge₂ ~ edge₁ ∘ inv_start
    have h1 : DgModule.ChainHomotopic
        ((φ.vertexIso (Z.lastVertex e)).invFun.comp
          ((H₂.edge e).comp (φ.vertexIso (Z.vertex e)).toFun))
        ((φ.vertexIso (Z.lastVertex e)).invFun.comp
          ((φ.vertexIso (Z.lastVertex e)).toFun.comp (H₁.edge e))) :=
      DgModule.chainHomotopic_comp_left _ (DgModule.chainHomotopic_symm (φ.edge_comm e))
    have h2 : DgModule.ChainHomotopic
        (((φ.vertexIso (Z.lastVertex e)).invFun.comp
          (φ.vertexIso (Z.lastVertex e)).toFun).comp (H₁.edge e))
        ((DgModule.ChainMap.id _).comp (H₁.edge e)) :=
      DgModule.chainHomotopic_comp_right (φ.vertexIso (Z.lastVertex e)).left_inv (H₁.edge e)
    rw [DgModule.ChainMap.comp_assoc, DgModule.ChainMap.id_comp] at h2
    have h3 : DgModule.ChainHomotopic
        ((φ.vertexIso (Z.lastVertex e)).invFun.comp
          ((H₂.edge e).comp (φ.vertexIso (Z.vertex e)).toFun))
        (H₁.edge e) :=
      DgModule.chainHomotopic_trans h1 h2
    have h4 : DgModule.ChainHomotopic
        (((φ.vertexIso (Z.lastVertex e)).invFun.comp
          ((H₂.edge e).comp (φ.vertexIso (Z.vertex e)).toFun)).comp
            (φ.vertexIso (Z.vertex e)).invFun)
        ((H₁.edge e).comp (φ.vertexIso (Z.vertex e)).invFun) :=
      DgModule.chainHomotopic_comp_right h3 (φ.vertexIso (Z.vertex e)).invFun
    have h5 : DgModule.ChainHomotopic
        (((φ.vertexIso (Z.lastVertex e)).invFun.comp (H₂.edge e)).comp
          ((φ.vertexIso (Z.vertex e)).toFun.comp (φ.vertexIso (Z.vertex e)).invFun))
        (((φ.vertexIso (Z.lastVertex e)).invFun.comp (H₂.edge e)).comp
          (DgModule.ChainMap.id _)) :=
      DgModule.chainHomotopic_comp_left _ (φ.vertexIso (Z.vertex e)).right_inv
    rw [DgModule.ChainMap.comp_id] at h5
    have heq :
        (((φ.vertexIso (Z.lastVertex e)).invFun.comp
          ((H₂.edge e).comp (φ.vertexIso (Z.vertex e)).toFun)).comp
            (φ.vertexIso (Z.vertex e)).invFun) =
        (((φ.vertexIso (Z.lastVertex e)).invFun.comp (H₂.edge e)).comp
          ((φ.vertexIso (Z.vertex e)).toFun.comp (φ.vertexIso (Z.vertex e)).invFun)) := by
      simp [DgModule.ChainMap.comp_assoc]
    rw [heq] at h4
    exact DgModule.chainHomotopic_trans (DgModule.chainHomotopic_symm h5) h4

/-- Composition of two `H0DiagramIso`s. -/
def H0DiagramIso.trans {H₁ H₂ H₃ : H0Diagram Z S G}
    (φ : H0DiagramIso H₁ H₂) (ψ : H0DiagramIso H₂ H₃) :
    H0DiagramIso H₁ H₃ where
  vertexIso v := (φ.vertexIso v).trans (ψ.vertexIso v)
  edge_comm e := by
    show DgModule.ChainHomotopic
      (((ψ.vertexIso (Z.lastVertex e)).toFun.comp (φ.vertexIso (Z.lastVertex e)).toFun).comp
        (H₁.edge e))
      ((H₃.edge e).comp
        ((ψ.vertexIso (Z.vertex e)).toFun.comp (φ.vertexIso (Z.vertex e)).toFun))
    rw [DgModule.ChainMap.comp_assoc]
    have h1 : DgModule.ChainHomotopic
        ((ψ.vertexIso (Z.lastVertex e)).toFun.comp
          ((φ.vertexIso (Z.lastVertex e)).toFun.comp (H₁.edge e)))
        ((ψ.vertexIso (Z.lastVertex e)).toFun.comp
          ((H₂.edge e).comp (φ.vertexIso (Z.vertex e)).toFun)) :=
      DgModule.chainHomotopic_comp_left _ (φ.edge_comm e)
    have h2 : DgModule.ChainHomotopic
        (((ψ.vertexIso (Z.lastVertex e)).toFun.comp (H₂.edge e)).comp
          (φ.vertexIso (Z.vertex e)).toFun)
        (((H₃.edge e).comp (ψ.vertexIso (Z.vertex e)).toFun).comp
          (φ.vertexIso (Z.vertex e)).toFun) :=
      DgModule.chainHomotopic_comp_right (ψ.edge_comm e) _
    simp only [DgModule.ChainMap.comp_assoc] at h2 ⊢
    exact DgModule.chainHomotopic_trans h1 h2

theorem H0DiagramIso.equiv_trans_assoc {H₁ H₂ H₃ H₄ : H0Diagram Z S G}
    (φ : H0DiagramIso H₁ H₂) (ψ : H0DiagramIso H₂ H₃) (χ : H0DiagramIso H₃ H₄) :
    H0DiagramIso.Equiv ((φ.trans ψ).trans χ) (φ.trans (ψ.trans χ)) := by
  intro v
  show DgModule.ChainHomotopic
    ((χ.vertexIso v).toFun.comp ((ψ.vertexIso v).toFun.comp (φ.vertexIso v).toFun))
    (((χ.vertexIso v).toFun.comp (ψ.vertexIso v).toFun).comp (φ.vertexIso v).toFun)
  rw [DgModule.ChainMap.comp_assoc]
  exact DgModule.chainHomotopic_refl _

theorem H0DiagramIso.equiv_refl_trans {H₁ H₂ : H0Diagram Z S G} (φ : H0DiagramIso H₁ H₂) :
    H0DiagramIso.Equiv ((H0DiagramIso.refl H₁).trans φ) φ := by
  intro v
  show DgModule.ChainHomotopic
    ((φ.vertexIso v).toFun.comp (DgModule.ChainMap.id _)) (φ.vertexIso v).toFun
  rw [DgModule.ChainMap.comp_id]
  exact DgModule.chainHomotopic_refl _

theorem H0DiagramIso.equiv_trans_refl {H₁ H₂ : H0Diagram Z S G} (φ : H0DiagramIso H₁ H₂) :
    H0DiagramIso.Equiv (φ.trans (H0DiagramIso.refl H₂)) φ := by
  intro v
  show DgModule.ChainHomotopic
    ((DgModule.ChainMap.id _).comp (φ.vertexIso v).toFun) (φ.vertexIso v).toFun
  rw [DgModule.ChainMap.id_comp]
  exact DgModule.chainHomotopic_refl _

theorem H0DiagramIso.equiv_trans_symm {H₁ H₂ : H0Diagram Z S G} (φ : H0DiagramIso H₁ H₂) :
    H0DiagramIso.Equiv (φ.trans φ.symm) (H0DiagramIso.refl H₁) :=
  fun v => (φ.vertexIso v).left_inv

theorem H0DiagramIso.equiv_symm_trans {H₁ H₂ : H0Diagram Z S G} (φ : H0DiagramIso H₁ H₂) :
    H0DiagramIso.Equiv (φ.symm.trans φ) (H0DiagramIso.refl H₂) :=
  fun v => (φ.vertexIso v).right_inv

end H0DiagramIsoOps

end ImplicitAtlas.Full.FA
end

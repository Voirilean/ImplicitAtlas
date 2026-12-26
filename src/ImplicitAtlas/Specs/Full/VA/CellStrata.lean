/-
Pardon, *Implicit atlases and integral virtual fundamental classes* (arXiv:1309.2370v6):
Section 6.1 (pp. 46–48):
- Definition 6.1.1: lower semicontinuous stratification `(X, ∂X) → (S, ∂S)` with downward-closed
  boundary `∂S ⊆ S`.
- Definition 6.1.2: cell-like stratification of a topological manifold with boundary
  (each `(M_{≤s}, M_{<s})` is a topological manifold with boundary of dimension `dim s`,
  not required to be a ball/cell), and induced stratifications on `∂M → ∂S` and
  `(M_{≤s}, M_{<s}) → (S_{≤s}, S_{<s})`.
- Lemma 6.1.5: local properties of cell-like stratifications (nonemptiness, dimension bound,
  openness of top strata, codimension-1 boundary uniqueness `#S_{>s} = 1`, codimension-1 interior
  two-sided collars `#S_{>s} = 2` and local flatness).
- Definition 6.1.6: implicit atlas with boundary and cell-like stratification over a finite poset
  `S`, `Γ_I`-invariant chart stratifications compatible along footprints `ψ_{IJ}`, stratified
  submersion local models with shifted dimension `s ↦ dim s + dim E_I`, `ℤ/2`-graded rank-one
  free `ℤ`-module orientation lines `o_s`, odd codimension-1 coboundary maps `o_s → o_t`,
  sheaf isomorphisms `o_{(X_I^reg)_{≤s}} ⊗ o_s ≃ o_{X_I^reg}` satisfying diagram (6.1.1) and
  compatibility with `ψ_{IJ}`, and restriction to `∂X → ∂S` (twisted by `o_ℝ`) and to
  `(X_{≤s}, X_{<s}) → (S_{≤s}, S_{<s})` (twisted by `o_s^∨`).

Remark 6.1.7 (weakened non-embedded-face generalization) is not required.

Card VA06 (SPEC). Definitions, directly verified basic properties, and statements to be proved
downstream; no conclusions are assumed as fields.
-/
import Mathlib
import ImplicitAtlas.Specs.PhaseOne
import ImplicitAtlas.Specs.Full.GA.Atlas
import ImplicitAtlas.Specs.Full.GA.Restriction
import ImplicitAtlas.Specs.Full.GA.OrientationSystem
import ImplicitAtlas.Specs.Full.VA.EquivariantDeformation

noncomputable section

namespace ImplicitAtlas.Full.VA

set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 1000000

/-! ### Definition 6.1.1: Stratifications with downward-closed boundary -/

/-- **Definition 6.1.1** (Pardon pp. 46–47): a stratification of a topological space `X` by a
poset `S`, together with a downward-closed boundary subset `∂S ⊆ S` and a dimension function
`dim : S → ℤ` (used in Def. 6.1.2 and Def. 6.1.6).
Lower semicontinuity of `level : X → S` means by definition that every upper set
`X_{≥ s} = {x | s ≤ level x}` is open. -/
structure Stratification (X S : Type) [TopologicalSpace X] [PartialOrder S] where
  level : X → S
  upper_open : ∀ s : S, IsOpen {x : X | s ≤ level x}
  boundary : Set S
  boundary_downward : ∀ ⦃s t : S⦄, s ≤ t → t ∈ boundary → s ∈ boundary
  dim : S → ℤ

section BasicStratification

variable {X S : Type} [TopologicalSpace X] [PartialOrder S] (σ : Stratification X S)

/-- The closed stratum `X_{≤ s} := {x ∈ X | level x ≤ s}` (Def. 6.1.1). -/
def closedStratum (s : S) : Set X := {x | σ.level x ≤ s}

/-- The lower strata `X_{< s} := {x ∈ X | level x < s}` (Def. 6.1.1–6.1.2). -/
def lowerStrata (s : S) : Set X := {x | σ.level x < s}

/-- The pure/open stratum `X_s := {x ∈ X | level x = s}` (Def. 6.1.1). -/
def openStratum (s : S) : Set X := {x | σ.level x = s}

/-- The upper set `X_{≥ s} := {x ∈ X | s ≤ level x}` (Def. 6.1.1). -/
def upperStrata (s : S) : Set X := {x | s ≤ σ.level x}

/-- The boundary preimage `X_{∂S} := level⁻¹(∂S)` (Def. 6.1.1). -/
def boundarySet : Set X := σ.level ⁻¹' σ.boundary

/-- Codimension-one incidence relation `codim(s ≼ t) = 1`: `s ≤ t` and `dim t = dim s + 1`. -/
def incidences (s t : S) : Prop := s ≤ t ∧ σ.dim t = σ.dim s + 1

theorem isOpen_upperStrata (s : S) : IsOpen (upperStrata σ s) := σ.upper_open s

/-- The preimage of any downward-closed subset of `S` under a lower semicontinuous map is closed
(Pardon Def. 6.1.1: "note that this implies automatically that `∂X ⊆ X` is closed"). -/
theorem isClosed_preimage_downward {D : Set S}
    (hD : ∀ ⦃s t : S⦄, s ≤ t → t ∈ D → s ∈ D) : IsClosed (σ.level ⁻¹' D) := by
  rw [← isOpen_compl_iff]
  have hcompl : (σ.level ⁻¹' D)ᶜ = ⋃ (s : S) (_ : s ∉ D), upperStrata σ s := by
    ext x
    simp only [Set.mem_compl_iff, Set.mem_preimage, Set.mem_iUnion, upperStrata, Set.mem_setOf_eq]
    constructor
    · intro hx
      exact ⟨σ.level x, hx, le_rfl⟩
    · rintro ⟨s, hs, hle⟩ hx
      exact hs (hD hle hx)
  rw [hcompl]
  exact isOpen_iUnion fun s => isOpen_iUnion fun _ => σ.upper_open s

/-- Def. 6.1.1: `X_{∂S}` is automatically closed in `X`. -/
theorem isClosed_boundarySet : IsClosed (boundarySet σ) :=
  isClosed_preimage_downward σ σ.boundary_downward

/-- Every closed stratum `X_{≤ s}` is closed in `X`. -/
theorem isClosed_closedStratum (s : S) : IsClosed (closedStratum σ s) :=
  isClosed_preimage_downward σ (D := Set.Iic s) (fun _ _ hle ht => le_trans hle ht)

/-- Every lower-strata union `X_{< s}` is closed in `X`. -/
theorem isClosed_lowerStrata (s : S) : IsClosed (lowerStrata σ s) :=
  isClosed_preimage_downward σ (D := Set.Iio s) (fun _ _ hle ht => lt_of_le_of_lt hle ht)

theorem lowerStrata_subset_closedStratum (s : S) : lowerStrata σ s ⊆ closedStratum σ s :=
  fun _ hx => le_of_lt hx

theorem openStratum_subset_closedStratum (s : S) : openStratum σ s ⊆ closedStratum σ s :=
  fun _ hx => le_of_eq hx

theorem openStratum_eq_diff (s : S) :
    openStratum σ s = closedStratum σ s \ lowerStrata σ s := by
  ext x
  simp only [openStratum, closedStratum, lowerStrata, Set.mem_diff, Set.mem_setOf_eq]
  exact ⟨fun h => ⟨le_of_eq h, by rw [h]; exact lt_irrefl _⟩,
    fun ⟨hle, hnotlt⟩ => (lt_or_eq_of_le hle).resolve_left hnotlt⟩

/-- Pullback of a stratification along a continuous map. -/
def Stratification.pullback {Y : Type} [TopologicalSpace Y] (f : Y → X) (hf : Continuous f) :
    Stratification Y S where
  level := σ.level ∘ f
  upper_open s := (σ.upper_open s).preimage hf
  boundary := σ.boundary
  boundary_downward := σ.boundary_downward
  dim := σ.dim

/-- Restriction of a stratification `(X, ∂X) → (S, ∂S)` to the boundary `∂X → ∂S` with empty
boundary (Def. 6.1.2, second paragraph). -/
def Stratification.restrictBoundary : Stratification ↥(boundarySet σ) ↥σ.boundary where
  level x := ⟨σ.level x.val, x.property⟩
  upper_open s := (σ.upper_open s.val).preimage continuous_subtype_val
  boundary := ∅
  boundary_downward _ _ _ ht := ht
  dim s := σ.dim s.val

/-- Restriction of a stratification `(X, ∂X) → (S, ∂S)` to a closed stratum
`(X_{≤ s}, X_{< s}) → (S_{≤ s}, S_{< s})` (Def. 6.1.2, second paragraph). -/
def Stratification.restrictClosed (s : S) :
    Stratification ↥(closedStratum σ s) {t : S // t ≤ s} where
  level x := ⟨σ.level x.val, x.property⟩
  upper_open t := (σ.upper_open t.val).preimage continuous_subtype_val
  boundary := {t | t.val < s}
  boundary_downward _ _ hle ht := lt_of_le_of_lt hle ht
  dim t := σ.dim t.val

/-- Restriction of a stratification to the lower strata `X_{< s} → S_{< s}` with empty boundary. -/
def Stratification.restrictLower (s : S) :
    Stratification ↥(lowerStrata σ s) {t : S // t < s} where
  level x := ⟨σ.level x.val, x.property⟩
  upper_open t := (σ.upper_open t.val).preimage continuous_subtype_val
  boundary := ∅
  boundary_downward _ _ _ ht := ht
  dim t := σ.dim t.val

end BasicStratification

/-! ### Definition 6.1.2: Topological manifolds with boundary and cell-like stratifications -/

/-- A pair `(M, B)` is a topological manifold with boundary `B` of integer dimension `k`:
`B` is closed in `M`, every point `p ∈ M \ B` has an open neighborhood homeomorphic to an open
subset of `ℝ^k` disjoint from `B`, and every point `p ∈ B` has an open neighborhood homeomorphic
to an open subset of `ℝ_{≥ 0} × ℝ^{k-1}` matching `B` with `{0} × ℝ^{k-1}`.
Notice that empty `M` satisfies this vacuously for any `k : ℤ`, and no ball/cell homeomorphism
is required (Pardon Def. 6.1.2). -/
def IsTopologicalManifoldWithBoundary {M : Type} [TopologicalSpace M] (B : Set M) (k : ℤ) :
    Prop :=
  IsClosed B ∧
  ∀ p : M,
    (p ∉ B ∧ ∃ m : ℕ, (m : ℤ) = k ∧
      ∃ e : PartialHomeomorph M (VFC.Rn m),
        p ∈ e.source ∧ ∀ z ∈ e.source, z ∉ B) ∨
    (p ∈ B ∧ ∃ m : ℕ, (m : ℤ) + 1 = k ∧
      ∃ e : PartialHomeomorph M (Set.Ici (0 : ℝ) × VFC.Rn m),
        p ∈ e.source ∧ ∀ z ∈ e.source, z ∈ B ↔ (e z).1.val = 0)

/-- **Definition 6.1.2** (Pardon p. 47): a stratification `(M, ∂M) → (S, ∂S)` of a topological
manifold with boundary `(M, ∂M)` of dimension `n` is *cell-like* iff every pair
`(M_{≤ s}, M_{< s})` is a topological manifold with boundary of dimension `σ.dim s`. -/
def IsCellLike {M S : Type} [TopologicalSpace M] [PartialOrder S]
    (σ : Stratification M S) (n : ℤ) : Prop :=
  IsTopologicalManifoldWithBoundary (boundarySet σ) n ∧
  ∀ s : S,
    IsTopologicalManifoldWithBoundary
      ((Subtype.val : ↥(closedStratum σ s) → M) ⁻¹' lowerStrata σ s) (σ.dim s)

/-- Def. 6.1.2 (second paragraph), statement to be proved: if `(M, ∂M) → (S, ∂S)` is cell-like
of dimension `n`, then `∂M → ∂S` (with empty boundary) is cell-like of dimension `n - 1`. -/
def CellLikeBoundaryStatement {M S : Type} [TopologicalSpace M] [PartialOrder S]
    (σ : Stratification M S) (n : ℤ) : Prop :=
  IsCellLike σ n → IsCellLike σ.restrictBoundary (n - 1)

/-- Def. 6.1.2 (second paragraph), statement to be proved: if `(M, ∂M) → (S, ∂S)` is cell-like
of dimension `n`, then `(M_{≤ s}, M_{< s}) → (S_{≤ s}, S_{< s})` is cell-like of dimension
`σ.dim s`. -/
def CellLikeRestrictClosedStatement {M S : Type} [TopologicalSpace M] [PartialOrder S]
    (σ : Stratification M S) (n : ℤ) (s : S) : Prop :=
  IsCellLike σ n → IsCellLike (σ.restrictClosed s) (σ.dim s)

/-! ### Lemma 6.1.5: Local properties of cell-like stratifications -/

section Lemma615

variable {M S : Type} [TopologicalSpace M] [PartialOrder S] (σ : Stratification M S) (n : ℤ)

/-- **Lemma 6.1.5 (i)** (Pardon p. 47): if `s < t`, then `M_s ⊆ M_{< t} = ∂M_{≤ t}`. -/
theorem lemma615_i {s t : S} (hst : s < t) : openStratum σ s ⊆ lowerStrata σ t := by
  intro x hx
  change σ.level x < t
  rw [show σ.level x = s from hx]
  exact hst

/-- Two-sided collar and local flatness condition of Lemma 6.1.5 (v): near every point `p ∈ M_s`,
there is a chart `e : PartialHomeomorph M (ℝ × ℝ^{n-1})` such that `M_s` corresponds to
`{0} × ℝ^{n-1}` (local flatness), while `M_{≤ t₁}` and `M_{≤ t₂}` correspond to the two half-spaces
`ℝ_{≥ 0} × ℝ^{n-1}` and `ℝ_{≤ 0} × ℝ^{n-1}` on either side of `M_s`. -/
def TwoSidedCollar (s t₁ t₂ : S) : Prop :=
  ∀ p ∈ openStratum σ s,
    ∃ m : ℕ, (m : ℤ) + 1 = n ∧
      ∃ e : PartialHomeomorph M (ℝ × VFC.Rn m),
        p ∈ e.source ∧
        ∀ z ∈ e.source,
          (z ∈ openStratum σ s ↔ (e z).1 = 0) ∧
          (z ∈ closedStratum σ t₁ ↔ 0 ≤ (e z).1) ∧
          (z ∈ closedStratum σ t₂ ↔ (e z).1 ≤ 0)

/-- **Lemma 6.1.5 (ii)–(v)** (Pardon p. 47), statements to be proved for a cell-like stratification
`(M, ∂M) → (S, ∂S)` of dimension `n`:
- (ii) if `M_s ≠ ∅`, then `dim s ≤ n`;
- (iii) if `dim s = n`, then `M_s ⊆ M` is open;
- (iv) if `dim s = n - 1`, `s ∈ ∂S`, and `M_s ≠ ∅`, then `#S_{> s} = 1`;
- (v) if `dim s = n - 1`, `s ∉ ∂S`, and `M_s ≠ ∅`, then `#S_{> s} = 2` and the two strata
  `M_{≤ t₁}`, `M_{≤ t₂}` give collars on either side of `M_s ⊆ M` (in particular `M_s ⊆ M` is
  locally flat). -/
def CellLikeLocalPropertiesStatement : Prop :=
  IsCellLike σ n →
    (∀ s : S, (openStratum σ s).Nonempty → σ.dim s ≤ n) ∧
    (∀ s : S, σ.dim s = n → IsOpen (openStratum σ s)) ∧
    (∀ s : S, σ.dim s = n - 1 → s ∈ σ.boundary → (openStratum σ s).Nonempty →
      ∃! t : S, s < t) ∧
    (∀ s : S, σ.dim s = n - 1 → s ∉ σ.boundary → (openStratum σ s).Nonempty →
      ∃ t₁ t₂ : S, t₁ ≠ t₂ ∧ {t : S | s < t} = {t₁, t₂} ∧ TwoSidedCollar σ n s t₁ t₂)

end Lemma615

/-! ### Definition 6.1.6 (i)–(ii): Graded integer orientation lines and odd coboundary maps -/

/-- **Definition 6.1.6 (i)** (Pardon p. 48): an *orientation line*, i.e. a free `ℤ/2`-graded
`ℤ`-module of rank one (a rank-one free `ℤ`-module concentrated in a single parity
`parity : ZMod 2`). -/
structure GradedOrientationLine where
  carrier : Type
  [addCommGroup : AddCommGroup carrier]
  parity : ZMod 2
  rankOne : Nonempty (carrier ≃ₗ[ℤ] ℤ)

attribute [instance] GradedOrientationLine.addCommGroup

namespace GradedOrientationLine

/-- Canonical isomorphism `(ℤ →ₗ[ℤ] ℤ) ≃ₗ[ℤ] ℤ` via evaluation at `1`. -/
def intDualEquiv : (ℤ →ₗ[ℤ] ℤ) ≃ₗ[ℤ] ℤ where
  toFun f := f 1
  invFun n := n • LinearMap.id
  left_inv f := by
    apply LinearMap.ext
    intro k
    simp [LinearMap.smul_apply, ← map_zsmul]
  right_inv n := by simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Tensor product of two graded orientation lines (parities add in `ℤ/2`). -/
def tensor (L₁ L₂ : GradedOrientationLine) : GradedOrientationLine where
  carrier := TensorProduct ℤ L₁.carrier L₂.carrier
  parity := L₁.parity + L₂.parity
  rankOne :=
    L₁.rankOne.elim fun e₁ =>
      L₂.rankOne.elim fun e₂ =>
        ⟨(TensorProduct.congr e₁ e₂).trans (TensorProduct.lid ℤ ℤ)⟩

/-- Dual of a graded orientation line `L^∨ = Hom_ℤ(L, ℤ)` (same parity in `ℤ/2`). -/
def dual (L : GradedOrientationLine) : GradedOrientationLine where
  carrier := L.carrier →ₗ[ℤ] ℤ
  parity := L.parity
  rankOne :=
    L.rankOne.elim fun e =>
      ⟨{ toFun := fun f => intDualEquiv (f.comp e.symm.toLinearMap)
         invFun := fun n => (intDualEquiv.symm n).comp e.toLinearMap
         left_inv := fun f => by
           ext x
           change intDualEquiv.symm (intDualEquiv (f.comp e.symm.toLinearMap)) (e x) = f x
           rw [intDualEquiv.symm_apply_apply]
           simp
         right_inv := fun n => by
           change intDualEquiv (((intDualEquiv.symm n).comp e.toLinearMap).comp e.symm.toLinearMap) = n
           have hcomp : ((intDualEquiv.symm n).comp e.toLinearMap).comp e.symm.toLinearMap =
               intDualEquiv.symm n := by
             apply LinearMap.ext
             intro k
             simp
           rw [hcomp, intDualEquiv.apply_symm_apply]
         map_add' := fun f g => by
           change intDualEquiv ((f + g).comp e.symm.toLinearMap) =
             intDualEquiv (f.comp e.symm.toLinearMap) + intDualEquiv (g.comp e.symm.toLinearMap)
           simp [intDualEquiv]
         map_smul' := fun r f => by
           change intDualEquiv ((r • f).comp e.symm.toLinearMap) =
             r • intDualEquiv (f.comp e.symm.toLinearMap)
           simp [intDualEquiv] }⟩

/-- The orientation line `o_ℝ` of `ℝ`: free of rank one over `ℤ` in odd parity (`1 : ZMod 2`),
used to twist orientation lines when restricting to the boundary `∂X → ∂S` (Def. 6.1.6). -/
def oR : GradedOrientationLine where
  carrier := ℤ
  parity := 1
  rankOne := ⟨LinearEquiv.refl ℤ ℤ⟩

/-- Base change of an integer orientation line to a commutative ring `R`: `R ⊗_ℤ L`. -/
def baseChange (R : Type) [CommRing R] (L : GradedOrientationLine) : ModuleCat.{0} R :=
  ModuleCat.of R (TensorProduct ℤ R L.carrier)

end GradedOrientationLine

/-- **Definition 6.1.6 (i)–(ii)** (Pardon p. 48): orientation data on a poset `(S, dim)` consists
of a `ℤ/2`-graded rank-one free `ℤ`-module `line s = o_s` for each `s ∈ S`, and for every
codimension-one incidence `s ≤ t`, `dim t = dim s + 1`, an odd isomorphism ("coboundary" map)
`o_s ≃ o_t` shifting parity by `1 : ZMod 2`. -/
structure StratumOrientationData (S : Type) [PartialOrder S] (dim : S → ℤ) where
  line : S → GradedOrientationLine
  coboundary : ∀ ⦃s t : S⦄, s ≤ t → dim t = dim s + 1 →
    (line s).carrier ≃ₗ[ℤ] (line t).carrier
  coboundary_odd : ∀ ⦃s t : S⦄, s ≤ t → dim t = dim s + 1 →
    (line t).parity = (line s).parity + 1

namespace StratumOrientationData

variable {S : Type} [PartialOrder S] {dim : S → ℤ}

/-- Twisting orientation data by a fixed graded orientation line `L`: replaces `o_s` with
`o_s ⊗ L` and coboundary maps with `coboundary ⊗ id_L` (preserving oddness). -/
def twist (O : StratumOrientationData S dim) (L : GradedOrientationLine) :
    StratumOrientationData S dim where
  line s := (O.line s).tensor L
  coboundary _ _ hst hdim := TensorProduct.congr (O.coboundary hst hdim) (LinearEquiv.refl ℤ L.carrier)
  coboundary_odd s t hst hdim := by
    change (O.line t).parity + L.parity = (O.line s).parity + L.parity + 1
    rw [O.coboundary_odd hst hdim]
    ring

/-- Boundary restriction twist (Def. 6.1.6, last paragraph): on `∂S`, tensor every orientation
line `o_s` with `o_ℝ`. -/
def twistBoundary (O : StratumOrientationData S dim) (B : Set S) :
    StratumOrientationData ↥B (fun s => dim s.val) where
  line s := (O.line s.val).tensor GradedOrientationLine.oR
  coboundary _ _ hst hdim :=
    TensorProduct.congr (O.coboundary hst hdim) (LinearEquiv.refl ℤ ℤ)
  coboundary_odd s t hst hdim := by
    change (O.line t.val).parity + 1 = (O.line s.val).parity + 1 + 1
    rw [O.coboundary_odd hst hdim]

/-- Closed-stratum restriction twist (Def. 6.1.6, last paragraph): on `S_{≤ s₀}`, tensor every
orientation line `o_s` with `o_{s₀}^∨`. -/
def twistClosed (O : StratumOrientationData S dim) (s₀ : S) :
    StratumOrientationData {t : S // t ≤ s₀} (fun t => dim t.val) where
  line t := (O.line t.val).tensor (O.line s₀).dual
  coboundary _ _ hst hdim :=
    TensorProduct.congr (O.coboundary hst hdim) (LinearEquiv.refl ℤ (O.line s₀).dual.carrier)
  coboundary_odd s t hst hdim := by
    change (O.line t.val).parity + (O.line s₀).parity =
      (O.line s.val).parity + (O.line s₀).parity + 1
    rw [O.coboundary_odd hst hdim]
    ring

end StratumOrientationData

/-! ### Definition 6.1.6: Implicit atlas with boundary and cell-like stratification -/

section StratifiedAtlasSection

variable {X S : Type} [TopologicalSpace X] [PartialOrder S]
variable [CompactSpace X] [T2Space X] {ι : Type} [DecidableEq ι] {d : ℤ}

/-- Compatibility of chart stratifications `u_I : X_I → S` with the base stratification `σ` and
footprint maps `ψ_{IJ}` (Def. 6.1.6 (i)):
1. `σ.level⁻¹(∂S) = ∂X`;
2. `u_∅ ∘ A.base = σ.level` (restriction to `X_∅` is `σ`);
3. along every footprint `GA.Foot A.transitions I J y x`, `u_J y = u_I x`. -/
def strataAgree (σ : Stratification X S) (A : GA.Atlas X ι d)
    (u : ∀ I, A.charts.space I → S) : Prop :=
  σ.level ⁻¹' σ.boundary = A.boundary ∧
  (∀ x, u ∅ (A.base x) = σ.level x) ∧
  ∀ I J y x, GA.Foot A.transitions I J y x → u J y = u I x

/-- **Definition 6.1.6 (ii)** (modified submersion/transversality axiom, Pardon p. 48):
in the local projection model `ℝ^{d + dim E_I} × E_{J\I} → E_{J\I}` (or
`(ℝ_{≥ 0} × ℝ^{d + dim E_I - 1}) × E_{J\I} → E_{J\I}` at a boundary point), the stratification
`u_J` on the domain is pulled back from a cell-like stratification `τ` on the first factor
with shifted dimension function `s ↦ σ.dim s + dim E_I`. -/
def StratifiedLocalProjection (σ : Stratification X S) (A : GA.Atlas X ι d)
    (u : ∀ I, A.charts.space I → S) (I J : Finset ι) (y : A.charts.space J) : Prop :=
  (∃ m : ℕ, (m : ℤ) = d + (GA.dimE A.lab I : ℤ) ∧
    ∃ e : PartialHomeomorph (A.charts.space J) (VFC.Rn m × GA.E A.lab (J \ I)),
      y ∈ e.source ∧
      (∀ z ∈ e.source, (e z).2 = GA.added A.charts I J z ∧ z ∉ A.charts.bd J) ∧
      ∃ τ : Stratification (VFC.Rn m) S,
        τ.boundary = σ.boundary ∧
        (∀ s : S, τ.dim s = σ.dim s + (GA.dimE A.lab I : ℤ)) ∧
        IsCellLike τ (m : ℤ) ∧
        ∀ z ∈ e.source, u J z = τ.level (e z).1) ∨
  (∃ m : ℕ, (m : ℤ) + 1 = d + (GA.dimE A.lab I : ℤ) ∧
    ∃ e : PartialHomeomorph (A.charts.space J)
        ((Set.Ici (0 : ℝ) × VFC.Rn m) × GA.E A.lab (J \ I)),
      y ∈ e.source ∧ y ∈ A.charts.bd J ∧
      (∀ z ∈ e.source, (e z).2 = GA.added A.charts I J z ∧
        (z ∈ A.charts.bd J ↔ (e z).1.1.val = 0)) ∧
      ∃ τ : Stratification (Set.Ici (0 : ℝ) × VFC.Rn m) S,
        τ.boundary = σ.boundary ∧
        (∀ s : S, τ.dim s = σ.dim s + (GA.dimE A.lab I : ℤ)) ∧
        IsCellLike τ ((m : ℤ) + 1) ∧
        ∀ z ∈ e.source, u J z = τ.level (e z).1)

/-- The closed stratum `(X_I^reg)_{≤ s}` inside the regular locus `A.Regular I`. -/
def regClosedStratum (A : GA.Atlas X ι d) (u : ∀ I, A.charts.space I → S)
    (I : Finset ι) (s : S) : Set (A.Regular I) :=
  {y | u I y.val ≤ s}

/-- The lower strata `(X_I^reg)_{< s}` inside the regular locus `A.Regular I`. -/
def regLowerStrata (A : GA.Atlas X ι d) (u : ∀ I, A.charts.space I → S)
    (I : Finset ι) (s : S) : Set (A.Regular I) :=
  {y | u I y.val < s}

/-- **Definition 6.1.6**, sheaf-level normal-line identifications and diagram (6.1.1) (Pardon p. 48):
for every chart `I` and stratum `s`, an isomorphism of integer orientation sheaves
`o_{(X_I^reg)_{≤ s}} ⊗ o_s ≃ o_{X_I^reg}` over `(X_I^reg)_{≤ s}`, compatible with:
1. the footprint maps `ψ_{IJ}` (for `I ⊆ J`, along `Foot A.transitions I J y x`, intertwining
   the induced identifications of orientation stalks);
2. **diagram (6.1.1)**: for every codimension-one incidence `s ≤ t`, `dim t = dim s + 1`,
   the square
   ```
   o_{(X_I^reg)_{≤ s}} ⊗ o_s  ——≃——>  o_{X_I^reg}
               |                           | id
   (boundaryIso⁻¹ ⊗ coboundary)            |
               v                           v
   o_{(X_I^reg)_{≤ t}} ⊗ o_t  ——≃——>  o_{X_I^reg}
   ```
   commutes on every stalk over `(X_I^reg)_{≤ s}`.
3. **corner compatibility**: across a codimension-two interval the boundary isomorphisms through
   two different intermediate strata are opposite (`boundaryIso_anticomm`). -/
structure NormalOrientationCompatibility (σ : Stratification X S) (A : GA.Atlas X ι d)
    (u : ∀ I, A.charts.space I → S) (O : StratumOrientationData S σ.dim) where
  /-- Orientation sheaf `o_{X_I^reg}` over `ℤ` on each regular locus `X_I^reg`. -/
  regOrient : ∀ I : Finset ι, GA.OrientationSystem (A.Regular I) ℤ
  /-- Orientation sheaf `o_{(X_I^reg)_{≤ s}}` over `ℤ` on each closed stratum `(X_I^reg)_{≤ s}`. -/
  stratumOrient : ∀ (I : Finset ι) (s : S),
    GA.OrientationSystem ↥(regClosedStratum A u I s) ℤ
  /-- Geometric boundary isomorphism `o_{(X_I^reg)_{≤ t}} ≃ o_{(X_I^reg)_{≤ s}}` on stalks over
  `(X_I^reg)_{≤ s}` for codimension-one incidences `s ≤ t`, `dim t = dim s + 1`. -/
  boundaryIso : ∀ (I : Finset ι) ⦃s t : S⦄ (hst : s ≤ t) (_ : σ.dim t = σ.dim s + 1)
    (y : ↥(regClosedStratum A u I s)),
    (stratumOrient I t).fiber ⟨y.val, le_trans y.property hst⟩ ≃ₗ[ℤ] (stratumOrient I s).fiber y
  /-- Footprint comparison on ambient chart orientation stalks along `ψ_{IJ}`. -/
  footRegIso : ∀ (I J : Finset ι) (y : A.Regular J) (x : A.Regular I),
    GA.Foot A.transitions I J y.val x.val →
    (regOrient I).fiber x ≃ₗ[ℤ] (regOrient J).fiber y
  /-- Footprint comparison on closed-stratum orientation stalks along `ψ_{IJ}`. -/
  footStratumIso : ∀ (I J : Finset ι) (s : S)
    (y : ↥(regClosedStratum A u J s)) (x : ↥(regClosedStratum A u I s)),
    GA.Foot A.transitions I J y.val.val x.val.val →
    (stratumOrient I s).fiber x ≃ₗ[ℤ] (stratumOrient J s).fiber y
  /-- The specified sheaf isomorphism `o_{(X_I^reg)_{≤ s}} ⊗ o_s ≃ o_{X_I^reg}` on stalks. -/
  normalIso : ∀ (I : Finset ι) (s : S) (y : ↥(regClosedStratum A u I s)),
    TensorProduct ℤ ((stratumOrient I s).fiber y) (O.line s).carrier ≃ₗ[ℤ]
      (regOrient I).fiber y.val
  /-- Local section compatibility: `normalIso` transports local sections of
  `o_{(X_I^reg)_{≤ s}}` tensored with any fixed `v ∈ o_s` to local sections of `o_{X_I^reg}`. -/
  normalIso_sections : ∀ (I : Finset ι) (s : S) (K : Set ↥(regClosedStratum A u I s))
    (sec : ∀ y : ↥K, (stratumOrient I s).fiber y.val) (v : (O.line s).carrier),
    GA.IsSection (stratumOrient I s) K sec →
    GA.IsSection (regOrient I) (Subtype.val '' K)
      (fun z =>
        let hz : ∃ y : ↥K, y.val.val = z.val := by
          rcases z.property with ⟨y, hy, heq⟩
          exact ⟨⟨y, hy⟩, heq⟩
        normalIso I s hz.choose.val (TensorProduct.tmul ℤ (sec hz.choose) v) |>
          fun w => by
            have hEq : hz.choose.val.val = z.val := hz.choose_spec
            exact hEq ▸ w)
  /-- Compatibility of `normalIso` with the footprint maps `ψ_{IJ}`. -/
  foot_compat : ∀ (I J : Finset ι) (s : S)
    (y : ↥(regClosedStratum A u J s)) (x : ↥(regClosedStratum A u I s))
    (hf : GA.Foot A.transitions I J y.val.val x.val.val)
    (ω : (stratumOrient I s).fiber x) (v : (O.line s).carrier),
    normalIso J s y (TensorProduct.tmul ℤ (footStratumIso I J s y x hf ω) v) =
      footRegIso I J y.val x.val hf (normalIso I s x (TensorProduct.tmul ℤ ω v))
  /-- **Diagram (6.1.1)** (Pardon p. 48): for `codim(s ≼ t) = 1`, `normalIso` commutes with
  `boundaryIso⁻¹ ⊗ coboundary`. -/
  diagram_611 : ∀ (I : Finset ι) ⦃s t : S⦄ (hst : s ≤ t) (hdim : σ.dim t = σ.dim s + 1)
    (y : ↥(regClosedStratum A u I s)) (ω : (stratumOrient I s).fiber y)
    (v : (O.line s).carrier),
    normalIso I t ⟨y.val, le_trans y.property hst⟩
      (TensorProduct.tmul ℤ ((boundaryIso I hst hdim y).symm ω) (O.coboundary hst hdim v)) =
    normalIso I s y (TensorProduct.tmul ℤ ω v)
  /-- **Corner compatibility of the geometric boundary maps** (Def. 6.1.6 with Lemma 6.1.5 (v)):
  across a codimension-two interval `s ≤ w`, the composites of the boundary isomorphisms through
  two different intermediate strata are opposite, as for the two faces meeting in a corner, each
  identified through its outward normal. -/
  boundaryIso_anticomm : ∀ (I : Finset ι) ⦃s t₁ t₂ w : S⦄ (h₁ : s ≤ t₁) (h₁' : t₁ ≤ w)
    (h₂ : s ≤ t₂) (h₂' : t₂ ≤ w) (d₁ : σ.dim t₁ = σ.dim s + 1) (d₁' : σ.dim w = σ.dim t₁ + 1)
    (d₂ : σ.dim t₂ = σ.dim s + 1) (d₂' : σ.dim w = σ.dim t₂ + 1), t₁ ≠ t₂ →
    ∀ (y : ↥(regClosedStratum A u I s))
      (θ : (stratumOrient I w).fiber ⟨y.val, le_trans y.property (le_trans h₁ h₁')⟩),
      boundaryIso I h₁ d₁ y (boundaryIso I h₁' d₁' ⟨y.val, le_trans y.property h₁⟩ θ) =
        -boundaryIso I h₂ d₂ y (boundaryIso I h₂' d₂' ⟨y.val, le_trans y.property h₂⟩ θ)

/-- **Definition 6.1.6** (Pardon p. 48): an implicit atlas of dimension `d` with boundary and
cell-like stratification on `(X, ∂X) → (S, ∂S)` (with finite poset `S`). -/
structure StratifiedAtlas (X S : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [PartialOrder S] [Fintype S] (ι : Type) [DecidableEq ι] (d : ℤ) where
  atlas : GA.Atlas X ι d
  baseStrata : Stratification X S
  chartLevel : ∀ I : Finset ι, atlas.charts.space I → S
  chart_lsc : ∀ (I : Finset ι) (s : S), IsOpen {y : atlas.charts.space I | s ≤ chartLevel I y}
  chart_bd : ∀ I : Finset ι, chartLevel I ⁻¹' baseStrata.boundary = atlas.charts.bd I
  chart_inv : ∀ (I : Finset ι) (g : GA.Gamma atlas.lab I) (y : atlas.charts.space I),
    chartLevel I (atlas.charts.act I g y) = chartLevel I y
  agree : strataAgree baseStrata atlas chartLevel
  stratified_lifts : ∀ (I J : Finset ι) (_ : I ⊆ J) (y : atlas.charts.space J)
    (x : atlas.charts.space I), GA.Foot atlas.transitions I J y x → x ∈ atlas.charts.reg I →
    StratifiedLocalProjection baseStrata atlas chartLevel I J y
  orientData : StratumOrientationData S baseStrata.dim
  normalCompat : NormalOrientationCompatibility baseStrata atlas chartLevel orientData

/-- The stratification of the thickening `X_I` packaged as a `Stratification` with shifted
dimension function `s ↦ σ.dim s + dim E_I`. -/
def StratifiedAtlas.chartStratification {S : Type} [PartialOrder S] [Fintype S]
    (SA : StratifiedAtlas X S ι d) (I : Finset ι) :
    Stratification (SA.atlas.charts.space I) S where
  level := SA.chartLevel I
  upper_open := SA.chart_lsc I
  boundary := SA.baseStrata.boundary
  boundary_downward := SA.baseStrata.boundary_downward
  dim s := SA.baseStrata.dim s + (GA.dimE SA.atlas.lab I : ℤ)

/-! ### Restrictions of a stratified atlas (Def. 6.1.6, last paragraph) -/

namespace StratifiedAtlas

open scoped Classical

variable {S : Type} [PartialOrder S] [Fintype S] (SA : StratifiedAtlas X S ι d)

/-- Base stratification on the atlas boundary `∂X → ∂S` with empty boundary. -/
def boundaryBaseStrata : Stratification ↥SA.atlas.boundary ↥SA.baseStrata.boundary where
  level x := ⟨SA.baseStrata.level x.val, (Set.ext_iff.mp SA.agree.1 x.val).mpr x.property⟩
  upper_open s := (SA.baseStrata.upper_open s.val).preimage continuous_subtype_val
  boundary := ∅
  boundary_downward _ _ _ ht := ht
  dim s := SA.baseStrata.dim s.val

/-- Chart level functions on the boundary atlas `∂X_I → ∂S`. -/
def boundaryChartLevel (I : Finset ι) (y : (GA.boundaryCharts SA.atlas).space I) :
    ↥SA.baseStrata.boundary :=
  ⟨SA.chartLevel I y.val, (Set.ext_iff.mp (SA.chart_bd I) y.val).mpr y.property⟩

/-- **Definition 6.1.6 (last paragraph, boundary restriction)**, statement to be proved:
restricting `SA` to `∂X → ∂S` yields a valid stratified implicit atlas of dimension `d - 1`
with empty boundary and orientation data twisted by `o_ℝ`. -/
def BoundaryStratifiedRestrictionStatement : Prop :=
  ∃ hbd : GA.BoundaryRestrictionValid SA.atlas,
    let A' := GA.Atlas.ofPre (GA.boundaryPre SA.atlas) hbd
    (∀ (I J : Finset ι) (_ : I ⊆ J) (y : A'.charts.space J) (x : A'.charts.space I),
      GA.Foot A'.transitions I J y x → x ∈ A'.charts.reg I →
      StratifiedLocalProjection SA.boundaryBaseStrata A' SA.boundaryChartLevel I J y) ∧
    Nonempty (NormalOrientationCompatibility SA.boundaryBaseStrata A' SA.boundaryChartLevel
      (SA.orientData.twistBoundary SA.baseStrata.boundary))

/-! #### Explicit `PreAtlas` construction on a closed stratum `(X_{≤ s}, X_{< s})` -/

/-- Closed stratum subspace `(X_I)_{≤ s} ⊆ X_I`. -/
def chartClosedSet (s : S) (I : Finset ι) : Set (SA.atlas.charts.space I) :=
  {y | SA.chartLevel I y ≤ s}

/-- Lower strata subspace `(X_I)_{< s} ⊆ (X_I)_{≤ s}`, forming the boundary of the restricted
chart. -/
def chartClosedBd (s : S) (I : Finset ι) : Set ↥(SA.chartClosedSet s I) :=
  {y | SA.chartLevel I y.val < s}

theorem isClosed_chartClosedBd (s : S) (I : Finset ι) :
    IsClosed (SA.chartClosedBd s I) := by
  have h1 : IsClosed (lowerStrata (SA.chartStratification I) s) :=
    isClosed_lowerStrata (SA.chartStratification I) s
  exact h1.preimage continuous_subtype_val

/-- The thickenings `(X_I)_{≤ s}` with boundary `(X_I)_{< s}` and inherited group actions,
coordinates, footprints and regular loci (Def. 6.1.6, last paragraph). -/
def closedStratumCharts (s : S) : GA.Charts.{0, 0, 0} SA.atlas.lab where
  space I := ↥(SA.chartClosedSet s I)
  act I g y := ⟨SA.atlas.charts.act I g y.val,
    show SA.chartLevel I (SA.atlas.charts.act I g y.val) ≤ s from
      (SA.chart_inv I g y.val).symm ▸ y.property⟩
  act_continuous I g :=
    ((SA.atlas.charts.act_continuous I g).comp continuous_subtype_val).subtype_mk _
  act_one I y := Subtype.ext (SA.atlas.charts.act_one I y.val)
  act_mul I g h y := Subtype.ext (SA.atlas.charts.act_mul I g h y.val)
  coord I a y := SA.atlas.charts.coord I a y.val
  continuous_coord I a := (SA.atlas.charts.continuous_coord I a).comp continuous_subtype_val
  coord_act I a g y := SA.atlas.charts.coord_act I a g y.val
  foot I J := Subtype.val ⁻¹' SA.atlas.charts.foot I J
  foot_open I J h := (SA.atlas.charts.foot_open I J h).preimage continuous_subtype_val
  foot_act I J h g y hy := SA.atlas.charts.foot_act I J h g y.val hy
  reg I := Subtype.val ⁻¹' SA.atlas.charts.reg I
  reg_act I g y hy := SA.atlas.charts.reg_act I g y.val hy
  bd I := SA.chartClosedBd s I
  bd_closed I := SA.isClosed_chartClosedBd s I
  bd_act I g y hy :=
    show SA.chartLevel I (SA.atlas.charts.act I g y.val) < s from
      (SA.chart_inv I g y.val).symm ▸ hy

/-- Map from the zero set of `(X_J)_{≤ s}` to the zero set of `X_J`. -/
def csZeroToZero (s : S) (I J : Finset ι) :
    ↥(GA.extraZero (SA.closedStratumCharts s) I J) → ↥(GA.extraZero SA.atlas.charts I J) :=
  fun y => ⟨y.val.val, y.property⟩

/-- Map from the footprint of `(X_I)_{≤ s}` to the footprint of `X_I`. -/
def csFootToFoot (s : S) (I J : Finset ι) :
    ↥((SA.closedStratumCharts s).foot I J) → ↥(SA.atlas.charts.foot I J) :=
  fun x => ⟨x.val.val, x.property⟩

theorem continuous_csZeroToZero (s : S) (I J : Finset ι) :
    Continuous (SA.csZeroToZero s I J) :=
  Continuous.subtype_mk (continuous_subtype_val.comp continuous_subtype_val) _

theorem continuous_csFootToFoot (s : S) (I J : Finset ι) :
    Continuous (SA.csFootToFoot s I J) :=
  Continuous.subtype_mk (continuous_subtype_val.comp continuous_subtype_val) _

theorem csFootToFoot_injective (s : S) (I J : Finset ι) :
    Function.Injective (SA.csFootToFoot s I J) := fun _ _ h => by
  have h2 := congrArg Subtype.val h
  exact Subtype.ext (Subtype.ext h2)

/-- Restricted footprint map `ψ_{IJ}` on `(X_J)_{≤ s}` landing in `(X_I)_{≤ s}`. -/
def closedStratumPsi (s : S) (I J : Finset ι) (h : I ⊆ J)
    (y : ↥(GA.extraZero (SA.closedStratumCharts s) I J)) :
    ↥((SA.closedStratumCharts s).foot I J) :=
  let res := SA.atlas.transitions.psi I J h (SA.csZeroToZero s I J y)
  have hfoot : GA.Foot SA.atlas.transitions I J y.val.val res.val := ⟨h, y.property, rfl⟩
  have hle : SA.chartLevel I res.val ≤ s := by
    rw [← SA.agree.2.2 I J y.val.val res.val hfoot]
    exact y.val.property
  ⟨⟨res.val, hle⟩, res.property⟩

/-- Footprint system on `(X_I)_{≤ s}` obtained by restricting `SA.atlas.transitions`. -/
def closedStratumTransitions (s : S) : GA.Footprints (SA.closedStratumCharts s) where
  psi := SA.closedStratumPsi s
  cont I J h := by
    have hc : Continuous (fun y => SA.csFootToFoot s I J (SA.closedStratumPsi s I J h y)) :=
      (SA.atlas.transitions.cont I J h).comp (SA.continuous_csZeroToZero s I J)
    exact Continuous.subtype_mk (Continuous.subtype_mk (continuous_subtype_val.comp hc) _) _
  opn I J h := by
    intro U hU
    obtain ⟨V, hV, rfl⟩ := isOpen_induced_iff.1 hU
    obtain ⟨W, hW, rfl⟩ := isOpen_induced_iff.1 hV
    have hO : IsOpen (SA.atlas.transitions.psi I J h ''
        {y' : ↥(GA.extraZero SA.atlas.charts I J) | y'.val ∈ W}) :=
      SA.atlas.transitions.opn I J h _ (hW.preimage continuous_subtype_val)
    have key : SA.closedStratumPsi s I J h '' (Subtype.val ⁻¹' (Subtype.val ⁻¹' W)) =
        SA.csFootToFoot s I J ⁻¹' (SA.atlas.transitions.psi I J h ''
          {y' : ↥(GA.extraZero SA.atlas.charts I J) | y'.val ∈ W}) := by
      ext x'
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact ⟨SA.csZeroToZero s I J y, hy, rfl⟩
      · rintro ⟨y', hy', hxy⟩
        have hfoot : GA.Foot SA.atlas.transitions I J y'.val (SA.csFootToFoot s I J x').val :=
          ⟨h, y'.property, congrArg Subtype.val hxy⟩
        have hle : SA.chartLevel J y'.val ≤ s := by
          rw [SA.agree.2.2 I J y'.val _ hfoot]
          exact x'.val.property
        exact ⟨⟨⟨y'.val, hle⟩, y'.property⟩, hy', SA.csFootToFoot_injective s I J hxy⟩
    rw [key]
    exact hO.preimage (SA.continuous_csFootToFoot s I J)
  surj I J h := by
    intro x'
    obtain ⟨y', hy'⟩ := SA.atlas.transitions.surj I J h (SA.csFootToFoot s I J x')
    have hfoot : GA.Foot SA.atlas.transitions I J y'.val (SA.csFootToFoot s I J x').val :=
      ⟨h, y'.property, congrArg Subtype.val hy'⟩
    have hle : SA.chartLevel J y'.val ≤ s := by
      rw [SA.agree.2.2 I J y'.val _ hfoot]
      exact x'.val.property
    exact ⟨⟨⟨y'.val, hle⟩, y'.property⟩, SA.csFootToFoot_injective s I J hy'⟩
  orbit I J h y z := by
    have horb := SA.atlas.transitions.orbit I J h (SA.csZeroToZero s I J y)
      (SA.csZeroToZero s I J z)
    constructor
    · intro heq
      obtain ⟨g, hg, hact⟩ := horb.mp (congrArg (SA.csFootToFoot s I J) heq)
      exact ⟨g, hg, Subtype.ext hact⟩
    · rintro ⟨g, hg, hact⟩
      exact SA.csFootToFoot_injective s I J (horb.mpr ⟨g, hg, congrArg Subtype.val hact⟩)
  equivariant I J h g y :=
    Subtype.ext (SA.atlas.transitions.equivariant I J h g (SA.csZeroToZero s I J y))

/-- Base homeomorphism `X_{≤ s} ≃ₜ (X_∅)_{≤ s}` obtained by restricting `SA.atlas.base`. -/
def closedStratumBase (s : S) :
    ↥(closedStratum SA.baseStrata s) ≃ₜ (SA.closedStratumCharts s).space ∅ where
  toFun x := ⟨SA.atlas.base x.val,
    show SA.chartLevel ∅ (SA.atlas.base x.val) ≤ s from (SA.agree.2.1 x.val).symm ▸ x.property⟩
  invFun y := ⟨SA.atlas.base.symm y.val,
    show SA.baseStrata.level (SA.atlas.base.symm y.val) ≤ s from
      (SA.agree.2.1 (SA.atlas.base.symm y.val)).symm ▸
        (SA.atlas.base.apply_symm_apply y.val).symm ▸ y.property⟩
  left_inv x := Subtype.ext (SA.atlas.base.symm_apply_apply x.val)
  right_inv y := Subtype.ext (SA.atlas.base.apply_symm_apply y.val)
  continuous_toFun :=
    (SA.atlas.base.continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun :=
    (SA.atlas.base.symm.continuous.comp continuous_subtype_val).subtype_mk _

/-- The `PreAtlas` on `X_{≤ s}` obtained by restricting `SA` to the closed stratum `≤ s`
(Def. 6.1.6, last paragraph). -/
def closedStratumPre (s : S) : GA.PreAtlas ↥(closedStratum SA.baseStrata s) SA.atlas.lab where
  charts := SA.closedStratumCharts s
  transitions := SA.closedStratumTransitions s
  base := SA.closedStratumBase s

/-- Chart level functions on the restricted closed stratum `(X_I)_{≤ s} → S_{≤ s}`. -/
def closedStratumChartLevel (s : S) (I : Finset ι) (y : (SA.closedStratumCharts s).space I) :
    {t : S // t ≤ s} :=
  ⟨SA.chartLevel I y.val, y.property⟩

instance closedStratum_compact (s : S) : CompactSpace ↥(closedStratum SA.baseStrata s) :=
  isCompact_iff_compactSpace.mp (isClosed_closedStratum SA.baseStrata s).isCompact

/-- **Definition 6.1.6 (last paragraph, closed-stratum restriction)**, statement to be proved:
restricting `SA` to `(X_{≤ s}, X_{< s}) → (S_{≤ s}, S_{< s})` yields a valid stratified implicit
atlas of dimension `σ.dim s` with boundary `X_{< s}` and orientation data twisted by `o_s^∨`. -/
def ClosedStratumRestrictionStatement (s : S) : Prop :=
  ∃ hvalid : (SA.closedStratumPre s).Valid (SA.baseStrata.dim s),
    let A' := GA.Atlas.ofPre (SA.closedStratumPre s) hvalid
    (∀ (I J : Finset ι) (_ : I ⊆ J) (y : A'.charts.space J) (x : A'.charts.space I),
      GA.Foot A'.transitions I J y x → x ∈ A'.charts.reg I →
      StratifiedLocalProjection (SA.baseStrata.restrictClosed s) A'
        (SA.closedStratumChartLevel s) I J y) ∧
    Nonempty (NormalOrientationCompatibility (SA.baseStrata.restrictClosed s) A'
      (SA.closedStratumChartLevel s) (SA.orientData.twistClosed s))

end StratifiedAtlas

end StratifiedAtlasSection

end ImplicitAtlas.Full.VA

end

import Mathlib
import ImplicitAtlas.Specs.Full.FA.FlowIndex

/-!
# Prop. 7.5.5 — boundary lifting for maps of semi-simplicial sets (Pardon, *The Implicit Atlas*, §7.5)

* `SemiMap T Z` is a map of semi-simplicial sets: the `SemiBase.Hom` of `FlowIndex.lean` with the
  dimension made explicit (the locked target uses `π.app n τ`).
* A `LiftBoundary π σ` carries **only the pure face data** of a lift of `σ : Z.cell n` along `π`
  (one element of `T.cell m` for each face `f : Δ^m → Δ^n` of the standard simplex, i.e. each
  order-preserving injection `Fin (m+1) → Fin (n+1)`), projecting to the faces of `σ` and compatible
  with iterated faces.  The comparison of the sheaf-theoretic data of (7.5.5–13) is left to the proof
  cards and is *not* built into the definition; the filling simplex is never an input.
* `boundaryLifting π` is the restricted lifting property of Prop. 7.5.5 with respect to
  `∂Δⁿ ↪ Δⁿ` for **all** `n ≥ 0` (zero-dimensional simplices included).
* Added below (all statements are `Prop`s with explicit hypotheses; proofs are left to proof cards):
  `SemiMap.id`/`SemiMap.comp` (mirroring `SemiBase.Hom.id`/`comp`), `boundaryLifting_id`,
  `boundaryLifting_comp`, the pullback square of Rem. 7.5.4 / (7.5.2) (`SemiBase.fiberProduct`,
  `boundaryLifting_pullback`), and the literal form (7.5.3) of Prop. 7.5.5 via `SemiBase.stdSimplex`
  / `SemiBase.stdBoundary` (`boundaryRLP`, `boundaryLifting_iff_RLP`).
-/

noncomputable section

namespace ImplicitAtlas.Full.FA

universe u v

variable {T : SemiBase.{u}} {Z : SemiBase.{v}}

universe w x

/-- A map of semi-simplicial sets (Prop. 7.5.5: `π : Z̃• → Z•`); `SemiBase.Hom` with the
dimension explicit. -/
structure SemiMap (T : SemiBase.{u}) (Z : SemiBase.{v}) : Type (max u v) where
  /-- the map on `n`-simplices -/
  app : ∀ (n : ℕ), T.cell n → Z.cell n
  /-- compatibility with faces -/
  comm : ∀ {n m : ℕ} (σ : T.cell m) (f : Fin (n + 1) → Fin (m + 1)) (hf : StrictMono f),
    app n (T.face σ f hf) = Z.face (app m σ) f hf

/-- Conversion from `SemiBase.Hom` (`FlowIndex.lean`). -/
def SemiMap.ofHom (φ : SemiBase.Hom T Z) : SemiMap T Z where
  app n := φ.app
  comm σ f hf := φ.comm σ f hf

/-- Conversion to `SemiBase.Hom` (`FlowIndex.lean`). -/
def SemiMap.toHom (π : SemiMap T Z) : SemiBase.Hom T Z where
  app := fun {n} => π.app n
  comm σ f hf := π.comm σ f hf

/-! ### Identity, composition, and the bridge to `SemiBase.Hom.id` / `SemiBase.Hom.comp` -/

/-- Two maps of semi-simplicial sets are equal iff they agree on all simplices. -/
@[ext] theorem SemiMap.ext {π χ : SemiMap T Z} (h : ∀ (n : ℕ) (τ : T.cell n), π.app n τ = χ.app n τ) :
    π = χ := by
  obtain ⟨a, ha⟩ := π
  obtain ⟨b, hb⟩ := χ
  have e : a = b := by
    funext n τ
    exact h n τ
  subst e
  rfl

/-- The identity map (the `SemiMap` counterpart of `SemiBase.Hom.id`). -/
def SemiMap.id (Z : SemiBase) : SemiMap Z Z where
  app _ τ := τ
  comm σ f hf := rfl

/-- Composition of maps (the `SemiMap` counterpart of `SemiBase.Hom.comp`): `χ ∘ π`. -/
def SemiMap.comp {W : SemiBase.{x}} (χ : SemiMap Z W) (π : SemiMap T Z) : SemiMap T W where
  app n τ := χ.app n (π.app n τ)
  comm := fun {n m : ℕ} (σ : T.cell m) (f : Fin (n + 1) → Fin (m + 1)) (hf : StrictMono f) => by
    show χ.app n (π.app n (T.face σ f hf)) = W.face (χ.app m (π.app m σ)) f hf
    rw [π.comm, χ.comm]

theorem SemiMap.id_app {n : ℕ} (τ : Z.cell n) : (SemiMap.id Z).app n τ = τ := rfl

theorem SemiMap.comp_app {W : SemiBase.{x}} {n : ℕ} (χ : SemiMap Z W) (π : SemiMap T Z)
    (τ : T.cell n) : (χ.comp π).app n τ = χ.app n (π.app n τ) := rfl

/-- `SemiMap.id` is the image of `SemiBase.Hom.id` under `SemiMap.ofHom`. -/
theorem SemiMap.ofHom_id : SemiMap.ofHom (SemiBase.Hom.id Z) = SemiMap.id Z := rfl

/-- `SemiMap.comp` is the image of `SemiBase.Hom.comp` under `SemiMap.ofHom`. -/
theorem SemiMap.ofHom_comp {Y : SemiBase.{w}} {W : SemiBase.{x}} (χ : SemiBase.Hom Z W)
    (φ : SemiBase.Hom Y Z) :
    SemiMap.ofHom (χ.comp φ) = (SemiMap.ofHom χ).comp (SemiMap.ofHom φ) := rfl

/-- Def. 7.5.5 / (7.5.5–13): the pure face data of a lift of `σ : Z.cell n` along `π`.  For each
face `f : Δ^m → Δ^n` of the standard simplex an element `part m h f hf : T.cell m`, projecting to
`Z.face σ f hf`, compatible with iterated faces. -/
structure LiftBoundary (π : SemiMap T Z) {n : ℕ} (σ : Z.cell n) : Type (max u v) where
  /-- for every face `f : Δ^m → Δ^n`, the lifted face in `T` -/
  part : ∀ (m : ℕ) (h : m + 1 ≤ n) (f : Fin (m + 1) → Fin (n + 1)), StrictMono f → T.cell m
  /-- the lifted faces project to the faces of `σ` -/
  part_app : ∀ (m : ℕ) (h : m + 1 ≤ n) (f : Fin (m + 1) → Fin (n + 1)) (hf : StrictMono f),
    π.app m (part m h f hf) = Z.face σ f hf
  /-- the lifted faces are compatible with iterated faces -/
  part_face : ∀ {m k : ℕ} (h : m + 1 ≤ n) (hk : k + 1 ≤ n) (hmk : m + 1 ≤ k)
      (f : Fin (k + 1) → Fin (n + 1)) (hf : StrictMono f) (g : Fin (m + 1) → Fin (k + 1))
      (hg : StrictMono g), T.face (part k hk f hf) g hg = part m h (f ∘ g) (hf.comp hg)

/-- Prop. 7.5.5: the restricted lifting property of `π : Z̃• → Z•` with respect to `∂Δⁿ ↪ Δⁿ` for
all `n ≥ 0`: every system of lifted faces of `σ` is realized by a simplex `τ` above `σ`. -/
def boundaryLifting (π : SemiMap T Z) : Prop :=
  ∀ (n : ℕ) (σ : Z.cell n) (b : LiftBoundary π σ),
    ∃ τ : T.cell n, π.app n τ = σ ∧ ∀ m h f hf, T.face τ f hf = b.part m h f hf

/-! ### Face restriction of boundary data -/

/-- Restriction of the lifted faces of `σ` along a face `f : Δ^k → Δ^n`. -/
def LiftBoundary.facePart (π : SemiMap T Z) {n : ℕ} (σ : Z.cell n) (b : LiftBoundary π σ)
    {k : ℕ} (h : k + 1 ≤ n) (f : Fin (k + 1) → Fin (n + 1)) (hf : StrictMono f) (m : ℕ)
    (h' : m + 1 ≤ k) (g : Fin (m + 1) → Fin (k + 1)) (hg : StrictMono g) : T.cell m :=
  b.part m (Nat.le_trans h' (Nat.le_of_succ_le h)) (f ∘ g) (hf.comp hg)

theorem LiftBoundary.facePart_app (π : SemiMap T Z) {n : ℕ} (σ : Z.cell n) (b : LiftBoundary π σ)
    {k : ℕ} (h : k + 1 ≤ n) (f : Fin (k + 1) → Fin (n + 1)) (hf : StrictMono f) (m : ℕ)
    (h' : m + 1 ≤ k) (g : Fin (m + 1) → Fin (k + 1)) (hg : StrictMono g) :
    π.app m (LiftBoundary.facePart π σ b h f hf m h' g hg) = Z.face (Z.face σ f hf) g hg := by
  unfold LiftBoundary.facePart
  exact (b.part_app m (Nat.le_trans h' (Nat.le_of_succ_le h)) (f ∘ g) (hf.comp hg)).trans
    (Z.face_comp σ f hf g hg).symm

theorem LiftBoundary.facePart_face (π : SemiMap T Z) {n : ℕ} (σ : Z.cell n) (b : LiftBoundary π σ)
    {k : ℕ} (h : k + 1 ≤ n) (f : Fin (k + 1) → Fin (n + 1)) (hf : StrictMono f) {m j : ℕ}
    (h' : m + 1 ≤ k) (hj : j + 1 ≤ k) (hmj : m + 1 ≤ j) (f' : Fin (j + 1) → Fin (k + 1))
    (hf' : StrictMono f') (g : Fin (m + 1) → Fin (j + 1)) (hg : StrictMono g) :
    T.face (LiftBoundary.facePart π σ b h f hf j hj f' hf') g hg =
      LiftBoundary.facePart π σ b h f hf m h' (f' ∘ g) (hf'.comp hg) := by
  unfold LiftBoundary.facePart
  exact b.part_face (Nat.le_trans (Nat.le_trans hmj (Nat.le_of_succ_le hj)) (Nat.le_of_succ_le h))
    (Nat.le_trans hj (Nat.le_of_succ_le h)) hmj (f ∘ f') (hf.comp hf') g hg

/-- Face restriction of boundary data: the lifted faces of the face `Z.face σ f hf`. -/
def LiftBoundary.face (π : SemiMap T Z) {n : ℕ} (σ : Z.cell n) (b : LiftBoundary π σ) {k : ℕ}
    (h : k + 1 ≤ n) (f : Fin (k + 1) → Fin (n + 1)) (hf : StrictMono f) :
    LiftBoundary π (Z.face σ f hf) where
  part := LiftBoundary.facePart π σ b h f hf
  part_app := LiftBoundary.facePart_app π σ b h f hf
  part_face := LiftBoundary.facePart_face π σ b h f hf

/-! ### Identity and composition preserve `boundaryLifting` (statements only) -/

/-- The identity map of a semi-simplicial set satisfies `boundaryLifting`.  (Statement only.) -/
def boundaryLifting_id : Prop := boundaryLifting (SemiMap.id T)

/-- `boundaryLifting` is stable under composition: if `π` and `χ` satisfy `boundaryLifting`, so does
`χ ∘ π`.  (Statement only.) -/
def boundaryLifting_comp {W : SemiBase.{x}} (π : SemiMap T Z) (χ : SemiMap Z W) : Prop :=
  boundaryLifting π → boundaryLifting χ → boundaryLifting (χ.comp π)

/-! ### Rem. 7.5.4 / (7.5.2): the pullback (fiber product) square -/

/-- Rem. 7.5.4 / (7.5.2): the fiber product `Y• ×_{Z•} T•` of semi-simplicial sets over `Z•`.  An
`n`-simplex is a pair `p = (τ, y)` of simplices `τ : T.cell n`, `y : Y.cell n` with
`f.app n y = π.app n τ`; faces are componentwise. -/
def SemiBase.fiberProduct {Y : SemiBase.{w}} (f : SemiMap Y Z) (π : SemiMap T Z) : SemiBase where
  cell n := { p : T.cell n × Y.cell n // f.app n p.2 = π.app n p.1 }
  face p g hg :=
    ⟨(T.face p.1.1 g hg, Y.face p.1.2 g hg), (f.comm p.1.2 g hg).trans
      ((congrArg (fun y => Z.face y g hg) p.2).trans (π.comm p.1.1 g hg).symm)⟩
  face_id p := by
    apply Subtype.ext
    show (T.face p.1.1 id strictMono_id, Y.face p.1.2 id strictMono_id) = p.1
    rw [T.face_id, Y.face_id]
  face_comp p g hg k hk := by
    apply Subtype.ext
    show (T.face (T.face p.1.1 g hg) k hk, Y.face (Y.face p.1.2 g hg) k hk) =
      (T.face p.1.1 (g ∘ k) (hg.comp hk), Y.face p.1.2 (g ∘ k) (hg.comp hk))
    rw [T.face_comp, Y.face_comp]

/-- Projection of the fiber product onto `T•` (the top map `Ỹ• → Z̃•` of (7.5.2)). -/
def SemiMap.fiberFst {Y : SemiBase.{w}} (f : SemiMap Y Z) (π : SemiMap T Z) :
    SemiMap (SemiBase.fiberProduct f π) T where
  app _ p := p.1.1
  comm _p _g _hg := rfl

/-- Projection of the fiber product onto `Y•` (the left map `Ỹ• → Y•` of (7.5.2)). -/
def SemiMap.fiberSnd {Y : SemiBase.{w}} (f : SemiMap Y Z) (π : SemiMap T Z) :
    SemiMap (SemiBase.fiberProduct f π) Y where
  app _ p := p.1.2
  comm _p _g _hg := rfl

/-- The fiber square (7.5.2) commutes: `f ∘ pr_Y = π ∘ pr_T` as maps `Y• ×_{Z•} T• → Z•`, i.e. the
composite of the pullback to `Z•` agrees with `π` (resp. `f`). -/
theorem SemiMap.fiberSquare {Y : SemiBase.{w}} (f : SemiMap Y Z) (π : SemiMap T Z) :
    f.comp (SemiMap.fiberSnd f π) = π.comp (SemiMap.fiberFst f π) :=
  SemiMap.ext fun _ p => p.2

/-- Rem. 7.5.4 / (7.5.2) + Prop. 7.5.5: `boundaryLifting` is stable under pullback.  If
`π : T• → Z•` satisfies `boundaryLifting`, then so does the projection
`Y• ×_{Z•} T• → Y•` for every `f : Y• → Z•` (the resolution commutes with pullback, so the pullback
resolution is again a resolution).  (Statement only.) -/
def boundaryLifting_pullback {Y : SemiBase.{w}} (f : SemiMap Y Z) (π : SemiMap T Z) : Prop :=
  boundaryLifting π → boundaryLifting (SemiMap.fiberSnd f π)

/-! ### The literal form (7.5.3) of Prop. 7.5.5: `∂Δⁿ ↪ Δⁿ` -/

/-- A strictly monotone map `Fin (k+1) → Fin (m+1)` forces `k ≤ m`. -/
lemma strictMono_fin_le {k m : ℕ} {g : Fin (k + 1) → Fin (m + 1)} (hg : StrictMono g) : k ≤ m :=
  Nat.le_of_succ_le_succ (by simpa using Fintype.card_le_of_embedding ⟨g, StrictMono.injective hg⟩)

/-- The semisimplicial `n`-simplex `Δⁿ` (Prop. 7.5.5): its `m`-simplices are the order-preserving
injections `Fin (m+1) → Fin (n+1)`, and faces are given by precomposition. -/
def SemiBase.stdSimplex (n : ℕ) : SemiBase where
  cell m := { f : Fin (m + 1) → Fin (n + 1) // StrictMono f }
  face σ g hg := ⟨σ.1 ∘ g, σ.2.comp hg⟩
  face_id σ := Subtype.ext (Function.comp_id σ.1)
  face_comp σ g _hg k _hk := Subtype.ext (Function.comp_assoc σ.1 g k)

/-- The boundary `∂Δⁿ` of the semisimplicial `n`-simplex: the simplices of `Δⁿ` of dimension `< n`. -/
def SemiBase.stdBoundary (n : ℕ) : SemiBase where
  cell m := { f : Fin (m + 1) → Fin (n + 1) // StrictMono f ∧ m + 1 ≤ n }
  face σ g hg :=
    ⟨σ.1 ∘ g, σ.2.1.comp hg, Nat.le_trans (Nat.succ_le_succ (strictMono_fin_le hg)) σ.2.2⟩
  face_id σ := Subtype.ext (Function.comp_id σ.1)
  face_comp σ g _hg k _hk := Subtype.ext (Function.comp_assoc σ.1 g k)

/-- The boundary inclusion `∂Δⁿ ↪ Δⁿ`. -/
def SemiMap.boundaryIncl (n : ℕ) : SemiMap (SemiBase.stdBoundary n) (SemiBase.stdSimplex n) where
  app _ σ := ⟨σ.1, σ.2.1⟩
  comm _σ _g _hg := rfl

/-- The map `Δⁿ → Z•` determined by an `n`-simplex `σ : Z.cell n` (the bottom map of (7.5.3)). -/
def SemiMap.fromCell {n : ℕ} (σ : Z.cell n) : SemiMap (SemiBase.stdSimplex n) Z where
  app _ f := Z.face σ f.1 f.2
  comm f g hg := (Z.face_comp σ f.1 f.2 g hg).symm

/-- Prop. 7.5.5 as literally stated ((7.5.3)): `π` has the right lifting property with respect to the
boundary inclusions `∂Δⁿ ↪ Δⁿ` for all `n ≥ 0`: every commuting square of solid arrows
`∂Δⁿ --h--> T•`, `Δⁿ --σ̃--> Z•` with `π ∘ h = σ̃ ∘ (∂Δⁿ ↪ Δⁿ)` admits a filler `H : Δⁿ → T•`. -/
def boundaryRLP (π : SemiMap T Z) : Prop :=
  ∀ (n : ℕ) (σ : Z.cell n) (h : SemiMap (SemiBase.stdBoundary n) T),
    π.comp h = (SemiMap.fromCell σ).comp (SemiMap.boundaryIncl n) →
    ∃ H : SemiMap (SemiBase.stdSimplex n) T,
      π.comp H = SemiMap.fromCell σ ∧ H.comp (SemiMap.boundaryIncl n) = h

/-- Prop. 7.5.5: the literal right lifting property (7.5.3) with respect to `∂Δⁿ ↪ Δⁿ` is equivalent
to the face-data formulation `boundaryLifting π` (a `SemiMap ∂Δⁿ → T•` over `σ` is exactly a
`LiftBoundary π σ`, and a filler `Δⁿ → T•` is exactly a simplex `τ` with the prescribed faces).
(Statement only.) -/
def boundaryLifting_iff_RLP (π : SemiMap T Z) : Prop := boundaryLifting π ↔ boundaryRLP π

end ImplicitAtlas.Full.FA

end

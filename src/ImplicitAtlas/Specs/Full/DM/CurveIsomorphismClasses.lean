import Mathlib
import ImplicitAtlas.Specs.Full.GW.TameGeometry
import ImplicitAtlas.Specs.Full.GW.MarkedNodes

/-!
# Stable curves: isomorphism classes and automorphism groups (DM01)

Pardon, arXiv:1309.2370v6, Definition 9.1.1 (p. 95) and §9.2, footnotes 31–32 (p. 96).

* **Definition 9.1.1.** A nodal curve of type `(g, n)` is a compact nodal Riemann surface `C` of
  arithmetic genus `g` with an injective `l : {1, …, n} → C` whose image avoids the nodes; an
  isomorphism `(C, l) → (C', l')` of curves of type `(g, n)` is an isomorphism of Riemann surfaces
  `ι : C → C'` with `l' = ι ∘ l`; the curve is *stable* iff its automorphism group is finite.  The
  curves are GW02's `MarkedCurve g n`, their isomorphisms GW02's `MarkedCurve.Iso`.
* "`M̄_{g,n}`, the Deligne–Mumford moduli space of stable nodal curves of type `(g, n)` … is a
  compact complex analytic orbifold" (p. 95).  Below `M̄_{g,n}` is first the **set** of isomorphism
  classes of stable curves (`DMcoarseSpace`); the compact Hausdorff topology and the complex-analytic
  orbifold atlas are *statements to be proved* (`DMCoarseSpaceStatement`), never assumptions.
* **§9.2, Def. 9.2.1 (iv), footnotes 31–32.** Locally `M̄` is `M_α/Γ_α` for a complex manifold
  `M_α` and a finite group `Γ_α` acting **possibly ineffectively** (fn. 31: `M̄_{1,1}` and `M̄_{2,0}`
  are ineffective orbifolds); the fibres of `C_α → M_α` are nodal curves, *not* quotiented by their
  automorphism groups (fn. 32).  This is `OrbifoldChart`.

## How the objects are presented

A **marked relation** `R : MarkedRelation A n` abstracts a collection `A` of marked Riemann
surfaces: `R.curve a` is the underlying point set of the surface `C`, `R.mark a : Fin n → C` the
marks `l`, and `R.iso a b` the set of bijections `ι : C → C'` which are isomorphisms of Riemann
surfaces.  For `A = MarkedCurve g n` (GW02) the set `(markedRelation g n).iso Γ Γ'` is the range of
`MarkedCurve.Iso.hom`: exactly the descents `ι` of GW02's isomorphisms (a biholomorphism `lift` of
the normalizations descending to `ι`).  *Every* analytic isomorphism is retained and none is
discarded at this stage; `IsoLiftUniqueStatement` (GW02) says `ι` determines the lift.  One then
keeps the isomorphisms preserving the marks (`MarkedIso`, Def. 9.1.1 `l' = ι ∘ l`), proves that this
is an equivalence relation, and only afterwards takes isomorphism classes (`coarsePoint`,
`DMcoarseSpace`).  The automorphism group `Aut(C, l)` is kept as a group acting on the curve, not
collapsed into the coarse point.
-/

open scoped Manifold ContDiff

open ImplicitAtlas.Full.GW

universe u

noncomputable section
namespace ImplicitAtlas.Full.DM

variable {A : Type u} {n : ℕ}

/-! ### Marked relations and the relation of being isomorphic -/

/-- A **marked relation** on `A`: a marked Riemann surface `C_a` for each `a : A`, with
`curve a = C_a` the underlying point set, `mark a i = l_i ∈ C_a` the marks and `iso a b` the set of
bijections `ι : C_a → C_b` which are isomorphisms of Riemann surfaces.  The fields `iso_id`,
`iso_symm`, `iso_trans` record that the isomorphisms contain the identity and are closed under
inverse and composition.  No analytic structure is placed on `curve a` itself: the analytic content
of an isomorphism is retained in *which* bijections belong to `iso a b` (see `markedRelation`). -/
structure MarkedRelation (A : Type u) (n : ℕ) where
  /-- The underlying point set `C` of the marked curve. -/
  curve : A → Type
  /-- The marks `l : {1, …, n} → C`. -/
  mark : ∀ a, Fin n → curve a
  /-- The isomorphisms of Riemann surfaces `ι : C_a → C_b`, as bijections of the point sets. -/
  iso : ∀ a b, Set (curve a ≃ curve b)
  iso_id : ∀ a, (Equiv.refl (curve a)) ∈ iso a a
  iso_symm : ∀ (a b : A) (f : curve a ≃ curve b), f ∈ iso a b → f.symm ∈ iso b a
  iso_trans : ∀ (a b c : A) (f : curve a ≃ curve b) (g : curve b ≃ curve c),
    f ∈ iso a b → g ∈ iso b c → f.trans g ∈ iso a c

/-- An isomorphism `(C, l) → (C', l')` of curves of type `(g, n)` (Def. 9.1.1): an isomorphism of
Riemann surfaces `ι : C → C'` with `l' = ι ∘ l`.  First the isomorphism of surfaces, then the
compatibility with the marks. -/
def MarkedIso (R : MarkedRelation A n) (a b : A) : Prop :=
  ∃ f : R.curve a ≃ R.curve b, f ∈ R.iso a b ∧ ∀ i, f (R.mark a i) = R.mark b i

theorem markedIso_refl (R : MarkedRelation A n) (a : A) : MarkedIso R a a :=
  ⟨Equiv.refl _, R.iso_id a, fun _ => rfl⟩

theorem markedIso_symm {R : MarkedRelation A n} {a b : A} (h : MarkedIso R a b) : MarkedIso R b a := by
  obtain ⟨f, hf, hm⟩ := h
  refine ⟨f.symm, R.iso_symm _ _ _ hf, fun i => ?_⟩
  exact (Equiv.symm_apply_eq _).2 (hm i).symm

theorem markedIso_trans {R : MarkedRelation A n} {a b c : A} (h : MarkedIso R a b)
    (h' : MarkedIso R b c) : MarkedIso R a c := by
  obtain ⟨f, hf, hm⟩ := h
  obtain ⟨g, hg, hm'⟩ := h'
  refine ⟨f.trans g, R.iso_trans _ _ _ _ _ hf hg, fun i => ?_⟩
  show g (f (R.mark a i)) = R.mark c i
  rw [hm, hm']

/-- Being isomorphic is an equivalence relation (Def. 9.1.1). -/
instance markedSetoid (R : MarkedRelation A n) : Setoid A where
  r := MarkedIso R
  iseqv := ⟨fun a => markedIso_refl R a, fun h => markedIso_symm h, fun h h' => markedIso_trans h h'⟩

/-- The coarse point `[a]`: the isomorphism class of the marked curve `a`. -/
def coarsePoint (R : MarkedRelation A n) (a : A) : Quotient (markedSetoid R) := Quotient.mk _ a

/-- Two marked curves have the same coarse point iff they are isomorphic (Def. 9.1.1). -/
theorem coarsePoint_eq (R : MarkedRelation A n) (a b : A) :
    coarsePoint R a = coarsePoint R b ↔
      ∃ f : R.curve a ≃ R.curve b, f ∈ R.iso a b ∧ ∀ i, f (R.mark a i) = R.mark b i :=
  @Quotient.eq A (markedSetoid R) a b

/-! ### Automorphism groups and stability -/

/-- The group of **self-isomorphisms of the marked curve `a`**: the bijections `ι : C_a → C_a` which
are isomorphisms of Riemann surfaces and preserve the marks. -/
def markedAutomorphismSubgroup (R : MarkedRelation A n) (a : A) : Subgroup (Equiv.Perm (R.curve a)) where
  carrier := {f | f ∈ R.iso a a ∧ ∀ i, f (R.mark a i) = R.mark a i}
  one_mem' := by
    refine ⟨?_, fun _ => rfl⟩
    show Equiv.refl _ ∈ R.iso a a
    exact R.iso_id a
  mul_mem' := by
    intro f g hf hg
    obtain ⟨hf, hfm⟩ := hf
    obtain ⟨hg, hgm⟩ := hg
    refine ⟨?_, fun i => ?_⟩
    · have h : f * g = Equiv.trans g f := Equiv.ext fun x => rfl
      rw [h]
      exact R.iso_trans _ _ _ _ _ hg hf
    · show f (g (R.mark a i)) = R.mark a i
      rw [hgm, hfm]
  inv_mem' := by
    intro f hf
    obtain ⟨hf, hfm⟩ := hf
    refine ⟨R.iso_symm _ _ _ hf, fun i => ?_⟩
    show f⁻¹ (R.mark a i) = R.mark a i
    exact (Equiv.symm_apply_eq _).2 (hfm i).symm

/-- The **automorphism group** `Aut(C, l)` of the marked curve `a` (Def. 9.1.1): the group of
self-isomorphisms of the curve of type `(g, n)`. -/
abbrev automorphismGroup (R : MarkedRelation A n) (a : A) : Type := ↥(markedAutomorphismSubgroup R a)

/-- Marked self-isomorphisms of `a` are exactly its automorphisms. -/
theorem markedIso_self_iff (R : MarkedRelation A n) (a : A) :
    MarkedIso R a a ↔ Nonempty (automorphismGroup R a) := by
  constructor
  · intro h
    obtain ⟨f, hf, hm⟩ := h
    exact ⟨⟨f, hf, hm⟩⟩
  · intro h
    obtain ⟨⟨f, hf, hm⟩⟩ := h
    exact ⟨f, hf, hm⟩

/-- A curve is **stable** iff its automorphism group is finite (Def. 9.1.1). -/
def IsStable (R : MarkedRelation A n) (a : A) : Prop := Finite (automorphismGroup R a)

/-- The stable locus. -/
def stableSet (R : MarkedRelation A n) : Set A := {a | IsStable R a}

/-- The stable curves. -/
abbrev stableCurves (R : MarkedRelation A n) := ↥(stableSet R)

/-- Conjugation by `f : C_a ≃ C_b`: `σ ↦ f ∘ σ ∘ f⁻¹`. -/
def conjugateEquiv (R : MarkedRelation A n) {a b : A} (f : R.curve a ≃ R.curve b)
    (σ : Equiv.Perm (R.curve a)) : Equiv.Perm (R.curve b) :=
  f.symm.trans (σ.trans f)

theorem conjugateEquiv_mem (R : MarkedRelation A n) {a b : A} {f : R.curve a ≃ R.curve b}
    (hf : f ∈ R.iso a b) (hfm : ∀ i, f (R.mark a i) = R.mark b i)
    {σ : Equiv.Perm (R.curve a)} (hσ : σ ∈ R.iso a a) (hσm : ∀ i, σ (R.mark a i) = R.mark a i) :
    conjugateEquiv R f σ ∈ markedAutomorphismSubgroup R b := by
  refine ⟨R.iso_trans _ _ _ _ _ (R.iso_symm _ _ _ hf) (R.iso_trans _ _ _ _ _ hσ hf), fun i => ?_⟩
  show f (σ (f.symm (R.mark b i))) = R.mark b i
  rw [show f.symm (R.mark b i) = R.mark a i from (Equiv.symm_apply_eq _).2 (hfm i).symm, hσm, hfm]

/-- Conjugation by a marked isomorphism given as data `f : (C_a, l) ≅ (C_b, l')`: a map
`Aut(C_a) → Aut(C_b)`. -/
def conjugateWith (R : MarkedRelation A n) {a b : A} (f : R.curve a ≃ R.curve b)
    (hf : f ∈ R.iso a b) (hfm : ∀ i, f (R.mark a i) = R.mark b i)
    (σ : automorphismGroup R a) : automorphismGroup R b :=
  ⟨conjugateEquiv R f σ.1, conjugateEquiv_mem R hf hfm σ.2.1 σ.2.2⟩

theorem conjugateWith_injective (R : MarkedRelation A n) {a b : A} (f : R.curve a ≃ R.curve b)
    (hf : f ∈ R.iso a b) (hfm : ∀ i, f (R.mark a i) = R.mark b i) :
    Function.Injective (conjugateWith R f hf hfm) := by
  intro σ τ hστ
  apply Subtype.ext
  refine Equiv.ext fun x => ?_
  have hx : x = f.symm (f x) := (Equiv.symm_apply_apply f x).symm
  rw [hx]
  refine f.injective ?_
  have he := congrArg (fun e : automorphismGroup R b => (e : Equiv.Perm (R.curve b)) (f x)) hστ
  exact he

/-- Conjugation by `f` is surjective: it is inverted by conjugation by `f⁻¹`. -/
theorem conjugateWith_surjective (R : MarkedRelation A n) {a b : A} (f : R.curve a ≃ R.curve b)
    (hf : f ∈ R.iso a b) (hfm : ∀ i, f (R.mark a i) = R.mark b i) :
    Function.Surjective (conjugateWith R f hf hfm) := by
  have hfs : f.symm ∈ R.iso b a := R.iso_symm _ _ _ hf
  have hfsm : ∀ i, f.symm (R.mark b i) = R.mark a i := fun i => by
    rw [← hfm i, Equiv.symm_apply_apply]
  rintro ⟨τ, hτ, hτm⟩
  exact ⟨conjugateWith R f.symm hfs hfsm ⟨τ, hτ, hτm⟩,
    Subtype.ext (Equiv.ext fun x => by
      show f (f.symm (τ (f.symm.symm (f.symm x)))) = τ x
      simp only [Equiv.symm_symm, Equiv.apply_symm_apply, Equiv.symm_apply_apply])⟩

/-- Conjugation by a marked isomorphism `(C_a, l) ≅ (C_b, l')`: a map `Aut(C_a) → Aut(C_b)`
(the representing isomorphism is chosen classically; the map is independent of the choice). -/
def conjugate (R : MarkedRelation A n) {a b : A} (h : MarkedIso R a b) :
    automorphismGroup R a → automorphismGroup R b := fun σ =>
  conjugateWith R (Exists.choose h) (Exists.choose_spec h).1 (Exists.choose_spec h).2 σ

theorem conjugate_injective (R : MarkedRelation A n) {a b : A} (h : MarkedIso R a b) :
    Function.Injective (conjugate R h) :=
  conjugateWith_injective R (Exists.choose h) (Exists.choose_spec h).1 (Exists.choose_spec h).2

theorem conjugate_surjective (R : MarkedRelation A n) {a b : A} (h : MarkedIso R a b) :
    Function.Surjective (conjugate R h) :=
  conjugateWith_surjective R (Exists.choose h) (Exists.choose_spec h).1 (Exists.choose_spec h).2

/-- Stability is invariant under isomorphism (Def. 9.1.1). -/
theorem IsStable.congr (R : MarkedRelation A n) {a b : A} (h : MarkedIso R a b) (hs : IsStable R a) :
    IsStable R b := by
  haveI : Finite (automorphismGroup R a) := hs
  exact Finite.of_surjective (conjugate R h) (conjugate_surjective R h)

theorem IsStable.congr_iff (R : MarkedRelation A n) {a b : A} (h : MarkedIso R a b) :
    IsStable R a ↔ IsStable R b :=
  ⟨fun hs => IsStable.congr R h hs, fun hs => IsStable.congr R (markedIso_symm h) hs⟩

/-- Stability is a property of the isomorphism class. -/
theorem mem_stableSet_congr {R : MarkedRelation A n} {a b : A} (h : MarkedIso R a b) :
    a ∈ stableSet R ↔ b ∈ stableSet R := IsStable.congr_iff R h

/-! ### The marked relation of nodal curves of type `(g, n)` -/

/-- The marked relation of **curves of type `(g, n)`** (Def. 9.1.1) on GW02's `MarkedCurve g n`: the
underlying point set `Γ.curve.C` of the compact nodal Riemann surface, the marks `Γ.mark`, and as
isomorphisms of Riemann surfaces the descents `Iso.hom` of GW02's isomorphisms `MarkedCurve.Iso`
(a biholomorphism `lift` of the normalizations descending to `hom`).  Every analytic isomorphism is
retained: `f ∈ iso Γ Γ'` iff `f` is the descent of some `e : Iso Γ Γ'`. -/
def markedRelation (g n : ℕ) : MarkedRelation (MarkedCurve g n) n where
  curve Γ := Γ.curve.C
  mark Γ := Γ.mark
  iso Γ Γ' := Set.range (fun e : MarkedCurve.Iso Γ Γ' => e.hom)
  iso_id Γ := Set.mem_range.2 ⟨MarkedCurve.Iso.refl Γ, rfl⟩
  iso_symm Γ Γ' f hf := by
    obtain ⟨e, he⟩ := Set.mem_range.1 hf
    exact Set.mem_range.2 ⟨e.symm, by subst he; rfl⟩
  iso_trans Γ Γ' Γ'' f g hf hg := by
    obtain ⟨e, he⟩ := Set.mem_range.1 hf
    obtain ⟨e', he'⟩ := Set.mem_range.1 hg
    exact Set.mem_range.2 ⟨e.trans e', by subst he; subst he'; rfl⟩

/-- The isomorphisms of the relation of type `(g, n)` are exactly the descents of GW02's isomorphisms. -/
theorem iso_mem_iff {g n : ℕ} {Γ Γ' : MarkedCurve g n} {f : Γ.curve.C ≃ Γ'.curve.C} :
    f ∈ (markedRelation g n).iso Γ Γ' ↔ ∃ e : MarkedCurve.Iso Γ Γ', e.hom = f :=
  Iff.rfl

/-- Two curves of type `(g, n)` are isomorphic in the sense of Def. 9.1.1 iff GW02's `Iso` is
nonempty (GW02's `Iso` already contains `hom_mark : l' = ι ∘ l`). -/
theorem markedIso_iff_nonemptyIso {g n : ℕ} {Γ Γ' : MarkedCurve g n} :
    MarkedIso (markedRelation g n) Γ Γ' ↔ Nonempty (MarkedCurve.Iso Γ Γ') := by
  constructor
  · intro h
    obtain ⟨f, hf, hm⟩ := h
    obtain ⟨e, he⟩ := Set.mem_range.1 hf
    exact ⟨e⟩
  · rintro ⟨e⟩
    exact ⟨e.hom, Set.mem_range.2 ⟨e, rfl⟩, e.hom_mark⟩

/-- The map from GW02's `Aut Γ = Iso Γ Γ` to the automorphism group of the relation of type `(g, n)`:
`σ ↦ σ.hom`. -/
def autToMarkedAut (g n : ℕ) (Γ : MarkedCurve g n) (σ : MarkedCurve.Aut Γ) :
    automorphismGroup (markedRelation g n) Γ :=
  ⟨σ.hom, Set.mem_range.2 ⟨σ, rfl⟩, σ.hom_mark⟩

/-! ### The Deligne–Mumford coarse space -/

/-- Restriction of a marked relation to a subset of its curves (used for the stable locus). -/
def MarkedRelation.restrict (R : MarkedRelation A n) (S : Set A) : MarkedRelation S n where
  curve a := R.curve a.1
  mark a := R.mark a.1
  iso a b := R.iso a.1 b.1
  iso_id a := R.iso_id a.1
  iso_symm a b f hf := R.iso_symm _ _ _ hf
  iso_trans a b c f g hf hg := R.iso_trans _ _ _ _ _ hf hg

/-- The **Deligne–Mumford coarse space** `M̄_{g,n}` (Def. 9.1.1): the set of isomorphism classes of
stable curves of type `(g, n)`.  The topology and the orbifold structure are *not* part of the
definition; see `DMCoarseSpaceStatement`. -/
def DMcoarseSpace (R : MarkedRelation A n) : Type u :=
  Quotient (markedSetoid (R.restrict (stableSet R)))

/-- The coarse point of a stable curve. -/
def DMcoarsePoint (R : MarkedRelation A n) (a : stableCurves R) : DMcoarseSpace R :=
  Quotient.mk _ a

/-- Two stable curves have the same coarse point iff they are isomorphic (Def. 9.1.1). -/
theorem DMcoarsePoint_eq (R : MarkedRelation A n) (a b : stableCurves R) :
    DMcoarsePoint R a = DMcoarsePoint R b ↔
      ∃ f : R.curve a ≃ R.curve b, f ∈ R.iso a b ∧ ∀ i, f (R.mark a i) = R.mark b i :=
  @Quotient.eq _ (markedSetoid (R.restrict (stableSet R))) a b

/-! ### The moduli problem at the set level -/

/-- A **family of stable curves over a base `S`**: to each `s` the actual stable curve `f s`, not its
isomorphism class (§9.2 footnote 32). -/
abbrev Family (R : MarkedRelation A n) (S : Type) := S → stableCurves R

/-- Two families are isomorphic iff they are fibrewise isomorphic (Def. 9.1.1). -/
def FamilyIso (R : MarkedRelation A n) (S : Type) (f g : Family R S) : Prop :=
  ∀ s, MarkedIso R (f s) (g s)

/-- The coarse map of a family: `s ↦ [f s]`. -/
def Family.coarse (R : MarkedRelation A n) {S : Type} (f : Family R S) : S → DMcoarseSpace R :=
  fun s => DMcoarsePoint R (f s)

/-- Pullback of a family along a map of bases. -/
def Family.pullback (R : MarkedRelation A n) {S S' : Type} (φ : S' → S) (f : Family R S) :
    Family R S' := f ∘ φ

/-! ### Interface for §9.1.2: stable maps -/

/-- The automorphism group of a **map** `u : C → X` from a marked curve (Def. 9.1.2): the
self-isomorphisms `ι` of the curve of type `(g, n)` with `u = u ∘ ι`. -/
def mapAutomorphismSubgroup (R : MarkedRelation A n) (a : A) {X : Type} (u : R.curve a → X) :
    Subgroup (automorphismGroup R a) where
  carrier := {f | ∀ x, u ((f : Equiv.Perm (R.curve a)) x) = u x}
  one_mem' x := by
    rw [Subgroup.coe_one, Equiv.Perm.one_apply]
  mul_mem' := by
    intro f g hf hg x
    calc u (((f * g : automorphismGroup R a) : Equiv.Perm (R.curve a)) x)
        = u ((f : Equiv.Perm (R.curve a)) ((g : Equiv.Perm (R.curve a)) x)) := rfl
      _ = u ((g : Equiv.Perm (R.curve a)) x) := hf _
      _ = u x := hg x
  inv_mem' := by
    intro f hf x
    calc u (((f⁻¹ : automorphismGroup R a) : Equiv.Perm (R.curve a)) x)
        = u ((f : Equiv.Perm (R.curve a)) (((f⁻¹ : automorphismGroup R a) : Equiv.Perm (R.curve a)) x)) :=
          (hf _).symm
      _ = u x := congrArg u (Equiv.apply_symm_apply (f : Equiv.Perm (R.curve a)) x)

/-- A map `u : C → X` from a marked curve is **stable** iff its automorphism group is finite
(Def. 9.1.2).  This is a condition on the pair `(C, u)`: Def. 9.1.2 imposes **no** stability
condition on the marked curve `C` itself. -/
def IsStableMap (R : MarkedRelation A n) (a : A) {X : Type} (u : R.curve a → X) : Prop :=
  Finite ↥(mapAutomorphismSubgroup R a u)

/-! ### Orbifold local presentations (§9.2, Def. 9.2.1 (iv), footnotes 31–32) -/

/-- A **local orbifold presentation** of the coarse space (Def. 9.2.1 (iv)): a complex manifold `M`
(a "smooth `Γ`-manifold") with an action of a finite group `Γ` — **not assumed effective**
(footnote 31: `M̄_{1,1}` and `M̄_{2,0}` are ineffective orbifolds) — such that the orbit quotient
`M ⧸ Γ = Quotient (MulAction.orbitRel Γ M)` maps injectively (`classOf`) to the coarse space, via the
family `C_α → M_α` whose fibre `fibre m` over `m` is the stable curve it represents: an *actual
curve*, not quotiented by its automorphism group (footnote 32).  The action of `Γ` on `M` lifts to
the family: `γ` carries the fibre over `m` onto the fibre over `γ • m` (`lift`).  The nodal-curve-family
structure and the equivariant pullback are the subject of DM02; the topological statements
(continuity, openness, covering) belong to `DMCoarseSpaceStatement`. -/
structure OrbifoldChart (R : MarkedRelation A n) where
  /-- The local manifold `M_α`. -/
  M : Type
  [instTopM : TopologicalSpace M]
  [instChartedM : ChartedSpace ℂ M]
  [instManifoldM : IsManifold 𝓘(ℂ, ℂ) ω M]
  /-- The finite group `Γ_α` (Def. 9.2.1 (iii)). -/
  Γ : Type
  [instGroupΓ : Group Γ]
  [instFiniteΓ : Finite Γ]
  /-- The action of `Γ_α` on `M_α`; no effectivity is assumed (footnote 31). -/
  [instMulActionM : MulAction Γ M]
  /-- The family `C_α → M_α`: the stable curve `fibre m` over `m ∈ M_α`, an actual curve (fn. 32). -/
  fibre : M → stableCurves R
  /-- The lift of the action to the family: `γ` induces a marked isomorphism `fibre m ≅ fibre (γ • m)`. -/
  lift : ∀ (m : M) (γ : Γ), MarkedIso R (fibre m) (fibre (γ • m))
  /-- The isomorphism of orbifolds `M_α/Γ_α ≅` (an open subset of) the coarse space. -/
  classOf : Quotient (MulAction.orbitRel Γ M) → DMcoarseSpace R
  classOf_eq : ∀ m : M, classOf (Quotient.mk _ m) = DMcoarsePoint R (fibre m)
  /-- Injectivity of the orbifold isomorphism onto its image: two points of `M_α` represent isomorphic
  curves iff they lie in the same `Γ_α`-orbit. -/
  classOf_injective : Function.Injective classOf

attribute [instance] OrbifoldChart.instTopM OrbifoldChart.instChartedM OrbifoldChart.instManifoldM
  OrbifoldChart.instGroupΓ OrbifoldChart.instFiniteΓ OrbifoldChart.instMulActionM

/-- **To be proved** (Pardon p. 95: "`M̄_{g,n}` … is a compact complex analytic orbifold"; §9.2
Def. 9.2.1 (iv), footnotes 31–32): the coarse space `M̄_{g,n}` of curves of type `(g, n)` carries a
compact Hausdorff topology in which it is covered by complex-analytic orbifold charts `M_α/Γ_α`
(`Γ_α` finite, possibly acting ineffectively): every point is in the image of the class map of a
chart, which is continuous and open onto its (open) range.  Nothing in the definitions above assumes
any of this. -/
def DMCoarseSpaceStatement (g n : ℕ) : Prop :=
  ∃ inst : TopologicalSpace (DMcoarseSpace (markedRelation g n)),
    @CompactSpace (DMcoarseSpace (markedRelation g n)) inst ∧
    @T2Space (DMcoarseSpace (markedRelation g n)) inst ∧
      ∀ x : DMcoarseSpace (markedRelation g n),
        ∃ (P : OrbifoldChart (markedRelation g n)) (m : P.M),
          P.classOf (Quotient.mk _ m) = x ∧
          @IsOpen (DMcoarseSpace (markedRelation g n)) inst (Set.range P.classOf) ∧
          @Continuous (Quotient (MulAction.orbitRel P.Γ P.M)) (DMcoarseSpace (markedRelation g n))
            inferInstance inst P.classOf ∧
          @IsOpenMap (Quotient (MulAction.orbitRel P.Γ P.M)) (DMcoarseSpace (markedRelation g n))
            inferInstance inst P.classOf

end ImplicitAtlas.Full.DM
end

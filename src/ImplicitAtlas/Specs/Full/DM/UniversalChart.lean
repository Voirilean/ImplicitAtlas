import Mathlib
import ImplicitAtlas.Specs.PhaseOne
import ImplicitAtlas.Specs.Full.AN.NodalFamily
import ImplicitAtlas.Specs.Full.DM.CurveIsomorphismClasses

/-!
# The universal curve over an étale chart

Pardon, Def. 9.2.1 (iv) and footnote 32 (pp. 95–96), (B.1.3)–(B.1.4) (p. 136), (B.1.9) (p. 139)
and Remark 2.1.6 (orbifold fibre product, p. 14).

A thickening datum `α` carries a smooth `Γ_α`-manifold `M_α` with `M_α/Γ_α ≅` an open subset of the
coarse moduli space, and `C_α → M_α` is the pullback of the universal family, i.e. the orbifold
fibre product (footnote 32).  Its fibres are **actual** nodal curves, not quotiented by their
automorphism groups, and the `Γ_α`-action on `M_α` lifts canonically to `C_α`.

Consequently every formula below is a genuine fibre transport **after a lifted chart has been
chosen**.  One may neither take a set-theoretic pullback on the coarse space nor quotient the
fibres by their automorphisms first: the coarse universal curve has fibres `C_a ⧸ Aut(C_a)`
(`UniversalCurve.coarseFibreStatement`), and the actual family `C_α` is recovered from it only when
the marked automorphisms act trivially on points (`OrbifoldChart.toCoarsePullback_eq_iff`).
-/

open scoped Manifold ContDiff

noncomputable section
namespace ImplicitAtlas.Full.DM

variable {A : Type u} {n : ℕ} {R : MarkedRelation A n}

/-! ### Fibre transport along an equivariant projection -/

/-- **Fibre transport** along a `Γ`-equivariant projection `π : C → M` (Def. 9.2.1 (iv), p. 96:
"the action of `Γ_α` on `M_α` lifts canonically to `C_α`"): given `h : π (g • z) = g • π z`, the
element `g` carries the fibre `π⁻¹(s) = {w // π w = s}` onto the fibre over `g • s` by the actual
action on the total space.  On `C_α` this is the transport realized by the chosen lift
(`PullbackFamily.transport`); it is *not* a pullback on the coarse space (footnote 32). -/
def carryFiber {C M Γ : Type*} [Group Γ] [MulAction Γ C] [MulAction Γ M]
    (π : C → M) (h : ∀ g : Γ, ∀ z, π (g • z) = g • π z)
    (g : Γ) (s : M) (z : {w : C // π w = s}) : {w : C // π w = g • s} :=
  ⟨g • z.val, by rw [h g z.val, z.2]⟩

/-! ### The total space of the pullback family over a chart -/

/-- The **total space** `C_α` of the pullback family (B.1.3) at the set level: a point over `m` is
a point of the *actual* curve `C_{fibre m}` (footnote 32). -/
abbrev OrbifoldChart.total (P : OrbifoldChart R) : Type := Σ m : P.M, R.curve (P.fibre m)

/-- The family projection `π : C_α → M_α`. -/
def OrbifoldChart.proj (P : OrbifoldChart R) : P.total → P.M := Sigma.fst

/-- The marking sections `σ_i : M_α → C_α`, `m ↦ l_i (fibre m)`. -/
def OrbifoldChart.markSection (P : OrbifoldChart R) (i : Fin n) : P.M → P.total :=
  fun m => ⟨m, R.mark (P.fibre m) i⟩

theorem OrbifoldChart.proj_markSection (P : OrbifoldChart R) (i : Fin n) (m : P.M) :
    P.proj (P.markSection i m) = m := rfl

/-- The fibre of the projection over `m` *is* the curve `C_{fibre m}`. -/
def OrbifoldChart.fibreEquiv (P : OrbifoldChart R) (m : P.M) :
    {w : P.total // P.proj w = m} ≃ R.curve (P.fibre m) where
  toFun z := by
    obtain ⟨⟨m', x⟩, hm⟩ := z
    subst hm
    exact x
  invFun x := ⟨⟨m, x⟩, rfl⟩
  left_inv z := by
    obtain ⟨⟨m', x⟩, hm⟩ := z
    subst hm
    rfl
  right_inv _ := rfl

/-! ### The lift of the `Γ_α`-action to the family -/

/-- **The lift of the `Γ_α`-action to the family** (Def. 9.2.1 (iv), p. 96: "the action of `Γ_α`
on `M_α` lifts canonically to `C_α` by the universal property of the pullback"): a `Γ_α`-action on
the total space `C_α` which, on the fibre over `m`, is the bijection `map m γ : C_{fibre m} ≃
C_{fibre (γ • m)}` — an isomorphism of Riemann surfaces carrying marks to marks.  The lift is
*canonical* (Remark 2.1.6); the uniqueness statement is `MarkingAddition.liftStatement` and the
torsor lemma `markedIso_torsor`. -/
class OrbifoldChart.EquivariantLift (P : OrbifoldChart R) where
  /-- The lifted action on the total space `C_α`. -/
  [instMulAction : MulAction P.Γ P.total]
  /-- The lift on the fibres, as a bijection of the actual curves. -/
  map : ∀ (m : P.M) (γ : P.Γ), R.curve (P.fibre m) ≃ R.curve (P.fibre (γ • m))
  /-- The action on the total space is the transport of the fibres by the lift:
  `γ • (m, x) = (γ • m, map m γ x)`. -/
  transport : ∀ (m : P.M) (γ : P.Γ) (x : R.curve (P.fibre m)),
      γ • (⟨m, x⟩ : P.total) = ⟨γ • m, map m γ x⟩
  /-- The lift is an isomorphism of Riemann surfaces. -/
  iso : ∀ (m : P.M) (γ : P.Γ), map m γ ∈ R.iso (P.fibre m) (P.fibre (γ • m))
  /-- The lift carries the `i`-th mark to the `i`-th mark. -/
  mark : ∀ (m : P.M) (γ : P.Γ) (i : Fin n), map m γ (R.mark (P.fibre m) i) = R.mark (P.fibre (γ • m)) i

attribute [instance] OrbifoldChart.EquivariantLift.instMulAction

theorem OrbifoldChart.EquivariantLift.proj_equivariant (P : OrbifoldChart R)
    (L : P.EquivariantLift) (γ : P.Γ) (z : P.total) : P.proj (γ • z) = γ • P.proj z := by
  obtain ⟨m, x⟩ := z
  rw [L.transport m γ x]
  rfl

/-- The lift induces DM01's `OrbifoldChart.lift`. -/
theorem OrbifoldChart.EquivariantLift.markedIso (P : OrbifoldChart R) (L : P.EquivariantLift)
    (m : P.M) (γ : P.Γ) : MarkedIso R (P.fibre m) (P.fibre (γ • m)) :=
  ⟨L.map m γ, L.iso m γ, L.mark m γ⟩

/-! ### The pullback family (B.1.3) as a nodal curve family -/

/-- The pullback family `C_α → M_α` of (B.1.3), Def. 9.2.1 (iv) and footnote 32: a marked nodal
curve family (AN `NodalCurveFamily`) over the manifold `M_α` whose fibre over `m` *is* the actual
stable curve `fibre m` (not its quotient by the automorphism group), whose marking sections are the
markings, and on which the lifted `Γ_α`-action transports each fibre by `carryFiber` followed by the
lift `L.map`. -/
structure PullbackFamily (P : OrbifoldChart R) (L : P.EquivariantLift) where
  /-- The total space `C_α`. -/
  C : Type
  [instTopC : TopologicalSpace C]
  /-- The marked projection `π : C_α → M_α` with its `n` marking sections. -/
  family : AN.NodalCurveFamily P.M C n
  /-- The fibre of `π` over `m` is the curve `C_{fibre m}`. -/
  fibreEquiv : ∀ m : P.M, ↥(family.fibre m) ≃ R.curve (P.fibre m)
  /-- The marking sections are the markings of the curve. -/
  fibreEquiv_mark : ∀ (m : P.M) (i : Fin n),
      fibreEquiv m ⟨family.mark i m, family.mark_section i m⟩ = R.mark (P.fibre m) i
  /-- The lifted action on the total space. -/
  [instMulActionC : MulAction P.Γ C]
  /-- `π` is `Γ_α`-equivariant. -/
  proj_equivariant : ∀ (γ : P.Γ) (z : C), family.proj (γ • z) = γ • family.proj z
  /-- **Fibre transport** (footnote 32): on the fibre over `m`, the action of `γ` on `C_α` is the
  transport `carryFiber`, and under `fibreEquiv` it is the lift `L.map m γ`. -/
  transport : ∀ (m : P.M) (γ : P.Γ) (z : {w : C // family.proj w = m}),
      fibreEquiv (γ • m) (carryFiber family.proj proj_equivariant γ m z) = L.map m γ (fibreEquiv m z)
  /-- The action is continuous (smoothness is part of the `NodalGeometry` data). -/
  smul_continuous : ∀ γ : P.Γ, Continuous (fun z : C => γ • z)

attribute [instance] PullbackFamily.instTopC PullbackFamily.instMulActionC

/-! ### Vertical tangent bundle and (0,1)-forms of the family ((B.1.3)–(B.1.4)) -/

section Vertical

variable {P : OrbifoldChart R} [L : P.EquivariantLift]
variable {EM : Type} [NormedAddCommGroup EM] [NormedSpace ℝ EM] {HM : Type} [TopologicalSpace HM]
  {EC : Type} [NormedAddCommGroup EC] [NormedSpace ℝ EC] {HC : Type} [TopologicalSpace HC]
  (IM : ModelWithCorners ℝ EM HM) (IC : ModelWithCorners ℝ EC HC)

/-- The **vertical tangent space** `T_{C_α/M_α, c} = ker dπ_c` of the full family at `c : C_α`
(AN `NodalCurveFamily.vertical`). -/
abbrev PullbackFamily.vertical (F : PullbackFamily P L) [ChartedSpace HM P.M] [ChartedSpace HC F.C]
    (c : F.C) : Submodule ℝ (TangentSpace IC c) := F.family.vertical IM IC c

/-- The **smooth locus** `C°_α ⊆ C_α` (B.1.3: "Let `C° ⊆ C` denote the open subset where the fibre
is smooth"): the points where `dπ` is surjective.  The (0,1)-forms of (B.1.4) live on the vertical
bundle restricted to `C°_α`. -/
abbrev PullbackFamily.smoothLocus (F : PullbackFamily P L) [ChartedSpace HM P.M] [ChartedSpace HC F.C] :
    Set F.C := F.family.smoothLocus IM IC

/-- The real and complex scalar multiplications on `ℂ` commute; this is what makes the space of
real-linear complex-valued forms a complex vector space (`LinearMap.module`). -/
instance realComplex_smulCommClass : SMulCommClass ℝ ℂ ℂ :=
  ⟨fun r z c => by simp only [smul_eq_mul, Complex.real_smul]; ring⟩

/-- The **complexified vertical cotangent space** at `c` (B.1.4: `T*_{C°/M} ⊗_ℝ ℂ`), as the
real-linear forms on the vertical tangent space. -/
abbrev PullbackFamily.verticalCotangentComplex (F : PullbackFamily P L) [ChartedSpace HM P.M]
    [ChartedSpace HC F.C] (c : F.C) : Type := F.vertical IM IC c →ₗ[ℝ] ℂ

/-- Precomposition with the vertical complex structure `j` on the complexified vertical cotangent
space (B.1.4): complex-linear, and antilinear on the forms themselves. -/
def PullbackFamily.precompJ (F : PullbackFamily P L) [ChartedSpace HM P.M] [ChartedSpace HC F.C]
    (G : AN.NodalGeometry F.family IM IC) {c : F.C} (h : c ∈ F.smoothLocus IM IC) :
    F.verticalCotangentComplex IM IC c →ₗ[ℂ] F.verticalCotangentComplex IM IC c where
  toFun α := α ∘ₗ G.j c h
  map_add' _ _ := rfl
  map_smul' z α := by
    ext v
    simp

/-- The **(0,1)-part** `Ω^{0,1}_{C°/M, c}` (B.1.4): the `-i`-eigenspace of precomposition with `j`,
i.e. the forms `α` with `α ∘ j = -i • α` (equivalently, vanishing on the `(1,0)`-vectors `v - i j v`
— the convention of AN's `NodalPerturbation.antilinear`). -/
def PullbackFamily.verticalForms01 (F : PullbackFamily P L) [ChartedSpace HM P.M] [ChartedSpace HC F.C]
    (G : AN.NodalGeometry F.family IM IC) {c : F.C} (h : c ∈ F.smoothLocus IM IC) :
    Submodule ℂ (F.verticalCotangentComplex IM IC c) :=
  LinearMap.ker (F.precompJ IM IC G h + (Complex.I : ℂ) • LinearMap.id)

end Vertical

/-! ### Chart transitions and the torsor of isomorphisms ((2.1.1)–(2.1.2), p. 97) -/

/-- The **overlap** of two charts (2.1.1): pairs `(m, m')` representing the same coarse point. -/
def OrbifoldChart.transitionSet (P Q : OrbifoldChart R) : Type :=
  {z : P.M × Q.M // P.classOf (Quotient.mk _ z.1) = Q.classOf (Quotient.mk _ z.2)}

/-- A **chart transition** on the overlap (2.1.1)–(2.1.2): a family of isomorphisms of the actual
curves `C_{fibre m} ≃ C'_{fibre m'}` over the overlap, unique up to the automorphism groups
(p. 97: a `φ_α` is "unique up to the action of `Γ_α`"; see `markedIso_torsor`). -/
structure ChartTransition (P Q : OrbifoldChart R) where
  /-- The isomorphism of the fibres over the point `z` of the overlap. -/
  iso : ∀ z : P.transitionSet Q, R.curve (P.fibre z.1.1) ≃ R.curve (Q.fibre z.1.2)
  iso_mem : ∀ z : P.transitionSet Q, iso z ∈ R.iso (P.fibre z.1.1) (Q.fibre z.1.2)
  iso_mark : ∀ (z : P.transitionSet Q) (i : Fin n), iso z (R.mark (P.fibre z.1.1) i) = R.mark (Q.fibre z.1.2) i

/-! ### Classifying property of a chart and the lift of (B.1.9) -/

variable {A' : Type u} {n' : ℕ}

/-- The chart `Q` **classifies** the family `g : Family R' S` at `s : S`: some fibre of `Q` is the
curve `g s` (Def. 9.2.1 (iv); (B.1.9): `φ̃_α(y¹, …, y^{r_α}, ·)` "classifies the curve in the last
factor after forgetting the last ℓ marked points and adding `y¹, …, y^{r_α}` as marked points").
Existence on the stable locus is the covering axiom `DMCoarseSpaceStatement`; uniqueness up to
`Q.Γ` is `OrbifoldChart.classifiesAt_unique`. -/
def OrbifoldChart.ClassifiesAt {R' : MarkedRelation A' n'} (Q : OrbifoldChart R') {S : Type}
    (g : Family R' S) (s : S) : Prop :=
  ∃ q : Q.M, MarkedIso R' (Q.fibre q) (g s)

/-- A **classifying lift** of a family `g : Family R' S` into a chart `Q` (the map `φ̃_α` of
(B.1.9)): a classifying map `classify : S → Q.M` together with isomorphisms of the *actual* curves
`C_{g s} ≃ C_{Q.fibre (classify s)}` carrying marks to marks. -/
structure ClassifyingLift (R' : MarkedRelation A' n') (Q : OrbifoldChart R') (S : Type)
    (g : Family R' S) where
  /-- The classifying map `S → Q.M`. -/
  classify : S → Q.M
  /-- The isomorphism `C_{g s} ≃ C_{Q.fibre (classify s)}`. -/
  iso : ∀ s, R'.curve (g s) ≃ R'.curve (Q.fibre (classify s))
  iso_mem : ∀ s, iso s ∈ R'.iso (g s) (Q.fibre (classify s))
  iso_mark : ∀ (s : S) (i : Fin n'), iso s (R'.mark (g s) i) = R'.mark (Q.fibre (classify s)) i

/-! ### The stabilization interface (DM03) and the universal property of (B.1.9) -/

/-- Input from DM03 (`ForgetStabilize`): the operation which, to the fibre `C_{fibre m}` of a chart
of curves of type `(g, n)` and `r` points `y` of that *actual curve*, associates the stabilized
curve `stab m y` of type `(g, n + r)` whose last `r` markings are `y` — "forgetting the last ℓ
marked points and adding `y¹, …, y^{r_α}` as marked points" (B.1.9).  `stabProj` identifies the old
curve with the stabilized one; `stab_perm` is the equivariance under `S_r` permuting the new
markings (the quotient `M̄_{g,n+r}/S_r` of Def. 9.2.1 (iv)). -/
structure MarkingAddition (r : ℕ)
    (R' : MarkedRelation A' (n + r)) (P : OrbifoldChart R) where
  /-- The stabilized curve `stab m y` of type `(g, n + r)`. -/
  stab : ∀ (m : P.M), (Fin r → R.curve (P.fibre m)) → stableCurves R'
  /-- The identification of the old curve with the stabilized curve. -/
  stabProj : ∀ (m : P.M) (y : Fin r → R.curve (P.fibre m)), R.curve (P.fibre m) ≃ R'.curve (stab m y)
  /-- The first `n` markings are those of `fibre m`. -/
  stabProj_mark : ∀ (m : P.M) (y : Fin r → R.curve (P.fibre m)) (i : Fin n),
      stabProj m y (R.mark (P.fibre m) i) = R'.mark (stab m y) (Fin.castAdd r i)
  /-- The last `r` markings are the new points `y`. -/
  stabProj_new : ∀ (m : P.M) (y : Fin r → R.curve (P.fibre m)) (j : Fin r),
      stabProj m y (y j) = R'.mark (stab m y) (Fin.natAdd n j)
  /-- Permuting the new markings gives the same stabilized curve, with the last `r` marks permuted
  (the `S_r`-action on `M̄_{g,n+r}`). -/
  stab_perm : ∀ (σ : Equiv.Perm (Fin r)) (m : P.M) (y : Fin r → R.curve (P.fibre m)),
      ∃ f : R'.curve (stab m (y ∘ ⇑σ)) ≃ R'.curve (stab m y),
        f ∈ R'.iso (stab m (y ∘ ⇑σ)) (stab m y) ∧
        (∀ i : Fin n, f (R'.mark (stab m (y ∘ ⇑σ)) (Fin.castAdd r i)) =
          R'.mark (stab m y) (Fin.castAdd r i)) ∧
        (∀ j : Fin r, f (R'.mark (stab m (y ∘ ⇑σ)) (Fin.natAdd n j)) =
          R'.mark (stab m y) (Fin.natAdd n (σ j)))

/-- **To be proved** ((B.1.9), Def. 9.2.1 (iv): "this follows from the fact that `C_α →
M̄_{g,n+r_α}/S_{r_α}` is étale"): given the chart `Q` at the stabilized curve `stab m x` and the
identification `φ_α : C_{fibre m} ≅ C_{Q.fibre q₀}` carrying `x` to the last `r` markings, the
classifying lift `φ̃_α` of the stabilized family exists on some subset `T` of the base containing
`(m, x)` and agrees with `φ_α` at `(m, x)`.  The *neighborhood* statement (local constancy and
continuity of `φ̃_α`) belongs to the topological cards DM04/DM05; uniqueness up to `Q.Γ` and up to
automorphisms is `OrbifoldChart.classifiesAt_unique` and `ClassifyingLift.unique`. -/
def MarkingAddition.liftStatement (R' : MarkedRelation A' (n + r)) (P : OrbifoldChart R)
    (add : MarkingAddition r R' P) (m : P.M)
    (x : Fin r → R.curve (P.fibre m)) (Q : OrbifoldChart R') (q₀ : Q.M)
    (φ : MarkedIso R' (add.stab m x) (Q.fibre q₀)) : Prop :=
  ∃ (T : Set (Σ m' : P.M, Fin r → R.curve (P.fibre m'))) (hx : Sigma.mk m x ∈ T)
    (Φ : ClassifyingLift R' Q ↥T (fun z => add.stab z.1.1 z.1.2))
    (hq : Φ.classify ⟨Sigma.mk m x, hx⟩ = q₀),
    Equiv.cast (congrArg (fun q => R'.curve (add.stab m x) ≃ R'.curve (Q.fibre q)) hq)
      (Φ.iso ⟨Sigma.mk m x, hx⟩) = φ.choose

/-! ### The universal curve over the coarse space (footnote 32) -/

/-- Points of the universal curve over the coarse space before quotienting: pairs `(a, x)` of a
stable curve and a point of the *actual* curve `C_a`. -/
def UniversalCurve (R : MarkedRelation A n) : Type u := Σ a : stableCurves R, R.curve a

/-- Isomorphism of pointed marked curves: `f : C_a ≃ C_{a'}` is an isomorphism of marked curves
(Def. 9.1.1) with `f x = x'`. -/
def UniversalCurve.rel (R : MarkedRelation A n) (z w : UniversalCurve R) : Prop :=
  ∃ f : R.curve z.1 ≃ R.curve w.1, f ∈ R.iso z.1 w.1 ∧ (∀ i, f (R.mark z.1 i) = R.mark w.1 i) ∧ f z.2 = w.2

instance UniversalCurve.setoid (R : MarkedRelation A n) : Setoid (UniversalCurve R) where
  r := UniversalCurve.rel R
  iseqv :=
    ⟨fun z => ⟨Equiv.refl _, R.iso_id z.1, fun _ => rfl, rfl⟩,
      fun h => ⟨h.choose.symm, R.iso_symm _ _ _ h.choose_spec.1,
        fun i => (Equiv.symm_apply_eq _).2 (h.choose_spec.2.1 i).symm,
        (Equiv.symm_apply_eq _).2 h.choose_spec.2.2.symm⟩,
      fun h h' => ⟨h.choose.trans h'.choose, R.iso_trans _ _ _ _ _ h.choose_spec.1 h'.choose_spec.1,
        fun i => by rw [Equiv.trans_apply, h.choose_spec.2.1 i, h'.choose_spec.2.1 i],
        by rw [Equiv.trans_apply, h.choose_spec.2.2, h'.choose_spec.2.2]⟩⟩

/-- The projection of the universal curve to the coarse space, `(a, x) ↦ [a]`. -/
def UniversalCurve.coarseProj (R : MarkedRelation A n) : UniversalCurve R → DMcoarseSpace R :=
  fun z => DMcoarsePoint R z.1

/-- The projection of the *coarse* universal curve `C̄ → M̄` (the stacky `C̄_{g,n+ℓ}` of (B.1.3),
quotiented by isomorphisms). -/
def UniversalCurve.coarseProjQuot (R : MarkedRelation A n) :
    Quotient (UniversalCurve.setoid R) → DMcoarseSpace R :=
  Quotient.lift (UniversalCurve.coarseProj R) (by
    intro z w h
    exact (DMcoarsePoint_eq R z.1 w.1).2 ⟨h.choose, h.choose_spec.1, h.choose_spec.2.1⟩)

/-- The actual family `C_α` maps to the universal curve, `(m, x) ↦ (fibre m, x)`. -/
def OrbifoldChart.toUniversal (P : OrbifoldChart R) (z : P.total) : UniversalCurve R :=
  ⟨P.fibre z.1, z.2⟩

theorem OrbifoldChart.toUniversal_coarse (P : OrbifoldChart R) (z : P.total) :
    UniversalCurve.coarseProjQuot R (Quotient.mk _ (P.toUniversal z)) = P.classOf (Quotient.mk _ (P.proj z)) :=
  (P.classOf_eq z.1).symm

/-- The set-level pullback of the coarse universal curve along the chart map. -/
def OrbifoldChart.toCoarsePullback (P : OrbifoldChart R) (z : P.total) :
    Σ m : P.M, {y : Quotient (UniversalCurve.setoid R) //
      UniversalCurve.coarseProjQuot R y = P.classOf (Quotient.mk _ m)} :=
  ⟨P.proj z, ⟨Quotient.mk _ (P.toUniversal z), P.toUniversal_coarse z⟩⟩

/-- **To be proved** (footnote 32: the fibres of `C_α → M_α` are nodal curves "not quotiented by
their automorphism group"): the coarse fibre of the coarse universal curve over `[a]` is the
quotient of the actual curve `C_a` by its automorphism group — never `C_a` itself unless
`Aut(C_a)` acts trivially. -/
def UniversalCurve.coarseFibreStatement (R : MarkedRelation A n) (a : stableCurves R) : Prop :=
  let e : R.curve a → {y : Quotient (UniversalCurve.setoid R) //
      UniversalCurve.coarseProjQuot R y = DMcoarsePoint R a} :=
    fun x => ⟨Quotient.mk _ ⟨a, x⟩, rfl⟩
  Function.Surjective e ∧ ∀ x y, e x = e y ↔
    ∃ σ : automorphismGroup R a, (σ : Equiv.Perm (R.curve a)) x = y

end ImplicitAtlas.Full.DM
end

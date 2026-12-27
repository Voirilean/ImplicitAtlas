import Mathlib
import ImplicitAtlas.Specs.Full.FA.CornerAtlas
import ImplicitAtlas.Specs.Full.FA.FModuleStrata
import ImplicitAtlas.Specs.Full.FA.DecompositionOrder
import ImplicitAtlas.Impl.Full.FA.FModuleDef.PullbackFunctoriality

/-!
Pardon, "Implicit atlases and integral virtual fundamental classes" (arXiv:1309.2370v6),
Definition 7.1.4 and Definition 7.2.1, pullback along `f : Y• → Z•`: the choices (7.1.3)–(7.1.5)
for `(σ,p,q)` over `Y` are those for `(fσ,p,q)` over `Z`, with the same factors, the same order,
and the same support.
-/

noncomputable section

namespace ImplicitAtlas.Full.FA.ResolutionPullback.Diagram

open CategoryTheory MonoidalCategory Limits

universe v u

variable {Z : SemiBase.{0}} {P : Generators.{0, 0} Z} {Y : SemiBase.{0}} (f : SemiBase.Hom Y Z)

/-- A generator over `f(σ(k))` regarded over `(fσ)(k)` is the image of the original one. -/
theorem total_castVertexAt {n : ℕ} (σ : Y.cell n) (k : Fin (n + 1))
    (x : P.gen (f.app (Y.vertexAt σ k))) :
    (⟨Z.vertexAt (f.app σ) k, castVertexAt f σ k x⟩ : P.total) =
      ⟨f.app (Y.vertexAt σ k), x⟩ :=
  FlowFactors.total_cast (f.vertexAt_comm σ k) x

/-- Equality of total generators over `Z` reflects to `Y` when the vertices of `σ` agree. -/
theorem total_reflect {n : ℕ} (σ : Y.cell n) {k k' : Fin (n + 1)} (hk : k = k')
    (x : P.gen (f.app (Y.vertexAt σ k))) (y : P.gen (f.app (Y.vertexAt σ k')))
    (h : (⟨f.app (Y.vertexAt σ k), x⟩ : P.total) = ⟨f.app (Y.vertexAt σ k'), y⟩) :
    (⟨Y.vertexAt σ k, x⟩ : (Generators.pullback f P).total) = ⟨Y.vertexAt σ k', y⟩ := by
  subst hk
  have e : x = y := eq_of_heq (Sigma.mk.inj_iff.1 h).2
  subst e
  rfl

variable {t : FlowTriple (Generators.pullback f P)}

/-- The choice (7.1.3)–(7.1.5) over `Z` obtained from one over `Y`. -/
def alongF (u : FlowFactors t) : FlowFactors (t.along f) where
  m := u.m
  ell := u.ell
  j := u.j
  j_mono := u.j_mono
  j_first := u.j_first
  j_last := u.j_last
  a := u.a
  a_mono := u.a_mono
  a_first := u.a_first
  a_last := u.a_last
  label i := castVertexAt f t.σ (u.j (u.a i)) (u.label i)
  label_first :=
    (total_castVertexAt f t.σ _ _).trans
      ((congrArg (Generators.pullbackTotal f) u.label_first).trans
        (FlowTriple.along_p_total f t).symm)
  label_last :=
    (total_castVertexAt f t.σ _ _).trans
      ((congrArg (Generators.pullbackTotal f) u.label_last).trans
        (FlowTriple.along_q_total f t).symm)
  admissible i := by
    rcases u.admissible i with h | h
    · exact Or.inl h
    · exact Or.inr (lt_of_eq_of_lt (action_castVertexAt f t.σ _ _)
        (lt_of_lt_of_eq h (action_castVertexAt f t.σ _ _).symm))

/-- The choice over `Y` obtained from one over `Z` for the image triple. -/
def backF (u : FlowFactors (t.along f)) : FlowFactors t where
  m := u.m
  ell := u.ell
  j := u.j
  j_mono := u.j_mono
  j_first := u.j_first
  j_last := u.j_last
  a := u.a
  a_mono := u.a_mono
  a_first := u.a_first
  a_last := u.a_last
  label i := cast (congrArg P.gen (f.vertexAt_comm t.σ (u.j (u.a i))).symm) (u.label i)
  label_first :=
    total_reflect f t.σ (k' := 0) (by rw [u.a_first, u.j_first]) _ t.p
      ((FlowFactors.total_cast (f.vertexAt_comm t.σ _).symm _).trans
        (u.label_first.trans (FlowTriple.along_p_total f t)))
  label_last :=
    total_reflect f t.σ (k' := Fin.last t.n) (by rw [u.a_last, u.j_last]; rfl) _ t.q
      ((FlowFactors.total_cast (f.vertexAt_comm t.σ _).symm _).trans
        (u.label_last.trans (FlowTriple.along_q_total f t)))
  admissible i := by
    rcases u.admissible i with h | h
    · exact Or.inl h
    · refine Or.inr ?_
      have key : ∀ (j : Fin (t.n + 1)) (x : P.gen (Z.vertexAt (f.app t.σ) j)),
          P.action (f.app (Y.vertexAt t.σ j))
            (cast (congrArg P.gen (f.vertexAt_comm t.σ j).symm) x) = P.action _ x :=
        fun j x => action_cast P (f.vertexAt_comm t.σ j).symm x
      exact lt_of_eq_of_lt (key _ _) (lt_of_lt_of_eq h (key _ _).symm)

@[simp] theorem alongF_m (u : FlowFactors t) : (alongF f u).m = u.m := rfl

@[simp] theorem backF_alongF (u : FlowFactors t) : backF f (alongF f u) = u := by
  cases u
  simp [alongF, backF, castVertexAt]

@[simp] theorem alongF_backF (u : FlowFactors (t.along f)) : alongF f (backF f u) = u := by
  cases u
  simp [alongF, backF, castVertexAt]

theorem alongF_codim (u : FlowFactors t) : (alongF f u).codim = u.codim := rfl

theorem alongF_top : alongF f (FlowFactors.top t) = FlowFactors.top (t.along f) :=
  (FlowFactors.codim_eq_zero_iff _).1 (FlowFactors.codim_top t)

/-- The factors of the image choice are the images of the factors (Definition 7.1.4). -/
theorem factor_along (u : FlowFactors t) (i : Fin u.m) :
    (alongF f u).factor i = (u.factor i).along f := by
  apply FlowTriple.ext_total
  · exact congrArg (Sigma.mk (u.pos i).m) (FactorPos.face_comm f (u.pos i) t.σ).symm
  · exact ((alongF f u).factor_p_total i).trans
      ((total_castVertexAt f t.σ _ _).trans
        ((congrArg (Generators.pullbackTotal f) (u.factor_p_total i).symm).trans
          (FlowTriple.along_p_total f (u.factor i)).symm))
  · exact ((alongF f u).factor_q_total i).trans
      ((total_castVertexAt f t.σ _ _).trans
        ((congrArg (Generators.pullbackTotal f) (u.factor_q_total i).symm).trans
          (FlowTriple.along_q_total f (u.factor i)).symm))

theorem factor_backF (u : FlowFactors (t.along f)) (i : Fin u.m) :
    ((backF f u).factor i).along f = u.factor i := by
  refine (factor_along f (backF f u) i).symm.trans ?_
  have key : ∀ (v w : FlowFactors (t.along f)) (h : v = w) (i : Fin v.m),
      v.factor i = w.factor (Fin.cast (by rw [h]) i) := by
    intro v w h i
    subst h
    rfl
  exact key _ u (alongF_backF f u) i

/-- The image of a coarsening. -/
def alongC {u v : FlowFactors t} (c : FlowFactors.Coarsens u v) :
    FlowFactors.Coarsens (alongF f u) (alongF f v) where
  ιa := c.ιa
  ιa_mono := c.ιa_mono
  ιa_first := c.ιa_first
  ιa_last := c.ιa_last
  ιj := c.ιj
  ιj_mono := c.ιj_mono
  j_comp := c.j_comp
  a_comp := c.a_comp
  label_comp k :=
    (total_castVertexAt f t.σ _ _).trans
      ((congrArg (Generators.pullbackTotal f) (c.label_comp k)).trans
        (total_castVertexAt f t.σ _ _).symm)

/-- A coarsening of the images comes from a coarsening over `Y`. -/
def backC {u v : FlowFactors (t.along f)} (c : FlowFactors.Coarsens u v) :
    FlowFactors.Coarsens (backF f u) (backF f v) where
  ιa := c.ιa
  ιa_mono := c.ιa_mono
  ιa_first := c.ιa_first
  ιa_last := c.ιa_last
  ιj := c.ιj
  ιj_mono := c.ιj_mono
  j_comp := c.j_comp
  a_comp := c.a_comp
  label_comp k :=
    total_reflect f t.σ (by
        show v.j (v.a k) = u.j (u.a (c.ιa k))
        rw [c.a_comp, c.j_comp]) _ _
      ((FlowFactors.total_cast (f.vertexAt_comm t.σ _).symm _).trans
        ((c.label_comp k).trans (FlowFactors.total_cast (f.vertexAt_comm t.σ _).symm _).symm))

theorem alongF_le_iff (u v : FlowFactors t) : alongF f u ≤ alongF f v ↔ u ≤ v := by
  rw [FlowFactors.le_def, FlowFactors.le_def]
  constructor
  · rintro ⟨c⟩
    have d := backC f c
    rw [backF_alongF, backF_alongF] at d
    exact ⟨d⟩
  · rintro ⟨c⟩
    exact ⟨alongC f c⟩

/-- The image choice satisfies the pullback relation of the implicit atlas of Definition 7.2.4. -/
theorem isPullbackStratum_alongF (u : FlowFactors t) : IsPullbackStratum f u (alongF f u) := by
  refine ⟨rfl, rfl, fun i j h => ?_⟩
  obtain rfl : i = j := Fin.ext h
  refine ⟨rfl, fun k l hkl => ?_, total_castVertexAt f t.σ _ _, total_castVertexAt f t.σ _ _⟩
  obtain rfl : k = l := Fin.ext hkl
  rfl

section Module

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] (W : FModule C P)

/-- Definition 7.1.6: the support of `f*W` is the preimage of the support of `W`. -/
theorem supp_along (s : FlowTriple (Generators.pullback f P)) :
    (W.pullback f).Supp s ↔ W.Supp (s.along f) := by
  rw [FModule.supp_iff_exists, FModule.supp_iff_exists]
  constructor
  · rintro ⟨u, hu⟩
    refine ⟨alongF f u, fun i => ?_⟩
    rw [factor_along f u i]
    exact hu i
  · rintro ⟨u, hu⟩
    refine ⟨backF f u, fun i => ?_⟩
    show ¬ IsInitialObj (W.obj (((backF f u).factor i).along f))
    rw [factor_backF f u i]
    exact hu i

/-- Definition 7.1.7: the strata poset of `f*W` at `(σ,p,q)` is that of `W` at `(fσ,p,q)`. -/
def strataIso (s : FlowTriple (Generators.pullback f P)) :
    (W.pullback f).Strata s ≃o W.Strata (s.along f) where
  toFun x := ⟨alongF f x.1, fun i => by
    rw [factor_along f x.1 i]
    exact (supp_along f W _).1 (x.2 i)⟩
  invFun y := ⟨backF f y.1, fun i => by
    refine (supp_along f W _).2 ?_
    rw [factor_backF f y.1 i]
    exact y.2 i⟩
  left_inv x := Subtype.ext (backF_alongF f x.1)
  right_inv y := Subtype.ext (alongF_backF f y.1)
  map_rel_iff' := by
    intro x y
    exact alongF_le_iff f x.1 y.1

@[simp] theorem strataIso_val (s : FlowTriple (Generators.pullback f P))
    (x : (W.pullback f).Strata s) : (strataIso f W s x).1 = alongF f x.1 := rfl

theorem strataIso_codim (s : FlowTriple (Generators.pullback f P))
    (x : (W.pullback f).Strata s) : (strataIso f W s x).codim = x.codim := rfl

end Module

end ImplicitAtlas.Full.FA.ResolutionPullback.Diagram

end

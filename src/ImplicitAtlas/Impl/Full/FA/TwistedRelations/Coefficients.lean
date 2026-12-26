import ImplicitAtlas.Impl.Full.FA.DegenerateDescent.Diagonal
import ImplicitAtlas.Impl.Full.FA.TwistedRelations.Matrix

/-!
# The twisted resolution coefficients (Pardon §7.7, Def. 7.7.3)

Facts about the coefficients `([[E]] ⊗ id)(λ̃_{σ,p,q})`:

* they vanish unless the virtual dimension is `0` and the flow space is nonempty;
* they are invariant under `H`;
* they satisfy (7.6.1), obtained by applying the map of F-modules `[[E]]` to the boundary formula
  (7.5.1) `dλ̃ = Σ ± λ̃·λ̃ − Σ ± λ̃`.
-/

noncomputable section
namespace ImplicitAtlas.Full.FA.TwistedRelations

open CategoryTheory MonoidalCategory FreeResolution
open scoped Classical

/-! ## Elements of tensor products of supercomplexes -/

section Tensor

variable {R : Type} [CommRing R]

local instance : (curriedTensor (ModuleCat.{0} R)).Additive := ⟨by
  intro X Y f g
  ext Z
  simp [MonoidalPreadditive.add_whiskerRight]⟩

local instance (X : ModuleCat.{0} R) :
    Limits.PreservesColimitsOfSize.{0, 0} ((curriedTensor (ModuleCat.{0} R)).obj X) :=
  have : Limits.PreservesColimitsOfSize.{0, 0} (tensorLeft X) := inferInstance
  ⟨fun {J} _ => Limits.preservesColimitsOfShape_of_natIso (J := J)
    (NatIso.ofComponents (fun Y => Iso.refl _) (by intros; simp [tensorLeft]) :
      tensorLeft X ≅ (curriedTensor (ModuleCat.{0} R)).obj X)⟩

theorem tensorElem_map {K K' L L' : SuperComplex R} (f : K ⟶ K') (g : L ⟶ L') (i j n : ℤ)
    (h : i + j = n) (x : K.X i) (y : L.X j) :
    ((f ⊗ g).f n).hom (tensorElem K L i j n h x y) =
      tensorElem K' L' i j n h ((f.f i).hom x) ((g.f j).hom y) := by
  have e := HomologicalComplex.ι_mapBifunctorMap (SuperComplex.toLiftFunctor.map f)
    (SuperComplex.toLiftFunctor.map g) (curriedTensor (ModuleCat.{0} R))
    (ComplexShape.up (ULift.{0} ℤ)) (ULift.up i) (ULift.up j) (ULift.up n) (ULift.ext _ _ h)
  exact congrArg (fun φ => φ.hom (x ⊗ₜ[R] y)) e

theorem tensorElem_zero_left (K L : SuperComplex R) (i j n : ℤ) (h : i + j = n) (y : L.X j) :
    tensorElem K L i j n h 0 y = 0 := by
  unfold tensorElem
  rw [TensorProduct.zero_tmul, map_zero]

end Tensor

/-! ## `[[E]]` on chains -/

variable {Z : SemiBase.{0}} {P : Generators.{0, 0} Z} {H : Type} [Group H]
  {E : EquivariantFlowCategoryDiagram Z P H} {A : EquivariantCornerAtlas E}
  {ω : CornerAtlas.EquivariantCoherentOrientation E A} {R : Type} [CommRing R] {n : ℕ}
  (ρ : ResolutionData E A ω R n)

/-- `[[E]]` on chains of degree `0`, read in `R`; zero in the other degrees. -/
def evalL (t : FlowTriple (Generators.pullback ρ.toSemiMap.toHom P)) (m : ℤ) :
    (ρ.replacement.Q.obj t).X m →ₗ[R] R :=
  if h : m = 0 then
    (ρ.constIso t).symm.toLinearMap ∘ₗ ((ρ.fundamentalMap.app t).f 0).hom ∘ₗ
      ((ρ.replacement.Q.obj t).XIsoOfEq h).hom.hom
  else 0

theorem evalL_zero_deg (t : FlowTriple (Generators.pullback ρ.toSemiMap.toHom P))
    (x : (ρ.replacement.Q.obj t).X 0) :
    evalL ρ t 0 x = (ρ.constIso t).symm (((ρ.fundamentalMap.app t).f 0).hom x) := by
  unfold evalL
  rw [dif_pos rfl]
  simp

theorem evalL_of_ne (t : FlowTriple (Generators.pullback ρ.toSemiMap.toHom P)) (m : ℤ)
    (h : m ≠ 0) (x : (ρ.replacement.Q.obj t).X m) : evalL ρ t m x = 0 := by
  unfold evalL
  rw [dif_neg h]
  rfl

theorem evalL_congr (t : FlowTriple (Generators.pullback ρ.toSemiMap.toHom P)) {m m' : ℤ}
    (h : m = m') {x : (ρ.replacement.Q.obj t).X m} {y : (ρ.replacement.Q.obj t).X m'}
    (hxy : HEq x y) : evalL ρ t m x = evalL ρ t m' y := by
  subst h
  rw [eq_of_heq hxy]

theorem evalL_XIsoOfEq (t : FlowTriple (Generators.pullback ρ.toSemiMap.toHom P)) {m m' : ℤ}
    (h : m = m') (x : (ρ.replacement.Q.obj t).X m) :
    evalL ρ t m' (((ρ.replacement.Q.obj t).XIsoOfEq h).hom.hom x) = evalL ρ t m x := by
  subst h
  simp

theorem coef_eq (t : FlowTriple (Generators.pullback ρ.toSemiMap.toHom P)) :
    twistedCoefficient ρ t = evalL ρ t (cochainDegree t) (ρ.lamTilde t) := by
  unfold twistedCoefficient evalL
  by_cases h : t.vdim = 0
  · have h' : cochainDegree t = 0 := by unfold cochainDegree; omega
    rw [dif_pos h, dif_pos h']
    rfl
  · have h' : ¬ cochainDegree t = 0 := by unfold cochainDegree; omega
    rw [dif_neg h, dif_neg h']
    rfl

theorem evalL_d (t : FlowTriple (Generators.pullback ρ.toSemiMap.toHom P)) (m m' : ℤ)
    (h : m + 1 = m') (x : (ρ.replacement.Q.obj t).X m) :
    evalL ρ t m' (((ρ.replacement.Q.obj t).d m m').hom x) = 0 := by
  by_cases h0 : m' = 0
  · subst h0
    rw [evalL_zero_deg]
    have hx : ((ρ.fundamentalMap.app t).f m).hom x = 0 := by
      have : Subsingleton ((ρ.const.obj t).X m) := ρ.const_vanish t m (by omega)
      exact Subsingleton.elim _ _
    have hc := congrArg (fun φ => φ.hom x) ((ρ.fundamentalMap.app t).comm m 0)
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hc
    rw [← hc, hx, map_zero, map_zero]
  · rw [evalL_of_ne ρ t m' h0]

theorem evalL_prod (t : FlowTriple (Generators.pullback ρ.toSemiMap.toHom P))
    (k : Fin (t.n + 1))
    (q : (Generators.pullback ρ.toSemiMap.toHom P).gen ((SemiBase.stdSimplex n).vertexAt t.σ k))
    (hl : 0 < k.val ∨ (Generators.pullback ρ.toSemiMap.toHom P).action _ t.p <
      (Generators.pullback ρ.toSemiMap.toHom P).action _ q)
    (hr : k.val < t.n ∨ (Generators.pullback ρ.toSemiMap.toHom P).action _ q <
      (Generators.pullback ρ.toSemiMap.toHom P).action _ t.q)
    (i j m : ℤ) (h : i + j = m) (hm : m = 0)
    (x : (ρ.replacement.Q.obj (t.left k q hl)).X i)
    (y : (ρ.replacement.Q.obj (t.right k q hr)).X j) :
    evalL ρ t m (((ρ.replacement.Q.prod t k q hl hr).f m).hom (tensorElem _ _ i j m h x y)) =
      evalL ρ (t.left k q hl) i x * evalL ρ (t.right k q hr) j y := by
  subst hm
  rw [evalL_zero_deg]
  have hc := congrArg (fun φ => (φ.f 0).hom (tensorElem _ _ i j 0 h x y))
    (ρ.fundamentalMap.comm_prod t k q hl hr)
  simp only [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply] at hc
  rw [tensorElem_map] at hc
  rw [← hc]
  by_cases hi : i = 0
  · have hj : j = 0 := by omega
    subst hi hj
    rw [evalL_zero_deg, evalL_zero_deg]
    obtain ⟨a, ha⟩ := (ρ.constIso (t.left k q hl)).surjective
      (((ρ.fundamentalMap.app (t.left k q hl)).f 0).hom x)
    obtain ⟨b, hb⟩ := (ρ.constIso (t.right k q hr)).surjective
      (((ρ.fundamentalMap.app (t.right k q hr)).f 0).hom y)
    rw [← ha, ← hb, ρ.const_prod, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply,
      LinearEquiv.symm_apply_apply]
  · have hx : ((ρ.fundamentalMap.app (t.left k q hl)).f i).hom x = 0 := by
      have : Subsingleton ((ρ.const.obj (t.left k q hl)).X i) :=
        ρ.const_vanish (t.left k q hl) i hi
      exact Subsingleton.elim _ _
    rw [hx, tensorElem_zero_left, map_zero, map_zero, evalL_of_ne ρ _ i hi, zero_mul]

theorem evalL_face (t : FlowTriple (Generators.pullback ρ.toSemiMap.toHom P))
    (k : Fin (t.n + 1)) (h0 : 0 < k.val) (hn : k.val < t.n) (m : ℤ)
    (x : (ρ.replacement.Q.obj (t.omit k h0 hn)).X m) :
    evalL ρ t m (((ρ.replacement.Q.face t k h0 hn).f m).hom x) =
      evalL ρ (t.omit k h0 hn) m x := by
  by_cases hm : m = 0
  · subst hm
    rw [evalL_zero_deg, evalL_zero_deg]
    have hc := congrArg (fun φ => (φ.f 0).hom x) (ρ.fundamentalMap.comm_face t k h0 hn)
    simp only [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply] at hc
    rw [← hc]
    obtain ⟨a, ha⟩ := (ρ.constIso (t.omit k h0 hn)).surjective
      (((ρ.fundamentalMap.app (t.omit k h0 hn)).f 0).hom x)
    rw [← ha, ρ.const_face, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]
  · rw [evalL_of_ne ρ _ m hm, evalL_of_ne ρ _ m hm]

/-! ## The coefficients -/

theorem vdim_of_ne (t : FlowTriple (Generators.pullback ρ.toSemiMap.toHom P))
    (h : twistedCoefficient ρ t ≠ 0) : t.vdim = 0 := by
  unfold twistedCoefficient at h
  by_contra hc
  exact h (dif_neg hc)

theorem nonempty_of_ne (t : FlowTriple (Generators.pullback ρ.toSemiMap.toHom P))
    (h : twistedCoefficient ρ t ≠ 0) :
    Nonempty (ρ.pullbackDiagram.toFlowCategoryDiagram.X.obj t) := by
  by_contra hc
  exact h (twistedCoefficient_eq_zero_of_isEmpty ρ t (not_nonempty_iff.mp hc))

theorem evalL_repAct (g : H) (t : FlowTriple (Generators.pullback ρ.toSemiMap.toHom P)) (m : ℤ)
    (x : (ρ.replacement.Q.obj t).X m) :
    evalL ρ (ρ.pullbackDiagram.gen.triple g t) m (((ρ.replacementAct g t).f m).hom x) =
      evalL ρ t m x := by
  by_cases hm : m = 0
  · subst hm
    rw [evalL_zero_deg, evalL_zero_deg]
    exact ρ.fundamental_invariant g t x
  · rw [evalL_of_ne ρ _ m hm, evalL_of_ne ρ _ m hm]

theorem coef_act (g : H) (t : FlowTriple (Generators.pullback ρ.toSemiMap.toHom P)) :
    twistedCoefficient ρ (ρ.pullbackDiagram.gen.triple g t) = twistedCoefficient ρ t := by
  have hdeg : cochainDegree (ρ.pullbackDiagram.gen.triple g t) = cochainDegree t := by
    unfold cochainDegree FlowTriple.vdim GeneratorAction.triple
    dsimp only
    rw [ρ.pullbackDiagram.gen.grade_act, ρ.pullbackDiagram.gen.grade_act]
    ring
  rw [coef_eq, coef_eq, ← evalL_repAct ρ g t]
  exact evalL_congr ρ _ hdeg (ρ.lamTilde_invariant g t).symm

theorem coef_eq_at (t : FlowTriple (Generators.pullback ρ.toSemiMap.toHom P)) :
    twistedCoefficient ρ t = twistedCoefficientAt ρ t.σ t.p t.q := by
  unfold twistedCoefficientAt
  rw [dif_pos t.allowed]

theorem at_ne {m : ℕ} (σ : (SemiBase.stdSimplex n).cell m)
    (p : (Generators.pullback ρ.toSemiMap.toHom P).gen ((SemiBase.stdSimplex n).vertex σ))
    (q : (Generators.pullback ρ.toSemiMap.toHom P).gen ((SemiBase.stdSimplex n).lastVertex σ))
    (h : twistedCoefficientAt ρ σ p q ≠ 0) :
    ∃ ha : 0 < m ∨ (Generators.pullback ρ.toSemiMap.toHom P).action _ p <
        (Generators.pullback ρ.toSemiMap.toHom P).action _ q,
      twistedCoefficient ρ ⟨m, σ, p, q, ha⟩ ≠ 0 := by
  unfold twistedCoefficientAt at h
  by_cases ha : 0 < m ∨ (Generators.pullback ρ.toSemiMap.toHom P).action _ p <
      (Generators.pullback ρ.toSemiMap.toHom P).action _ q
  · rw [dif_pos ha] at h
    exact ⟨ha, h⟩
  · rw [dif_neg ha] at h
    exact absurd rfl h

theorem at_congr {m m' : ℕ} {σ : (SemiBase.stdSimplex n).cell m}
    {σ' : (SemiBase.stdSimplex n).cell m'}
    (h : (⟨m, σ⟩ : Σ m, (SemiBase.stdSimplex n).cell m) = ⟨m', σ'⟩)
    {p : (Generators.pullback ρ.toSemiMap.toHom P).gen ((SemiBase.stdSimplex n).vertex σ)}
    {q : (Generators.pullback ρ.toSemiMap.toHom P).gen ((SemiBase.stdSimplex n).lastVertex σ)}
    {p' : (Generators.pullback ρ.toSemiMap.toHom P).gen ((SemiBase.stdSimplex n).vertex σ')}
    {q' : (Generators.pullback ρ.toSemiMap.toHom P).gen ((SemiBase.stdSimplex n).lastVertex σ')}
    (hp : HEq p p') (hq : HEq q q') :
    twistedCoefficientAt ρ σ p q = twistedCoefficientAt ρ σ' p' q' := by
  obtain ⟨rfl, h2⟩ := Sigma.mk.inj_iff.1 h
  obtain rfl := eq_of_heq h2
  rw [eq_of_heq hp, eq_of_heq hq]

/-- Definition 7.2.1 (iv)–(v) for the pulled-back flow spaces: the coefficient matrix of a simplex
`σ` of `Δⁿ` has degree `1 − dim σ` and satisfies the Novikov finiteness conditions. -/
theorem good_at {m : ℕ} (σ : (SemiBase.stdSimplex n).cell m) :
    Good ((Generators.pullback ρ.toSemiMap.toHom P).grade ((SemiBase.stdSimplex n).vertex σ))
      ((Generators.pullback ρ.toSemiMap.toHom P).action ((SemiBase.stdSimplex n).vertex σ))
      ((Generators.pullback ρ.toSemiMap.toHom P).grade ((SemiBase.stdSimplex n).lastVertex σ))
      ((Generators.pullback ρ.toSemiMap.toHom P).action ((SemiBase.stdSimplex n).lastVertex σ))
      (1 - (m : ℤ)) (fun p q => twistedCoefficientAt ρ σ p q) := by
  have hne : ∀ p q, twistedCoefficientAt ρ σ p q ≠ 0 →
      Nonempty (ρ.pullbackDiagram.toFlowCategoryDiagram.X.space σ p q) := by
    intro p q h
    obtain ⟨ha, hc⟩ := at_ne ρ σ p q h
    unfold FModule.space
    rw [dif_pos ha]
    exact nonempty_of_ne ρ _ hc
  refine ⟨fun p q h => ?_, ?_, fun p M => ?_⟩
  · obtain ⟨ha, hc⟩ := at_ne ρ σ p q h
    have := vdim_of_ne ρ _ hc
    unfold FlowTriple.vdim at this
    dsimp only at this
    omega
  · obtain ⟨L, hL⟩ := (ρ.pullbackDiagram.finiteness m σ).2
    exact ⟨L, fun p q h => hL p q (hne p q h)⟩
  · refine ((ρ.pullbackDiagram.finiteness m σ).1 p
      (M - (Generators.pullback ρ.toSemiMap.toHom P).action _ p)).subset ?_
    rintro q ⟨h, hq⟩
    exact ⟨hne p q h, by linarith⟩

/-- `H`-invariance of the coefficients. -/
theorem at_act {m : ℕ} (σ : (SemiBase.stdSimplex n).cell m) (g : H)
    (p : (Generators.pullback ρ.toSemiMap.toHom P).gen ((SemiBase.stdSimplex n).vertex σ))
    (q : (Generators.pullback ρ.toSemiMap.toHom P).gen ((SemiBase.stdSimplex n).lastVertex σ)) :
    twistedCoefficientAt ρ σ (ρ.pullbackDiagram.gen.act _ g p)
        (ρ.pullbackDiagram.gen.act _ g q) = twistedCoefficientAt ρ σ p q := by
  have hiff : (0 < m ∨ (Generators.pullback ρ.toSemiMap.toHom P).action _
        (ρ.pullbackDiagram.gen.act _ g p) <
        (Generators.pullback ρ.toSemiMap.toHom P).action _ (ρ.pullbackDiagram.gen.act _ g q)) ↔
      (0 < m ∨ (Generators.pullback ρ.toSemiMap.toHom P).action _ p <
        (Generators.pullback ρ.toSemiMap.toHom P).action _ q) := by
    rw [ρ.pullbackDiagram.gen.action_act, ρ.pullbackDiagram.gen.action_act,
      add_lt_add_iff_left]
  unfold twistedCoefficientAt
  by_cases ha : 0 < m ∨ (Generators.pullback ρ.toSemiMap.toHom P).action _ p <
      (Generators.pullback ρ.toSemiMap.toHom P).action _ q
  · rw [dif_pos (hiff.2 ha), dif_pos ha]
    exact coef_act ρ g ⟨m, σ, p, q, ha⟩
  · rw [dif_neg (mt hiff.1 ha), dif_neg ha]

/-! ## The relation (7.6.1) on one flow triple -/

theorem flowSign_mul (k : ℕ) (g : ℤ) : flowSign 0 g * flowSign k g = (-1) ^ k := by
  unfold flowSign
  rcases Nat.even_or_odd k with hk | hk
  · rw [hk.neg_one_pow]
    obtain ⟨j, rfl⟩ := hk
    have : (((j + j : ℕ) : ℤ) + g) % 2 = (((0 : ℕ) : ℤ) + g) % 2 := by push_cast; omega
    rw [this]
    split_ifs <;> norm_num
  · rw [hk.neg_one_pow]
    obtain ⟨j, rfl⟩ := hk
    rcases Int.even_or_odd g with ⟨l, rfl⟩ | ⟨l, rfl⟩
    · rw [if_pos (by push_cast; omega), if_neg (by push_cast; omega)]
      norm_num
    · rw [if_neg (by push_cast; omega), if_pos (by push_cast; omega)]
      norm_num

/-- (7.6.1) for the coefficients of one flow triple `(σ, p, r)`: the products over all middle
vertices and generators equal the inner faces. -/
theorem coef_relation (t : FlowTriple (Generators.pullback ρ.toSemiMap.toHom P)) :
    (∑ k : Fin (t.n + 1), (-1 : R) ^ (k : ℕ) *
      ∑ᶠ q : (Generators.pullback ρ.toSemiMap.toHom P).gen
          ((SemiBase.stdSimplex n).vertexAt t.σ k),
        if h : (0 < k.val ∨ (Generators.pullback ρ.toSemiMap.toHom P).action _ t.p <
              (Generators.pullback ρ.toSemiMap.toHom P).action _ q) ∧
            (k.val < t.n ∨ (Generators.pullback ρ.toSemiMap.toHom P).action _ q <
              (Generators.pullback ρ.toSemiMap.toHom P).action _ t.q) then
          twistedCoefficient ρ (t.left k q h.1) * twistedCoefficient ρ (t.right k q h.2)
        else 0) =
      ∑ k ∈ Finset.Ico 1 t.n, (-1 : R) ^ k *
        (if h : 0 < k ∧ k < t.n then
          twistedCoefficient ρ (t.omit ⟨k, by omega⟩ h.1 h.2) else 0) := by
  have hd := cochainDegree_homogeneous (P := Generators.pullback ρ.toSemiMap.toHom P)
  by_cases hv : t.vdim = 1
  swap
  · have h1 : ∀ (k : Fin (t.n + 1)) (q : (Generators.pullback ρ.toSemiMap.toHom P).gen
          ((SemiBase.stdSimplex n).vertexAt t.σ k)),
        (if h : (0 < k.val ∨ (Generators.pullback ρ.toSemiMap.toHom P).action _ t.p <
              (Generators.pullback ρ.toSemiMap.toHom P).action _ q) ∧
            (k.val < t.n ∨ (Generators.pullback ρ.toSemiMap.toHom P).action _ q <
              (Generators.pullback ρ.toSemiMap.toHom P).action _ t.q) then
          twistedCoefficient ρ (t.left k q h.1) * twistedCoefficient ρ (t.right k q h.2)
        else 0) = 0 := by
      intro k q
      split_ifs with h
      · by_contra hne
        have hl := vdim_of_ne ρ _ (left_ne_zero_of_mul hne)
        have hr := vdim_of_ne ρ _ (right_ne_zero_of_mul hne)
        have := hd.prod t k q h.1 h.2
        unfold cochainDegree at this
        omega
      · rfl
    have h2 : ∀ k : ℕ, (if h : 0 < k ∧ k < t.n then
        twistedCoefficient ρ (t.omit ⟨k, by omega⟩ h.1 h.2) else 0) = 0 := by
      intro k
      split_ifs with h
      · by_contra hne
        have ho := vdim_of_ne ρ _ hne
        have := hd.face t ⟨k, by omega⟩ h.1 h.2
        unfold cochainDegree at this
        omega
      · rfl
    simp only [h1, h2, finsum_zero, mul_zero, Finset.sum_const_zero]
  have hm : cochainDegree t + 1 = 0 := by unfold cochainDegree; omega
  have hS : ∀ k : Fin (t.n + 1),
      evalL ρ t (cochainDegree t + 1) ((ρ.lamSystem.products t k.val).sum fun _ x => x) =
      ∑ᶠ q : (Generators.pullback ρ.toSemiMap.toHom P).gen
          ((SemiBase.stdSimplex n).vertexAt t.σ k),
        if h : (0 < k.val ∨ (Generators.pullback ρ.toSemiMap.toHom P).action _ t.p <
              (Generators.pullback ρ.toSemiMap.toHom P).action _ q) ∧
            (k.val < t.n ∨ (Generators.pullback ρ.toSemiMap.toHom P).action _ q <
              (Generators.pullback ρ.toSemiMap.toHom P).action _ t.q) then
          twistedCoefficient ρ (t.left k q h.1) * twistedCoefficient ρ (t.right k q h.2)
        else 0 := by
    intro k
    have hterm : ∀ q : (Generators.pullback ρ.toSemiMap.toHom P).gen
          ((SemiBase.stdSimplex n).vertexAt t.σ k),
        (if h : (0 < k.val ∨ (Generators.pullback ρ.toSemiMap.toHom P).action _ t.p <
              (Generators.pullback ρ.toSemiMap.toHom P).action _ q) ∧
            (k.val < t.n ∨ (Generators.pullback ρ.toSemiMap.toHom P).action _ q <
              (Generators.pullback ρ.toSemiMap.toHom P).action _ t.q) then
          twistedCoefficient ρ (t.left k q h.1) * twistedCoefficient ρ (t.right k q h.2)
        else 0) =
        evalL ρ t (cochainDegree t + 1) (ρ.lamSystem.products t k.val ⟨k.isLt, q⟩) := by
      intro q
      split_ifs with h
      · rw [ρ.lamSystem.products_eq hd t k q h.1 h.2,
          evalL_prod ρ t k q h.1 h.2 _ _ _ (hd.prod t k q h.1 h.2) hm, coef_eq, coef_eq]
        rfl
      · have : ρ.lamSystem.products t k.val ⟨k.isLt, q⟩ = 0 := by
          by_contra hne
          exact h (ρ.lamSystem.products_mem t k.val _ (Finsupp.mem_support_iff.mpr hne))
        rw [this, map_zero]
    let e : (Generators.pullback ρ.toSemiMap.toHom P).gen
          ((SemiBase.stdSimplex n).vertexAt t.σ k) ≃ Resolution.MiddleIndexR t k.val :=
      { toFun := fun q => ⟨k.isLt, q⟩
        invFun := fun i => i.2
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [finsum_congr hterm, Finsupp.sum, map_sum]
    refine Eq.symm (Eq.trans (finsum_comp_equiv e
      (f := fun i => evalL ρ t (cochainDegree t + 1) (ρ.lamSystem.products t k.val i))) ?_)
    refine finsum_eq_sum_of_support_subset _ fun i hi => ?_
    exact Finsupp.mem_support_iff.mpr fun h => hi (by
      show evalL ρ t (cochainDegree t + 1) (ρ.lamSystem.products t k.val i) = 0
      rw [h, map_zero])
  have hF : ∀ k ∈ Finset.Ico 1 t.n,
      evalL ρ t (cochainDegree t + 1) (ρ.lamSystem.faces t k) =
        (if h : 0 < k ∧ k < t.n then
          twistedCoefficient ρ (t.omit ⟨k, by omega⟩ h.1 h.2) else 0) := by
    intro k hk
    obtain ⟨h0, hn⟩ := Finset.mem_Ico.mp hk
    have h' : 0 < k ∧ k < t.n := ⟨h0, hn⟩
    rw [dif_pos h', ρ.lamSystem.faces_eq hd t ⟨k, by omega⟩ h0 hn, evalL_face,
      evalL_XIsoOfEq ρ _ (hd.face t ⟨k, by omega⟩ h0 hn), coef_eq]
    rfl
  have hb := congrArg (evalL ρ t (cochainDegree t + 1)) (ρ.lamSystem.boundary t)
  rw [evalL_d ρ t _ _ rfl] at hb
  unfold Resolution.systemBoundaryR at hb
  rw [map_sub, map_sum, map_sum] at hb
  simp only [map_zsmul, zsmul_eq_mul] at hb
  rw [Finset.sum_range (fun k => (flowSign k ((Generators.pullback ρ.toSemiMap.toHom P).grade _
      t.p) : R) * evalL ρ t (cochainDegree t + 1)
        ((ρ.lamSystem.products t k).sum fun _ x => x))] at hb
  have key : ∀ (k : ℕ) (g : ℤ) (x : R),
      (flowSign 0 g : R) * ((flowSign k g : R) * x) = (-1) ^ k * x := by
    intro k g x
    rw [← mul_assoc, ← Int.cast_mul, flowSign_mul]
    push_cast
    rfl
  have := congrArg ((flowSign 0 ((Generators.pullback ρ.toSemiMap.toHom P).grade _ t.p) : R)
    * ·) hb
  simp only [mul_zero, mul_sub, Finset.mul_sum, key] at this
  refine Eq.trans ?_ (Eq.trans (sub_eq_zero.mp this.symm) ?_)
  · exact Finset.sum_congr rfl fun k _ => by rw [hS k]
  · exact Finset.sum_congr rfl fun k hk => by rw [hF k hk]

end ImplicitAtlas.Full.FA.TwistedRelations
end

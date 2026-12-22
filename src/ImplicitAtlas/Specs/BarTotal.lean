import ImplicitAtlas.Specs.BarHorizontal

/-!
# The integer total complex of the homotopy colimit

Pardon, arXiv:1309.2370, Definition A.7.2, equation (A.7.1) (p. 128): for a homotopy diagram
`A_{s,t}` over a finite poset `S`,
`hocolim A_{s,t} = ⨁_{p ≥ 0} ⨁_{s₀ ≺ ⋯ ≺ s_p} A^{• + p}_{s₀,s_p}`, with differential (decreasing `p`)
given by the alternating sum of the maps forgetting one `s_i`, plus the internal differential.
Footnote 45: strictly increasing chains (non-degenerate simplices) are used, as in cards D21
(`BarFlag`, `barFace`, `barFaceMap`) and D22 (`BarColumn`, `barHorizontal`).

## What is defined

* `BarGraded F q`: the term of total degree `q`, `⨁ p : ℕ, BarColumn F p (q + p)`: in column `p` the
  internal degree is `q + p`.
* `barTotalIn F p q`: the inclusion of the column `p`.
* `barInternal F p a b`: the internal differential of the summands, from internal degree `a` to `b`.
* `barD F q : BarGraded F q →ₗ[ℚ] BarGraded F (q + 1)`: on column `p + 1` the horizontal differential
  `barHorizontal` (regraded: internal degree `q + (p+1) = (q+1) + p`) plus `(-1)^(p+1)` times the
  internal differential; on column `0` only the internal differential (sign `(-1)^0 = 1`).
* `barTotal F : CochainComplex (ModuleCat ℚ) ℤ`, with the terms `BarGraded F q`.

## What is proved

* `barD_sq`: `d ∘ d = 0`.  The horizontal square vanishes by `barHorizontal_sq` (D22); the
  internal square vanishes by `d ∘ d = 0` in each `A_{s,t}`; the mixed terms cancel because the
  horizontal differential is a chain map (the face maps are chain maps), together with the sign
  `(-1)^p` on the internal differential.
* `barTotal_zero`, `barTotal_succ`: the differential of the total complex on a summand.

The empty poset is allowed (all columns above `0` vanish; `BarFlag S 0` is empty), no map is required
to be a quasi-isomorphism.

## What is not asserted

Lemmas A.7.3 and A.7.4 (terminal object, invariance under quasi-isomorphism), functoriality and
the comparison with other models of the homotopy colimit are not part of this card.
-/

open CategoryTheory

noncomputable section
namespace ImplicitAtlas

open scoped Classical DirectSum

variable {S : Type} [PartialOrder S] [Fintype S] (F : HomDiagram S)

/-- The term of total degree `q`: in column `p` the internal degree is `q + p`. -/
abbrev BarGraded (q : ℤ) : Type := ⨁ p : ℕ, BarColumn F p (q + (p : ℤ))

/-- The inclusion of the column `p` into the term of total degree `q`. -/
def barTotalIn (p : ℕ) (q : ℤ) : BarColumn F p (q + (p : ℤ)) →ₗ[ℚ] BarGraded F q :=
  DirectSum.lof ℚ ℕ (fun r => BarColumn F r (q + (r : ℤ))) p

/-! ### The internal differential of a column -/

/-- The internal differential of the summands of a column, from internal degree `a` to `b`. -/
def barInternal (p : ℕ) (a b : ℤ) : BarColumn F p a →ₗ[ℚ] BarColumn F p b :=
  DirectSum.toModule ℚ (BarFlag S p) (BarColumn F p b) fun σ =>
    (barIn F p b σ).comp ((barTerm F σ).d a b).hom

theorem barInternal_in (p : ℕ) (a b : ℤ) (σ : BarFlag S p) (x : (barTerm F σ).X a) :
    barInternal F p a b (barIn F p a σ x) = barIn F p b σ ((barTerm F σ).d a b x) := by
  simp only [barInternal, barIn, DirectSum.toModule_lof, LinearMap.comp_apply]

theorem barInternal_sq (p : ℕ) (a b c : ℤ) (y : BarColumn F p a) :
    barInternal F p b c (barInternal F p a b y) = 0 := by
  have key : (barInternal F p b c).comp (barInternal F p a b) = 0 := by
    refine DirectSum.linearMap_ext ℚ fun σ => LinearMap.ext fun x => ?_
    show barInternal F p b c (barInternal F p a b (barIn F p a σ x)) = 0
    rw [barInternal_in, barInternal_in]
    have h0 : ((barTerm F σ).d b c) (((barTerm F σ).d a b) x) = 0 := by
      rw [← ModuleCat.comp_apply, HomologicalComplex.d_comp_d]
      rfl
    rw [h0, map_zero]
  exact LinearMap.congr_fun key y

theorem barFaceMap_comm {p : ℕ} (σ : BarFlag S (p + 1)) (i : Fin (p + 2)) (a b : ℤ)
    (y : (barTerm F σ).X a) :
    (barTerm F (barFace σ i)).d a b ((barFaceMap F σ i).f a y) =
      (barFaceMap F σ i).f b ((barTerm F σ).d a b y) := by
  rw [← ModuleCat.comp_apply, HomologicalComplex.Hom.comm, ModuleCat.comp_apply]

/-- The horizontal differential commutes with the internal one. -/
theorem barInternal_barHorizontal (p : ℕ) (a b : ℤ) (x : BarColumn F (p + 1) a) :
    barInternal F p a b (barHorizontal F p a x) =
      barHorizontal F p b (barInternal F (p + 1) a b x) := by
  have key : (barInternal F p a b).comp (barHorizontal F p a) =
      (barHorizontal F p b).comp (barInternal F (p + 1) a b) := by
    refine DirectSum.linearMap_ext ℚ fun σ => LinearMap.ext fun y => ?_
    show barInternal F p a b (barHorizontal F p a (barIn F (p + 1) a σ y)) =
      barHorizontal F p b (barInternal F (p + 1) a b (barIn F (p + 1) a σ y))
    rw [barHorizontal_in, barInternal_in, map_sum, barHorizontal_in]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, barInternal_in, barFaceMap_comm]
  exact LinearMap.congr_fun key x

/-! ### Regraded horizontal step -/

/-- The horizontal differential with an explicit identification of internal degrees. -/
def barHStep (p : ℕ) {a b : ℤ} (e : a = b) : BarColumn F (p + 1) a →ₗ[ℚ] BarColumn F p b := by
  subst e
  exact barHorizontal F p a

theorem barHStep_apply (p : ℕ) {a b : ℤ} (e : a = b) (x : BarColumn F (p + 1) a) :
    barHStep F p e x = cast (congrArg (BarColumn F p) e) (barHorizontal F p a x) := by
  subst e
  rfl

theorem barHStep_sq (p : ℕ) {a b c : ℤ} (e : a = b) (e' : b = c) (x : BarColumn F (p + 2) a) :
    barHStep F p e' (barHStep F (p + 1) e x) = 0 := by
  subst e
  subst e'
  exact barHorizontal_sq F p a x

theorem barInternal_barHStep (p : ℕ) {a b a' b' : ℤ} (e : a = b) (e' : a' = b')
    (x : BarColumn F (p + 1) a) :
    barInternal F p b b' (barHStep F p e x) = barHStep F p e' (barInternal F (p + 1) a a' x) := by
  subst e
  subst e'
  exact barInternal_barHorizontal F p a a' x

/-- Column degrees match: `q + (p + 1) = (q + 1) + p`. -/
theorem bar_succ_eq (q : ℤ) (p : ℕ) : q + ((p + 1 : ℕ) : ℤ) = q + 1 + (p : ℤ) := by omega

/-! ### The total differential -/

/-- The horizontal part, column by column. -/
def barHorComp (q : ℤ) : (p : ℕ) → BarColumn F p (q + (p : ℤ)) →ₗ[ℚ] BarGraded F (q + 1)
  | 0 => 0
  | p + 1 => (barTotalIn F p (q + 1)).comp (barHStep F p (bar_succ_eq q p))

/-- The internal part, column by column, with the sign `(-1)^p`. -/
def barVerComp (q : ℤ) (p : ℕ) : BarColumn F p (q + (p : ℤ)) →ₗ[ℚ] BarGraded F (q + 1) :=
  (barTotalIn F p (q + 1)).comp (((-1 : ℚ) ^ p) • barInternal F p (q + (p : ℤ)) (q + 1 + (p : ℤ)))

/-- The horizontal part of the total differential. -/
def barHor (q : ℤ) : BarGraded F q →ₗ[ℚ] BarGraded F (q + 1) :=
  DirectSum.toModule ℚ ℕ (BarGraded F (q + 1)) (barHorComp F q)

/-- The internal part of the total differential. -/
def barVer (q : ℤ) : BarGraded F q →ₗ[ℚ] BarGraded F (q + 1) :=
  DirectSum.toModule ℚ ℕ (BarGraded F (q + 1)) (barVerComp F q)

/-- The total differential. -/
def barD (q : ℤ) : BarGraded F q →ₗ[ℚ] BarGraded F (q + 1) := barHor F q + barVer F q

theorem barHor_in_zero (q : ℤ) (y : BarColumn F 0 (q + ((0 : ℕ) : ℤ))) :
    barHor F q (barTotalIn F 0 q y) = 0 := by
  simp only [barHor, barTotalIn, DirectSum.toModule_lof]
  rfl

theorem barHor_in_succ (q : ℤ) (p : ℕ) (y : BarColumn F (p + 1) (q + ((p + 1 : ℕ) : ℤ))) :
    barHor F q (barTotalIn F (p + 1) q y) =
      barTotalIn F p (q + 1) (barHStep F p (bar_succ_eq q p) y) := by
  simp only [barHor, barTotalIn, DirectSum.toModule_lof]
  rfl

theorem barVer_in (q : ℤ) (p : ℕ) (y : BarColumn F p (q + (p : ℤ))) :
    barVer F q (barTotalIn F p q y) =
      ((-1 : ℚ) ^ p) • barTotalIn F p (q + 1)
        (barInternal F p (q + (p : ℤ)) (q + 1 + (p : ℤ)) y) := by
  simp only [barVer, barTotalIn, DirectSum.toModule_lof]
  simp [barVerComp, barTotalIn]

theorem barHor_hor (q : ℤ) (x : BarGraded F q) :
    barHor F (q + 1) (barHor F q x) = 0 := by
  have key : (barHor F (q + 1)).comp (barHor F q) = 0 := by
    refine DirectSum.linearMap_ext ℚ fun p => LinearMap.ext fun y => ?_
    show barHor F (q + 1) (barHor F q (barTotalIn F p q y)) = 0
    cases p with
    | zero => rw [barHor_in_zero, map_zero]
    | succ p =>
      rw [barHor_in_succ]
      cases p with
      | zero => rw [barHor_in_zero]
      | succ p => rw [barHor_in_succ, barHStep_sq, map_zero]
  exact LinearMap.congr_fun key x

theorem barVer_ver (q : ℤ) (x : BarGraded F q) :
    barVer F (q + 1) (barVer F q x) = 0 := by
  have key : (barVer F (q + 1)).comp (barVer F q) = 0 := by
    refine DirectSum.linearMap_ext ℚ fun p => LinearMap.ext fun y => ?_
    show barVer F (q + 1) (barVer F q (barTotalIn F p q y)) = 0
    rw [barVer_in, map_smul, barVer_in, barInternal_sq, map_zero, smul_zero, smul_zero]
  exact LinearMap.congr_fun key x

theorem barHor_ver (q : ℤ) (x : BarGraded F q) :
    barHor F (q + 1) (barVer F q x) + barVer F (q + 1) (barHor F q x) = 0 := by
  have key : (barHor F (q + 1)).comp (barVer F q) + (barVer F (q + 1)).comp (barHor F q) = 0 := by
    refine DirectSum.linearMap_ext ℚ fun p => LinearMap.ext fun y => ?_
    show barHor F (q + 1) (barVer F q (barTotalIn F p q y)) +
      barVer F (q + 1) (barHor F q (barTotalIn F p q y)) = 0
    cases p with
    | zero => rw [barVer_in, map_smul, barHor_in_zero, barHor_in_zero, smul_zero, map_zero, add_zero]
    | succ p =>
      rw [barVer_in, map_smul, barHor_in_succ, barHor_in_succ, barVer_in,
        barInternal_barHStep F p (bar_succ_eq q p) (bar_succ_eq (q + 1) p),
        ← add_smul]
      have h : ((-1 : ℚ) ^ (p + 1) + (-1 : ℚ) ^ p) = 0 := by ring
      rw [h, zero_smul]
  exact LinearMap.congr_fun key x

theorem barD_sq (q : ℤ) (x : BarGraded F q) : barD F (q + 1) (barD F q x) = 0 := by
  have h := barHor_ver F q x
  simp only [barD, LinearMap.add_apply, map_add, barHor_hor, barVer_ver, zero_add, add_zero]
  exact (add_comm _ _).trans h

/-- The total complex of the homotopy colimit of a diagram `F : S ⥤ Ch(ℚ)` over a finite
poset: degree `q` is the direct sum of the columns `p ↦ (barTerm F σ).X (q + p)`. -/
def barTotal : CochainComplex (ModuleCat.{0} ℚ) ℤ :=
  CochainComplex.of (fun q => ModuleCat.of ℚ (BarGraded F q))
    (fun q => ModuleCat.ofHom (barD F q))
    (by
      intro q
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      exact barD_sq F q x)

theorem barTotal_d (q : ℤ) : (barTotal F).d q (q + 1) = ModuleCat.ofHom (barD F q) :=
  CochainComplex.of_d _ _ _ q

theorem barTotal_zero (q : ℤ) (σ : BarFlag S 0) (x : (barTerm F σ).X (q + ((0 : ℕ) : ℤ))) :
    (barTotal F).d q (q + 1) (barTotalIn F 0 q (barIn F 0 _ σ x)) =
      barTotalIn F 0 (q + 1) (barIn F 0 _ σ
        ((barTerm F σ).d (q + ((0 : ℕ) : ℤ)) (q + 1 + ((0 : ℕ) : ℤ)) x)) := by
  rw [barTotal_d]
  show barD F q _ = _
  rw [barD, LinearMap.add_apply, barHor_in_zero, barVer_in, barInternal_in, pow_zero, one_smul,
    zero_add]

theorem barTotal_succ (q : ℤ) (p : ℕ) (σ : BarFlag S (p + 1))
    (x : (barTerm F σ).X (q + ((p + 1 : ℕ) : ℤ))) :
    (barTotal F).d q (q + 1) (barTotalIn F (p + 1) q (barIn F (p + 1) _ σ x)) =
      barTotalIn F p (q + 1)
        (cast (congrArg (BarColumn F p)
          (show q + ((p + 1 : ℕ) : ℤ) = q + 1 + (p : ℤ) by omega))
          (barHorizontal F p _ (barIn F (p + 1) _ σ x))) +
      ((-1 : ℚ) ^ (p + 1)) • barTotalIn F (p + 1) (q + 1)
        (barIn F (p + 1) _ σ ((barTerm F σ).d (q + ((p + 1 : ℕ) : ℤ))
          (q + 1 + ((p + 1 : ℕ) : ℤ)) x)) := by
  rw [barTotal_d]
  show barD F q _ = _
  rw [barD, LinearMap.add_apply, barHor_in_succ, barVer_in, barInternal_in, barHStep_apply]

end ImplicitAtlas
end

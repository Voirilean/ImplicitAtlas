/-
The coefficient of the product map `prodMap (x ⊗ y)` on the image of a lattice path flag.
(XT3_FLOER_AUG_BDRY_PROD)
-/
import ImplicitAtlas.Impl.Full.FA.AugBoundaryProd.ProdSupp
import ImplicitAtlas.Impl.Full.FA.AugBoundaryProd.ProdStrata

open CategoryTheory
open scoped DirectSum Classical TensorProduct

noncomputable section

namespace ImplicitAtlas.Full.FA.AugBoundaryProd

open ImplicitAtlas.Full.HA ImplicitAtlas.Full.FA.AugmentedFlow
open ImplicitAtlas.Full.VA.StratumTotal (flagShift)

set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 400000

variable {R : Type} [CommRing R]

section Maps

variable {S : Type} [PartialOrder S] [Fintype S]

theorem flagComp_flagSumMap {F G : Diagram R S} (u : DiagramHom F G) (n : ℕ) (ρ : BarFlag S n)
    (q : ℤ) (x : flagSum F q) :
    flagComp G n ρ q (flagSumMap u q x) =
      ((u.app (ρ 0) (ρ (Fin.last n)) (ρ.monotone (Fin.zero_le _))).f (q + (n : ℤ))).hom
        (flagComp F n ρ q x) := by
  induction x using flagSum_induction' F with
  | zero => simp only [map_zero]
  | add a b ha hb => simp only [map_add, ha, hb]
  | gen p σ a =>
    rw [flagSumMap_in, flagColumnMap_in]
    by_cases h : ∃ e : p = n, HEq σ ρ
    · obtain ⟨rfl, h⟩ := h
      obtain rfl := eq_of_heq h
      rw [flagComp_self, flagComp_self]
    · rw [flagComp_ne G n ρ q p σ _ (fun e hh => h ⟨e, hh⟩),
        flagComp_ne F n ρ q p σ _ (fun e hh => h ⟨e, hh⟩), map_zero]

theorem flagComp_flagShift (F G : Diagram R S) (k : ℤ)
    (f : ∀ (a b : S) (h : a ≤ b) (m m' : ℤ), m' = m + k →
      ((F.obj a b h).X m →ₗ[R] (G.obj a b h).X m'))
    (q q' : ℤ) (hq : q' = q + k) (n : ℕ) (ρ : BarFlag S n) (x : flagSum F q) :
    flagComp G n ρ q' (flagShift F G k f q q' hq x) =
      f (ρ 0) (ρ (Fin.last n)) (ρ.monotone (Fin.zero_le _)) (q + (n : ℤ)) (q' + (n : ℤ))
        (by omega) (flagComp F n ρ q x) := by
  induction x using flagSum_induction' F with
  | zero => simp only [map_zero]
  | add a b ha hb => simp only [map_add, ha, hb]
  | gen p σ a =>
    have e : flagShift F G k f q q' hq (flagSumIn F p q (flagIn F p (q + (p : ℤ)) σ a)) =
        flagSumIn G p q' (flagIn G p (q' + (p : ℤ)) σ
          (f (σ 0) (σ (Fin.last p)) (σ.monotone (Fin.zero_le _)) (q + (p : ℤ)) (q' + (p : ℤ))
            (by omega) a)) := by
      simp only [flagShift, flagSumIn, flagIn, DirectSum.toModule_lof, LinearMap.comp_apply]
      try rfl
    rw [e]
    by_cases h : ∃ e : p = n, HEq σ ρ
    · obtain ⟨rfl, h⟩ := h
      obtain rfl := eq_of_heq h
      rw [flagComp_self, flagComp_self]
    · rw [flagComp_ne G n ρ q' p σ _ (fun e hh => h ⟨e, hh⟩),
        flagComp_ne F n ρ q p σ _ (fun e hh => h ⟨e, hh⟩), map_zero]

theorem flagComp_reindexSum {T : Type} [PartialOrder T] [Fintype T] (φ : S → T)
    (hφ : StrictMono φ) (hinj : Function.Injective φ) (G : Diagram R T) (n : ℕ)
    (ρ : BarFlag S n) (q : ℤ) (x : flagSum (comapDiagram φ hφ G) q) :
    flagComp G n (pushFlag φ hφ ρ) q (reindexSum φ hφ G q x) =
      flagComp (comapDiagram φ hφ G) n ρ q x := by
  induction x using flagSum_induction' (comapDiagram φ hφ G) with
  | zero => simp only [map_zero]
  | add a b ha hb =>
    simp only [map_add, ha, hb]
  | gen p σ a =>
    rw [reindexSum_in, reindexColumn_in]
    by_cases h : ∃ e : p = n, HEq σ ρ
    · obtain ⟨rfl, h⟩ := h
      obtain rfl := eq_of_heq h
      exact (flagComp_self G p (pushFlag φ hφ σ) q
          (show (flagValue G (pushFlag φ hφ σ)).X (q + (p : ℤ)) from a)).trans
        (flagComp_self (comapDiagram φ hφ G) p σ q a).symm
    · rw [flagComp_ne (comapDiagram φ hφ G) n ρ q p σ _ (fun e hh => h ⟨e, hh⟩)]
      refine flagComp_ne G n (pushFlag φ hφ ρ) q p (pushFlag φ hφ σ) a (fun e hh => h ?_)
      subst e
      refine ⟨rfl, heq_of_eq (DFunLike.ext _ _ fun i => hinj ?_)⟩
      exact DFunLike.congr_fun (eq_of_heq hh) i

theorem comp4_f_apply {K0 K1 K2 K3 K4 : ComplexOf R} (f1 : K0 ⟶ K1) (f2 : K1 ⟶ K2)
    (f3 : K2 ⟶ K3) (f4 : K3 ⟶ K4) (n : ℤ) (x : K0.X n) :
    ((f1 ≫ f2 ≫ f3 ≫ f4).f n).hom x =
      (f4.f n).hom ((f3.f n).hom ((f2.f n).hom ((f1.f n).hom x))) := rfl

theorem totalMap_f_apply {F G : Diagram R S} (u : DiagramHom F G) (n : ℤ) (z : flagSum F n) :
    ((totalMap u).f n).hom z = flagSumMap u n z := rfl

theorem reindexTotal_f_apply {T : Type} [PartialOrder T] [Fintype T] (φ : S → T)
    (hφ : StrictMono φ) (G : Diagram R T) (n : ℤ) (z : flagSum (comapDiagram φ hφ G) n) :
    ((reindexTotal φ hφ G).f n).hom z = reindexSum φ hφ G n z := rfl

theorem totalShift_f_apply (k : ℤ) (G : Diagram R S) (n : ℤ) (z : flagSum (shiftDiagram k G) n) :
    ((totalShift k G).f n).hom z =
      flagShift (shiftDiagram k G) G (-k)
        (fun a b h m m' e => castX (G.obj a b h) (show m - k = m' by omega)) n (n - k)
        (by omega) z := rfl

end Maps

section Prod

open ImplicitAtlas.Full.FA ImplicitAtlas.Full.VA

variable {Z : SemiBase.{0}} {P : Generators.{0, 0} Z} {D : FlowCategoryDiagram Z P}
  {A : CornerAtlas D} [∀ t, Finite (A.index t)] {R : Type} [CommRing R]
  {data : AugmentationData A R}

theorem prodStratum_injective {T X Y : FlowTriple P} (d : ProdDatum T X Y) :
    Function.Injective (fun p : D.X.Strata X × D.X.Strata Y => prodStratum D.X d p.1 p.2) := by
  intro a b h
  have h1 := le_of_prodStratum_le D.X d _ _ _ _ (le_of_eq h)
  have h2 := le_of_prodStratum_le D.X d _ _ _ _ (le_of_eq h.symm)
  exact Prod.ext (le_antisymm h1.1 h2.1) (le_antisymm h1.2 h2.2)

variable {T X Y : FlowTriple P} {d : ProdDatum T X Y}
  {pin : ProductInput data d} (hp : ProductCoherent pin)
  (cohX : Coherent data X) (cohY : Coherent data Y) (cohT : Coherent data T)

/-- The coefficient of `prodMap (x ⊗ y)` on the image of the lattice path flag is the
Eilenberg–Zilber term followed by the product map of that flag. -/
theorem flagComp_prodMap (hez : HA.EZCommutes (relDiag cohX) (relDiag cohY))
    (n i j : ℤ) (hij : i + j = n) {p q : ℕ} (π : LatticePath p q)
    (α : BarFlag (D.X.Strata X) p) (β : BarFlag (D.X.Strata Y) q)
    (x : flagSum (relDiag cohX) i) (y : flagSum (relDiag cohY) j) :
    flagComp (bdDiag cohT) (p + q)
        (pushFlag _ (prodStratum_strictMono d) (π.flag α β)) (n - -1)
        (((prodMap hp cohX cohY cohT hez).f n).hom
          (tensorIn (augRel cohX) (augRel cohY) n i j hij (x ⊗ₜ[R] y))) =
      castX ((bdDiag cohT).obj
          (pushFlag _ (prodStratum_strictMono d) (π.flag α β) 0)
          (pushFlag _ (prodStratum_strictMono d) (π.flag α β) (Fin.last _))
          ((pushFlag _ (prodStratum_strictMono d) (π.flag α β)).monotone (Fin.zero_le _)))
        (show (n + ((p + q : ℕ) : ℤ)) - -1 = (n - -1) + ((p + q : ℕ) : ℤ) by omega)
        ((((prodHom hp cohX cohY cohT).app (π.flag α β 0) (π.flag α β (Fin.last _))
            ((π.flag α β).monotone (Fin.zero_le _))).f (n + ((p + q : ℕ) : ℤ))).hom
          ((exchangeSign R (parityOf i) (parityOf (q : ℤ)) * (-1 : R) ^ π.invCount) •
            ((π.embed (relDiag cohX) (relDiag cohY) α β).f (n + ((p + q : ℕ) : ℤ))).hom
              (tensorIn (flagValue (relDiag cohX) α) (flagValue (relDiag cohY) β)
                (n + ((p + q : ℕ) : ℤ)) (i + (p : ℤ)) (j + (q : ℤ)) (by omega)
                (flagComp (relDiag cohX) p α i x ⊗ₜ[R] flagComp (relDiag cohY) q β j y)))) := by
  have h1 : ((ezArrow hez).f n).hom
      (tensorIn (augRel cohX) (augRel cohY) n i j hij (x ⊗ₜ[R] y)) =
      ezBilin (relDiag cohX) (relDiag cohY) n i j hij x y :=
    ezArrow_tensorIn _ _ hez n i j hij x y
  have h0 : ((prodMap hp cohX cohY cohT hez).f n).hom
        (tensorIn (augRel cohX) (augRel cohY) n i j hij (x ⊗ₜ[R] y)) =
      flagShift (shiftDiagram (-1) (bdDiag cohT)) (bdDiag cohT) (- -1)
        (fun a b h m m' e => castX ((bdDiag cohT).obj a b h) (show m - -1 = m' by omega))
        n (n - -1) (by omega)
        (reindexSum _ (prodStratum_strictMono d) (shiftDiagram (-1) (bdDiag cohT)) n
          (flagSumMap (prodHom hp cohX cohY cohT) n
            (ezBilin (relDiag cohX) (relDiag cohY) n i j hij x y))) := by
    unfold prodMap
    simp only [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply]
    rw [h1, totalMap_f_apply, reindexTotal_f_apply, totalShift_f_apply]
  rw [h0]
  refine (flagComp_flagShift _ _ _ _ _ _ _ _ _ _).trans ?_
  refine congrArg _ ?_
  refine (flagComp_reindexSum _ (prodStratum_strictMono d) (prodStratum_injective d)
    (shiftDiagram (-1) (bdDiag cohT)) (p + q) (π.flag α β) n _).trans ?_
  refine (flagComp_flagSumMap _ _ _ _ _).trans ?_
  rw [flagComp_ezBilin (relDiag cohX) (relDiag cohY) n i j hij π α β x y]

end Prod

end ImplicitAtlas.Full.FA.AugBoundaryProd
end

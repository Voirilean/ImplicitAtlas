import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.Extend.Enlarge

/-!
Unit and composition laws of the enlargement maps of partial virtual cochains, for arbitrary
maps of atlases onto subatlases whose maps of deformation spaces, coordinates and top classes
are compatible.
-/

open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct DirectSum Classical
noncomputable section
namespace ImplicitAtlas.Full.FA.AugmentedCoherence.Enlarge
open ImplicitAtlas.Full.HA
open ImplicitAtlas.Full.VA
open ImplicitAtlas.Full.VA.ExteriorDual
open ImplicitAtlas.Full.FA.CycleProduct
open ImplicitAtlas.Full.FA.AugmentedFlow
open ImplicitAtlas.Full.FA.AugmentedCoherence

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 1000000

variable (R : Type) [CommRing R]

section Unit

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ} (P : GA.Atlas X ι d)
  {S : Set ι} [Fintype ↥S] {g : GA.RestrictionValid P S} (φ : AtlasMap P (P.restrict S g))

/-- Enlargement along a map of atlases which adds no coordinates and is the identity on the
deformation spaces, with the unit cycle, is the identity. -/
theorem enlMap_self
    (hJ : (Finset.univ \ GA.upSet S Finset.univ : Finset ι) = ∅)
    (zc : (vectorMinus R P.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι)).X 0)
    (hz : topVal R P.lab _ zc =
      castTop R (dim_empty P.lab _ hJ) (unitTop R (finrank_empty P.lab _ hJ)))
    (hI : ∀ I : Finset ι, enlI φ I = I)
    (hΦ : ∀ e : GA.E P.lab Finset.univ, enlΦ φ (e, 0) = e)
    (hg : ∀ (I J : Finset ι) (ee : I ⊆ J) (y : ↥(deform P I J)),
      HEq (enlG φ I J ee (y, 0)).val y.val)
    (I J : Finset ι) (ee : I ⊆ J) (m : ℤ)
    (y : ((partialRel P R I J).obj (fullSupport X)).X m) :
    HEq (enlMap R φ zc I J ee m y) y := by
  by_cases hm : d + (GA.dimE P.lab Finset.univ : ℤ) < m
  · have y0 : y = 0 := pcv_zero R P I J m hm y
    rw [y0]
    refine (heq_of_eq (enlMap_zero R φ zc I J ee m)).trans ?_
    exact heq_zero R P I J (hI I) (hI J) m
  obtain ⟨p₀, h0⟩ : ∃ p₀ : ℕ, d + (GA.dimE P.lab Finset.univ : ℤ) - (p₀ : ℤ) = m :=
    ⟨(d + (GA.dimE P.lab Finset.univ : ℤ) - m).toNat, by omega⟩
  have hq : GA.dimE P.lab (Finset.univ \ GA.upSet S Finset.univ : Finset ι) = 0 :=
    (dim_empty P.lab _ hJ).symm
  set i : C(↥(deform P I J), ↥(deform P (enlI φ I) (enlI φ J))) :=
    (enlG φ I J ee).comp ⟨fun y => (y, 0), continuous_id.prod_mk continuous_const⟩ with hi
  have hiZ : Set.MapsTo i (supp P I J (fullSupport X))ᶜ
      (supp P (enlI φ I) (enlI φ J) (fullSupport X))ᶜ :=
    fun y hy => enlG_mapsTo φ I J ee (Or.inl ⟨hy, trivial⟩)
  refine heq_of_pcv R P I J (hI I) (hI J) m p₀ h0 _ _ ?_
  rw [pcv_enlMap R φ zc I J ee m p₀ p₀ h0 h0 (by omega) (by omega) y, hz,
    gten_castUnit R (E := GA.E P.lab Finset.univ) (E₁ := GA.E P.lab Finset.univ)
      (finrank_empty P.lab _ hJ) _ (dim_empty P.lab _ hJ) (enlG φ I J ee) (enlG_mapsTo φ I J ee)
      i (fun _ => rfl) hiZ (enlΦ φ) (ContinuousLinearEquiv.refl ℝ _) hΦ,
    dualTr_id R (ContinuousLinearEquiv.refl ℝ (GA.E P.lab Finset.univ)) (fun _ => rfl)]
  exact map_heq R P I J (hI I) (hI J) i hiZ (fun y => hg I J ee y) p₀ _

end Unit

section Comp

variable {X Y W : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
  [TopologicalSpace W] [CompactSpace W] [T2Space W]
  {ι κ μ : Type} [DecidableEq ι] [Fintype ι] [DecidableEq κ] [Fintype κ]
  [DecidableEq μ] [Fintype μ] {d e f : ℤ}
  {P : GA.Atlas X ι d} {Q : GA.Atlas Y κ e} {T : GA.Atlas W μ f}
  {S : Set κ} [Fintype ↥S] {g : GA.RestrictionValid Q S}
  {S' : Set μ} [Fintype ↥S'] {g' : GA.RestrictionValid T S'}
  {S'' : Set μ} [Fintype ↥S''] {g'' : GA.RestrictionValid T S''}
  (φ₁ : AtlasMap P (Q.restrict S g)) (φ₂ : AtlasMap Q (T.restrict S' g'))
  (φ₃ : AtlasMap P (T.restrict S'' g''))

/-- Two successive enlargements are the enlargement along the composite, when the maps of
deformation spaces, the obstruction coordinates and the cycles compose. -/
theorem enlMap_comp
    (z₁ : (vectorMinus R Q.lab (Finset.univ \ GA.upSet S Finset.univ : Finset κ)).X 0)
    (z₂ : (vectorMinus R T.lab (Finset.univ \ GA.upSet S' Finset.univ : Finset μ)).X 0)
    (z₃ : (vectorMinus R T.lab (Finset.univ \ GA.upSet S'' Finset.univ : Finset μ)).X 0)
    (hI : ∀ I : Finset ι, enlI φ₂ (enlI φ₁ I) = enlI φ₃ I)
    (Ψ : (GA.E Q.lab (Finset.univ \ GA.upSet S Finset.univ : Finset κ) ×
        GA.E T.lab (Finset.univ \ GA.upSet S' Finset.univ : Finset μ))
      ≃L[ℝ] GA.E T.lab (Finset.univ \ GA.upSet S'' Finset.univ : Finset μ))
    (htop : ∀ ed : GA.dimE Q.lab (Finset.univ \ GA.upSet S Finset.univ : Finset κ) +
          GA.dimE T.lab (Finset.univ \ GA.upSet S' Finset.univ : Finset μ) =
          GA.dimE T.lab (Finset.univ \ GA.upSet S'' Finset.univ : Finset μ),
      tprod R Ψ ed ed (finrank_obstruction _ _) (finrank_obstruction _ _)
          (topVal R _ _ z₁) (topVal R _ _ z₂) = topVal R _ _ z₃)
    (hΦ : ∀ u a b, enlΦ φ₂ (enlΦ φ₁ (u, a), b) = enlΦ φ₃ (u, Ψ (a, b)))
    (hg : ∀ (I J : Finset ι) (ee : I ⊆ J) (ee' : enlI φ₁ I ⊆ enlI φ₁ J)
      (y : ↥(deform P I J))
      (a : GA.E Q.lab (Finset.univ \ GA.upSet S Finset.univ : Finset κ))
      (b : GA.E T.lab (Finset.univ \ GA.upSet S' Finset.univ : Finset μ)),
      HEq (enlG φ₂ (enlI φ₁ I) (enlI φ₁ J) ee' (enlG φ₁ I J ee (y, a), b)).val
        (enlG φ₃ I J ee (y, Ψ (a, b))).val)
    (I J : Finset ι) (ee : I ⊆ J) (ee' : enlI φ₁ I ⊆ enlI φ₁ J) (m : ℤ)
    (y : ((partialRel P R I J).obj (fullSupport X)).X m) :
    HEq (enlMap R φ₂ z₂ (enlI φ₁ I) (enlI φ₁ J) ee' m (enlMap R φ₁ z₁ I J ee m y))
      (enlMap R φ₃ z₃ I J ee m y) := by
  have n₁ : GA.dimE P.lab Finset.univ +
      GA.dimE Q.lab (Finset.univ \ GA.upSet S Finset.univ : Finset κ) =
      GA.dimE Q.lab Finset.univ := dim_of_coords (L := P.lab) (I := Finset.univ) (M := Q.lab) (K := Finset.univ)
      (enlΦ φ₁) (finrank_obstruction Q.lab (Finset.univ \ GA.upSet S Finset.univ : Finset κ))
  have n₂ : GA.dimE Q.lab Finset.univ +
      GA.dimE T.lab (Finset.univ \ GA.upSet S' Finset.univ : Finset μ) =
      GA.dimE T.lab Finset.univ := dim_of_coords (L := Q.lab) (I := Finset.univ) (M := T.lab) (K := Finset.univ)
      (enlΦ φ₂) (finrank_obstruction T.lab (Finset.univ \ GA.upSet S' Finset.univ : Finset μ))
  have n₃ : GA.dimE P.lab Finset.univ +
      GA.dimE T.lab (Finset.univ \ GA.upSet S'' Finset.univ : Finset μ) =
      GA.dimE T.lab Finset.univ := dim_of_coords (L := P.lab) (I := Finset.univ) (M := T.lab) (K := Finset.univ)
      (enlΦ φ₃) (finrank_obstruction T.lab (Finset.univ \ GA.upSet S'' Finset.univ : Finset μ))
  have ed : GA.dimE Q.lab (Finset.univ \ GA.upSet S Finset.univ : Finset κ) +
      GA.dimE T.lab (Finset.univ \ GA.upSet S' Finset.univ : Finset μ) =
      GA.dimE T.lab (Finset.univ \ GA.upSet S'' Finset.univ : Finset μ) := by omega
  by_cases hm : d + (GA.dimE P.lab Finset.univ : ℤ) < m
  · have y0 : y = 0 := pcv_zero R P I J m hm y
    rw [y0, enlMap_zero, enlMap_zero, enlMap_zero]
    exact heq_zero R T (enlI φ₃ I) (enlI φ₃ J) (hI I) (hI J) m
  obtain ⟨p₀, h0⟩ : ∃ p₀ : ℕ, d + (GA.dimE P.lab Finset.univ : ℤ) - (p₀ : ℤ) = m :=
    ⟨(d + (GA.dimE P.lab Finset.univ : ℤ) - m).toNat, by omega⟩
  have dd₁ : d = e := φ₁.dim_eq
  have dd₂ : e = f := φ₂.dim_eq
  have h1 : e + (GA.dimE Q.lab Finset.univ : ℤ) -
      ((p₀ + GA.dimE Q.lab (Finset.univ \ GA.upSet S Finset.univ : Finset κ) : ℕ) : ℤ) = m := by
    omega
  have h2 : f + (GA.dimE T.lab Finset.univ : ℤ) -
      ((p₀ + GA.dimE Q.lab (Finset.univ \ GA.upSet S Finset.univ : Finset κ) +
        GA.dimE T.lab (Finset.univ \ GA.upSet S' Finset.univ : Finset μ) : ℕ) : ℤ) = m := by
    omega
  refine heq_of_pcv R T (enlI φ₃ I) (enlI φ₃ J) (hI I) (hI J) m _ h2 _ _ ?_
  rw [pcv_enlMap R φ₂ z₂ (enlI φ₁ I) (enlI φ₁ J) ee' m _ _ h1 h2 rfl n₂,
    pcv_enlMap R φ₁ z₁ I J ee m p₀ _ h0 h1 rfl n₁ y,
    pcv_enlMap R φ₃ z₃ I J ee m p₀ _ h0 h2 (by omega) n₃ y]
  set g₁ := enlG φ₁ I J ee with hg₁
  set g₂ := enlG φ₂ (enlI φ₁ I) (enlI φ₁ J) ee' with hg₂
  set k : C(↥(deform P I J) × GA.E T.lab (Finset.univ \ GA.upSet S'' Finset.univ : Finset μ),
      ↥(deform Q (enlI φ₁ I) (enlI φ₁ J)) ×
        GA.E T.lab (Finset.univ \ GA.upSet S' Finset.univ : Finset μ)) :=
    ⟨fun w => (g₁ (w.1, (Ψ.symm w.2).1), (Ψ.symm w.2).2),
      (g₁.continuous.comp (continuous_fst.prod_mk
        (continuous_fst.comp (Ψ.symm.continuous.comp continuous_snd)))).prod_mk
        (continuous_snd.comp (Ψ.symm.continuous.comp continuous_snd))⟩ with hk
  have hg₃' : Set.MapsTo (g₂.comp k) (relativeShuffleSet (supp P I J (fullSupport X))ᶜ
        ({0}ᶜ : Set (GA.E T.lab (Finset.univ \ GA.upSet S'' Finset.univ : Finset μ))))
      (supp T (enlI φ₂ (enlI φ₁ I)) (enlI φ₂ (enlI φ₁ J)) (fullSupport W))ᶜ := by
    intro w hw
    refine enlG_mapsTo φ₂ (enlI φ₁ I) (enlI φ₁ J) ee' ?_
    rcases hw with hw | hw
    · exact Or.inl ⟨enlG_mapsTo φ₁ I J ee (Or.inl ⟨hw.1, trivial⟩), trivial⟩
    · by_cases c : (Ψ.symm w.2).2 = 0
      · refine Or.inl ⟨enlG_mapsTo φ₁ I J ee (Or.inr ⟨trivial, fun c' => hw.2 ?_⟩), trivial⟩
        have : Ψ.symm w.2 = 0 := Prod.ext c' c
        have := congrArg Ψ this
        rw [Ψ.apply_symm_apply, map_zero] at this
        exact this
      · exact Or.inr ⟨trivial, c⟩
  have assoc := gten_assoc R (E := GA.E P.lab Finset.univ) (E₁ := GA.E Q.lab Finset.univ)
    (E₂ := GA.E T.lab Finset.univ)
    (F := GA.E Q.lab (Finset.univ \ GA.upSet S Finset.univ : Finset κ))
    (H := GA.E T.lab (Finset.univ \ GA.upSet S' Finset.univ : Finset μ))
    (G := GA.E T.lab (Finset.univ \ GA.upSet S'' Finset.univ : Finset μ))
    g₁ (enlG_mapsTo φ₁ I J ee) g₂ (enlG_mapsTo φ₂ (enlI φ₁ I) (enlI φ₁ J) ee') (g₂.comp k)
    hg₃' Ψ (fun y a b => by
      change _ = g₂ (g₁ (y, (Ψ.symm (Ψ (a, b))).1), (Ψ.symm (Ψ (a, b))).2)
      rw [Ψ.symm_apply_apply]) (enlΦ φ₁) (enlΦ φ₂) (enlΦ φ₃) hΦ
    (p := p₀) (q := GA.dimE Q.lab (Finset.univ \ GA.upSet S Finset.univ : Finset κ))
    (r := GA.dimE T.lab (Finset.univ \ GA.upSet S' Finset.univ : Finset μ))
    (s := p₀ + GA.dimE Q.lab (Finset.univ \ GA.upSet S Finset.univ : Finset κ))
    (t := GA.dimE T.lab (Finset.univ \ GA.upSet S'' Finset.univ : Finset μ))
    (n := p₀ + GA.dimE Q.lab (Finset.univ \ GA.upSet S Finset.univ : Finset κ) +
      GA.dimE T.lab (Finset.univ \ GA.upSet S' Finset.univ : Finset μ))
    rfl rfl ed (by omega) n₁ n₂ ed n₃ (finrank_obstruction P.lab Finset.univ)
    (finrank_obstruction Q.lab (Finset.univ \ GA.upSet S Finset.univ : Finset κ))
    (finrank_obstruction T.lab (Finset.univ \ GA.upSet S' Finset.univ : Finset μ)) (finrank_obstruction Q.lab Finset.univ)
    (finrank_obstruction T.lab (Finset.univ \ GA.upSet S'' Finset.univ : Finset μ))
    (pcv R P I J m p₀ h0 y) (topVal R _ _ z₁) (topVal R _ _ z₂)
  refine (heq_of_eq (assoc.trans (congrArg (gten R (E := GA.E P.lab Finset.univ)
    (E₁ := GA.E T.lab Finset.univ) (g₂.comp k) hg₃' (enlΦ φ₃) _ n₃ (finrank_obstruction P.lab Finset.univ)
    (finrank_obstruction T.lab (Finset.univ \ GA.upSet S'' Finset.univ : Finset μ)) _) (htop ed)))).trans ?_
  refine gten_heq R T (enlI φ₃ I) (enlI φ₃ J) (hI I) (hI J)
    (E := GA.E P.lab Finset.univ) (E₁ := GA.E T.lab Finset.univ) (g₂.comp k)
    (enlG φ₃ I J ee) hg₃' (enlG_mapsTo φ₃ I J ee) (fun w => ?_) (enlΦ φ₃) _ _ _ _ _ _
  obtain ⟨y, c⟩ := w
  obtain ⟨⟨a, b⟩, rfl⟩ := Ψ.surjective c
  have eq : (g₂.comp k) (y, Ψ (a, b)) = g₂ (g₁ (y, a), b) := by
    change g₂ (g₁ (y, (Ψ.symm (Ψ (a, b))).1), (Ψ.symm (Ψ (a, b))).2) = _
    rw [Ψ.symm_apply_apply]
  rw [eq]
  exact hg I J ee ee' y a b

end Comp

end ImplicitAtlas.Full.FA.AugmentedCoherence.Enlarge

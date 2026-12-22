import ImplicitAtlas.Impl.Full.VA.VectorFundamental.Evaluation

/-! # The twisted chains of an obstruction space

Pardon, Definition 4.2.4 (4.2.3), and the target of (4.2.7).
The statement about the canonical class uses only the actual evaluation maps.
-/
open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct
noncomputable section
namespace ImplicitAtlas.Full.VA
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 1000000
variable (R : Type) [CommRing R] {ι : Type} (L : GA.Labels.{0,0} ι) (I : Finset ι)

/-- The unshifted relative singular chains at the origin. -/
abbrev vectorPair := HA.singularPair R ({0}ᶜ : Set (GA.E L I))

/-- On chains the group acts by the maps induced by its linear action. -/
def vectorAction (g : GA.Gamma L I) : vectorPair R L I ⟶ vectorPair R L I :=
  HA.pairMap R _ _ (GA.rhoMap L I g) (GA.rhoMap_mapsTo L I g)

theorem vectorAction_one : vectorAction R L I 1 = 𝟙 _ := by
  unfold vectorAction vectorPair
  rw [← HA.pairMap_id R ({0}ᶜ : Set (GA.E L I)) (fun _ h => h)]
  congr 1
  exact GA.rhoMap_one L I

theorem vectorAction_mul (g h : GA.Gamma L I) :
    vectorAction R L I (g * h) = vectorAction R L I h ≫ vectorAction R L I g := by
  unfold vectorAction
  rw [HA.pairMap_comp]
  congr 1
  exact GA.rhoMap_mul L I g h

/-- In ordinary degree n, the fixed submodule of the chains twisted by the dual
of the local orientation line, with its contragredient action. -/
def vectorChains : ChainComplex (ModuleCat.{0} R) ℕ :=
  fixedChains R L I (vectorPair R L I) (vectorAction R L I)

/-- The reverse grading in (4.2.7), with original degree dim E - q. -/
def vectorMinus : CochainComplex (ModuleCat.{0} R) ℤ :=
  (HA.regradeFunctor R (GA.dimE L I : ℤ)).obj (vectorChains R L I)

/-- The homological grading of (4.2.3), with original degree dim E + q.
Reflecting the index changes the shape back to a chain complex. -/
def vectorPlus : ChainComplex (ModuleCat.{0} R) ℤ where
  X q := (vectorMinus R L I).X (-q)
  d i j := (vectorMinus R L I).d (-i) (-j)
  shape := by
    intro i j hij
    apply (vectorMinus R L I).shape
    change j + 1 ≠ i at hij
    change -i + 1 ≠ -j
    omega
  d_comp_d' := by
    intro i j k _ _
    exact (vectorMinus R L I).d_comp_d (-i) (-j) (-k)

def vectorMinusIso (n : ℕ) :
    (vectorMinus R L I).X ((GA.dimE L I : ℤ) - n) ≅ (vectorChains R L I).X n :=
  HA.regradeIso R (GA.dimE L I) (vectorChains R L I) n

def vectorPlusIso (n : ℕ) :
    (vectorPlus R L I).X ((n : ℤ) - GA.dimE L I) ≅ (vectorChains R L I).X n :=
  eqToIso (congrArg (vectorMinus R L I).X (neg_sub (n : ℤ) (GA.dimE L I))) ≪≫
    vectorMinusIso R L I n

theorem vectorMinus_zero (q : ℤ) (h : (GA.dimE L I : ℤ) - q < 0) :
    IsZero ((vectorMinus R L I).X q) :=
  HA.regrade_isZero_of_lt R _ q (vectorChains R L I) (by omega)

theorem vectorPlus_zero (q : ℤ) (h : (GA.dimE L I : ℤ) + q < 0) :
    IsZero ((vectorPlus R L I).X q) :=
  vectorMinus_zero R L I (-q) (by omega)

/-- Evaluate at any vector of the orientation line, without picking a basis. -/
def vectorEval (v : GA.ObsLine L I R) : vectorChains R L I ⟶ vectorPair R L I :=
  fixedEval R L I (vectorPair R L I) (vectorAction R L I) v

theorem vectorEval_apply (v : GA.ObsLine L I R) (n : ℕ) (z : (vectorChains R L I).X n) :
    ((vectorEval R L I v).f n).hom z =
      TensorProduct.rid R ((vectorPair R L I).X n)
        (TensorProduct.map LinearMap.id (Module.Dual.eval R (GA.ObsLine L I R) v)
          (fixedVal R L I (vectorPair R L I) (vectorAction R L I) n z)) := rfl

/-- The associated endomorphism of the orientation line acts as the identity. -/
def IsVectorFundamental (x : (vectorChains R L I).homology (GA.dimE L I)) : Prop :=
  ∀ v : GA.ObsLine L I R,
    (HomologicalComplex.homologyMap (vectorEval R L I v) (GA.dimE L I)).hom x = v

/-- The claims of Definition 4.2.4, in the original unshifted degrees.
Invertibility is imposed only on the theorem to be proved. -/
def VectorClassStatement : Prop :=
  GA.UnitsAt L R → (∃! x, IsVectorFundamental R L I x) ∧
    (∀ x, IsVectorFundamental R L I x → Function.Bijective (fun r : R => r • x)) ∧
    (∀ n : ℕ, n ≠ GA.dimE L I → Subsingleton ↥((vectorChains R L I).homology n))

/-- Extraction from unique existence alone. -/
def vectorClass (h : ∃! x, IsVectorFundamental R L I x) :
    (vectorChains R L I).homology (GA.dimE L I) := h.exists.choose

theorem vectorClass_eval (h : ∃! x, IsVectorFundamental R L I x) :
    IsVectorFundamental R L I (vectorClass R L I h) := h.exists.choose_spec

theorem vectorClass_unique (h : ∃! x, IsVectorFundamental R L I x)
    {x} (hx : IsVectorFundamental R L I x) : x = vectorClass R L I h :=
  h.unique hx (vectorClass_eval R L I h)

/-- The evaluation of a scalar multiple is multiplication on the orientation line. -/
theorem vectorClass_smul_eval {x} (hx : IsVectorFundamental R L I x)
    (r : R) (v : GA.ObsLine L I R) :
    (HomologicalComplex.homologyMap (vectorEval R L I v) (GA.dimE L I)).hom (r • x) =
      r • v := by
  rw [map_smul, hx v]

/-- When the class statement is established, its canonical identification with R
is obtained by inverting the scalar-multiplication map. -/
def vectorClassIso (s : VectorClassStatement R L I) (h : GA.UnitsAt L R) :
    ↥((vectorChains R L I).homology (GA.dimE L I)) ≃ₗ[R] R :=
  (LinearEquiv.ofBijective
    (LinearMap.toSpanSingleton R _ (vectorClass R L I (s h).1))
    ((s h).2.1 _ (vectorClass_eval R L I (s h).1))).symm

theorem vectorClassIso_apply (s : VectorClassStatement R L I) (h : GA.UnitsAt L R) :
    vectorClassIso R L I s h (vectorClass R L I (s h).1) = 1 := by
  apply (vectorClassIso R L I s h).symm.injective
  rw [LinearEquiv.symm_apply_apply]
  change _ = (1 : R) • vectorClass R L I (s h).1
  rw [one_smul]

end ImplicitAtlas.Full.VA
end

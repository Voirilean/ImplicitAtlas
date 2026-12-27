import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.Extend.Coords

/-!
Enlargement of partial virtual cochains along a map of atlases onto a subatlas: on strict flags
it is the exterior product with a cycle of the new obstruction spaces, pushed along the maps of
deformation spaces (Pardon (4.2.1), (4.2.13)).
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

/-! ### Enlargement along a map of atlases -/

section Enlargement

variable {X Y : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
  {ι κ : Type} [DecidableEq ι] [Fintype ι] [DecidableEq κ] [Fintype κ] {d e : ℤ}
  {P : GA.Atlas X ι d} {Q : GA.Atlas Y κ e} {S : Set κ} [Fintype ↥S]
  {g : GA.RestrictionValid Q S} (φ : AtlasMap P (Q.restrict S g))

/-- The indices of `Q` of an interval of indices of `P`. -/
abbrev enlI (I : Finset ι) : Finset κ := GA.upSet S (φ.intervalEmb I)

/-- The map of deformation spaces: identify, then extend by the new coordinates. -/
def enlG (I J : Finset ι) (ee : I ⊆ J) :
    C(↥(deform P I J) × GA.E Q.lab (Finset.univ \ GA.upSet S Finset.univ : Finset κ),
      ↥(deform Q (enlI φ I) (enlI φ J))) :=
  (extendDeformation Q S g (φ.intervalEmb I) (φ.intervalEmb J)
      (φ.intervalEmb.monotone ee)).comp
    ((deformTo φ I J (φ.intervalEmb I) (φ.intervalEmb J) (φ.mem_intervalEmb I)
      (φ.mem_intervalEmb J)).prodMap (ContinuousMap.id _))

theorem enlG_mapsTo (I J : Finset ι) (ee : I ⊆ J) :
    Set.MapsTo (enlG φ I J ee) (relativeShuffleSet (supp P I J (fullSupport X))ᶜ
        ({0}ᶜ : Set (GA.E Q.lab (Finset.univ \ GA.upSet S Finset.univ : Finset κ))))
      (supp Q (enlI φ I) (enlI φ J) (fullSupport Y))ᶜ := by
  intro w hw
  refine extendDeformation_mapsTo Q S g (φ.intervalEmb I) (φ.intervalEmb J)
    (φ.intervalEmb.monotone ee) (fullSupport Y) ?_
  rcases hw with h | h
  · exact Or.inl ⟨fun c => h.1 ((deformTo_mem_supp_iff φ I J _ _ (φ.mem_intervalEmb I)
      (φ.mem_intervalEmb J) w.1).1 c), trivial⟩
  · exact Or.inr ⟨trivial, h.2⟩

/-- The coordinates of `E_P` and of the new obstruction spaces in `E_Q`. -/
def enlΦ : (GA.E P.lab Finset.univ ×
      GA.E Q.lab (Finset.univ \ GA.upSet S Finset.univ : Finset κ))
    ≃L[ℝ] GA.E Q.lab Finset.univ :=
  (prodEq (obsEq (φ.fin _ _ φ.mem_univ)) (ContinuousLinearEquiv.refl ℝ _)).trans
    (adjoinEquiv Q.lab S)

variable (zc : (vectorMinus R Q.lab (Finset.univ \ GA.upSet S Finset.univ : Finset κ)).X 0)

/-- The map of partial cochains along `φ`, multiplying with `zc`. -/
def enlMap (I J : Finset ι) (ee : I ⊆ J) (m : ℤ)
    (y : ((partialRel P R I J).obj (fullSupport X)).X m) :
    ((partialRel Q R (enlI φ I) (enlI φ J)).obj (fullSupport Y)).X m :=
  ((adjoinRel Q R S g (φ.intervalEmb I) (φ.intervalEmb J) (φ.intervalEmb.monotone ee)
      (fullSupport Y)).f m).hom
    (HA.tensorIn ((partialRel (Q.restrict S g) R (φ.intervalEmb I) (φ.intervalEmb J)).obj
        (fullSupport Y))
      (vectorMinus R Q.lab (Finset.univ \ GA.upSet S Finset.univ : Finset κ)) m m 0 (add_zero m)
      (((partialTransport φ I J (φ.intervalEmb I) (φ.intervalEmb J) (φ.mem_intervalEmb I)
        (φ.mem_intervalEmb J) R).f m).hom y ⊗ₜ[R] zc))

theorem enlMap_zero (I J : Finset ι) (ee : I ⊆ J) (m : ℤ) :
    enlMap R φ zc I J ee m 0 = 0 := by
  unfold enlMap
  rw [map_zero, TensorProduct.zero_tmul, map_zero, map_zero]

theorem pcv_enlMap (I J : Finset ι) (ee : I ⊆ J) (m : ℤ) (p p' : ℕ)
    (h : d + (GA.dimE P.lab Finset.univ : ℤ) - p = m)
    (h' : e + (GA.dimE Q.lab Finset.univ : ℤ) - p' = m)
    (hp : p + GA.dimE Q.lab (Finset.univ \ GA.upSet S Finset.univ : Finset κ) = p')
    (hd : GA.dimE P.lab Finset.univ +
      GA.dimE Q.lab (Finset.univ \ GA.upSet S Finset.univ : Finset κ) =
      GA.dimE Q.lab Finset.univ)
    (y : ((partialRel P R I J).obj (fullSupport X)).X m) :
    pcv R Q (enlI φ I) (enlI φ J) m p' h' (enlMap R φ zc I J ee m y) =
      gten R (E := GA.E P.lab Finset.univ) (E₁ := GA.E Q.lab Finset.univ)
        (enlG φ I J ee) (enlG_mapsTo φ I J ee) (enlΦ φ) hp hd
        (finrank_obstruction P.lab Finset.univ) (finrank_obstruction Q.lab _)
        (pcv R P I J m p h y) (topVal R Q.lab _ zc) := by
  obtain rfl : d = e := φ.dim_eq
  have hE : GA.dimE P.lab Finset.univ = GA.dimE (Q.restrict S g).lab Finset.univ :=
    dimE_eq (φ.fin Finset.univ Finset.univ φ.mem_univ)
  have h0 : d + (GA.dimE (Q.restrict S g).lab Finset.univ : ℤ) - p = m := by
    rw [← hE]
    exact h
  have hd' : GA.dimE (Q.restrict S g).lab Finset.univ +
      GA.dimE Q.lab (Finset.univ \ GA.upSet S Finset.univ : Finset κ) =
      GA.dimE Q.lab Finset.univ := by
    rw [← hE]
    exact hd
  unfold enlMap
  refine (pcv_adjoinRel R Q S g (φ.intervalEmb I) (φ.intervalEmb J)
    (φ.intervalEmb.monotone ee) m p p' h0 h' hp hd' _ zc).trans ?_
  rw [pcv_partialTransport R φ I J (φ.intervalEmb I) (φ.intervalEmb J) (φ.mem_intervalEmb I)
    (φ.mem_intervalEmb J) m p h h0 y]
  exact gten_transport R (E := GA.E P.lab Finset.univ)
    (E' := GA.E (Q.restrict S g).lab Finset.univ) (E₁ := GA.E Q.lab Finset.univ)
    (obsEq (φ.fin Finset.univ Finset.univ φ.mem_univ))
    (dimE_eq (φ.fin Finset.univ Finset.univ φ.mem_univ))
    (deformTo φ I J (φ.intervalEmb I) (φ.intervalEmb J) (φ.mem_intervalEmb I)
      (φ.mem_intervalEmb J))
    (by
      intro w hw hq
      exact hw ((deformTo_mem_supp_iff φ I J (φ.intervalEmb I) (φ.intervalEmb J)
        (φ.mem_intervalEmb I) (φ.mem_intervalEmb J) w).1 hq))
    (extendDeformation Q S g (φ.intervalEmb I) (φ.intervalEmb J) (φ.intervalEmb.monotone ee))
    (extendDeformation_mapsTo Q S g (φ.intervalEmb I) (φ.intervalEmb J)
      (φ.intervalEmb.monotone ee) (fullSupport Y))
    (enlG φ I J ee) (enlG_mapsTo φ I J ee) (fun _ _ => rfl) (adjoinEquiv Q.lab S) (enlΦ φ)
    (fun _ _ => rfl) hp hd' hd (finrank_obstruction P.lab Finset.univ)
    (finrank_obstruction (Q.restrict S g).lab Finset.univ) (finrank_obstruction Q.lab _)
    (pcv R P I J m p h y) (topVal R Q.lab _ zc)

/-- The flag of `Q` of a flag of `P`. -/
abbrev enlFlag {p : ℕ} (σ : HA.BarFlag (Finset ι) p) : HA.BarFlag (Finset κ) p :=
  extendFlag S (pushFlag φ.intervalEmb φ.intervalEmb.strictMono σ)

theorem enl_flag (hP : GA.UnitsAt P.lab R) (hQ : GA.UnitsAt Q.lab R)
    (hz : ((vectorMinus R Q.lab (Finset.univ \ GA.upSet S Finset.univ : Finset κ)).d 0 1).hom
      zc = 0)
    (p : ℕ) (q : ℤ) (σ : HA.BarFlag (Finset ι) p)
    (y : (HA.flagValue (relDiagram P R hP (fullSupport X)) σ).X (q + (p : ℤ))) :
    ((virtualTransport φ R hP (adjoinUnits Q R S g hQ) ≫ tensorCycle _ _ zc hz ≫
        extendVirtualRel Q R hQ S g (adjoinUnits Q R S g hQ) (fullSupport Y)).f q).hom
      (HA.flagSumIn (relDiagram P R hP (fullSupport X)) p q
        (HA.flagIn (relDiagram P R hP (fullSupport X)) p (q + (p : ℤ)) σ y)) =
      HA.flagSumIn (relDiagram Q R hQ (fullSupport Y)) p q
        (HA.flagIn (relDiagram Q R hQ (fullSupport Y)) p (q + (p : ℤ)) (enlFlag φ σ)
          (enlMap R φ zc (σ 0) (σ (Fin.last p)) (σ.monotone (Fin.zero_le _)) (q + (p : ℤ))
            y)) := by
  obtain rfl : d = e := φ.dim_eq
  change ((extendVirtualRel Q R hQ S g (adjoinUnits Q R S g hQ) (fullSupport Y)).f q).hom
    (HA.tensorIn ((virtualRel (Q.restrict S g) R (adjoinUnits Q R S g hQ)).obj (fullSupport Y))
      (vectorMinus R Q.lab (Finset.univ \ GA.upSet S Finset.univ : Finset κ)) q q 0 (add_zero _)
      (((virtualTransport φ R hP (adjoinUnits Q R S g hQ)).f q).hom
        (HA.flagSumIn (relDiagram P R hP (fullSupport X)) p q
          (HA.flagIn (relDiagram P R hP (fullSupport X)) p (q + (p : ℤ)) σ y)) ⊗ₜ[R] zc)) = _
  rw [virtualTransport_flag φ hP (adjoinUnits Q R S g hQ) p q σ y]
  exact extendVirtualRel_flag Q R hQ S g (adjoinUnits Q R S g hQ) (fullSupport Y) q q 0
    (add_zero _) p _ _ zc

end Enlargement

theorem gten_castUnit {Y Y' U E E₁ : Type} [TopologicalSpace Y] [TopologicalSpace Y']
    {Z : Set Y} {Z' : Set Y'} [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    (h0 : Module.finrank ℝ U = 0) (q : ℕ) (hq : 0 = q) (g : C(Y × U, Y'))
    (hg : Set.MapsTo g (relativeShuffleSet Z ({0}ᶜ : Set U)) Z') (i : C(Y, Y'))
    (hi : ∀ y, g (y, 0) = i y) (hiZ : Set.MapsTo i Z Z') (Φ : (E × U) ≃L[ℝ] E₁)
    (α : E ≃L[ℝ] E₁) (hα : ∀ e, Φ (e, 0) = α e) {p e : ℕ} (h : p + q = p) (k : e + q = e)
    (he : Module.finrank ℝ E = e) (hf : Module.finrank ℝ U = q) (x : Gw R Z E p e) :
    gten R g hg Φ h k he hf x (castTop R hq (unitTop R h0)) =
      TensorProduct.map ((HA.pairMap R Z Z' i hiZ).f p).hom' (dualTr R α e) x := by
  subst hq
  exact gten_unit R h0 g hg i hi hiZ Φ α hα he x

end ImplicitAtlas.Full.FA.AugmentedCoherence.Enlarge

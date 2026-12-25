import ImplicitAtlas.Specs.Full.HA.HomologicalAlgebraConvention
import ImplicitAtlas.Impl.Full.GA.ReliefStalk.Chains
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.Descent.MVTotal.Continuity

/-!
# Cocycle representatives and regraded chains
-/

noncomputable section
set_option linter.unusedSectionVars false

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open ImplicitAtlas.Full ImplicitAtlas.Full.HA ImplicitAtlas.Full.HA.SmallChains
open ImplicitAtlas.Full.HA.Impl.LocalExcision ImplicitAtlas.Full.GA.Impl.ReliefStalk

namespace ImplicitAtlas.Impl.Full.HA.ReliefConvention.OB

variable {R : Type} [CommRing R]

/-! ### Cocycle classes -/

/-- The class of a cocycle of an integer graded complex. -/
def cls (C : ComplexOf R) (q : ℤ) (z : C.X q) (hz : C.d q (q+1) z = 0) : C.homology q :=
  C.homologyπ q (Classical.choose (ImplicitAtlas.Full.DR.HomProduct.lift_exists C q z hz))

theorem iCycles_inj (C : ComplexOf R) (q : ℤ) : Function.Injective (C.iCycles q) :=
  (ModuleCat.mono_iff_injective _).1 inferInstance

theorem cls_eq (C : ComplexOf R) (q : ℤ) (z : C.X q) (hz : C.d q (q+1) z = 0)
    (w : C.cycles q) (hw : C.iCycles q w = z) : cls C q z hz = C.homologyπ q w := by
  unfold cls
  congr 1
  apply iCycles_inj
  rw [hw]
  exact Classical.choose_spec (ImplicitAtlas.Full.DR.HomProduct.lift_exists C q z hz)

theorem cls_surj (C : ComplexOf R) (q : ℤ) (v : C.homology q) :
    ∃ (z : C.X q) (hz : C.d q (q+1) z = 0), cls C q z hz = v := by
  obtain ⟨w, rfl⟩ := class_surj_int C q v
  exact ⟨_, cycle_closed_int C q w, cls_eq C q _ _ w rfl⟩

theorem closed_map {C D : ComplexOf R} (φ : C ⟶ D) (q : ℤ) (z : C.X q)
    (hz : C.d q (q+1) z = 0) : D.d q (q+1) (φ.f q z) = 0 := by
  have := congrArg (fun f => f z) (φ.comm q (q+1))
  simp only [ModuleCat.comp_apply] at this
  rw [this, hz, map_zero]

theorem cls_map {C D : ComplexOf R} (φ : C ⟶ D) (q : ℤ) (z : C.X q) (hz : C.d q (q+1) z = 0)
    (hz' : D.d q (q+1) (φ.f q z) = 0) :
    homologyMap φ q (cls C q z hz) = cls D q (φ.f q z) hz' := by
  obtain ⟨w, hw⟩ := ImplicitAtlas.Full.DR.HomProduct.lift_exists C q z hz
  rw [cls_eq C q z hz w hw, map_class_int]
  symm
  apply cls_eq
  rw [map_cycle_int, hw]

theorem cls_congr (C : ComplexOf R) (q : ℤ) {z z' : C.X q} (hz : C.d q (q+1) z = 0)
    (hz' : C.d q (q+1) z' = 0) (e : z = z') : cls C q z hz = cls C q z' hz' := by
  subst e
  rfl

theorem cls_add (C : ComplexOf R) (q : ℤ) (z z' : C.X q) (hz : C.d q (q+1) z = 0)
    (hz' : C.d q (q+1) z' = 0) (h : C.d q (q+1) (z+z') = 0) :
    cls C q (z+z') h = cls C q z hz + cls C q z' hz' := by
  obtain ⟨w, hw⟩ := ImplicitAtlas.Full.DR.HomProduct.lift_exists C q z hz
  obtain ⟨w', hw'⟩ := ImplicitAtlas.Full.DR.HomProduct.lift_exists C q z' hz'
  rw [cls_eq C q z hz w hw, cls_eq C q z' hz' w' hw', ← map_add]
  apply cls_eq
  rw [map_add, hw, hw']

theorem cls_smul (C : ComplexOf R) (q : ℤ) (r : R) (z : C.X q) (hz : C.d q (q+1) z = 0)
    (h : C.d q (q+1) (r • z) = 0) : cls C q (r • z) h = r • cls C q z hz := by
  obtain ⟨w, hw⟩ := ImplicitAtlas.Full.DR.HomProduct.lift_exists C q z hz
  rw [cls_eq C q z hz w hw, ← map_smul]
  apply cls_eq
  rw [map_smul, hw]

theorem cls_eq_zero (C : ComplexOf R) (k q : ℤ) (h : k + 1 = q) (z : C.X q)
    (hz : C.d q (q+1) z = 0) : cls C q z hz = 0 ↔ ∃ x : C.X k, C.d k q x = z := by
  subst h
  obtain ⟨w, hw⟩ := ImplicitAtlas.Full.DR.HomProduct.lift_exists C (k+1) z hz
  rw [cls_eq C (k+1) z hz w hw, class_zero_succ, hw]

/-! ### Regraded chains -/

/-- A chain of degree `k` as a cochain of degree `q = m - k`. -/
def rg (C : ChainComplex (ModuleCat.{0} R) ℕ) (m q : ℤ) (k : ℕ) (h : m - (k:ℤ) = q) :
    C.X k →ₗ[R] ((regradeFunctor R m).obj C).X q :=
  (C.extendXIso (ImplicitAtlas.chainIndex m) (i := k) (i' := q) h).inv.hom

variable (C : ChainComplex (ModuleCat.{0} R) ℕ) (m q : ℤ) (k : ℕ) (h : m - (k:ℤ) = q)

theorem rg_surj : Function.Surjective (rg C m q k h) := fun y =>
  ⟨(C.extendXIso (ImplicitAtlas.chainIndex m) (i := k) (i' := q) h).hom y,
    Iso.hom_inv_id_apply (C.extendXIso (ImplicitAtlas.chainIndex m) (i := k) (i' := q) h) y⟩

theorem rg_inj : Function.Injective (rg C m q k h) :=
  Function.LeftInverse.injective
    (g := fun y => (C.extendXIso (ImplicitAtlas.chainIndex m) (i := k) (i' := q) h).hom y)
    (fun x => Iso.inv_hom_id_apply (C.extendXIso (ImplicitAtlas.chainIndex m) (i := k) (i' := q) h) x)

theorem rg_d (q' : ℤ) (h1 : m - ((k+1 : ℕ):ℤ) = q) (h2 : m - (k:ℤ) = q') (x : C.X (k+1)) :
    ((regradeFunctor R m).obj C).d q q' (rg C m q (k+1) h1 x) =
      rg C m q' k h2 (C.d (k+1) k x) := by
  have e := C.extend_d_eq (ImplicitAtlas.chainIndex m) (i := k+1) (j := k) (i' := q) (j' := q')
    h1 h2
  have := congrArg (fun f => f (rg C m q (k+1) h1 x)) e
  simp only [ModuleCat.comp_apply] at this
  refine this.trans ?_
  exact congrArg (fun y => (C.extendXIso (ImplicitAtlas.chainIndex m) h2).inv (C.d (k+1) k y))
    (Iso.inv_hom_id_apply (C.extendXIso (ImplicitAtlas.chainIndex m) h1) x)

theorem rg_map {C' : ChainComplex (ModuleCat.{0} R) ℕ} (φ : C ⟶ C') (x : C.X k) :
    ((regradeFunctor R m).map φ).f q (rg C m q k h x) = rg C' m q k h (φ.f k x) := by
  have e := HomologicalComplex.extendMap_f φ (ImplicitAtlas.chainIndex m) (i := k) (i' := q) h
  have := congrArg (fun f => f (rg C m q k h x)) e
  simp only [ModuleCat.comp_apply] at this
  refine this.trans ?_
  exact congrArg (fun y => (C'.extendXIso (ImplicitAtlas.chainIndex m) h).inv (φ.f k y))
    (Iso.inv_hom_id_apply (C.extendXIso (ImplicitAtlas.chainIndex m) h) x)

theorem regrade_above (hq : m < q) (y : ((regradeFunctor R m).obj C).X q) : y = 0 := by
  have := congrArg (fun f => f y) ((regrade_isZero_of_lt R m q C hq).eq_of_src (𝟙 _) 0)
  simpa using this

theorem regrade_X_zero (hC : ∀ (k : ℕ) (x : C.X k), x = 0)
    (y : ((regradeFunctor R m).obj C).X q) : y = 0 := by
  by_cases h : ∃ k : ℕ, m - (k:ℤ) = q
  · obtain ⟨k, hk⟩ := h
    obtain ⟨x, rfl⟩ := rg_surj C m q k hk y
    rw [hC k x, map_zero]
  · have := congrArg (fun f => f y) ((C.isZero_extend_X (ImplicitAtlas.chainIndex m) q
      (fun k hk => h ⟨k, hk⟩)).eq_of_src (𝟙 _) 0)
    simpa using this

/-! ### Relative chains -/

section Chains

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

theorem pair_univ_zero (A : Set X) (hA : A = Set.univ) (k : ℕ)
    (x : (singularPair R A).X k) : x = 0 := by
  obtain ⟨c, rfl⟩ := pr_surj (R := R) A k x
  rw [pr_eq_zero, hA]
  show c ∈ Finsupp.supported R R {σ : C(Pt k, X) | Set.range σ ⊆ Set.univ}
  rw [Finsupp.mem_supported]
  exact fun σ _ => Set.subset_univ _

theorem pairMap_pr (A : Set X) (B : Set Y) (f : C(X,Y)) (hf : Set.MapsTo f A B) (k : ℕ)
    (c : singularChain R X k) :
    (pairMap R A B f hf).f k (pr R A k c) = pr R B k (push R k f c) :=
  congrArg (fun g : (singularFunctor R).obj (TopCat.of X) ⟶ singularPair R B => g.f k c)
    (pairMap_proj R A B f hf)

theorem d_pr (A : Set X) (k : ℕ) (c : singularChain R X (k+1)) :
    (singularPair R A).d (k+1) k (pr R A (k+1) c) = pr R A k (bd R k c) :=
  proj_d R A k c

/-- Vanishing of the regraded differential means being a relative cycle. -/
theorem rel_iff_rg_d (A : Set X) (k : ℕ) (h0 : (k:ℤ) - (k:ℤ) = 0) (c : singularChain R X k) :
    Rel R A k c ↔
      ((regradeFunctor R (k:ℤ)).obj (singularPair R A)).d 0 1
        (rg (singularPair R A) (k:ℤ) 0 k h0 (pr R A k c)) = 0 := by
  cases k with
  | zero =>
    refine ⟨fun _ => ?_, fun _ => rel_zero A c⟩
    exact regrade_above _ _ _ (by simp) _
  | succ k =>
    have h1 : ((k+1 : ℕ) : ℤ) - (k:ℤ) = 1 := by push_cast; ring
    rw [rg_d (singularPair R A) ((k+1 : ℕ) : ℤ) 0 k 1 h0 h1, d_pr, rel_succ]
    constructor
    · intro h
      rw [(pr_eq_zero A k _).mpr h, map_zero]
    · intro h
      exact (pr_eq_zero A k _).mp ((rg_inj _ _ _ _ h1) (by rw [h, map_zero]))

end Chains

end ImplicitAtlas.Impl.Full.HA.ReliefConvention.OB
end

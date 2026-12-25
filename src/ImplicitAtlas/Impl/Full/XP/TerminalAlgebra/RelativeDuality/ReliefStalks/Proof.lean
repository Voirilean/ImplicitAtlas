import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.RelativeDuality.ReliefStalks.Support
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.RelativeDuality.ReliefStalks.T1Excision
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.RelativeDuality.ReliefStalks.HalfBoundary
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.RelativeDuality.ReliefStalks.Models

/-!
# Pardon A.6.8: the stalks of `F•`

We compute the stalks of the complex `F•` of (A.6.7) at every point of `X⁺`:
at the added point `∞` all stalks vanish; at `x ∈ X` the source term of the cone is
`C_{n-1-•}(N, N ∖ {x})` and the target term is `C_{n-•}(M, M ∖ {x})`, and the local
models of `M` and `N` together with the cone exact sequence give concentration in degree
`0` where the stalk is `R` exactly on `M° ∪ N°`.
-/

open CategoryTheory CategoryTheory.Limits TopCat AlgebraicTopology
open scoped NNReal
noncomputable section
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 1000000
set_option linter.unusedSectionVars false

namespace ImplicitAtlas.Full.XP.ReliefStalks

open ImplicitAtlas.Full.HA
open ImplicitAtlas.Full.HA.PointHomology
open ImplicitAtlas.Full.HA.SmallChains
open ImplicitAtlas.Full.HA.Impl.LocalExcision
open ImplicitAtlas.Full.XP.LocalModels

variable {R : Type} [CommRing R]
variable {M₀ : Type} [TopologicalSpace M₀]

/-! ## Helper lemmas -/

lemma subsingleton_congr_iso {M N : ModuleCat.{0} R} (e : M ≅ N) :
    Subsingleton ↥M ↔ Subsingleton ↥N := by
  constructor
  · intro h
    refine ⟨fun a b => ?_⟩
    exact iso_hom_injective e.symm
      (h.allEq ((ConcreteCategory.hom e.symm.hom) a) ((ConcreteCategory.hom e.symm.hom) b))
  · intro h
    refine ⟨fun a b => ?_⟩
    exact iso_hom_injective e
      (h.allEq ((ConcreteCategory.hom e.hom) a) ((ConcreteCategory.hom e.hom) b))

lemma subsingleton_shift_neg_one_iff (C : ComplexOf R) (q : ℤ) :
    Subsingleton ↥((shiftComplex C (-1)).homology q) ↔ Subsingleton ↥(C.homology (q - 1)) :=
  subsingleton_shift_homology_iff C (-1) (shiftSign_neg_one R) q

def homologyCastIso (C : ComplexOf R) {i j : ℤ} (h : i = j) :
    C.homology i ≅ C.homology j := by
  subst h
  exact Iso.refl _

lemma acyclicCB_of_subsingleton (C : ComplexOf R)
    (h : ∀ q : ℤ, Subsingleton ↥(C.homology q)) : AcyclicCB C := by
  intro i j k hij hjk
  rw [cb_iff C i j k hij hjk]
  exact h j

lemma subsingleton_of_acyclicCB (C : ComplexOf R) (h : AcyclicCB C) (q : ℤ) :
    Subsingleton ↥(C.homology q) :=
  (cb_iff C (q-1) q (q+1) (by omega) rfl).mp (h (q-1) q (q+1) (by omega) rfl)

lemma subsingleton_shift_neg_one_of_acyclic (C : ComplexOf R) (h : Acyclic C) (q : ℤ) :
    Subsingleton ↥((shiftComplex C (-1)).homology q) := by
  rw [subsingleton_shift_neg_one_iff]
  exact (cb_iff C ((q-1)-1) (q-1) ((q-1)+1) (by omega) rfl).mp (h (q-1))

lemma acyclicShift_neg_one (C : ComplexOf R) (h : Acyclic C) :
    Acyclic (shiftComplex C (-1)) := by
  intro q
  change CB (shiftComplex C (-1)) (q-1) q (q+1)
  rw [cb_iff (shiftComplex C (-1)) (q-1) q (q+1) (by omega) rfl]
  exact subsingleton_shift_neg_one_of_acyclic C h q

lemma acyclicCB_of_isZero (C : ComplexOf R) (h : IsZero C) : AcyclicCB C := by
  intro i j k hij hjk
  rw [cb_iff C i j k hij hjk]
  have hq : IsZero (C.X j) :=
    (HomologicalComplex.eval (ModuleCat.{0} R) (ComplexShape.up ℤ) j).map_isZero h
  exact subsingleton_homology_of_isZero_X C j hq

lemma acyclicCB_regrade_of_isZero (K : ChainComplex (ModuleCat.{0} R) ℕ) (m : ℤ)
    (h : IsZero K) : AcyclicCB ((regradeFunctor R m).obj K) := by
  haveI : (regradeFunctor R m).PreservesZeroMorphisms := by
    unfold regradeFunctor
    infer_instance
  exact acyclicCB_of_isZero _ ((regradeFunctor R m).map_isZero h)

lemma acyclicCB_regrade_of_subsingleton (K : ChainComplex (ModuleCat.{0} R) ℕ) (m : ℤ)
    (hK : ∀ k : ℕ, Subsingleton ↥(K.homology k)) :
    AcyclicCB ((regradeFunctor R m).obj K) := by
  intro i j k hij hjk
  rw [cb_iff _ i j k hij hjk]
  by_cases hle : j ≤ m
  · have hcast : (((m - j).toNat : ℕ) : ℤ) = m - j :=
      Int.toNat_of_nonneg (by omega)
    have hj_eq : j = m - (((m - j).toNat : ℕ) : ℤ) := by omega
    rw [hj_eq]
    rw [regrade_subsingleton_iff]
    exact hK _
  · exact subsingleton_regrade_homology_of_lt K m j (by omega)

/-! ## The two values of the closure of a singleton -/

lemma onePointClosure_infty (X : Set M₀) :
    onePointClosure X (⟨{OnePoint.infty}, isCompact_singleton⟩ : KSet (OnePoint ↥X)) = ∅ := by
  ext z
  simp only [onePointClosure, Set.mem_image, Set.mem_preimage, Set.mem_singleton_iff,
    Set.mem_empty_iff_false, iff_false, not_exists, not_and]
  intro u hu _
  exact OnePoint.coe_ne_infty u hu

lemma onePointClosure_some (X : Set M₀) (x : ↥X) :
    onePointClosure X (⟨{OnePoint.some x}, isCompact_singleton⟩ : KSet (OnePoint ↥X)) = {x.1} := by
  ext z
  constructor
  · rintro ⟨u, hu, rfl⟩
    have hu' : u = x := by injection hu
    simp [hu']
  · intro hz
    rw [Set.mem_singleton_iff] at hz
    exact ⟨x, by simp, hz.symm⟩

/-! ## The theorem -/


variable {n : ℕ} [NeZero n] {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M]

/-- `pointValue` of `reliefComplex` at `p` is the shifted cone at `{p}`. -/
lemma pointValue_reliefComplex_eq (X N : Set M) (p : OnePoint ↥X) (q : ℤ) :
    (pointValue (reliefComplex R n X N) p).homology q =
      (shiftComplex (cone ((reliefArrow R n X N).app ⟨{p}, isCompact_singleton⟩)) (-1)).homology q :=
  rfl

lemma relief_subsingleton_of_cone_acyclic (X N : Set M) (p : OnePoint ↥X)
    (h : Acyclic (cone ((reliefArrow R n X N).app ⟨{p}, isCompact_singleton⟩))) (q : ℤ) :
    Subsingleton ↥((pointValue (reliefComplex R n X N) p).homology q) := by
  rw [pointValue_reliefComplex_eq]
  exact subsingleton_shift_neg_one_of_acyclic _ h q

end ImplicitAtlas.Full.XP.ReliefStalks

namespace ImplicitAtlas.Full.XP

open ImplicitAtlas.Full.HA
open ImplicitAtlas.Full.HA.PointHomology
open ImplicitAtlas.Full.HA.SmallChains
open ImplicitAtlas.Full.HA.Impl.LocalExcision
open ImplicitAtlas.Full.XP.LocalModels
open ImplicitAtlas.Full.XP.ReliefStalks

theorem relief_stalks_proved : ∀ (R : Type) [CommRing R] (n : ℕ) [NeZero n] (M : Type)
    [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace n) M] (X N : Set M),
    IsClosed X → IsTameBoundarySubmanifold n M N →
      ReliefStalks (R := R) (n := n) (M := M) (X := X) (N := N) := by
  intro R _ n _ M _ _ X N hX hN
  constructor
  · -- the added point `∞`
    intro q
    let Kinf : KSet (OnePoint ↥X) := ⟨{OnePoint.infty}, isCompact_singleton⟩
    have hsrc : (reliefSourceFamily X N).set Kinf = ∅ := by
      show (Subtype.val : ↥N → M) ⁻¹' onePointClosure X Kinf = ∅
      rw [onePointClosure_infty]
      exact Set.preimage_empty
    have htgt : (reliefTargetFamily X).set Kinf = ∅ := onePointClosure_infty X
    have hA : AcyclicCB ((supportPairK R ((n:ℤ)-1) (reliefSourceFamily X N)).obj Kinf) := by
      have h : (supportPairK R ((n:ℤ)-1) (reliefSourceFamily X N)).obj Kinf =
          (regradeFunctor R ((n:ℤ)-1)).obj (singularPair R ((∅ : Set ↥N)ᶜ)) := by
        show (regradeFunctor R ((n:ℤ)-1)).obj
          (singularPair R ((reliefSourceFamily X N).set Kinf)ᶜ) = _
        rw [hsrc]
      rw [h]
      exact acyclicCB_regrade_of_isZero _ _ (isZero_singularPair_compl_empty R ↥N)
    have hB : AcyclicCB ((supportPairK R ((n:ℤ)-1) (reliefTargetFamily X)).obj Kinf) := by
      have h : (supportPairK R ((n:ℤ)-1) (reliefTargetFamily X)).obj Kinf =
          (regradeFunctor R ((n:ℤ)-1)).obj (singularPair R ((∅ : Set M)ᶜ)) := by
        show (regradeFunctor R ((n:ℤ)-1)).obj
          (singularPair R ((reliefTargetFamily X).set Kinf)ᶜ) = _
        rw [htgt]
      rw [h]
      exact acyclicCB_regrade_of_isZero _ _ (isZero_singularPair_compl_empty R M)
    have hcone : Acyclic (cone ((reliefArrow R n X N).app Kinf)) :=
      cone_acyclic _ (acyclic_of_acyclicCB hA) (acyclic_of_acyclicCB hB)
    exact relief_subsingleton_of_cone_acyclic (R := R) (n := n) X N OnePoint.infty hcone q
  · -- points `x : ↥X`
    intro x
    have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (NeZero.ne n)
    let Kx : KSet (OnePoint ↥X) := ⟨{OnePoint.some x}, isCompact_singleton⟩
    let u := (reliefArrow R n X N).app Kx
    have hclos_src : (reliefSourceFamily X N).set Kx =
        (Subtype.val : ↥N → M) ⁻¹' {x.1} := by
      show (Subtype.val : ↥N → M) ⁻¹' onePointClosure X Kx = _
      rw [onePointClosure_some]
    have hclos_tgt : (reliefTargetFamily X).set Kx = {x.1} := onePointClosure_some X x
    have hP_eq : (supportPairK R ((n:ℤ)-1) (reliefTargetFamily X)).obj Kx =
        (regradeFunctor R ((n:ℤ)-1)).obj (singularPair R ({x.1}ᶜ : Set M)) := by
      show (regradeFunctor R ((n:ℤ)-1)).obj (singularPair R ((reliefTargetFamily X).set Kx)ᶜ) = _
      rw [hclos_tgt]
    -- `x` in the interior of `M`
    by_cases hint : x.1 ∈ interiorPoints n M
    · have hxnotN : x.1 ∉ N := fun h => hN.1 h hint
      have hZempty : (reliefSourceFamily X N).set Kx = ∅ := by
        rw [hclos_src]
        ext y
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false,
          iff_false, not_exists]
        intro h
        exact hxnotN (h ▸ y.2)
      have hA : AcyclicCB ((supportPairK R ((n:ℤ)-1) (reliefSourceFamily X N)).obj Kx) := by
        have h : (supportPairK R ((n:ℤ)-1) (reliefSourceFamily X N)).obj Kx =
            (regradeFunctor R ((n:ℤ)-1)).obj (singularPair R ((∅ : Set ↥N)ᶜ)) := by
          show (regradeFunctor R ((n:ℤ)-1)).obj
            (singularPair R ((reliefSourceFamily X N).set Kx)ᶜ) = _
          rw [hZempty]
        rw [h]
        exact acyclicCB_regrade_of_isZero _ _ (isZero_singularPair_compl_empty R ↥N)
      have hPiso : Nonempty ((singularPair R ({x.1}ᶜ : Set M)).homology n ≅ ModuleCat.of R R) :=
        interior_pointH_iso (R := R) hint
      have hPvan : ∀ k : ℕ, k ≠ n →
          Subsingleton ↥((singularPair R ({x.1}ᶜ : Set M)).homology k) :=
        fun k hk => interior_pointH_vanish (R := R) hint k hk
      have hrelief_van : ∀ q : ℤ, q ≠ 0 →
          Subsingleton ↥((pointValue (reliefComplex R n X N) (OnePoint.some x)).homology q) := by
        intro q hq
        change Subsingleton ↥((shiftComplex (cone u) (-1)).homology q)
        rw [subsingleton_shift_neg_one_iff]
        have hBsub : Subsingleton ↥(((regradeFunctor R ((n:ℤ)-1)).obj
            (singularPair R ({x.1}ᶜ : Set M))).homology (q - 1)) := by
          by_cases hqle : q ≤ (n : ℤ)
          · have hcast : (((n - q).toNat : ℕ) : ℤ) = n - q :=
              Int.toNat_of_nonneg (by omega)
            have hkne : (n - q).toNat ≠ n := by
              intro h; apply hq; omega
            have hidx : ((n:ℤ) - 1) - (((n - q).toNat : ℕ) : ℤ) = q - 1 := by omega
            rw [← hidx]
            exact (regrade_subsingleton_iff (singularPair R ({x.1}ᶜ : Set M)) ((n:ℤ)-1)
              (n - q).toNat).mpr (hPvan _ hkne)
          · exact subsingleton_regrade_homology_of_lt (singularPair R ({x.1}ᶜ : Set M))
              ((n:ℤ)-1) (q - 1) (by omega)
        have e := coneInclHomologyIso u hA (q - 1)
        -- `B.homology (q-1) ≅ (cone u).homology (q-1)`
        have hB' : Subsingleton ↥(((supportPairK R ((n:ℤ)-1) (reliefTargetFamily X)).obj
            Kx).homology (q - 1)) := by
          rw [hP_eq]
          exact hBsub
        exact (subsingleton_congr_iso e).mp hB'
      refine ⟨hrelief_van, ?_, ?_⟩
      · -- isomorphism in degree `0`
        intro _
        obtain ⟨isoP⟩ := hPiso
        have e1 := shiftHomologyIso (cone u) (-1) (shiftSign_neg_one R) 0
        have e2 := (coneInclHomologyIso u hA (0 + -1)).symm
        have e3 : ((supportPairK R ((n:ℤ)-1) (reliefTargetFamily X)).obj Kx).homology
            (0 + -1) ≅ (singularPair R ({x.1}ᶜ : Set M)).homology n := by
          rw [hP_eq]
          refine (homologyCastIso _ ?_).trans (regradeHomologyIso (singularPair R ({x.1}ᶜ : Set M)) ((n:ℤ)-1) n)
          omega
        change Nonempty ((shiftComplex (cone u) (-1)).homology 0 ≅ ModuleCat.of R R)
        exact ⟨e1.trans (e2.trans (e3.trans isoP))⟩
      · intro hmem
        exfalso
        exact hmem (by simp [interiorUnion, hint])
    · -- boundary points of `M`
      have hMvan : ∀ k : ℕ, Subsingleton ↥((singularPair R ({x.1}ᶜ : Set M)).homology k) :=
        fun k => boundary_pointH_vanish (R := R) hint k
      have hB : AcyclicCB ((supportPairK R ((n:ℤ)-1) (reliefTargetFamily X)).obj Kx) := by
        rw [hP_eq]
        exact acyclicCB_regrade_of_subsingleton _ _ hMvan
      by_cases hri : x.1 ∈ relativeInterior n M N
      · -- `x ∈ N°`: concentrated in degree `0`, value `R`
        have hxN : x.1 ∈ N := hri.1
        have hpre_eq : (Subtype.val : ↥N → M) ⁻¹' {x.1} = ({⟨x.1, hxN⟩} : Set ↥N) := by
          ext y
          simp only [Set.mem_preimage, Set.mem_singleton_iff]
          constructor
          · intro h; exact Subtype.ext (show y.1 = x.1 from h)
          · intro h; rw [h]
        have hQ_eq : (singularPair R (((reliefSourceFamily X N).set Kx)ᶜ)) =
            singularPair R (({⟨x.1, hxN⟩} : Set ↥N)ᶜ) := by
          rw [hclos_src, hpre_eq]
        obtain ⟨hNiso, hNvan⟩ := (N_local_models (R := R) hN hxN).1 hri
        have hQiso : Nonempty ((singularPair R (((reliefSourceFamily X N).set Kx)ᶜ)).homology
            (n - 1) ≅ ModuleCat.of R R) := by
          rw [hQ_eq]
          obtain ⟨iso⟩ := hNiso
          exact ⟨iso⟩
        have hQvan : ∀ k : ℕ, k ≠ n - 1 →
            Subsingleton ↥((singularPair R (((reliefSourceFamily X N).set Kx)ᶜ)).homology k) := by
          intro k hk
          rw [hQ_eq]
          exact hNvan k hk
        have hA_van : ∀ q : ℤ, q ≠ 0 →
            Subsingleton ↥(((supportPairK R ((n:ℤ)-1) (reliefSourceFamily X N)).obj Kx).homology q) := by
          intro q hq
          by_cases hqle : q ≤ (n:ℤ) - 1
          · have hcast : ((((n:ℤ) - 1 - q).toNat : ℕ) : ℤ) = (n:ℤ) - 1 - q :=
              Int.toNat_of_nonneg (by omega)
            have hkne : ((n:ℤ) - 1 - q).toNat ≠ n - 1 := by
              intro h
              have h2 : ((((n:ℤ) - 1 - q).toNat : ℕ) : ℤ) = ((n - 1 : ℕ) : ℤ) := by rw [h]
              omega
            have hidx : ((n:ℤ) - 1) - ((((n:ℤ) - 1 - q).toNat : ℕ) : ℤ) = q := by omega
            have := (regrade_subsingleton_iff
              (singularPair R (((reliefSourceFamily X N).set Kx)ᶜ)) ((n:ℤ)-1)
              (((n:ℤ) - 1 - q).toNat)).mpr (hQvan _ hkne)
            rw [hidx] at this
            exact this
          · exact subsingleton_regrade_homology_of_lt _ ((n:ℤ)-1) q (by omega)
        refine ⟨?_, ?_, ?_⟩
        · intro q hq
          change Subsingleton ↥((shiftComplex (cone u) (-1)).homology q)
          rw [subsingleton_shift_neg_one_iff]
          have hA' : Subsingleton ↥(((supportPairK R ((n:ℤ)-1)
              (reliefSourceFamily X N)).obj Kx).homology q) := hA_van q hq
          have e := coneProjHomologyIso u hB (q - 1)
          have e' : ((supportPairK R ((n:ℤ)-1) (reliefSourceFamily X N)).obj Kx).homology q ≅
              (cone u).homology (q - 1) :=
            (homologyCastIso _ (show q = (q - 1) + 1 from by omega)).trans e.symm
          exact (subsingleton_congr_iso e').mp hA'
        · intro _
          obtain ⟨isoQ⟩ := hQiso
          have e1 := shiftHomologyIso (cone u) (-1) (shiftSign_neg_one R) 0
          have e2 := coneProjHomologyIso u hB ((0:ℤ) - 1)
          have e3a : ((supportPairK R ((n:ℤ)-1) (reliefSourceFamily X N)).obj Kx).homology
              ((0:ℤ) - 1 + 1) ≅
              ((supportPairK R ((n:ℤ)-1) (reliefSourceFamily X N)).obj Kx).homology
                (((n:ℤ) - 1) - ((n - 1 : ℕ) : ℤ)) :=
            homologyCastIso _ (by omega)
          have e3b := regradeHomologyIso
            (singularPair R (((reliefSourceFamily X N).set Kx)ᶜ)) ((n:ℤ)-1) (n - 1)
          change Nonempty ((shiftComplex (cone u) (-1)).homology 0 ≅ ModuleCat.of R R)
          exact ⟨e1.trans (e2.trans (e3a.trans (e3b.trans isoQ)))⟩
        · intro hmem
          exfalso
          exact hmem (by simp [interiorUnion, hri])
      · -- `x ∉ M° ∪ N°`: everything vanishes
        have hnotunion : x.1 ∉ interiorUnion n M N := fun hu => hu.elim hint hri
        have hA : AcyclicCB ((supportPairK R ((n:ℤ)-1) (reliefSourceFamily X N)).obj Kx) := by
          by_cases hxN : x.1 ∈ N
          · have hpre_eq : (Subtype.val : ↥N → M) ⁻¹' {x.1} = ({⟨x.1, hxN⟩} : Set ↥N) := by
              ext y
              simp only [Set.mem_preimage, Set.mem_singleton_iff]
              constructor
              · intro h; exact Subtype.ext (show y.1 = x.1 from h)
              · intro h; rw [h]
            have hQ_eq : (singularPair R (((reliefSourceFamily X N).set Kx)ᶜ)) =
                singularPair R (({⟨x.1, hxN⟩} : Set ↥N)ᶜ) := by
              rw [hclos_src, hpre_eq]
            have hQvan' := (N_local_models (R := R) hN hxN).2 hri
            have hQvan : ∀ k : ℕ,
                Subsingleton ↥((singularPair R (((reliefSourceFamily X N).set Kx)ᶜ)).homology k) := by
              intro k; rw [hQ_eq]; exact hQvan' k
            exact acyclicCB_regrade_of_subsingleton _ _ hQvan
          · have hZempty : (reliefSourceFamily X N).set Kx = ∅ := by
              rw [hclos_src]
              ext y
              simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false,
                iff_false, not_exists]
              intro h
              exact hxN (h ▸ y.2)
            have h : (supportPairK R ((n:ℤ)-1) (reliefSourceFamily X N)).obj Kx =
                (regradeFunctor R ((n:ℤ)-1)).obj (singularPair R ((∅ : Set ↥N)ᶜ)) := by
              show (regradeFunctor R ((n:ℤ)-1)).obj
                (singularPair R ((reliefSourceFamily X N).set Kx)ᶜ) = _
              rw [hZempty]
            rw [h]
            exact acyclicCB_regrade_of_isZero _ _ (isZero_singularPair_compl_empty R ↥N)
        have hcone : Acyclic (cone u) :=
          cone_acyclic u (acyclic_of_acyclicCB hA) (acyclic_of_acyclicCB hB)
        refine ⟨?_, ?_, ?_⟩
        · intro q _
          exact relief_subsingleton_of_cone_acyclic (R := R) (n := n) X N (OnePoint.some x)
            (by simpa [Kx, u] using hcone) q
        · intro hmem
          exact absurd hmem hnotunion
        · intro _
          exact relief_subsingleton_of_cone_acyclic (R := R) (n := n) X N (OnePoint.some x)
            (by simpa [Kx, u] using hcone) 0

end ImplicitAtlas.Full.XP


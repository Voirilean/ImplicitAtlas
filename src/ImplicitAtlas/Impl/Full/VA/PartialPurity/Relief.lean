import ImplicitAtlas.Impl.Full.HA.ReliefConvention.KSheaf
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.RelativeDuality.ReliefStalks.Proof
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.Descent.Purity.Proof
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.CechPurity.NormalizedStalkComparison.StalkCriterion.Proof
import ImplicitAtlas.Impl.Full.VA.PartialPurity.Cone
import ImplicitAtlas.Impl.Full.VA.PartialPurity.Regrade

/-!
# Consequences of the relief complex

For a manifold with boundary `M` and a tame `N ⊆ ∂M`: the relative cone with supports
in a closed set missing `M° ∪ N°` is acyclic, and at finitely many points it is
concentrated in the dimension of `M`.
-/

open CategoryTheory CategoryTheory.Limits TopologicalSpace
noncomputable section

namespace ImplicitAtlas.Full.VA.PartialPurity

open ImplicitAtlas.Full ImplicitAtlas.Full.HA ImplicitAtlas.Full.HA.PureGluingProof

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 200000

variable {R : Type} [CommRing R]

/-! ## Pairs -/

/-- The map of pairs `(N, N ∖ S) → (M, M ∖ S)` on singular chains. -/
def pairArrow (R : Type) [CommRing R] {M : Type} [TopologicalSpace M] (N S : Set M) :
    singularPair R (Subtype.val ⁻¹' Sᶜ : Set N) ⟶ singularPair R Sᶜ :=
  pairMap R (Subtype.val ⁻¹' Sᶜ : Set N) Sᶜ ⟨Subtype.val, continuous_subtype_val⟩
    (fun _ h => h)

theorem ex_cone_regrade {K L : ChainComplex (ModuleCat.{0} R) ℕ} (g : K ⟶ L) (m m' q q' : ℤ)
    (h : q - m = q' - m') (hx : Ex (HA.cone ((regradeFunctor R m').map g)) q') :
    Ex (HA.cone ((regradeFunctor R m).map g)) q := by
  obtain ⟨j, rfl⟩ : ∃ j, m' = m + j := ⟨m' - m, by ring⟩
  exact ex_cone_shift j (rShift m j K) (rShift m j L) (rShift_d m j) (rShift_d m j)
    (rShift_map m j g) q q' (by omega) hx

/-! ## Finite sets -/

theorem subsingleton_of_finite {Y : Type} [TopologicalSpace Y] (G : KComplex R Y)
    (h0 : emptyDescent G) (hmv : mvDescent G) (S : Finset Y) (q : ℤ)
    (hstalk : ∀ y ∈ S, Subsingleton ((pointValue G y).homology q)) :
    Subsingleton ((G.obj ⟨(S : Set Y), S.finite_toSet.isCompact⟩).homology q) := by
  classical
  induction S using Finset.induction with
  | empty =>
    have e : (⟨((∅ : Finset Y) : Set Y), (∅ : Finset Y).finite_toSet.isCompact⟩ : KSet Y) =
        ⟨∅, isCompact_empty⟩ := Subtype.ext Finset.coe_empty
    rw [e]
    exact subsingleton_of_ex q (h0 q)
  | @insert a s ha ih =>
    refine subsingleton_of_ex q (fun z hz => ?_)
    let A : KSet Y := ⟨{a}, isCompact_singleton⟩
    let B : KSet Y := ⟨(s : Set Y), s.finite_toSet.isCompact⟩
    let U : KSet Y := ⟨(insert a s : Finset Y), (insert a s).finite_toSet.isCompact⟩
    let I : KSet Y := ⟨∅, isCompact_empty⟩
    have hU : U.1 = A.1 ∪ B.1 := by
      show ((insert a s : Finset Y) : Set Y) = {a} ∪ (s : Set Y)
      rw [Finset.coe_insert, Set.insert_eq]
    have hI : I.1 = A.1 ∩ B.1 := by
      symm
      exact Set.singleton_inter_eq_empty.2 (by exact_mod_cast ha)
    have hA : A.1 ⊆ U.1 := by rw [hU]; exact Set.subset_union_left
    have hB : B.1 ⊆ U.1 := by rw [hU]; exact Set.subset_union_right
    have ia : I.1 ⊆ A.1 := Set.empty_subset _
    have ib : I.1 ⊆ B.1 := Set.empty_subset _
    have sA : Subsingleton ((G.obj A).homology q) :=
      hstalk a (Finset.mem_insert_self _ _)
    have sB : Subsingleton ((G.obj B).homology q) :=
      ih (fun y hy => hstalk y (Finset.mem_insert_of_mem hy))
    have exA : Ex (G.obj A) q := ex_of_subsingleton q
    have exB : Ex (G.obj B) q := ex_of_subsingleton q
    obtain ⟨a', ha'⟩ := ex_get exA (q - 1) (q + 1) (by ring) rfl ((G.res U A hA).f q z)
      (by rw [comm_apply, hz, map_zero])
    obtain ⟨b', hb'⟩ := ex_get exB (q - 1) (q + 1) (by ring) rfl ((G.res U B hB).f q z)
      (by rw [comm_apply, hz, map_zero])
    have exI : Ex (G.obj I) (q - 1) := h0 (q - 1)
    obtain ⟨t, ht⟩ := ex_get exI (q - 2) q (by ring) (by ring)
      (-((G.res A I ia).f (q - 1) a' - (G.res B I ib).f (q - 1) b')) (by
        rw [map_neg, map_sub, comm_apply, comm_apply, ha', hb']
        have r1 : (G.res A I ia).f q ((G.res U A hA).f q z) =
            (G.res B I ib).f q ((G.res U B hB).f q z) := by
          rw [← ModuleCat.comp_apply, ← ModuleCat.comp_apply, ← HomologicalComplex.comp_f,
            ← HomologicalComplex.comp_f, G.res_comp, G.res_comp]
        rw [r1, sub_self, neg_zero])
    obtain ⟨y, _, _, _, hy, _⟩ := hmv A B U I hU hI hA hB ia ib q z a' b' t hz ha'.symm
      hb'.symm (by rw [ht, add_neg_cancel])
    have e : q - 1 = q - 1 := rfl
    exact ⟨y, hy⟩

/-! ## The zero presheaf -/

def zeroK (R : Type) [CommRing R] (Y : Type) [TopologicalSpace Y] : KComplex R Y where
  obj _ := (HomologicalComplex.zero : CochainComplex (ModuleCat.{0} R) ℤ)
  res _ _ _ := 𝟙 _
  res_id _ := rfl
  res_comp _ _ _ _ _ := Category.comp_id _

theorem zeroK_X {Y : Type} [TopologicalSpace Y] (K : KSet Y) (q : ℤ) :
    Subsingleton (((zeroK R Y).obj K).X q) :=
  subsingleton_of_isZero_mod _ ((HomologicalComplex.eval (ModuleCat.{0} R) (ComplexShape.up ℤ) q).map_isZero
    HomologicalComplex.isZero_zero)

theorem zeroK_homology {Y : Type} [TopologicalSpace Y] (K : KSet Y) (q : ℤ) :
    Subsingleton (((zeroK R Y).obj K).homology q) :=
  subsingleton_of_ex q (fun z _ => ⟨0, by
    have := zeroK_X (R := R) K q
    exact Subsingleton.elim _ _⟩)

theorem zeroK_homK (R : Type) [CommRing R] (Y : Type) [TopologicalSpace Y] [T2Space Y]
    [LocallyCompactSpace Y] : homK (zeroK R Y) := by
  refine ⟨fun q z _ => ⟨0, ?_⟩, ?_, ?_⟩
  · have := zeroK_X (R := R) (Y := Y) ⟨∅, isCompact_empty⟩ q
    exact Subsingleton.elim _ _
  · intro A B U I _ _ _ _ _ _ n z a b t _ _ _ _
    refine ⟨0, 0, 0, 0, ?_, ?_, ?_, ?_⟩
    · have := zeroK_X (R := R) U n
      exact Subsingleton.elim _ _
    · have := zeroK_X (R := R) A (n - 1)
      exact Subsingleton.elim _ _
    · have := zeroK_X (R := R) B (n - 1)
      exact Subsingleton.elim _ _
    · have := zeroK_X (R := R) I (n - 2)
      exact Subsingleton.elim _ _
  · intro K i
    have nb : ∀ L : KSet Y, L.1 ⊆ L.1 → ∃ M : KSet Y, L.1 ⊆ interior M.1 := by
      intro L _
      obtain ⟨M, hM, h⟩ := exists_compact_superset L.2
      exact ⟨⟨M, hM⟩, h⟩
    refine ⟨fun a => ?_, fun L hL h b _ => ⟨L, hL, Set.Subset.refl _, ?_⟩⟩
    · obtain ⟨M, hM⟩ := nb K (Set.Subset.refl _)
      refine ⟨M, hM, hM.trans interior_subset, 0, ?_⟩
      have := zeroK_homology (R := R) K i
      exact Subsingleton.elim _ _
    · have := zeroK_homology (R := R) L i
      exact Subsingleton.elim _ _

/-! ## The relief complex -/

section Relief

variable (n : ℕ) [NeZero n] {M : Type} [TopologicalSpace M] [T2Space M]
  [LocallyCompactSpace M] [ChartedSpace (EuclideanHalfSpace n) M] (X N : Set M)

theorem onePointClosure_univ :
    onePointClosure X ⟨Set.univ, isCompact_univ⟩ = X := by
  show Subtype.val '' (OnePoint.some ⁻¹' Set.univ) = X
  rw [Set.preimage_univ, Set.image_univ, Subtype.range_coe]

theorem relief_acyclic (hX : IsClosed X) (hN : IsTameBoundarySubmanifold n M N)
    (hdisj : ∀ x ∈ X, x ∉ interiorUnion n M N) (K : KSet (OnePoint ↥X)) (q : ℤ) :
    Subsingleton (((reliefComplex R n X N).obj K).homology q) := by
  have : LocallyCompactSpace ↥X := hX.locallyCompactSpace
  obtain ⟨hK, hP⟩ := ImplicitAtlas.Impl.Full.HA.ReliefConvention.reliefKSheaf R n M X N hX hN
  have hs := strongLower_of_pureK _ hP
  have hstalks := ImplicitAtlas.Full.XP.relief_stalks_proved R n M X N hX hN
  have hpt : ∀ (y : OnePoint ↥X) (p : ℤ),
      Subsingleton ((pointValue (reliefComplex R n X N) y).homology p) := by
    intro y p
    induction y using OnePoint.rec with
    | infty => exact hstalks.1 p
    | coe x =>
      by_cases hp : p = 0
      · subst hp
        exact (hstalks.2 x).2.2 (hdisj x.1 x.2)
      · exact (hstalks.2 x).1 p hp
  let u : KArrow (reliefComplex R n X N) (zeroK R (OnePoint ↥X)) :=
    { app := fun _ => 0
      naturality := fun _ _ _ => by rw [comp_zero, zero_comp] }
  have hu : stalkQuasiIso u := by
    intro y p
    have : Subsingleton (((reliefComplex R n X N).obj ⟨{y}, isCompact_singleton⟩).homology p) :=
      hpt y p
    have := zeroK_homology (R := R) (Y := OnePoint ↥X) ⟨{y}, isCompact_singleton⟩ p
    exact ⟨fun a b _ => Subsingleton.elim _ _, fun c => ⟨0, Subsingleton.elim _ _⟩⟩
  have h := (ImplicitAtlas.Full.XP.cech_norm_stalk_criterion R (OnePoint ↥X) _ _ hK
    (zeroK_homK R _) ⟨0, fun K i hi => hs K i hi⟩ ⟨0, fun K i _ => zeroK_homology K i⟩ u).2 hu
  have := zeroK_homology (R := R) K q
  exact ⟨fun a b => (h K q).1 (Subsingleton.elim _ _)⟩

/-- The pair with supports in a closed set missing `M° ∪ N°` has acyclic cone. -/
theorem ex_cone_of_disjoint (hX : IsClosed X) (hN : IsTameBoundarySubmanifold n M N)
    (hdisj : ∀ x ∈ X, x ∉ interiorUnion n M N) (m q : ℤ) :
    Ex (HA.cone ((regradeFunctor R m).map (pairArrow R N X))) q := by
  have key : ∀ (S : Set M), S = X →
      (∀ p, Ex (HA.cone ((regradeFunctor R ((n : ℤ) - 1)).map (pairArrow R N S))) p) →
      Ex (HA.cone ((regradeFunctor R m).map (pairArrow R N X))) q := by
    rintro S rfl h
    exact ex_cone_regrade _ m ((n : ℤ) - 1) q (q - m + ((n : ℤ) - 1)) (by ring) (h _)
  refine key _ (onePointClosure_univ X) (fun p => ?_)
  have h := relief_acyclic (R := R) n X N hX hN hdisj ⟨Set.univ, isCompact_univ⟩ (p + 1)
  change Subsingleton ((shiftComplex ((kCone (reliefArrow R n X N)).obj
    ⟨Set.univ, isCompact_univ⟩) (-1)).homology (p + 1)) at h
  rw [ImplicitAtlas.Full.XP.ReliefStalks.subsingleton_shift_neg_one_iff,
    add_sub_cancel_right] at h
  exact @ex_of_subsingleton R _ _ p h

/-- At finitely many points the relative cone is concentrated in cone degree zero for the
regrading by the dimension. -/
theorem ex_cone_of_finite (hX : X.Finite) (hN : IsTameBoundarySubmanifold n M N) (q : ℤ)
    (hq : q ≠ 0) : Ex (HA.cone ((regradeFunctor R n).map (pairArrow R N X))) q := by
  have hXc : IsClosed X := hX.isClosed
  have : LocallyCompactSpace ↥X := hXc.locallyCompactSpace
  have : Finite ↥X := hX.to_subtype
  have : Fintype ↥X := Fintype.ofFinite _
  classical
  obtain ⟨hK, _⟩ := ImplicitAtlas.Impl.Full.HA.ReliefConvention.reliefKSheaf R n M X N hXc hN
  have hstalks := ImplicitAtlas.Full.XP.relief_stalks_proved R n M X N hXc hN
  let S : Finset (OnePoint ↥X) := Finset.univ.image OnePoint.some
  have hS : ∀ y ∈ S, Subsingleton ((pointValue (reliefComplex R n X N) y).homology q) := by
    intro y hy
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.1 hy
    exact (hstalks.2 x).1 q hq
  have h := subsingleton_of_finite (reliefComplex R n X N) hK.1 hK.2.1 S q hS
  set K : KSet (OnePoint ↥X) := ⟨(S : Set _), S.finite_toSet.isCompact⟩ with hKdef
  have hXK : onePointClosure X K = X := by
    show Subtype.val '' (OnePoint.some ⁻¹' (S : Set (OnePoint ↥X))) = X
    have : (OnePoint.some ⁻¹' (S : Set (OnePoint ↥X))) = Set.univ := by
      ext x
      simp [S]
    rw [this, Set.image_univ, Subtype.range_coe]
  have key : ∀ (T : Set M), T = X →
      Ex (HA.cone ((regradeFunctor R ((n : ℤ) - 1)).map (pairArrow R N T))) (q - 1) →
      Ex (HA.cone ((regradeFunctor R n).map (pairArrow R N X))) q := by
    rintro T rfl h'
    exact ex_cone_regrade _ n ((n : ℤ) - 1) q (q - 1) (by ring) h'
  refine key _ hXK ?_
  change Subsingleton ((shiftComplex ((kCone (reliefArrow R n X N)).obj K) (-1)).homology q) at h
  rw [ImplicitAtlas.Full.XP.ReliefStalks.subsingleton_shift_neg_one_iff] at h
  exact @ex_of_subsingleton R _ _ (q - 1) h

end Relief

end ImplicitAtlas.Full.VA.PartialPurity

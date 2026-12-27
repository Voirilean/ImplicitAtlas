import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.AugQiso.LeftGrow
import ImplicitAtlas.Impl.Full.VA.PartialOrientationStalk.Off.Basic
import ImplicitAtlas.Impl.Full.VA.PartialOrientationStalk.DiagCont.Aux
import ImplicitAtlas.Impl.Full.VA.PartialOrientation.Abs.Germs
import ImplicitAtlas.Impl.Full.VA.PartialPurity.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence.Fibres
import ImplicitAtlas.Impl.Full.XP.TerminalAtlas.BoundaryOrientation.LocalGen
import ImplicitAtlas.Impl.Full.XP.Completion.HomologicalAlgebraConvention.Gluing

noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Set
open scoped Classical DirectSum

namespace ImplicitAtlas.Full.FA.AugmentedCoherence.AugQiso.GoodTwoOfThree

open ImplicitAtlas.Full.HA ImplicitAtlas.Full.VA
open ImplicitAtlas.Full.HA.PureGluingProof
open ImplicitAtlas.Impl.Full.VA.PartialOrientationStalk.DiagCont
open ImplicitAtlas.Impl.Full.VA.PartialOrientation.Abs

set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 1000000

/-! ## General homological input -/

section General

variable {R : Type} [CommRing R]

/-- A chain map commutes with the identifications of equal degrees. -/
theorem castX_map {C D : HA.ComplexOf R} (f : C ⟶ D) {a b : ℤ} (h : a = b) (x : C.X a) :
    HA.castX D h (f.f a x) = f.f b (HA.castX C h x) := by
  subst h
  simp [HA.castX]

/-- The horizontal boundary of an edge flag is the difference of the two vertex inclusions. -/
theorem edge_horizontal {S : Type} [PartialOrder S] [Fintype S]
    {D : HA.Diagram R S} {a b : S} (h : a < b) (n : ℤ)
    (z : (HA.flagValue D (edgeFlag h)).X n) :
    HA.flagHorizontal D 0 n (HA.flagIn D 1 n (edgeFlag h) z) =
      HA.flagIn D 0 n (HA.vertexFlag b) ((D.map h.le le_rfl h.le le_rfl).f n z) -
      HA.flagIn D 0 n (HA.vertexFlag a) ((D.map h.le le_rfl le_rfl h.le).f n z) := by
  rw [HA.flagHorizontal_in, Fin.sum_univ_two]
  simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_smul]
  rw [sub_eq_add_neg]
  have e0 : HA.flagIn D 0 n (HA.flagFace (edgeFlag h) 0)
        ((HA.flagFaceMap D (edgeFlag h) 0).f n z) =
      HA.flagIn D 0 n (HA.vertexFlag b) ((D.map h.le le_rfl h.le le_rfl).f n z) :=
    HA.flagIn_map_congr D 0 n (edgeFace_zero h) h.le _ _ h.le le_rfl z
  have e1 : HA.flagIn D 0 n (HA.flagFace (edgeFlag h) 1)
        ((HA.flagFaceMap D (edgeFlag h) 1).f n z) =
      HA.flagIn D 0 n (HA.vertexFlag a) ((D.map h.le le_rfl le_rfl h.le).f n z) :=
    HA.flagIn_map_congr D 0 n (edgeFace_one h) h.le _ _ le_rfl h.le z
  rw [e0, e1]

/-- All-degree version of `edge_cast`. -/
theorem edge_cast_gen {S : Type} [PartialOrder S] [Fintype S]
    {D : HA.Diagram R S} (a b : S) (h : a < b) (q : ℤ)
    (w : (HA.flagValue D (edgeFlag h)).X q)
    (n m : ℤ) (h0 : q = n) (e : n = m + ((0 : ℕ) : ℤ)) (hm : q = m) :
    HA.flagSumIn D 0 m (cast (congrArg (HA.flagColumn D 0) e)
      (HA.flagIn D 0 n (HA.vertexFlag b)
          ((D.map h.le le_rfl h.le le_rfl).f n (HA.castX (D.obj a b h.le) h0 w)) -
        HA.flagIn D 0 n (HA.vertexFlag a)
          ((D.map h.le le_rfl le_rfl h.le).f n (HA.castX (D.obj a b h.le) h0 w)))) =
      HA.castX (HA.totalDiagram D) hm
        ((HA.vertexIncl D b).f q ((D.map h.le le_rfl h.le le_rfl).f q w) -
          (HA.vertexIncl D a).f q ((D.map h.le le_rfl le_rfl h.le).f q w)) := by
  subst h0
  subst hm
  rw [castX_refl (HA.totalDiagram D), cast_column_sub D e, cast_flagIn D e, cast_flagIn D e,
    map_sub]
  simp only [HA.castX]
  rfl

/-- All-degree version of the edge boundary: the two vertex inclusions agree on the edge. -/
theorem edge_boundary_gen {S : Type} [PartialOrder S] [Fintype S]
    {D : HA.Diagram R S} (a b : S) (h : a < b) (q : ℤ)
    (w : (D.obj a b h.le).X q) (hw : (D.obj a b h.le).d q (q + 1) w = 0) :
    ∃ y : (HA.totalDiagram D).X (q - 1), (HA.totalDiagram D).d (q - 1) q y =
      (HA.vertexIncl D b).f q ((D.map h.le le_rfl h.le le_rfl).f q w) -
      (HA.vertexIncl D a).f q ((D.map h.le le_rfl le_rfl h.le).f q w) := by
  let σ : HA.BarFlag S 1 := edgeFlag h
  have h0 : q = (q - 1) + ((0 + 1 : ℕ) : ℤ) := by omega
  have hm : q = (q - 1) + 1 := by omega
  let x0 : (HA.flagValue D σ).X q := w
  let x : (HA.flagValue D σ).X ((q - 1) + ((0 + 1 : ℕ) : ℤ)) :=
    HA.castX (HA.flagValue D σ) h0 x0
  refine ⟨HA.flagSumIn D 1 (q - 1) (HA.flagIn D 1 _ σ x), ?_⟩
  have hd : (HA.flagValue D σ).d ((q - 1) + ((0 + 1 : ℕ) : ℤ))
      ((q - 1) + 1 + ((0 + 1 : ℕ) : ℤ)) x = 0 := by
    have hw0 : (HA.flagValue D σ).d q (q + 1) x0 = 0 := hw
    have qq := HA.castX_d (HA.flagValue D σ) h0
      (show q + 1 = (q - 1) + 1 + ((0 + 1 : ℕ) : ℤ) by omega) x0
    rw [hw0, map_zero] at qq
    exact qq
  have h1 := HA.totalDiagram_succ D (q - 1) 0 σ x
  rw [hd, map_zero, map_zero, smul_zero, add_zero] at h1
  refine castD (HA.totalDiagram D) hm _ (h1.trans ?_)
  rw [edge_horizontal h _ x]
  exact edge_cast_gen a b h q x0 ((q - 1) + ((0 + 1 : ℕ) : ℤ)) ((q - 1) + 1) h0
    (by omega) hm

/-- All-degree edge relation on homology. -/
theorem vertex_edge_gen {S : Type} [PartialOrder S] [Fintype S]
    {D : HA.Diagram R S} (a b : S) (h : a < b) (q : ℤ)
    (c : (D.obj a b h.le).homology q) :
    HomologicalComplex.homologyMap (HA.vertexIncl D b) q
        (HomologicalComplex.homologyMap (D.map h.le le_rfl h.le le_rfl) q c) =
      HomologicalComplex.homologyMap (HA.vertexIncl D a) q
        (HomologicalComplex.homologyMap (D.map h.le le_rfl le_rfl h.le) q c) := by
  obtain ⟨z, rfl⟩ := homologyπ_surjective (C := D.obj a b h.le) q c
  rw [map_homologyπ, map_homologyπ, map_homologyπ, map_homologyπ, ← sub_eq_zero, ← map_sub,
    homologyπ_eq_zero_iff]
  obtain ⟨y, hy⟩ := edge_boundary_gen (R := R) a b h q ((D.obj a b h.le).iCycles q z)
    (d_iCycles_apply _ _ _)
  refine ⟨y, hy.trans ?_⟩
  rw [map_sub, iCycles_map, iCycles_map, iCycles_map, iCycles_map]

/-- Abstract degreewise 2-of-3 for functions. -/
theorem bijective_of_comm {A B D E : Type*} (f : A → D) (v : B → A) (h : E → D) (u : B → E)
    (heq : ∀ z, h (u z) = f (v z))
    (hv : Function.Bijective v) (hh : Function.Bijective h) (hu : Function.Bijective u) :
    Function.Bijective f := by
  constructor
  · intro x y hxy
    obtain ⟨x', rfl⟩ := hv.2 x
    obtain ⟨y', rfl⟩ := hv.2 y
    have h1 : h (u x') = h (u y') := by rw [heq, heq, hxy]
    have h2 : u x' = u y' := hh.1 h1
    have h3 : x' = y' := hu.1 h2
    rw [h3]
  · intro d
    obtain ⟨e, rfl⟩ := hh.2 d
    obtain ⟨z, rfl⟩ := hu.2 e
    exact ⟨v z, (heq z).symm⟩

/-- Two-of-three for vertex inclusions of a homotopy diagram on a poset. -/
theorem vertexIncl_quasiIso_of_edge {S : Type} [PartialOrder S] [Fintype S]
    (D : HA.Diagram R S) (a b : S) (hab : a ≤ b)
    (hu : HA.isQuasiIso (D.map hab le_rfl hab le_rfl))
    (hv : HA.isQuasiIso (D.map hab le_rfl le_rfl hab))
    (hb : HA.isQuasiIso (HA.vertexIncl D b)) :
    HA.isQuasiIso (HA.vertexIncl D a) := by
  by_cases hab' : a = b
  · subst hab'
    exact hb
  have hlt : a < b := lt_of_le_of_ne hab hab'
  intro q
  exact bijective_of_comm
    (fun z => (HomologicalComplex.homologyMap (HA.vertexIncl D a) q).hom z)
    (fun z => (HomologicalComplex.homologyMap (D.map hab le_rfl le_rfl hab) q).hom z)
    (fun z => (HomologicalComplex.homologyMap (HA.vertexIncl D b) q).hom z)
    (fun z => (HomologicalComplex.homologyMap (D.map hab le_rfl hab le_rfl) q).hom z)
    (fun z => vertex_edge_gen a b hlt q z)
    (hv q) (hb q) (hu q)

/-- Transfer of bijectivity from chain degree `n` to regraded cochain degree `0`. -/
theorem regrade_bijective_zero {K L : ChainComplex (ModuleCat.{0} R) ℕ} (f : K ⟶ L)
    (m : ℤ) (n : ℕ) (hn : m = (n : ℤ))
    (h : Function.Bijective (HomologicalComplex.homologyMap f n)) :
    Function.Bijective (HomologicalComplex.homologyMap
      ((HA.regradeFunctor R m).map f) 0) := by
  subst hn
  have hN : (ImplicitAtlas.chainIndex ((n : ℤ))).f n = 0 := by
    show (n : ℤ) - (n : ℤ) = 0
    omega
  let eK := K.extendHomologyIso (ImplicitAtlas.chainIndex ((n : ℤ))) hN
  let eL := L.extendHomologyIso (ImplicitAtlas.chainIndex ((n : ℤ))) hN
  let Fmap := HomologicalComplex.homologyMap ((HA.regradeFunctor R ((n : ℤ))).map f) 0
  have e := ext_inv_naturality f (n : ℤ) n hN
  have hF : Fmap = eK.hom ≫ HomologicalComplex.homologyMap f n ≫ eL.inv := by
    calc Fmap = (eK.hom ≫ eK.inv) ≫ Fmap := by rw [Iso.hom_inv_id, Category.id_comp]
      _ = eK.hom ≫ (eK.inv ≫ Fmap) := by rw [Category.assoc]
      _ = eK.hom ≫ (HomologicalComplex.homologyMap f n ≫ eL.inv) := by rw [e]
  haveI : IsIso (HomologicalComplex.homologyMap f n) :=
    (ConcreteCategory.isIso_iff_bijective _).2 h
  have : IsIso Fmap := by
    rw [hF]
    infer_instance
  exact (ConcreteCategory.isIso_iff_bijective Fmap).1 this

end General

section Main

theorem good_two_of_three
    {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    {R : Type} [CommRing R] {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ}
    (A : ImplicitAtlas.Full.GA.Atlas X ι d)
    (hU : ImplicitAtlas.Full.GA.UnitsAt A.lab R) (x : X)
    {a b : Finset ι}
    (hab : a ⊆ b)
    (hga : ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence.Good A x a)
    (hgb : ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence.Good A x b)
    (hqb : ImplicitAtlas.Full.HA.isQuasiIso
      (ImplicitAtlas.Full.HA.vertexIncl
        (ImplicitAtlas.Full.VA.relDiagram A R hU ⟨{x}, isCompact_singleton⟩) b)) :
    ImplicitAtlas.Full.HA.isQuasiIso
      (ImplicitAtlas.Full.HA.vertexIncl
        (ImplicitAtlas.Full.VA.relDiagram A R hU ⟨{x}, isCompact_singleton⟩) a) := by
  classical
  by_cases hba : a = b
  · subst hba
    exact hqb
  by_cases hbd : x ∈ A.boundary
  · -- Boundary point: both source and totalization have vanishing homology.
    let K : KSet X := ⟨{x}, isCompact_singleton⟩
    have hsub : ∀ (s t : Finset ι) (hst : s ⊆ t) (q : ℤ),
        Subsingleton (((VA.relDiagram A R hU K).obj s t hst).homology q) := by
      intro s t hst q
      change Subsingleton (((VA.partialRel A R s t).obj K).homology q)
      by_cases hq : q = 0
      · subst hq
        exact ImplicitAtlas.Impl.Full.VA.PartialOrientationStalk.Off.stalk_vanish
          A s t hU hst x (Or.inr hbd)
      · exact (VA.PartialPurity.purity A s t R hU hst).1.2.1 x q hq
    intro q
    have hsrc : Subsingleton (((VA.relDiagram A R hU K).obj a a le_rfl).homology q) :=
      hsub a a (Finset.Subset.refl a) q
    have htot : Subsingleton ((HA.totalDiagram (VA.relDiagram A R hU K)).homology q) := by
      apply subsingleton_of_ex (i := q)
      apply total_ex (i := q)
      intro p _ σ
      exact ex_of_subsingleton
        (C := HA.flagValue (VA.relDiagram A R hU K) σ) (i := q + (p : ℤ))
        (h := hsub (σ 0) (σ (Fin.last p)) (σ.monotone (Fin.zero_le _)) (q + (p : ℤ)))
    exact ⟨fun u v _ => hsrc.elim u v, fun y => ⟨0, htot.elim _ _⟩⟩
  · -- Interior point: degreewise 2-of-3 via the edge relation and two transfers.
    have hxa : x ∈ A.regularImage a :=
      (ImplicitAtlas.Impl.Full.XP.TerminalAtlas.BoundaryOrientation.mem_regularImage_iff_good
        A a x).2 hga
    have hxb : x ∈ A.regularImage b :=
      (ImplicitAtlas.Impl.Full.XP.TerminalAtlas.BoundaryOrientation.mem_regularImage_iff_good
        A b x).2 hgb
    let K : KSet X := ⟨{x}, isCompact_singleton⟩
    have hqu : HA.isQuasiIso ((VA.relDiagram A R hU K).map hab le_rfl hab le_rfl) := by
      have hmap : (VA.relDiagram A R hU K).map hab le_rfl hab le_rfl =
          (VA.relTransfer A R a b hab (Finset.Subset.refl b) (Finset.Subset.refl b)).app K := by
        rw [VA.relDiagram_map, VA.transitionWeight_self, one_smul]
      rw [hmap]
      exact ImplicitAtlas.Full.FA.AugmentedCoherence.AugQiso.leftGrow_quasiIso
        A R hU a b hab x hxa hxb
    have hqv : HA.isQuasiIso ((VA.relDiagram A R hU K).map hab le_rfl le_rfl hab) := by
      have hmap : (VA.relDiagram A R hU K).map hab le_rfl le_rfl hab =
          VA.transitionWeight A.lab R hU b a •
            (VA.relTransfer A R a b (Finset.Subset.refl a) (Finset.Subset.refl a) hab).app K := by
        rw [VA.relDiagram_map]
      rw [hmap]
      have hrel : HA.isQuasiIso ((VA.relTransfer A R a b (Finset.Subset.refl a) (Finset.Subset.refl a) hab).app K) := by
        intro q
        by_cases hq : q = 0
        · subst hq
          have hm0 : 0 ≤ d + (GA.dimE A.lab Finset.univ : ℤ) := by
            obtain ⟨y, hy, _⟩ := hxa
            have h1 := (A.regular_dimension a y hy).1
            have h2 : GA.dimE A.lab a ≤ GA.dimE A.lab Finset.univ :=
              Finset.sum_le_sum_of_subset (Finset.subset_univ _)
            omega
          obtain ⟨n, hn⟩ : ∃ n : ℕ, (n : ℤ) = d + (GA.dimE A.lab Finset.univ : ℤ) :=
            ⟨_, Int.toNat_of_nonneg hm0⟩
          have hbij := ImplicitAtlas.Impl.Full.VA.PartialOrientationStalk.Off.twisted_bij
            (R := R) A a b hU hab x hxa hxb hbd n hn
          exact regrade_bijective_zero
            (VA.twistedTransfer A R a b (Finset.Subset.refl a) (Finset.Subset.refl a) hab K)
            (d + (GA.dimE A.lab Finset.univ : ℤ)) n hn.symm hbij
        · have hsrc : Subsingleton (((VA.partialRel A R a b).obj K).homology q) :=
            (VA.PartialPurity.purity A a b R hU hab).1.2.1 x q hq
          have htgt : Subsingleton (((VA.partialRel A R a a).obj K).homology q) :=
            (VA.PartialPurity.purity A a a R hU (Finset.Subset.refl a)).1.2.1 x q hq
          exact ⟨fun u v _ => hsrc.elim u v, fun y => ⟨0, htgt.elim _ _⟩⟩
      intro q
      have hr : IsUnit (VA.transitionWeight A.lab R hU b a) :=
        VA.transitionWeight_unit A.lab R hU b a
      exact ImplicitAtlas.Impl.Full.VA.PartialOrientation.Abs.bij_smul
        (fun z => (HomologicalComplex.homologyMap
          (VA.transitionWeight A.lab R hU b a •
            (VA.relTransfer A R a b (Finset.Subset.refl a) (Finset.Subset.refl a) hab).app K) q).hom z)
        (fun z => (HomologicalComplex.homologyMap
          ((VA.relTransfer A R a b (Finset.Subset.refl a) (Finset.Subset.refl a) hab).app K) q).hom z)
        (VA.transitionWeight A.lab R hU b a) hr
        (fun z => ImplicitAtlas.Impl.Full.VA.PartialOrientation.Abs.hsmul
          (VA.transitionWeight A.lab R hU b a)
          ((VA.relTransfer A R a b (Finset.Subset.refl a) (Finset.Subset.refl a) hab).app K) q z)
        (hrel q)
    exact vertexIncl_quasiIso_of_edge (VA.relDiagram A R hU K) a b hab hqu hqv hqb

end Main


end ImplicitAtlas.Full.FA.AugmentedCoherence.AugQiso.GoodTwoOfThree

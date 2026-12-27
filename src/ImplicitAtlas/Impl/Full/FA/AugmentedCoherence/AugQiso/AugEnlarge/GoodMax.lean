import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.AugQiso.Subposet
import ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence.Fibres
import ImplicitAtlas.Impl.Full.VA.PartialOrientationStalk.Off.Basic
import ImplicitAtlas.Impl.Full.VA.PartialPurity.Basic

/-!
# The largest good index set at a point

At a point `x` the index sets which have a regular point over `x` are closed under union, so
there is a largest one `M`.  In the diagram of relative partial virtual cochains at `x`, the
terms outside `M` are acyclic and the maps which shrink the right index inside `M` are
quasi-isomorphisms.  Hence the vertex inclusion at `M` is a quasi-isomorphism.
-/

noncomputable section
set_option linter.unusedSectionVars false

open CategoryTheory TopologicalSpace Set
open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.HA
open ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence

namespace ImplicitAtlas.Full.FA.AugmentedCoherence.AugQiso.GoodMax

set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 1000000

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ} (A : GA.Atlas X ι d)
  (R : Type) [CommRing R]

/-- Some index set is good and contains every good one. -/
theorem exists_largest (x : X) :
    ∃ M : Finset ι, Good A x M ∧ ∀ I : Finset ι, Good A x I → I ⊆ M := by
  classical
  obtain ⟨I₀, h₀⟩ := good_cover A x
  have key : ∀ s : Finset (Finset ι), (∀ J ∈ s, Good A x J) → Good A x (I₀ ∪ s.sup id) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro _
      have e : I₀ ∪ (∅ : Finset (Finset ι)).sup id = I₀ := by
        rw [Finset.sup_empty]
        exact Finset.union_empty I₀
      rw [e]
      exact h₀
    | @insert J s _ ih =>
      intro hs
      have hJ : Good A x J := hs J (Finset.mem_insert_self J s)
      have h1 := good_union A hJ (ih fun K hK => hs K (Finset.mem_insert_of_mem hK))
      have e : I₀ ∪ (insert J s).sup id = J ∪ (I₀ ∪ s.sup id) := by
        rw [Finset.sup_insert]
        exact Finset.union_left_comm I₀ J (s.sup id)
      rw [e]
      exact h1
  refine ⟨I₀ ∪ (Finset.univ.filter fun I => Good A x I).sup id,
    key _ fun J hJ => (Finset.mem_filter.1 hJ).2, fun I hI => ?_⟩
  have hm : I ∈ Finset.univ.filter (fun I => Good A x I) :=
    Finset.mem_filter.2 ⟨Finset.mem_univ I, hI⟩
  have h2 : I ⊆ (Finset.univ.filter fun I => Good A x I).sup id :=
    Finset.le_sup (f := id) hm
  exact h2.trans Finset.subset_union_right

theorem regularImage_of_good {x : X} {I : Finset ι} (h : Good A x I) :
    x ∈ A.regularImage I := by
  obtain ⟨y, p⟩ := h
  exact ⟨y.val, y.property, p⟩

theorem good_of_regularImage {x : X} {I : Finset ι} (h : x ∈ A.regularImage I) :
    Good A x I := by
  obtain ⟨y, hy, p⟩ := h
  exact ⟨⟨y, hy⟩, p⟩

/-- A set between a good set and the footprint of a good set is good. -/
theorem good_between {x : X} {a b M : Finset ι} (hab : a ⊆ b) (hbM : b ⊆ M)
    (ha : Good A x a) (hM : Good A x M) : Good A x b := by
  have hfoot : A.base x ∈ A.charts.foot ∅ b := by
    obtain ⟨z, q⟩ := hM
    obtain ⟨y, _, p⟩ :=
      (A.compatible.2.1 ∅ b M (Finset.empty_subset b) hbM z.val (A.base x)).1 q
    exact mem_foot_of_over A p
  obtain ⟨y, p⟩ := ha
  obtain ⟨w, hw⟩ := lift_over A hab y p hfoot
  exact ⟨w, over_of_foot A hab hw p⟩

/-- Away from the boundary, the transfer `(I, J) → (I, I)` at a point of `V_I ∩ V_J` is
bijective on degree zero cohomology. -/
theorem transfer_bij (hU : GA.UnitsAt A.lab R) (I J : Finset ι) (hIJ : I ⊆ J) (x : X)
    (hxI : x ∈ A.regularImage I) (hxJ : x ∈ A.regularImage J) (hb : x ∉ A.boundary) :
    Function.Bijective (HomologicalComplex.homologyMap
      ((VA.relTransfer A R I J (Finset.Subset.refl I) (Finset.Subset.refl I) hIJ).app
        ⟨{x}, isCompact_singleton⟩) 0) := by
  have hm0 : 0 ≤ d + (GA.dimE A.lab Finset.univ : ℤ) := by
    obtain ⟨y, hy, _⟩ := hxI
    have h1 := (A.regular_dimension I y hy).1
    have h2 : GA.dimE A.lab I ≤ GA.dimE A.lab Finset.univ :=
      Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    omega
  obtain ⟨n, hn⟩ : ∃ n : ℕ, (n : ℤ) = d + (GA.dimE A.lab Finset.univ : ℤ) :=
    ⟨_, Int.toNat_of_nonneg hm0⟩
  have htw := ImplicitAtlas.Impl.Full.VA.PartialOrientationStalk.Off.twisted_bij
    (R := R) A I J hU hIJ x hxI hxJ hb n hn
  have hq : d + (GA.dimE A.lab Finset.univ : ℤ) - (n : ℤ) = 0 := by omega
  have h1 : QuasiIsoAt (VA.twistedTransfer A R I J (Finset.Subset.refl I)
      (Finset.Subset.refl I) hIJ ⟨{x}, isCompact_singleton⟩) n :=
    (quasiIsoAt_iff_isIso_homologyMap _ _).2
      ((ConcreteCategory.isIso_iff_bijective _).2 htw)
  have h2 : QuasiIsoAt (HomologicalComplex.extendMap (VA.twistedTransfer A R I J
      (Finset.Subset.refl I) (Finset.Subset.refl I) hIJ ⟨{x}, isCompact_singleton⟩)
      (chainIndex (d + (GA.dimE A.lab Finset.univ : ℤ)))) 0 :=
    (HomologicalComplex.quasiIsoAt_extendMap_iff _
      (chainIndex (d + (GA.dimE A.lab Finset.univ : ℤ))) hq).2 h1
  rw [quasiIsoAt_iff_isIso_homologyMap] at h2
  exact (ConcreteCategory.isIso_iff_bijective _).1 h2

theorem smul_bij {C D : ComplexOf R} (f : C ⟶ D) (w : R) (hw : IsUnit w) (q : ℤ)
    (h : Function.Bijective (HomologicalComplex.homologyMap f q)) :
    Function.Bijective (HomologicalComplex.homologyMap (w • f) q) := by
  have hsm : ∀ v, HomologicalComplex.homologyMap (w • f) q v =
      w • HomologicalComplex.homologyMap f q v := fun v =>
    ImplicitAtlas.Impl.Full.VA.PartialOrientationStalk.Off.homologyMap_of_smul f (w • f) w
      (fun _ _ => rfl) q v
  refine ⟨fun a b e => h.1 (hw.smul_left_cancel.1 ?_), fun b => ?_⟩
  · exact (hsm a).symm.trans (e.trans (hsm b))
  · obtain ⟨a, ha⟩ := h.2 ((↑hw.unit⁻¹ : R) • b)
    refine ⟨a, (hsm a).trans ?_⟩
    rw [ha, smul_smul, IsUnit.mul_val_inv, one_smul]

/-- The terms whose right index leaves the largest good set are acyclic. -/
theorem acyclic_outside (hU : GA.UnitsAt A.lab R) (x : X) {M : Finset ι}
    (hmax : ∀ I : Finset ι, Good A x I → I ⊆ M) (a b : Finset ι) (h : a ⊆ b)
    (hb : ¬ b ⊆ M) (q : ℤ) :
    Subsingleton (((VA.partialRel A R a b).obj ⟨{x}, isCompact_singleton⟩).homology q) := by
  by_cases hq : q = 0
  swap
  · exact (ImplicitAtlas.Full.VA.PartialPurity.purity A a b R hU h).1.2.1 x q hq
  subst hq
  refine ImplicitAtlas.Impl.Full.VA.PartialOrientationStalk.Off.stalk_vanish
    (R := R) A a b hU h x (Or.inl fun hx => hb (hmax b (good_of_regularImage A hx.2)))

/-- Inside the largest good set the maps shrinking the right index are quasi-isomorphisms. -/
theorem shrink_quasiIso (hU : GA.UnitsAt A.lab R) (x : X) {M : Finset ι} (hM : Good A x M)
    (a b b' : Finset ι) (h : a ⊆ b) (h' : a ⊆ b') (r : b' ⊆ b) (hb : b ⊆ M) :
    HA.isQuasiIso ((VA.relDiagram A R hU ⟨{x}, isCompact_singleton⟩).map
      (a := a) (b := b) (c := a) (d := b') h h' le_rfl r) := by
  intro q
  show Function.Bijective (HomologicalComplex.homologyMap
    (VA.transitionWeight A.lab R hU b b' •
      (VA.relTransfer A R a b (Finset.Subset.refl a) h' r).app
        ⟨{x}, isCompact_singleton⟩) q)
  refine smul_bij R _ _ (VA.transitionWeight_unit A.lab R hU b b') q ?_
  have hzero : Subsingleton (((VA.partialRel A R a b).obj
        ⟨{x}, isCompact_singleton⟩).homology q) →
      Subsingleton (((VA.partialRel A R a b').obj ⟨{x}, isCompact_singleton⟩).homology q) →
      Function.Bijective (HomologicalComplex.homologyMap
        ((VA.relTransfer A R a b (Finset.Subset.refl a) h' r).app
          ⟨{x}, isCompact_singleton⟩) q) := fun h1 h2 =>
    ⟨fun u v _ => h1.elim u v, fun v => ⟨0, h2.elim _ _⟩⟩
  by_cases hq : q = 0
  swap
  · exact hzero ((ImplicitAtlas.Full.VA.PartialPurity.purity A a b R hU h).1.2.1 x q hq)
      ((ImplicitAtlas.Full.VA.PartialPurity.purity A a b' R hU h').1.2.1 x q hq)
  subst hq
  have hvan : ∀ (c : Finset ι) (hc : a ⊆ c), x ∉ A.regularImage a ∨ x ∈ A.boundary →
      Subsingleton (((VA.partialRel A R a c).obj ⟨{x}, isCompact_singleton⟩).homology 0) := by
    intro c hc hx
    refine ImplicitAtlas.Impl.Full.VA.PartialOrientationStalk.Off.stalk_vanish
      (R := R) A a c hU hc x ?_
    exact hx.imp (fun hn hh => hn hh.1) id
  by_cases hbd : x ∈ A.boundary
  · exact hzero (hvan b h (Or.inr hbd)) (hvan b' h' (Or.inr hbd))
  by_cases hxa : x ∈ A.regularImage a
  swap
  · exact hzero (hvan b h (Or.inl hxa)) (hvan b' h' (Or.inl hxa))
  have ha : Good A x a := good_of_regularImage A hxa
  have hxb : x ∈ A.regularImage b := regularImage_of_good A (good_between A h hb ha hM)
  have hxb' : x ∈ A.regularImage b' :=
    regularImage_of_good A (good_between A h' (r.trans hb) ha hM)
  have htot := transfer_bij A R hU a b h x hxa hxb hbd
  have hsnd := transfer_bij A R hU a b' h' x hxa hxb' hbd
  have hcomp : (VA.relTransfer A R a b (Finset.Subset.refl a) h' r).app
          ⟨{x}, isCompact_singleton⟩ ≫
        (VA.relTransfer A R a b' (Finset.Subset.refl a) (Finset.Subset.refl a) h').app
          ⟨{x}, isCompact_singleton⟩ =
      (VA.relTransfer A R a b (Finset.Subset.refl a) (Finset.Subset.refl a) h).app
        ⟨{x}, isCompact_singleton⟩ :=
    congrArg (fun u => u.app (⟨{x}, isCompact_singleton⟩ : KSet X))
      (VA.relTransfer_comp A R a b (Finset.Subset.refl a) h' r (Finset.Subset.refl a)
        (Finset.Subset.refl a) h')
  rw [← hcomp, HomologicalComplex.homologyMap_comp] at htot
  refine ⟨fun u v e => htot.1 ?_, fun v => ?_⟩
  · simp only [ModuleCat.comp_apply]
    rw [e]
  · obtain ⟨u, hu⟩ := htot.2 (HomologicalComplex.homologyMap
      ((VA.relTransfer A R a b' (Finset.Subset.refl a) (Finset.Subset.refl a) h').app
        ⟨{x}, isCompact_singleton⟩) 0 v)
    exact ⟨u, hsnd.1 (by rw [ModuleCat.comp_apply] at hu; exact hu)⟩

/-- The vertex inclusion at the largest good set of a point is a quasi-isomorphism. -/
theorem good_max {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    {R : Type} [CommRing R] {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ}
    (A : GA.Atlas X ι d) (hU : GA.UnitsAt A.lab R) (x : X) :
    ∃ M : Finset ι,
      ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence.Good A x M ∧
      (∀ I : Finset ι,
        ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence.Good A x I → I ⊆ M) ∧
      ImplicitAtlas.Full.HA.isQuasiIso
        (ImplicitAtlas.Full.HA.vertexIncl
          (ImplicitAtlas.Full.VA.relDiagram A R hU ⟨{x}, isCompact_singleton⟩) M) := by
  obtain ⟨M, hM, hmax⟩ := exists_largest A x
  refine ⟨M, hM, hmax, vertexIncl_quasiIso_of_acyclic _ M
    (fun a b h hb q => ?_) (fun a b b' h h' r hb => ?_)⟩
  · exact acyclic_outside A R hU x hmax a b h hb q
  · exact shrink_quasiIso A R hU x hM a b b' h h' r hb

end ImplicitAtlas.Full.FA.AugmentedCoherence.AugQiso.GoodMax

end

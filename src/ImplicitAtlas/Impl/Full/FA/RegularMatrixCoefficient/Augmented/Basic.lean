import Mathlib
import ImplicitAtlas.Specs.Full.FA.RegularAugmented
import ImplicitAtlas.Impl.Full.VA.StratumTotal.Basic
import ImplicitAtlas.Impl.Full.VA.BoundaryPartial.Boundary
import ImplicitAtlas.Impl.Full.VA.VirtualFunctional.Basic
import ImplicitAtlas.Impl.Full.GA.StabilizerOrientation.Free
import ImplicitAtlas.Impl.Full.FA.DiagonalUnit.Unit
import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.StratumTotal.Support
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.Coefficient.Basic

/-!
The augmented side of Pardon (7.8.2): when every chart is regular and the virtual dimension is
zero, only the top closed stratum contributes.

* The lower closed strata have negative dimension, so their base spaces are empty.
* The top closed stratum has dimension zero, so its boundary is empty.
* Hence all the terms of (7.3.3) except the top vertex, and all the terms of (7.3.4), are zero.
  The embedding `relTop` of the top term is then surjective and `mu = 0`.

No quasi-isomorphism theorem is used.
-/

noncomputable section

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 1000000

open CategoryTheory CategoryTheory.Limits
open scoped Classical TensorProduct DirectSum

namespace ImplicitAtlas.Impl.Full.FA.RegularMatrixCoefficient.Augmented

open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.VA ImplicitAtlas.Full.VA.StratumTotal
  ImplicitAtlas.Full.FA ImplicitAtlas.Full.FA.AugmentedFlow
  ImplicitAtlas.Full.FA.RegularMatrixCoefficient

/-! ## Transport along equalities of degrees -/

section Transport

variable {R : Type} [CommRing R]

theorem f_heq {C D : HA.ComplexOf R} (f : C ⟶ D) {i j : ℤ} (h : i = j) {x : C.X i} {y : C.X j}
    (hxy : HEq x y) : HEq ((f.f i).hom x) ((f.f j).hom y) := by
  subst h
  rw [eq_of_heq hxy]

theorem xiso_heq (C : HA.ComplexOf R) {i j : ℤ} (h : i = j) (x : C.X i) :
    HEq ((C.XIsoOfEq h).hom.hom x) x := by
  subst h
  rfl

theorem xiso_inv_heq (C : HA.ComplexOf R) {i j : ℤ} (h : i = j) (x : C.X j) :
    HEq ((C.XIsoOfEq h).inv.hom x) x := by
  subst h
  rfl

theorem xiso_hom_inv (C : HA.ComplexOf R) {i j : ℤ} (h : i = j) (x : C.X j) :
    (C.XIsoOfEq h).hom.hom ((C.XIsoOfEq h).inv.hom x) = x := by
  subst h
  rfl

theorem d_xiso_inv (C : HA.ComplexOf R) {a b i j : ℤ} (h : a = i) (h' : b = j) (x : C.X i) :
    (C.d a b).hom ((C.XIsoOfEq h).inv.hom x) = (C.XIsoOfEq h').inv.hom ((C.d i j).hom x) := by
  subst h
  subst h'
  rfl

theorem comm_apply {C D : HA.ComplexOf R} (f : C ⟶ D) (i j : ℤ) (x : C.X i) :
    (D.d i j).hom ((f.f i).hom x) = (f.f j).hom ((C.d i j).hom x) :=
  congrArg (fun m => m.hom x) (f.comm i j)

theorem exists_cycle0' (C : HA.ComplexOf R) (x : C.X 0) (hx : (C.d 0 1).hom x = 0) :
    ∃ c : C.cycles 0, (C.iCycles 0).hom c = x := by
  let k : ModuleCat.of R R ⟶ C.X 0 := ModuleCat.ofHom (LinearMap.toSpanSingleton R (C.X 0) x)
  have hk : k ≫ C.d 0 1 = 0 := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext_ring
    show (C.d 0 1).hom ((1 : R) • x) = 0
    rw [one_smul]
    exact hx
  refine ⟨(C.liftCycles k 1 (by simp) hk).hom (1 : R), ?_⟩
  refine (congrArg (fun m => m.hom (1 : R)) (C.liftCycles_i k 1 (by simp) hk)).trans ?_
  exact one_smul R x

/-- A term of a complex isomorphic to one which vanishes in that degree. -/
theorem zero_of_iso {C D : HA.ComplexOf R} (e : C ≅ D) (m : ℤ) (h : ∀ y : D.X m, y = 0)
    (x : C.X m) : x = 0 := by
  have h1 : (e.inv.f m).hom ((e.hom.f m).hom x) = x :=
    congrArg (fun φ : C ⟶ C => (φ.f m).hom x) e.hom_inv_id
  rw [h ((e.hom.f m).hom x), map_zero] at h1
  exact h1.symm

theorem zero_of_eq {C D : HA.ComplexOf R} (e : C = D) (h : ∀ (m : ℤ) (y : D.X m), y = 0)
    (m : ℤ) (x : C.X m) : x = 0 := by
  subst e
  exact h m x

theorem castX_castX (C : HA.ComplexOf R) {a b : ℤ} (e : a = b) (e' : b = a) (x : C.X a) :
    HA.castX C e' (HA.castX C e x) = x := by
  subst e
  rfl

end Transport

/-! ## A total complex concentrated at the top vertex -/

section Vertex

variable {R : Type} [CommRing R] {T : Type} [PartialOrder T] [Fintype T] (F : HA.Diagram R T)

theorem vertexIncl_injective (s : T) (q : ℤ) :
    Function.Injective ((HA.vertexIncl F s).f q).hom := by
  intro a b h
  have h' : HA.vertexInclAux F s q a = HA.vertexInclAux F s q b := h
  simp only [HA.vertexInclAux, LinearMap.comp_apply, HA.flagSumIn, HA.flagIn] at h'
  have h1 := congrArg
    (DirectSum.component R ℕ (fun r => HA.flagColumn F r (q + (r : ℤ))) 0) h'
  rw [DirectSum.component.lof_self, DirectSum.component.lof_self] at h1
  have h2 := congrArg (DirectSum.component R (HA.BarFlag T 0)
    (fun τ => ↥((HA.flagValue F τ).X (q + ((0 : ℕ) : ℤ)))) (HA.vertexFlag s)) h1
  rw [DirectSum.component.lof_self, DirectSum.component.lof_self] at h2
  have h3 := congrArg (HA.castX (HA.flagValue F (HA.vertexFlag s))
    (by simp : q + ((0 : ℕ) : ℤ) = q)) h2
  exact (castX_castX _ _ _ a).symm.trans (h3.trans (castX_castX _ _ _ b))

/-- If all the terms beginning below the maximum vanish, the maximal vertex generates the total
complex. -/
theorem vertexIncl_surjective (top : T) (htop : ∀ a, a ≤ top)
    (h0 : ∀ (a b : T) (h : a ≤ b), a ≠ top → ∀ (m : ℤ) (x : (F.obj a b h).X m), x = 0)
    (q : ℤ) (z : (HA.totalDiagram F).X q) : ∃ y, ((HA.vertexIncl F top).f q).hom y = z := by
  have key : (LinearMap.range (HA.vertexInclAux F top q)).mkQ = 0 := by
    refine flagSum_linearMap_ext fun p σ y => ?_
    rw [LinearMap.zero_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    by_cases hσ : σ 0 = top
    · cases p with
      | zero =>
        have e : σ = HA.vertexFlag top := by
          ext i
          rw [Fin.eq_zero i, hσ]
          rfl
        subst e
        refine ⟨HA.castX (HA.flagValue F (HA.vertexFlag top))
          (by simp : q + ((0 : ℕ) : ℤ) = q) y, ?_⟩
        unfold HA.vertexInclAux
        simp only [LinearMap.comp_apply]
        exact congrArg (fun w => HA.flagSumIn F 0 q (HA.flagIn F 0 _ (HA.vertexFlag top) w))
          (castX_castX _ _ _ y)
      | succ p =>
        have h1 : σ 0 < σ 1 := σ.strictMono Fin.zero_lt_one
        rw [hσ] at h1
        exact absurd (lt_of_lt_of_le h1 (htop _)) (lt_irrefl _)
    · have hy : y = 0 := h0 _ _ _ hσ _ y
      rw [hy, map_zero, map_zero]
      exact Submodule.zero_mem _
  have h := LinearMap.congr_fun key z
  rw [LinearMap.zero_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h
  exact h

end Vertex

/-! ## Boundary chains of a boundaryless atlas -/

theorem boundaryK_eq_zero {Y : Type} [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
    {ι : Type} [DecidableEq ι] [Fintype ι] {e : ℤ} (A : GA.Atlas Y ι e) (R : Type) [CommRing R]
    (I J : Finset ι) (K : KSet Y) (m : ℤ) (hb : A.boundary = ∅)
    (x : ((boundaryK A R I J).obj K).X m) : x = 0 := by
  have hsupp : ∀ p, p ∈ (boundarySupport A I J K)ᶜ := by
    intro p hp
    rw [mem_boundarySupport] at hp
    obtain ⟨-, z, ⟨-, hz⟩, -⟩ := hp
    rw [hb] at hz
    exact hz
  have h0 : ∀ i : ℕ, IsZero ((HA.singularPair R (boundarySupport A I J K)ᶜ).X i) :=
    Impl.Full.XP.Completion.VirtualCycle.StratumTotal.isZero_singularPair_of_forall R _ hsupp
  by_cases hm : m ≤ e + (GA.dimE A.lab Finset.univ : ℤ)
  · have hz : IsZero (((boundaryK A R I J).obj K).X m) := by
      have hf : (chainIndex (e + (GA.dimE A.lab Finset.univ : ℤ))).f
          (e + (GA.dimE A.lab Finset.univ : ℤ) - m).toNat = m := chainIndex_toNat _ _ hm
      refine IsZero.of_iso ?_ (HomologicalComplex.extendXIso (boundaryChains A R I J K)
        (chainIndex (e + (GA.dimE A.lab Finset.univ : ℤ))) hf)
      have hsub : Subsingleton ((HA.singularPair R (boundarySupport A I J K)ᶜ).X
          (e + (GA.dimE A.lab Finset.univ : ℤ) - m).toNat) :=
        ⟨fun a b => (eq_zero_of_isZero (h0 _) a).trans (eq_zero_of_isZero (h0 _) b).symm⟩
      have : Subsingleton ((boundaryChains A R I J K).X
          (e + (GA.dimE A.lab Finset.univ : ℤ) - m).toNat) := by
        refine ⟨fun a b => ?_⟩
        apply fixedVal_injective R A.lab Finset.univ _ (boundaryChainAct A R I J K)
        exact Subsingleton.elim (α := (HA.singularPair R (boundarySupport A I J K)ᶜ).X _ ⊗[R]
          Module.Dual R (GA.ObsLine A.lab Finset.univ R)) _ _
      exact ModuleCat.isZero_of_subsingleton _
    exact eq_zero_of_isZero hz x
  · exact eq_zero_of_isZero (boundaryK_zero A R I J K m (by omega)) x

/-! ## The everywhere regular case -/

section Data

variable {X : SimpBase.{0}} {P : Generators.{0, 0} X.toSemiBase} {H : Type} [Group H]
  {E : EquivariantFlowCategoryDiagram X.toSemiBase P H} {A : EquivariantCornerAtlas E}
  {ω : CornerAtlas.EquivariantCoherentOrientation E A} {R : Type} [CommRing R] {n : ℕ}
  (ρ : ResolutionData E A ω R n)

theorem subAtlas_reg (hreg : IsEverywhereRegular A.toCornerAtlas)
    (t : FlowTriple (Generators.pullback ρ.toSemiMap.toHom P))
    (s : ρ.pullbackDiagram.toFlowCategoryDiagram.X.Strata t)
    (I : Finset (cornerIndex ρ.pullbackDiagram.toFlowCategoryDiagram ρ.subAtlasB.index t s))
    (y : (ρ.subAtlasB.atlas t s).atlas.charts.space I) :
    y ∈ (ρ.subAtlasB.atlas t s).atlas.charts.reg I := by
  have h1 := (ρ.subAtlasB_isRestriction t s).2.2.2.2.2.1 I y
  obtain ⟨Φ⟩ := ρ.pullback_pinned
  have h2 := (Φ.h_restriction t s).2.2.2.2.2.1 _ (ρ.subAtlasB_chartHomeo t s I y)
  exact h1.2 (h2.2 (hreg _ _ _ _))

theorem stratum_dim (t : FlowTriple (Generators.pullback ρ.toSemiMap.toHom P))
    (s u : ρ.pullbackDiagram.toFlowCategoryDiagram.X.Strata t) (h : s ≤ u) (ht : t.vdim = 0) :
    (ρ.subAtlasB.atlas t u).baseStrata.dim ⟨s, h⟩ = -(s.codim : ℤ) := by
  rw [ρ.subAtlasB.baseStrata_eq]
  change (ρ.pullbackDiagram.toFlowCategoryDiagram.stratification t).dim s = _
  rw [ρ.pullbackDiagram.toFlowCategoryDiagram.stratification_dim]
  unfold FlowTriple.vdim at ht
  omega

variable [∀ t, Finite (ρ.subAtlasB.index t)]

theorem closed_reg (hreg : IsEverywhereRegular A.toCornerAtlas)
    (t : FlowTriple (Generators.pullback ρ.toSemiMap.toHom P))
    {s u : ρ.pullbackDiagram.toFlowCategoryDiagram.X.Strata t} (h : s ≤ u)
    (I : Finset (cornerIndex ρ.pullbackDiagram.toFlowCategoryDiagram ρ.subAtlasB.index t u))
    (y : (closedA ρ.augData t h).charts.space I) : y ∈ (closedA ρ.augData t h).charts.reg I :=
  subAtlas_reg ρ hreg t u I y.val

theorem closed_isEmpty (hreg : IsEverywhereRegular A.toCornerAtlas)
    (t : FlowTriple (Generators.pullback ρ.toSemiMap.toHom P)) (ht : t.vdim = 0)
    {s u : ρ.pullbackDiagram.toFlowCategoryDiagram.X.Strata t} (h : s ≤ u) (hs : s.codim ≠ 0) :
    IsEmpty ↥(closedStratum (ρ.subAtlasB.atlas t u).baseStrata ⟨s, h⟩) := by
  refine ⟨fun x => ?_⟩
  have h1 := ((closedA ρ.augData t h).regular_dimension ∅ ((closedA ρ.augData t h).base x)
    (closed_reg ρ hreg t h ∅ _)).1
  have h0 : GA.dimE (closedA ρ.augData t h).lab ∅ = 0 := by simp [GA.dimE]
  rw [h0, stratum_dim ρ t s u h ht] at h1
  push_cast at h1
  omega

theorem closed_boundary (hreg : IsEverywhereRegular A.toCornerAtlas)
    (t : FlowTriple (Generators.pullback ρ.toSemiMap.toHom P)) (ht : t.vdim = 0)
    {s u : ρ.pullbackDiagram.toFlowCategoryDiagram.X.Strata t} (h : s ≤ u) (hs : s.codim = 0) :
    (closedA ρ.augData t h).boundary = ∅ := by
  refine Set.eq_empty_of_forall_not_mem fun x hx => ?_
  have h1 := ((closedA ρ.augData t h).regular_dimension ∅ ((closedA ρ.augData t h).base x)
    (closed_reg ρ hreg t h ∅ _)).2 hx
  have h0 : GA.dimE (closedA ρ.augData t h).lab ∅ = 0 := by simp [GA.dimE]
  rw [h0, stratum_dim ρ t s u h ht, hs] at h1
  simp at h1

theorem relV_zero (hreg : IsEverywhereRegular A.toCornerAtlas)
    (t : FlowTriple (Generators.pullback ρ.toSemiMap.toHom P)) (ht : t.vdim = 0)
    {s u : ρ.pullbackDiagram.toFlowCategoryDiagram.X.Strata t} (h : s ≤ u) (hs : s.codim ≠ 0)
    (m : ℤ) (x : (relV ρ.augData t h).X m) : x = 0 := by
  have hempty := closed_isEmpty ρ hreg t ht h hs
  refine flagSum_eq_zero (fun a b _ m y => ?_) m x
  refine Impl.Full.XP.Completion.VirtualCycle.StratumTotal.partialRel_eq_zero_of_supp
    (closedA ρ.augData t h) R a b (fullSupport _) m (fun p hp => ?_) y
  obtain ⟨-, z, -, -⟩ := hp
  exact hempty.elim z

theorem bdV_zero (hreg : IsEverywhereRegular A.toCornerAtlas)
    (t : FlowTriple (Generators.pullback ρ.toSemiMap.toHom P)) (ht : t.vdim = 0)
    {s u : ρ.pullbackDiagram.toFlowCategoryDiagram.X.Strata t} (h : s ≤ u) (hs : s.codim = 0)
    (m : ℤ) (x : (bdV ρ.augData t h).X m) : x = 0 := by
  refine flagSum_eq_zero (fun a b _ m y => ?_) m x
  exact boundaryK_eq_zero (closedA ρ.augData t h) R a b (fullSupport _) m
    (closed_boundary ρ hreg t ht h hs) y

theorem bdTerm_zero (hreg : IsEverywhereRegular A.toCornerAtlas)
    (t : FlowTriple (Generators.pullback ρ.toSemiMap.toHom P)) (ht : t.vdim = 0)
    {s u : ρ.pullbackDiagram.toFlowCategoryDiagram.X.Strata t} (h : s ≤ u)
    (m : ℤ) (x : (bdTerm ρ.augData t h).X m) : x = 0 := by
  by_cases hc : s.codim = 0 ∧ u.codim = 0
  · have e : bdTerm ρ.augData t h = bdV ρ.augData t h := if_pos hc
    exact zero_of_eq e (fun m y => bdV_zero ρ hreg t ht h hc.1 m y) m x
  · have e : bdTerm ρ.augData t h = relTerm ρ.augData t h := if_neg hc
    have hs : s.codim ≠ 0 := by
      intro hs
      refine hc ⟨hs, ?_⟩
      have := FModule.Strata.codim_antitone h
      omega
    exact zero_of_eq e (fun m y => relV_zero ρ hreg t ht h hs (m - (s.codim : ℤ)) y) m x

end Data

/-! ## The top term of the augmented complex -/

section Top

variable {Y : SemiBase.{0}} {Q : Generators.{0, 0} Y} {D : FlowCategoryDiagram Y Q}
  {subB : CornerAtlas D} [∀ t, Finite (subB.index t)] {R : Type} [CommRing R]
  {data : AugmentationData subB R} {t : FlowTriple Q}

/-- If only the top vertex contributes, a closed element of degree zero of (7.3.3) is the image of
a closed chain of the top closed stratum. -/
theorem exists_top_chain (coh : Coherent data t) (top : D.X.Strata t) (htop : top.codim = 0)
    (hmax : ∀ a : D.X.Strata t, a ≤ top)
    (h0 : ∀ (a b : D.X.Strata t) (h : a ≤ b), a ≠ top →
      ∀ (m : ℤ) (x : (relTerm data t h).X m), x = 0)
    (c0 : (augRel coh).X 0) (hdc0 : ((augRel coh).d 0 1).hom c0 = 0) :
    ∃ b0 : (relV data t (le_refl top)).X 0,
      ((relV data t (le_refl top)).d 0 1).hom b0 = 0 ∧ ((relTop coh top htop).f 0).hom b0 = c0 := by
  obtain ⟨y0, hy0⟩ := vertexIncl_surjective (relDiag coh) top hmax
    (fun a b h hne m x => h0 a b h hne m x) 0 c0
  have hsh : (0 : ℤ) = 0 - (top.codim : ℤ) := by omega
  let b0 : (relV data t (le_refl top)).X 0 :=
    ((relV data t (le_refl top)).XIsoOfEq hsh).inv.hom y0
  have htoShift : ((toShift (top.codim : ℤ) (by omega)
      (relV data t (le_refl top))).f 0).hom b0 = y0 :=
    xiso_hom_inv (relV data t (le_refl top)) hsh y0
  have hrel : ((relTop coh top htop).f 0).hom b0 = c0 :=
    (congrArg (((HA.vertexIncl (relDiag coh) top).f 0).hom) htoShift).trans hy0
  refine ⟨b0, ?_, hrel⟩
  have h1 : ((augRel coh).d 0 1).hom (((relTop coh top htop).f 0).hom b0) =
      ((relTop coh top htop).f 1).hom (((relV data t (le_refl top)).d 0 1).hom b0) :=
    comm_apply (relTop coh top htop) 0 1 b0
  rw [hrel, hdc0] at h1
  have h2 : ((HA.vertexIncl (relDiag coh) top).f 1).hom
      (((toShift (top.codim : ℤ) (by omega) (relV data t (le_refl top))).f 1).hom
        (((relV data t (le_refl top)).d 0 1).hom b0)) = 0 := h1.symm
  have h3 := vertexIncl_injective (relDiag coh) top 1 (h2.trans (map_zero _).symm)
  have h4 : (1 : ℤ) = 1 - (top.codim : ℤ) := by omega
  have h5 : (((relV data t (le_refl top)).XIsoOfEq h4).hom).hom
      (((relV data t (le_refl top)).d 0 1).hom b0) = 0 := h3
  have h6 := congrArg (((relV data t (le_refl top)).XIsoOfEq h4).inv.hom) h5
  rw [map_zero] at h6
  exact (eq_of_heq ((xiso_inv_heq _ h4 _).trans (xiso_heq _ h4 _))).symm.trans h6

/-- `s_*` on the top term is the pushforward of the top closed stratum, followed by the vertex
inclusion. -/
theorem sStar_top (pc : PushCoherent data t) (coh : Coherent data t) (oc : ObsCoherent data t)
    (top : D.X.Strata t) (htop : top.codim = 0)
    (hd : (subB.atlas t top).baseStrata.dim ⟨top, le_refl top⟩ = 0) (ht : t.vdim = 0)
    (b0 : (relV data t (le_refl top)).X 0)
    (w : (Full.VA.Offset.translate ((subB.atlas t top).baseStrata.dim ⟨top, le_refl top⟩)
      (relV data t (le_refl top))).X 0)
    (hw : HEq w b0) (hq : (0 : ℤ) = 0 - -t.vdim) :
    ((sStar pc coh oc).f 0).hom
        (((augRel coh).XIsoOfEq hq).hom.hom (((relTop coh top htop).f 0).hom b0)) =
      ((HA.vertexIncl (obsDiag oc) top).f 0).hom
        (((Full.VA.virtualPush (closedA data t (le_refl top)) R (data.units t top)).f 0).hom w) := by
  have hsh : (0 : ℤ) = 0 - (top.codim : ℤ) := by omega
  let y0 : (relTerm data t (le_refl top)).X 0 :=
    ((relV data t (le_refl top)).XIsoOfEq hsh).hom.hom b0
  have hrel : ((relTop coh top htop).f 0).hom b0 =
      ((HA.vertexIncl (relDiag coh) top).f 0).hom y0 := rfl
  let y1 : (relTerm data t (le_refl top)).X (0 - -t.vdim) :=
    ((relTerm data t (le_refl top)).XIsoOfEq hq).hom.hom y0
  have hc1 : ((augRel coh).XIsoOfEq hq).hom.hom (((relTop coh top htop).f 0).hom b0) =
      ((HA.vertexIncl (relDiag coh) top).f (0 - -t.vdim)).hom y1 := by
    refine eq_of_heq ((xiso_heq (augRel coh) hq _).trans ((heq_of_eq hrel).trans ?_))
    exact f_heq (HA.vertexIncl (relDiag coh) top) hq
      (xiso_heq (relTerm data t (le_refl top)) hq y0).symm
  have hy1 : ((pushApp data t (le_refl top)).f 0).hom y1 =
      ((Full.VA.virtualPush (closedA data t (le_refl top)) R (data.units t top)).f 0).hom w := by
    have hq2 : (0 : ℤ) - -t.vdim - (top.codim : ℤ) =
        (subB.atlas t top).baseStrata.dim ⟨top, le_refl top⟩ + 0 := by omega
    have h1 : HEq (((relV data t (le_refl top)).XIsoOfEq hq2).hom.hom y1) w :=
      (xiso_heq (relV data t (le_refl top)) hq2 y1).trans
        ((xiso_heq (relTerm data t (le_refl top)) hq y0).trans
          ((xiso_heq (relV data t (le_refl top)) hsh b0).trans hw.symm))
    exact congrArg
      (((Full.VA.virtualPush (closedA data t (le_refl top)) R (data.units t top)).f 0).hom) (eq_of_heq h1)
  have hun : ((totalUnshift (-t.vdim) (relDiag coh)).f 0).hom
        (((HA.vertexIncl (relDiag coh) top).f (0 - -t.vdim)).hom y1) =
      ((HA.vertexIncl (shiftDiagram (-t.vdim) (relDiag coh)) top).f 0).hom y1 :=
    Full.FA.DiagonalUnit.totalUnshift_vertexIncl (-t.vdim) (relDiag coh) top y1
  have htot : ((HA.totalMap (pushHomDiag pc coh oc)).f 0).hom
        (((HA.vertexIncl (shiftDiagram (-t.vdim) (relDiag coh)) top).f 0).hom y1) =
      ((HA.vertexIncl (obsDiag oc) top).f 0).hom
        (((pushApp data t (le_refl top)).f 0).hom y1) :=
    congrArg (fun φ => (φ.f 0).hom y1) (vertexIncl_totalMap (pushHomDiag pc coh oc) top)
  rw [hc1]
  refine (congrArg (((HA.totalMap (pushHomDiag pc coh oc)).f 0).hom) hun).trans (htot.trans ?_)
  exact congrArg (((HA.vertexIncl (obsDiag oc) top).f 0).hom) hy1

end Top

/-! ## The pushforward class of a translated cycle -/

theorem virtualPushClass_cycle {Y : Type} [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
    {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ} (A : GA.Atlas Y ι d) (R : Type) [CommRing R]
    (h : GA.UnitsAt A.lab R) (zW : ((virtualRel A R h).obj (fullSupport Y)).cycles d)
    (w : (Full.VA.Offset.translate d ((virtualRel A R h).obj (fullSupport Y))).cycles 0)
    (htr : (translateHomologyIso ((virtualRel A R h).obj (fullSupport Y)) d).inv.hom
        ((((virtualRel A R h).obj (fullSupport Y)).homologyπ d).hom zW) =
      ((Full.VA.Offset.translate d ((virtualRel A R h).obj (fullSupport Y))).homologyπ 0).hom w) :
    ((vectorMinus R A.lab Finset.univ).homologyπ 0).hom
        ((HomologicalComplex.cyclesMap (Full.VA.virtualPush A R h) 0).hom w) =
      virtualPushClass A R h
        ((((virtualRel A R h).obj (fullSupport Y)).homologyπ d).hom zW) := by
  unfold virtualPushClass
  rw [ModuleCat.hom_comp, LinearMap.comp_apply, htr]
  exact (congrArg (fun m => m.hom w)
    (HomologicalComplex.homologyπ_naturality (Full.VA.virtualPush A R h) 0)).symm

/-! ## Transport of a chain map through two identifications -/

theorem app_of_pinned {R : Type} [CommRing R] {C D E F : HA.ComplexOf R} (s : C ⟶ D)
    (oI : D ≅ E) (rI : C ≅ F) (g : F ⟶ E) (h : s ≫ oI.hom = rI.hom ≫ g) (i : ℤ) (x : C.X i) :
    (s.f i).hom x = (oI.inv.f i).hom ((g.f i).hom ((rI.hom.f i).hom x)) := by
  have h1 : (oI.hom.f i).hom ((s.f i).hom x) = (g.f i).hom ((rI.hom.f i).hom x) :=
    congrArg (fun φ : C ⟶ E => (φ.f i).hom x) h
  rw [← h1]
  exact (congrArg (fun φ : D ⟶ D => (φ.f i).hom ((s.f i).hom x)) oI.hom_inv_id).symm

/-! ## The argument, with the local description as an abstract predicate -/

section Core

variable {Y : SemiBase.{0}} {Q' : Generators.{0, 0} Y} {D : FlowCategoryDiagram Y Q'}
  {subB : CornerAtlas D} [∀ t, Finite (subB.index t)] {R : Type} [CommRing R]
  {data : AugmentationData subB R} {t : FlowTriple Q'}

theorem core (coh : Coherent data t) (pc : PushCoherent data t) (oc : ObsCoherent data t)
    (top : D.X.Strata t) (htop : top.codim = 0) (hmax : ∀ a : D.X.Strata t, a ≤ top)
    (ht : t.vdim = 0) (hd : (subB.atlas t top).baseStrata.dim ⟨top, le_refl top⟩ = 0)
    (hrelz : ∀ (a b : D.X.Strata t) (h : a ≤ b), a ≠ top →
      ∀ (m : ℤ) (x : (relTerm data t h).X m), x = 0)
    (hbdz : ∀ (m : ℤ) (y : (augBd coh).X m), y = 0)
    {bdF relF : HA.ComplexOf R} (a : bdF ⟶ relF) (deg : ℤ) (hdeg : deg = -t.vdim)
    (bdI : bdF ≅ shiftCx (-t.vdim) (augBd coh)) (relI : relF ≅ shiftCx (-t.vdim) (augRel coh))
    (mu : bdF.X (deg + 1)) (lam : relF.X deg)
    (z0 : (CochainComplex.mappingCone a).cycles deg)
    (hz0 : ((CochainComplex.mappingCone a).iCycles deg).hom z0 =
      ((CochainComplex.mappingCone.inl a).v (deg + 1) deg (by omega)).hom (-mu) +
        ((CochainComplex.mappingCone.inr a).f deg).hom lam)
    (Q : GA.NormalProductLaws (closedA data t (le_refl top)) R →
      (HA.cone ((virtualBoundaryArrow (closedA data t (le_refl top)) R (data.units t top)).app
        ⟨Set.univ, isCompact_univ⟩)).cycles 0 →
      ↥(closedStratum (subB.atlas t top).baseStrata ⟨top, le_refl top⟩) →
      (CochainComplex.mappingCone a).homology deg → Prop)
    (hQ : ∃ u : GA.NormalProductLaws (closedA data t (le_refl top)) R,
      ∀ W : (HA.cone ((virtualBoundaryArrow (closedA data t (le_refl top)) R
          (data.units t top)).app ⟨Set.univ, isCompact_univ⟩)).cycles 0,
      ∃ z : (CochainComplex.mappingCone a).cycles deg,
        ((CochainComplex.mappingCone a).iCycles deg).hom z =
          ((CochainComplex.mappingCone.inl a).v (deg + 1) deg (by omega)).hom
              (ResolutionPinning.augBdEmbed coh top htop bdI deg hdeg
                (((HA.cone ((virtualBoundaryArrow (closedA data t (le_refl top)) R
                  (data.units t top)).app ⟨Set.univ, isCompact_univ⟩)).iCycles 0).hom W).1) +
            ((CochainComplex.mappingCone.inr a).f deg).hom
              (ResolutionPinning.augRelEmbed coh top htop relI deg hdeg
                (((HA.cone ((virtualBoundaryArrow (closedA data t (le_refl top)) R
                  (data.units t top)).app ⟨Set.univ, isCompact_univ⟩)).iCycles 0).hom W).2) ∧
        ∀ x, Q u W x (((CochainComplex.mappingCone a).homologyπ deg).hom z)) :
    ∃ (u : GA.NormalProductLaws (closedA data t (le_refl top)) R)
      (W : (HA.cone ((virtualBoundaryArrow (closedA data t (le_refl top)) R
        (data.units t top)).app ⟨Set.univ, isCompact_univ⟩)).cycles 0)
      (zW : ((virtualRel (closedA data t (le_refl top)) R (data.units t top)).obj
        (fullSupport _)).cycles ((subB.atlas t top).baseStrata.dim ⟨top, le_refl top⟩))
      (cv : (vectorMinus R (closedA data t (le_refl top)).lab Finset.univ).cycles 0),
      HEq ((((virtualRel (closedA data t (le_refl top)) R (data.units t top)).obj
          (fullSupport _)).iCycles ((subB.atlas t top).baseStrata.dim ⟨top, le_refl top⟩)).hom zW)
        (((HA.cone ((virtualBoundaryArrow (closedA data t (le_refl top)) R
          (data.units t top)).app ⟨Set.univ, isCompact_univ⟩)).iCycles 0).hom W).2 ∧
      (∀ x, Q u W x (((CochainComplex.mappingCone a).homologyπ deg).hom z0)) ∧
      ((vectorMinus R (closedA data t (le_refl top)).lab Finset.univ).homologyπ 0).hom cv =
        virtualPushClass (closedA data t (le_refl top)) R (data.units t top)
          ((((virtualRel (closedA data t (le_refl top)) R (data.units t top)).obj
            (fullSupport _)).homologyπ
              ((subB.atlas t top).baseStrata.dim ⟨top, le_refl top⟩)).hom zW) ∧
      HEq (((sStar pc coh oc).f deg).hom ((relI.hom.f deg).hom lam))
        (((HA.vertexIncl (obsDiag oc) top).f 0).hom
          (((vectorMinus R (closedA data t (le_refl top)).lab Finset.univ).iCycles 0).hom cv)) := by
  have hq0 : (0 : ℤ) = deg - -t.vdim := by omega
  have hdeg0 : deg = 0 := by omega
  have hmu : mu = 0 := zero_of_iso bdI _ (fun y => hbdz _ y) _
  have hz0' : ((CochainComplex.mappingCone a).iCycles deg).hom z0 =
      ((CochainComplex.mappingCone.inr a).f deg).hom lam := by
    rw [hz0, hmu, neg_zero, map_zero, zero_add]
  have hchain : (relF.d deg (deg + 1)).hom lam = 0 := by
    have h1 : ((CochainComplex.mappingCone a).d deg (deg + 1)).hom
        (((CochainComplex.mappingCone a).iCycles deg).hom z0) = 0 :=
      congrArg (fun m => m.hom z0) ((CochainComplex.mappingCone a).iCycles_d deg (deg + 1))
    rw [hz0', comm_apply] at h1
    have h2 := congrArg (((CochainComplex.mappingCone.snd a).v (deg + 1) (deg + 1)
      (add_zero _)).hom) h1
    rw [map_zero] at h2
    have h3 := congrArg (fun m => m.hom ((relF.d deg (deg + 1)).hom lam))
      (CochainComplex.mappingCone.inr_f_snd_v a (deg + 1))
    exact h3.symm.trans h2
  have hdc : ((augRel coh).d (deg - -t.vdim) (deg + 1 - -t.vdim)).hom
      ((relI.hom.f deg).hom lam) = 0 := by
    have h : ((augRel coh).d (deg - -t.vdim) (deg + 1 - -t.vdim)).hom
        ((relI.hom.f deg).hom lam) =
        (relI.hom.f (deg + 1)).hom ((relF.d deg (deg + 1)).hom lam) :=
      comm_apply relI.hom deg (deg + 1) lam
    rw [h, hchain, map_zero]
  let c0 : (augRel coh).X 0 := ((augRel coh).XIsoOfEq hq0).inv.hom ((relI.hom.f deg).hom lam)
  have hdc0 : ((augRel coh).d 0 1).hom c0 = 0 := by
    have h1 : (1 : ℤ) = deg + 1 - -t.vdim := by omega
    refine (d_xiso_inv (augRel coh) hq0 h1 _).trans ?_
    rw [hdc, map_zero]
  obtain ⟨b0, hdb0, hrel⟩ := exists_top_chain coh top htop hmax hrelz c0 hdc0
  obtain ⟨W, hW⟩ := exists_cycle0' (HA.cone ((virtualBoundaryArrow (closedA data t (le_refl top))
      R (data.units t top)).app ⟨Set.univ, isCompact_univ⟩))
    (((HA.coneIncl ((virtualBoundaryArrow (closedA data t (le_refl top)) R
      (data.units t top)).app ⟨Set.univ, isCompact_univ⟩)).f 0).hom b0)
    (by
      refine (comm_apply (HA.coneIncl ((virtualBoundaryArrow (closedA data t (le_refl top)) R
        (data.units t top)).app ⟨Set.univ, isCompact_univ⟩)) 0 1 b0).trans ?_
      refine (congrArg _ (show (((virtualRel (closedA data t (le_refl top)) R
        (data.units t top)).obj ⟨Set.univ, isCompact_univ⟩).d 0 1).hom b0 = 0 from hdb0)).trans ?_
      exact map_zero _)
  obtain ⟨u, hu⟩ := hQ
  obtain ⟨z, hz, hQz⟩ := hu W
  have hW1 : (((HA.cone ((virtualBoundaryArrow (closedA data t (le_refl top)) R
      (data.units t top)).app ⟨Set.univ, isCompact_univ⟩)).iCycles 0).hom W).1 = 0 := by
    rw [hW]; rfl
  have hW2 : (((HA.cone ((virtualBoundaryArrow (closedA data t (le_refl top)) R
      (data.units t top)).app ⟨Set.univ, isCompact_univ⟩)).iCycles 0).hom W).2 = b0 := by
    rw [hW]; rfl
  have herel : ResolutionPinning.augRelEmbed coh top htop relI deg hdeg b0 = lam := by
    change (relI.inv.f deg).hom (((augRel coh).XIsoOfEq hq0).hom.hom
      (((relTop coh top htop).f 0).hom b0)) = lam
    rw [hrel]
    have h1 : ((augRel coh).XIsoOfEq hq0).hom.hom c0 = (relI.hom.f deg).hom lam :=
      xiso_hom_inv (augRel coh) hq0 _
    rw [h1]
    exact congrArg (fun φ => (φ.f deg).hom lam) relI.hom_inv_id
  have hzz : z = z0 := by
    apply (ModuleCat.mono_iff_injective ((CochainComplex.mappingCone a).iCycles deg)).mp
      inferInstance
    refine hz.trans (Eq.trans ?_ hz0'.symm)
    rw [hW1, hW2, herel, map_zero, map_zero, zero_add]
  obtain ⟨zW, hzW⟩ : ∃ zW : ((virtualRel (closedA data t (le_refl top)) R (data.units t top)).obj
      (fullSupport _)).cycles ((subB.atlas t top).baseStrata.dim ⟨top, le_refl top⟩),
      HEq ((((virtualRel (closedA data t (le_refl top)) R (data.units t top)).obj
        (fullSupport _)).iCycles ((subB.atlas t top).baseStrata.dim ⟨top, le_refl top⟩)).hom zW)
        b0 := by
    have key : ∀ m : ℤ, m = 0 → ∃ z : ((virtualRel (closedA data t (le_refl top)) R
        (data.units t top)).obj (fullSupport _)).cycles m,
        HEq ((((virtualRel (closedA data t (le_refl top)) R (data.units t top)).obj
          (fullSupport _)).iCycles m).hom z) b0 := by
      intro m hm
      subst hm
      obtain ⟨z, hz⟩ := exists_cycle0' ((virtualRel (closedA data t (le_refl top)) R
        (data.units t top)).obj (fullSupport _)) b0 hdb0
      exact ⟨z, heq_of_eq hz⟩
    exact key _ hd
  obtain ⟨w, hw, htr⟩ := Impl.Full.XP.Completion.SteenrodAndComparison.Coefficient.translate_rep
    ((virtualRel (closedA data t (le_refl top)) R (data.units t top)).obj (fullSupport _))
    ((subB.atlas t top).baseStrata.dim ⟨top, le_refl top⟩) zW
  refine ⟨u, W, zW, (HomologicalComplex.cyclesMap (Full.VA.virtualPush
    (closedA data t (le_refl top)) R (data.units t top)) 0).hom w, ?_, ?_, ?_, ?_⟩
  · rw [hW2]
    exact hzW
  · rw [← hzz]
    exact hQz
  · exact virtualPushClass_cycle (closedA data t (le_refl top)) R (data.units t top) zW w htr
  · have hq1 : (0 : ℤ) = 0 - -t.vdim := by omega
    have hc1 : HEq ((relI.hom.f deg).hom lam) (((augRel coh).XIsoOfEq hq1).hom.hom c0) :=
      (xiso_inv_heq (augRel coh) hq0 _).symm.trans (xiso_heq (augRel coh) hq1 c0).symm
    have htop' := sStar_top pc coh oc top htop hd ht b0
      (((Full.VA.Offset.translate ((subB.atlas t top).baseStrata.dim ⟨top, le_refl top⟩)
        ((virtualRel (closedA data t (le_refl top)) R (data.units t top)).obj
          (fullSupport _))).iCycles 0).hom w)
      (hw.trans hzW) hq1
    rw [hrel] at htop'
    refine (f_heq (sStar pc coh oc) hdeg0 hc1).trans (heq_of_eq (htop'.trans ?_))
    exact congrArg (((HA.vertexIncl (obsDiag oc) top).f 0).hom)
      (congrArg (fun m => m.hom w) (HomologicalComplex.cyclesMap_i (Full.VA.virtualPush
        (closedA data t (le_refl top)) R (data.units t top)) 0)).symm

end Core

/-! ## The statement -/

theorem proved : RegularAugmentedStatement := by
  intro X P H _ E A ω R _ hreg n ρ t ht hs top B units d
  letI : ∀ t, Finite (ρ.subAtlasB.index t) :=
    Resolution.subAtlasBFinite ρ.B_finite ρ.subAtlasB_index
  have htopc : top.codim = 0 :=
    (FModule.Strata.codim_eq_zero_iff ρ.pullbackDiagram.toFlowCategoryDiagram.X t hs top).mpr rfl
  have hmax : ∀ a : ρ.pullbackDiagram.toFlowCategoryDiagram.X.Strata t, a ≤ top := fun a =>
    FModule.Strata.le_top ρ.pullbackDiagram.toFlowCategoryDiagram.X t hs a
  have hd : d = 0 := by
    show (ρ.subAtlasB.atlas t top).baseStrata.dim ⟨top, le_refl top⟩ = 0
    rw [stratum_dim ρ t top top (le_refl top) ht, htopc]
    simp
  have hBreg : B.charts.reg ∅ = Set.univ :=
    Set.eq_univ_of_forall fun y => closed_reg ρ hreg t (le_refl top) ∅ y
  have hbd : B.boundary = ∅ := closed_boundary ρ hreg t ht (le_refl top) htopc
  have hfree : Full.GA.FreeAtRegularZeros B := by
    intro I x hx g hg
    have hfoot : GA.Foot B.transitions ∅ I x.val
        (B.transitions.psi ∅ I (Finset.empty_subset I) ⟨x.val, hx⟩).val :=
      ⟨Finset.empty_subset I, hx, rfl⟩
    have h := (B.lifts ∅ I (Finset.empty_subset I) x.val _ hfoot
      (closed_reg ρ hreg t (le_refl top) ∅ _)).2.2
    exact h g (funext fun a => absurd a.2 (Finset.not_mem_empty _)) hg
  have hdeg : FreeResolution.cochainDegree t = 0 := by
    unfold FreeResolution.cochainDegree; omega
  have hsv : ∀ (z0 : (CochainComplex.mappingCone (ρ.bdArrow.app t)).cycles
        (FreeResolution.cochainDegree t)),
      (ρ.coneIso t hs).hom.hom (((CochainComplex.mappingCone (ρ.bdArrow.app t)).homologyπ
          (FreeResolution.cochainDegree t)).hom z0) =
        GA.oneSection (ρ.pullbackOrientation.O t top) R (ρ.pullbackOrientation.ω t hs)
          (ρ.pullbackOrientation.ω_section t hs) →
      ∀ x : ↥(closedStratum (ρ.subAtlasB.atlas t top).baseStrata ⟨top, le_refl top⟩),
        GA.sectionValue (ρ.pullbackOrientation.O t top) R x.val
          ((ρ.coneIso t hs).hom.hom (((CochainComplex.mappingCone (ρ.bdArrow.app t)).homologyπ
            (FreeResolution.cochainDegree t)).hom z0)) =
        (1 : R) ⊗ₜ[ℤ] ρ.pullbackOrientation.ω t hs x.val := by
    intro z0 h x
    rw [h]
    rfl
  refine Exists.elim (ρ.pair_class t hs) fun z0 hz0 => ?_
  have hsign : ((t.vdim.negOnePow : ℤˣ) : ℤ) = 1 := by
    rw [ht, Int.negOnePow_zero, Units.val_one]
  have hsv' := hsv z0 (hz0.2.trans (by rw [hsign]; exact one_smul ℤ _))
  have hcore := core (ρ.augCoh t) (ρ.augPushCoh t) (ρ.augObsCoh t) top htopc hmax ht hd
    (fun a b h hne m x => relV_zero ρ hreg t ht h
      (fun ha => hne ((FModule.Strata.codim_eq_zero_iff
        ρ.pullbackDiagram.toFlowCategoryDiagram.X t hs a).mp ha)) (m - (a.codim : ℤ)) x)
    (fun m y => flagSum_eq_zero (F := bdDiag (ρ.augCoh t))
      (fun a b h m x => bdTerm_zero ρ hreg t ht h m x) m y)
    (ρ.bdArrow.app t) (FreeResolution.cochainDegree t) rfl (ρ.bdIso t) (ρ.relIso t) (ρ.mu t)
    (ρ.chainSystem.chain t) z0 hz0.1
    (fun u W x c => ∀ v, GA.sectionValue (ρ.pullbackOrientation.O t top) R x.val
        ((ρ.coneIso t hs).hom.hom c) = v →
      IsConeValueAt B R units u W x
        (fun I y' _ hy w cc => ResolutionPinning.IntValue ρ.augData top
          (ρ.pullbackAtlas.atlas t top).atlas (ρ.pullbackOrientation.O t top)
          (ρ.pullbackOrientation.isOrientation t top)
          (fun a => ⟨a.1, (ρ.subAtlasB_index a.1.1.triple a.2).val⟩)
          (fun J => ⟨fun z => ρ.subAtlasB_chartHomeo t top J z.val,
            (ρ.subAtlasB_chartHomeo t top J).continuous.comp continuous_subtype_val⟩)
          x v I y' hy w cc)
        (fun I y' _ w cc => ResolutionPinning.BdValue ρ.augData top
          (ρ.pullbackAtlas.atlas t top).atlas (ρ.pullbackOrientation.O t top)
          (ρ.pullbackOrientation.isOrientation t top)
          (fun a => ⟨a.1, (ρ.subAtlasB_index a.1.1.triple a.2).val⟩)
          (fun J => ⟨fun z => ρ.subAtlasB_chartHomeo t top J z.val,
            (ρ.subAtlasB_chartHomeo t top J).continuous.comp continuous_subtype_val⟩)
          x v I y' w cc))
    (Exists.imp (fun u hu W => Exists.imp (fun z hz => ⟨hz.1, fun x v e => e ▸ hz.2 x⟩) (hu W))
      (ρ.coneIso_pinned t hs))
  have hstar := app_of_pinned (ρ.sStarData.app t) (ρ.obsIso t) (ρ.relIso t)
    (Resolution.sStarB (ρ.augPushCoh t) (ρ.augCoh t) (ρ.augObsCoh t)) (ρ.sStarData_eq t)
    (FreeResolution.cochainDegree t) (ρ.chainSystem.chain t)
  exact Exists.elim hcore fun u h1 => Exists.elim h1 fun W h2 => Exists.elim h2 fun zW h3 =>
    Exists.elim h3 fun cv h =>
    ⟨hd, hBreg, hbd, Full.GA.locallyOrientable_of_free B hfree, u, W, zW, cv, 0,
      h.1, fun x => h.2.1 x _ (hsv' x), h.2.2.1,
      (sub_eq_zero.mpr (eq_of_heq ((xiso_heq (ρ.obstruction.obj t) _ _).trans
        ((heq_of_eq hstar).trans (f_heq (ρ.obsIso t).inv hdeg h.2.2.2))))).trans
          (map_zero _).symm⟩

end ImplicitAtlas.Impl.Full.FA.RegularMatrixCoefficient.Augmented

end


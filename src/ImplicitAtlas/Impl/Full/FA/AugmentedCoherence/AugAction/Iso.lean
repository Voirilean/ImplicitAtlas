import Mathlib
import ImplicitAtlas.Impl.Full.XP.Completion.UniversalFunctional.Enlargement.Reindex.Formula
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.Descent.MVTotal.Continuity
import ImplicitAtlas.Specs.Full.VA.OrientedComparison

/-!
# Isomorphisms of implicit atlases over a homeomorphism of the base

An isomorphism `P ≅ Q` of implicit atlases over a homeomorphism `σ` of the base spaces (index
bijection, homeomorphisms of the thickenings preserving regular loci, boundaries and footprint
maps) induces isomorphisms of the relative and boundary virtual cochains over corresponding
compacta, compatible with restrictions, with the boundary arrow and with the slice maps.
-/

noncomputable section

namespace ImplicitAtlas.Full.FA.AugmentedCoherence.AugAction

open CategoryTheory TopologicalSpace Topology
open scoped TensorProduct
open ImplicitAtlas.Full ImplicitAtlas.Full.VA ImplicitAtlas.Full.FA.AugmentedFlow
open ImplicitAtlas.Full.GA.UniversalIdent
open ImplicitAtlas.Impl.Full.XP.Completion.UniversalFunctional.Enlargement.Reindex

set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 1000000

/-! ## Generic isomorphisms of chains -/

theorem pairMap_isIso {R : Type} [CommRing R] {M N : Type} [TopologicalSpace M]
    [TopologicalSpace N] (A : Set M) (B : Set N) (f : C(M, N)) (g : C(N, M))
    (hf : Set.MapsTo f A B) (hg : Set.MapsTo g B A) (gf : ∀ x, g (f x) = x)
    (fg : ∀ y, f (g y) = y) : IsIso (HA.pairMap R A B f hf) := by
  refine ⟨HA.pairMap R B A g hg, ?_, ?_⟩
  · rw [HA.pairMap_comp]
    refine Eq.trans ?_ (HA.pairMap_id R A (fun _ h => h))
    exact RelativePartial.pairCongr gf
  · rw [HA.pairMap_comp]
    refine Eq.trans ?_ (HA.pairMap_id R B (fun _ h => h))
    exact RelativePartial.pairCongr fg

theorem fixedTransport_isIso {ι κ : Type} [DecidableEq ι] [DecidableEq κ]
    {L : GA.Labels.{0, 0} ι} {M : GA.Labels.{0, 0} κ} {I : Finset ι} {K : Finset κ}
    (ψ : FinIso L I M K) (R : Type) [CommRing R] (C : ChainComplex (ModuleCat.{0} R) ℕ)
    (ρ : GA.Gamma L I → (C ⟶ C)) (D : ChainComplex (ModuleCat.{0} R) ℕ)
    (τ : GA.Gamma M K → (D ⟶ D)) (f : C ⟶ D) (hf : ∀ g, ρ g ≫ f = f ≫ τ (gamEq ψ g))
    [IsIso f] : IsIso (fixedTransport ψ R C ρ D τ f hf) := by
  have hcomp : ∀ n, IsIso ((fixedTransport ψ R C ρ D τ f hf).f n) := by
    intro n
    haveI : IsIso (f.f n) :=
      (inferInstance : IsIso ((HomologicalComplex.eval _ _ n).map f))
    have h1 : Function.Bijective (f.f n).hom := (asIso (f.f n)).toLinearEquiv.bijective
    have h2 : Function.Bijective (dualObsMap ψ R) :=
      (LinearEquiv.dualMap (obsLineIso ψ R).symm.toLinearEquiv).bijective
    let e := TensorProduct.congr (LinearEquiv.ofBijective _ h1) (LinearEquiv.ofBijective _ h2)
    have ht : ∀ w, twistMap ψ R C D f n w = e w := fun w => rfl
    have hb : Function.Bijective ((fixedTransport ψ R C ρ D τ f hf).f n).hom := by
      constructor
      · intro a b hab
        apply fixedVal_injective R L I C ρ n
        have h3 := congrArg (fixedVal R M K D τ n) hab
        exact e.injective (by rw [← ht, ← ht]; exact h3)
      · intro w
        letI : AddCommGroup ↥(fixedPart R L I C ρ n) :=
          Module.addCommMonoidToAddCommGroup R
        set v := fixedVal R M K D τ n w with hv
        have hfix : e.symm v ∈ fixedPart R L I C ρ n := by
          intro g
          apply e.injective
          have h4 := LinearMap.congr_fun (twistMap_diagonal ψ R C ρ D τ f hf g n) (e.symm v)
          simp only [LinearMap.comp_apply, ht, LinearEquiv.apply_symm_apply] at h4
          rw [LinearEquiv.apply_symm_apply, ← h4]
          exact w.property (gamEq ψ g)
        refine ⟨⟨e.symm v, hfix⟩, ?_⟩
        apply fixedVal_injective R M K D τ n
        exact (ht _).trans (e.apply_symm_apply v)
    exact (LinearEquiv.ofBijective _ hb).toModuleIso.isIso_hom
  exact HomologicalComplex.Hom.isIso_of_components _

/-! ## Isomorphisms of atlases over a homeomorphism -/

/-- An isomorphism of atlases over a homeomorphism `σ` of the base spaces. -/
structure Iso {X Y ι κ : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] [DecidableEq ι] [Fintype ι]
    [DecidableEq κ] [Fintype κ] {d e : ℤ} (P : GA.Atlas X ι d) (Q : GA.Atlas Y κ e)
    extends AtlasMap P Q where
  σ : X ≃ₜ Y
  inv : ∀ (I : Finset ι) (K : Finset κ), (∀ a, a ∈ I ↔ idx a ∈ K) →
    C(Q.charts.space K, P.charts.space I)
  inv_chart : ∀ I K h x, inv I K h (chart I K h x) = x
  chart_inv : ∀ I K h y, chart I K h (inv I K h y) = y
  reg_of : ∀ I K h x, chart I K h x ∈ Q.charts.reg K → x ∈ P.charts.reg I
  bd_iff : ∀ I K h x, chart I K h x ∈ Q.charts.bd K ↔ x ∈ P.charts.bd I
  foot_of : ∀ (I : Finset ι) (K : Finset κ) (h : ∀ a, a ∈ I ↔ idx a ∈ K) (J : Finset ι)
    (L : Finset κ) (h' : ∀ a, a ∈ J ↔ idx a ∈ L) (y : P.charts.space J) (x : P.charts.space I),
    GA.Foot Q.transitions K L (chart J L h' y) (chart I K h x) →
      GA.Foot P.transitions I J y x
  base : ∀ (h : ∀ a, a ∈ (∅ : Finset ι) ↔ idx a ∈ (∅ : Finset κ)) (x : X),
    chart ∅ ∅ h (P.base x) = Q.base (σ x)

section Rel

variable {X Y ι κ : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] [DecidableEq ι] [Fintype ι]
  [DecidableEq κ] [Fintype κ] {d e : ℤ} {P : GA.Atlas X ι d} {Q : GA.Atlas Y κ e}
  (Φ : Iso P Q)

/-- The index image of an interval. -/
abbrev emb (I : Finset ι) : Finset κ := Φ.toAtlasMap.intervalEmb I

theorem memEmb (I : Finset ι) (a : ι) : a ∈ I ↔ Φ.idx a ∈ emb Φ I :=
  Φ.toAtlasMap.mem_intervalEmb I a

theorem memEmpty (a : ι) : a ∈ (∅ : Finset ι) ↔ Φ.idx a ∈ (∅ : Finset κ) := by simp

theorem emb_surj (K : Finset κ) : ∃ I : Finset ι, K = emb Φ I := by
  refine ⟨K.map Φ.idx.symm.toEmbedding, ?_⟩
  ext b
  obtain ⟨a, rfl⟩ := Φ.idx.surjective b
  rw [← memEmb, Finset.mem_map]
  constructor
  · intro h
    exact ⟨Φ.idx a, h, Φ.idx.symm_apply_apply a⟩
  · rintro ⟨c, hc, h⟩
    rw [← h]
    exact (show Φ.idx (Φ.idx.symm c) = c from Φ.idx.apply_symm_apply c).symm ▸ hc

/-- The map of deformation spaces over the induced map of intervals. -/
abbrev dmap (I J : Finset ι) :
    C(↥(deform P I J), ↥(deform Q (emb Φ I) (emb Φ J))) :=
  deformTo Φ.toAtlasMap I J (emb Φ I) (emb Φ J) (memEmb Φ I) (memEmb Φ J)

/-- The underlying map of the inverse of `dmap`. -/
def dinvFun (I J : Finset ι) (q : ↥(deform Q (emb Φ I) (emb Φ J))) :
    GA.E P.lab Finset.univ × (ι → ℝ) × P.charts.space J :=
  ((obsEq (Φ.toAtlasMap.fin Finset.univ Finset.univ Φ.toAtlasMap.mem_univ)).symm q.val.1,
    fun a => q.val.2.1 (Φ.idx a), Φ.inv J (emb Φ J) (memEmb Φ J) q.val.2.2)

theorem positiveIndex_pull (t : κ → ℝ) (a : ι) :
    a ∈ positiveIndex (fun a => t (Φ.idx a)) ↔ Φ.idx a ∈ positiveIndex t := by
  simp only [mem_positiveIndex]

theorem dinv_mem (I J : Finset ι) (q : ↥(deform Q (emb Φ I) (emb Φ J))) :
    dinvFun Φ I J q ∈ deform P I J := by
  obtain ⟨hIJ, hreg, ht0, htz, hco, y, hy, hf⟩ := q.property
  set x0 := Φ.inv J (emb Φ J) (memEmb Φ J) q.val.2.2 with hx0
  have hx : Φ.chart J (emb Φ J) (memEmb Φ J) x0 = q.val.2.2 := Φ.chart_inv _ _ _ _
  refine ⟨(Φ.toAtlasMap.intervalEmb.le_iff_le).mp hIJ,
    Φ.reg_of J (emb Φ J) (memEmb Φ J) x0 (hx.symm ▸ hreg), fun a => ht0 _,
    fun a ha => htz _ (fun h => ha ((memEmb Φ I a).mpr h)), ?_, ?_⟩
  · intro a
    have h1 := Φ.chart_coord J (emb Φ J) (memEmb Φ J) a x0
    rw [hx] at h1
    have h2 := hco (memEquiv Φ.idx J (emb Φ J) (memEmb Φ J) a)
    have h3 := obsEq_apply (Φ.toAtlasMap.fin Finset.univ Finset.univ Φ.toAtlasMap.mem_univ)
      ((obsEq (Φ.toAtlasMap.fin Finset.univ Finset.univ Φ.toAtlasMap.mem_univ)).symm q.val.1)
      ⟨a.val, Finset.mem_univ _⟩
    rw [ContinuousLinearEquiv.apply_symm_apply] at h3
    apply (Φ.obs a.val).injective
    refine h1.symm.trans (h2.trans ?_)
    refine Eq.trans ?_ (map_smul (Φ.obs a.val) _ _).symm
    exact congrArg (fun v => q.val.2.1 (Φ.idx a.val) • v) h3
  · have hpos : ∀ a, a ∈ positiveIndex (fun a => q.val.2.1 (Φ.idx a)) ↔
        Φ.idx a ∈ positiveIndex q.val.2.1 := positiveIndex_pull Φ _
    refine ⟨Φ.inv (positiveIndex (fun a => q.val.2.1 (Φ.idx a))) (positiveIndex q.val.2.1)
      hpos y, ?_, ?_⟩
    · apply Φ.reg_of _ _ hpos
      rw [Φ.chart_inv]
      exact hy
    · refine Φ.foot_of _ _ hpos J (emb Φ J) (memEmb Φ J) x0 _ ?_
      rw [Φ.chart_inv, Φ.chart_inv]
      exact hf

/-- The inverse of the map of deformation spaces. -/
def dinv (I J : Finset ι) : C(↥(deform Q (emb Φ I) (emb Φ J)), ↥(deform P I J)) where
  toFun q := ⟨dinvFun Φ I J q, dinv_mem Φ I J q⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    refine Continuous.prod_mk
      ((obsEq (Φ.toAtlasMap.fin Finset.univ Finset.univ Φ.toAtlasMap.mem_univ)).symm.continuous.comp
        (continuous_fst.comp continuous_subtype_val))
      (Continuous.prod_mk (continuous_pi fun a => ?_)
        ((Φ.inv J (emb Φ J) (memEmb Φ J)).continuous.comp
          (continuous_snd.comp (continuous_snd.comp continuous_subtype_val))))
    exact (continuous_apply _).comp
      (continuous_fst.comp (continuous_snd.comp continuous_subtype_val))

theorem dinv_dmap (I J : Finset ι) (p : ↥(deform P I J)) : dinv Φ I J (dmap Φ I J p) = p := by
  refine Subtype.ext (Prod.ext ?_ (Prod.ext ?_ ?_))
  · exact (obsEq _).symm_apply_apply p.val.1
  · funext a
    show p.val.2.1 (Φ.idx.symm (Φ.idx a)) = p.val.2.1 a
    rw [Equiv.symm_apply_apply]
  · exact Φ.inv_chart _ _ _ _

theorem dmap_dinv (I J : Finset ι) (q : ↥(deform Q (emb Φ I) (emb Φ J))) :
    dmap Φ I J (dinv Φ I J q) = q := by
  refine Subtype.ext (Prod.ext ?_ (Prod.ext ?_ ?_))
  · exact (obsEq _).apply_symm_apply q.val.1
  · funext b
    show q.val.2.1 (Φ.idx (Φ.idx.symm b)) = q.val.2.1 b
    rw [Equiv.apply_symm_apply]
  · exact Φ.chart_inv _ _ _ _

/-- Compacta corresponding under `σ`. -/
def Corr (Z : KSet X) (Z' : KSet Y) : Prop := ∀ x, Φ.σ x ∈ Z'.1 ↔ x ∈ Z.1

theorem supp_iff (I J : Finset ι) (Z : KSet X) (Z' : KSet Y) (hZ : Corr Φ Z Z')
    (p : ↥(deform P I J)) :
    dmap Φ I J p ∈ supp Q (emb Φ I) (emb Φ J) Z' ↔ p ∈ supp P I J Z := by
  have hE := memEmpty Φ
  rw [mem_supp, mem_supp, deformTo_vec, deformTo_foot]
  constructor
  · rintro ⟨h0, y, hy, hf⟩
    have hy' : Φ.σ (Φ.σ.symm y) = y := Φ.σ.apply_symm_apply y
    refine ⟨(obsEq _).map_eq_zero_iff.mp h0, Φ.σ.symm y, (hZ _).mp (by rw [hy']; exact hy), ?_⟩
    rw [← hy', ← Φ.base hE] at hf
    exact Φ.foot_of ∅ ∅ hE J (emb Φ J) (memEmb Φ J) _ _ hf
  · rintro ⟨h0, x, hx, hf⟩
    refine ⟨by rw [h0, map_zero], Φ.σ x, (hZ x).mpr hx, ?_⟩
    rw [← Φ.base hE]
    exact Φ.chart_foot ∅ ∅ hE J (emb Φ J) (memEmb Φ J) _ _ hf

variable (R : Type) [CommRing R]

/-- The map of relative singular chains. -/
def raw (I J : Finset ι) (Z : KSet X) (Z' : KSet Y) (hZ : Corr Φ Z Z') :
    HA.singularPair R (supp P I J Z)ᶜ ⟶ HA.singularPair R (supp Q (emb Φ I) (emb Φ J) Z')ᶜ :=
  HA.pairMap R _ _ (dmap Φ I J) (fun p hp hq => hp ((supp_iff Φ I J Z Z' hZ p).1 hq))

theorem raw_equivariant (I J : Finset ι) (Z : KSet X) (Z' : KSet Y) (hZ : Corr Φ Z Z')
    (g : GA.Gamma P.lab Finset.univ) :
    deformChainAct P R I J Z g ≫ raw Φ R I J Z Z' hZ =
      raw Φ R I J Z Z' hZ ≫ deformChainAct Q R (emb Φ I) (emb Φ J) Z'
        (gamEq (Φ.toAtlasMap.fin _ _ Φ.toAtlasMap.mem_univ) g) := by
  unfold deformChainAct raw
  erw [HA.pairMap_comp, HA.pairMap_comp]
  exact RelativePartial.pairCongr
    (deformTo_act Φ.toAtlasMap I J _ _ (memEmb Φ I) (memEmb Φ J) g)

theorem raw_isIso (I J : Finset ι) (Z : KSet X) (Z' : KSet Y) (hZ : Corr Φ Z Z') :
    IsIso (raw Φ R I J Z Z' hZ) := by
  refine pairMap_isIso _ _ _ (dinv Φ I J) _ (fun q hq hp => ?_) (dinv_dmap Φ I J) (dmap_dinv Φ I J)
  have h := (supp_iff Φ I J Z Z' hZ (dinv Φ I J q)).2 hp
  rw [dmap_dinv] at h
  exact hq h

/-- The map of invariant twisted chains. -/
def twisted (I J : Finset ι) (Z : KSet X) (Z' : KSet Y) (hZ : Corr Φ Z Z') :
    twistedChains P R I J Z ⟶ twistedChains Q R (emb Φ I) (emb Φ J) Z' :=
  fixedTransport (Φ.toAtlasMap.fin _ _ Φ.toAtlasMap.mem_univ) R _
    (deformChainAct P R I J Z) _ (deformChainAct Q R (emb Φ I) (emb Φ J) Z')
    (raw Φ R I J Z Z' hZ) (raw_equivariant Φ R I J Z Z' hZ)

theorem twisted_isIso (I J : Finset ι) (Z : KSet X) (Z' : KSet Y) (hZ : Corr Φ Z Z') :
    IsIso (twisted Φ R I J Z Z' hZ) := by
  haveI := raw_isIso Φ R I J Z Z' hZ
  exact fixedTransport_isIso _ R _ _ _ _ _ _

theorem twisted_restrict (I J : Finset ι) (K L : KSet X) (h : L.1 ⊆ K.1) (K' L' : KSet Y)
    (h' : L'.1 ⊆ K'.1) (hK : Corr Φ K K') (hL : Corr Φ L L') :
    twisted Φ R I J K K' hK ≫ twistedRestrict Q R (emb Φ I) (emb Φ J) K' L' h' =
      twistedRestrict P R I J K L h ≫ twisted Φ R I J L L' hL := by
  unfold twisted twistedRestrict
  apply fixedTransport_natural
  unfold raw rawRestrict
  erw [HA.pairMap_comp, HA.pairMap_comp]
  exact RelativePartial.pairCongr fun _ => rfl

theorem twisted_transfer (I J : Finset ι) {I' J' : Finset ι} (a : I ⊆ I') (b : I' ⊆ J')
    (c : J' ⊆ J) (Z : KSet X) (Z' : KSet Y) (hZ : Corr Φ Z Z') :
    twisted Φ R I J Z Z' hZ ≫
        twistedTransfer Q R (emb Φ I) (emb Φ J) (Φ.toAtlasMap.intervalEmb.monotone a)
          (Φ.toAtlasMap.intervalEmb.monotone b) (Φ.toAtlasMap.intervalEmb.monotone c) Z' =
      twistedTransfer P R I J a b c Z ≫ twisted Φ R I' J' Z Z' hZ := by
  unfold twisted twistedTransfer
  apply fixedTransport_natural
  unfold raw rawTransfer
  erw [HA.pairMap_comp, HA.pairMap_comp]
  exact RelativePartial.pairCongr
    (fun p => (deformTo_deformMap Φ.toAtlasMap I J _ _ (memEmb Φ I) (memEmb Φ J)
      (memEmb Φ I') (memEmb Φ J') a b c _ _ _ p).symm)

/-- The map of relative partial virtual cochains. -/
def part (I J : Finset ι) (Z : KSet X) (Z' : KSet Y) (hZ : Corr Φ Z Z') :
    (partialRel P R I J).obj Z ⟶ (partialRel Q R (emb Φ I) (emb Φ J)).obj Z' :=
  (HA.regradeFunctor R (d + (GA.dimE P.lab Finset.univ : ℤ))).map (twisted Φ R I J Z Z' hZ) ≫
    eqToHom (congrArg (fun n : ℤ => (HA.regradeFunctor R n).obj
      (twistedChains Q R (emb Φ I) (emb Φ J) Z')) Φ.toAtlasMap.total_eq)

theorem part_isIso (I J : Finset ι) (Z : KSet X) (Z' : KSet Y) (hZ : Corr Φ Z Z') :
    IsIso (part Φ R I J Z Z' hZ) := by
  haveI := twisted_isIso Φ R I J Z Z' hZ
  unfold part
  infer_instance

theorem part_restrict (I J : Finset ι) (K L : KSet X) (h : L.1 ⊆ K.1) (K' L' : KSet Y)
    (h' : L'.1 ⊆ K'.1) (hK : Corr Φ K K') (hL : Corr Φ L L') :
    (partialRel P R I J).res K L h ≫ part Φ R I J L L' hL =
      part Φ R I J K K' hK ≫ (partialRel Q R (emb Φ I) (emb Φ J)).res K' L' h' := by
  have e1 := congrArg (HA.regradeFunctor R (d + (GA.dimE P.lab Finset.univ : ℤ))).map
    (twisted_restrict Φ R I J K L h K' L' h' hK hL)
  rw [Functor.map_comp, Functor.map_comp] at e1
  have e2 := regradeMap_eqToHom R
    (twistedRestrict Q R (emb Φ I) (emb Φ J) K' L' h') Φ.toAtlasMap.total_eq
  unfold part
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (congrArg (fun m => m ≫ eqToHom (congrArg (fun n : ℤ => (HA.regradeFunctor R n).obj
    (twistedChains Q R (emb Φ I) (emb Φ J) L')) Φ.toAtlasMap.total_eq)) e1.symm).trans ?_
  refine (Category.assoc _ _ _).trans ?_
  refine Eq.trans ?_ (Category.assoc _ _ _).symm
  exact congrArg (fun m => (HA.regradeFunctor R (d + (GA.dimE P.lab Finset.univ : ℤ))).map
    (twisted Φ R I J K K' hK) ≫ m) e2

theorem part_transfer (I J : Finset ι) {I' J' : Finset ι} (a : I ⊆ I') (b : I' ⊆ J')
    (c : J' ⊆ J) (Z : KSet X) (Z' : KSet Y) (hZ : Corr Φ Z Z') :
    (relTransfer P R I J a b c).app Z ≫ part Φ R I' J' Z Z' hZ =
      part Φ R I J Z Z' hZ ≫ (relTransfer Q R (emb Φ I) (emb Φ J)
        (Φ.toAtlasMap.intervalEmb.monotone a) (Φ.toAtlasMap.intervalEmb.monotone b)
        (Φ.toAtlasMap.intervalEmb.monotone c)).app Z' := by
  have e1 := congrArg (HA.regradeFunctor R (d + (GA.dimE P.lab Finset.univ : ℤ))).map
    (twisted_transfer Φ R I J a b c Z Z' hZ)
  rw [Functor.map_comp, Functor.map_comp] at e1
  have e2 := regradeMap_eqToHom R
    (twistedTransfer Q R (emb Φ I) (emb Φ J) (Φ.toAtlasMap.intervalEmb.monotone a)
      (Φ.toAtlasMap.intervalEmb.monotone b) (Φ.toAtlasMap.intervalEmb.monotone c) Z')
    Φ.toAtlasMap.total_eq
  rw [relTransfer_app, relTransfer_app]
  unfold part
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (congrArg (fun m => m ≫ eqToHom (congrArg (fun n : ℤ => (HA.regradeFunctor R n).obj
    (twistedChains Q R (emb Φ I') (emb Φ J') Z')) Φ.toAtlasMap.total_eq)) e1.symm).trans ?_
  refine (Category.assoc _ _ _).trans ?_
  refine Eq.trans ?_ (Category.assoc _ _ _).symm
  exact congrArg (fun m => (HA.regradeFunctor R (d + (GA.dimE P.lab Finset.univ : ℤ))).map
    (twisted Φ R I J Z Z' hZ) ≫ m) e2

variable (hP : GA.UnitsAt P.lab R) (hQ : GA.UnitsAt Q.lab R)

/-- The morphism of normalized interval diagrams. -/
def diagHom (Z : KSet X) (Z' : KSet Y) (hZ : Corr Φ Z Z') :
    HA.DiagramHom (relDiagram P R hP Z)
      (comapDiagram Φ.toAtlasMap.intervalEmb Φ.toAtlasMap.intervalEmb.strictMono
        (relDiagram Q R hQ Z')) where
  app I J _ := part Φ R I J Z Z' hZ
  naturality {I J I' J'} h i l r := by
    change (transitionWeight P.lab R hP J J' • (relTransfer P R I J l i r).app Z) ≫
        part Φ R I' J' Z Z' hZ =
      part Φ R I J Z Z' hZ ≫
        (transitionWeight Q.lab R hQ (emb Φ J) (emb Φ J') •
          (relTransfer Q R (emb Φ I) (emb Φ J) (Φ.toAtlasMap.intervalEmb.monotone l)
            (Φ.toAtlasMap.intervalEmb.monotone i) (Φ.toAtlasMap.intervalEmb.monotone r)).app Z')
    rw [Linear.smul_comp, Linear.comp_smul,
      ← transitionWeight_transport Φ.toAtlasMap R hP hQ J J' _ _ (memEmb Φ J) (memEmb Φ J'),
      part_transfer Φ R I J l i r Z Z' hZ]

/-- The map of relative virtual cochains over corresponding compacta. -/
def phiZ (Z : KSet X) (Z' : KSet Y) (hZ : Corr Φ Z Z') :
    (virtualRel P R hP).obj Z ⟶ (virtualRel Q R hQ).obj Z' :=
  HA.totalMap (diagHom Φ R hP hQ Z Z' hZ) ≫
    reindexTotal Φ.toAtlasMap.intervalEmb Φ.toAtlasMap.intervalEmb.strictMono
      (relDiagram Q R hQ Z')

theorem phiZ_res (K L : KSet X) (h : L.1 ⊆ K.1) (K' L' : KSet Y) (h' : L'.1 ⊆ K'.1)
    (hK : Corr Φ K K') (hL : Corr Φ L L') :
    (virtualRel P R hP).res K L h ≫ phiZ Φ R hP hQ L L' hL =
      phiZ Φ R hP hQ K K' hK ≫ (virtualRel Q R hQ).res K' L' h' := by
  have hsq : HA.DiagramHom.comp (relDiagramRes P R hP K L h) (diagHom Φ R hP hQ L L' hL) =
      HA.DiagramHom.comp (diagHom Φ R hP hQ K K' hK)
        (comapHom Φ.toAtlasMap.intervalEmb Φ.toAtlasMap.intervalEmb.strictMono
          (relDiagramRes Q R hQ K' L' h')) :=
    HA.DiagramHom.ext _ _ fun I J _ => part_restrict Φ R I J K L h K' L' h' hK hL
  change HA.totalMap (relDiagramRes P R hP K L h) ≫
      HA.totalMap (diagHom Φ R hP hQ L L' hL) ≫
        reindexTotal Φ.toAtlasMap.intervalEmb Φ.toAtlasMap.intervalEmb.strictMono
          (relDiagram Q R hQ L') =
    (HA.totalMap (diagHom Φ R hP hQ K K' hK) ≫
        reindexTotal Φ.toAtlasMap.intervalEmb Φ.toAtlasMap.intervalEmb.strictMono
          (relDiagram Q R hQ K')) ≫
      HA.totalMap (relDiagramRes Q R hQ K' L' h')
  rw [← Category.assoc, ← HA.totalMap_comp, hsq, HA.totalMap_comp, Category.assoc,
    Category.assoc, reindexTotal_natural]

theorem vertex_reindex (G : HA.Diagram R (Finset κ)) (I : Finset ι) :
    HA.vertexIncl (comapDiagram Φ.toAtlasMap.intervalEmb Φ.toAtlasMap.intervalEmb.strictMono G) I ≫
        reindexTotal Φ.toAtlasMap.intervalEmb Φ.toAtlasMap.intervalEmb.strictMono G =
      HA.vertexIncl G (emb Φ I) := by
  apply HomologicalComplex.Hom.ext
  funext q
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  show reindexSum Φ.toAtlasMap.intervalEmb Φ.toAtlasMap.intervalEmb.strictMono G q
      (HA.vertexInclAux _ I q x) = HA.vertexInclAux G (emb Φ I) q x
  unfold HA.vertexInclAux
  simp only [LinearMap.comp_apply]
  rw [reindexSum_in, reindexColumn_in]
  have hv : pushFlag Φ.toAtlasMap.intervalEmb Φ.toAtlasMap.intervalEmb.strictMono
      (HA.vertexFlag I) = HA.vertexFlag (emb Φ I) := DFunLike.ext _ _ fun _ => rfl
  have key : ∀ (σ τ : HA.BarFlag (Finset κ) 0) (e : σ = τ) (m : ℤ)
      (z : (HA.flagValue G σ).X m) (w : (HA.flagValue G τ).X m), HEq z w →
      HA.flagIn G 0 m σ z = HA.flagIn G 0 m τ w := by
    intro σ τ e m z w h
    subst e
    rw [eq_of_heq h]
  exact congrArg (HA.flagSumIn G 0 q) (key _ _ hv _ _ _ HEq.rfl)

theorem phiZ_vertex (Z : KSet X) (Z' : KSet Y) (hZ : Corr Φ Z Z') (I : Finset ι) :
    HA.vertexIncl (relDiagram P R hP Z) I ≫ phiZ Φ R hP hQ Z Z' hZ =
      part Φ R I I Z Z' hZ ≫ HA.vertexIncl (relDiagram Q R hQ Z') (emb Φ I) := by
  have h1 : HA.vertexIncl (relDiagram P R hP Z) I ≫ HA.totalMap (diagHom Φ R hP hQ Z Z' hZ) =
      part Φ R I I Z Z' hZ ≫ HA.vertexIncl
        (comapDiagram Φ.toAtlasMap.intervalEmb Φ.toAtlasMap.intervalEmb.strictMono
          (relDiagram Q R hQ Z')) I :=
    (HA.vertexIncl_naturality (diagHom Φ R hP hQ Z Z' hZ) I).symm
  unfold phiZ
  rw [← Category.assoc, h1, Category.assoc, vertex_reindex]

theorem comap_total_isIso {F G : HA.Diagram R (Finset ι)} (u : HA.DiagramHom F G)
    (hu : ∀ (a b : Finset ι) (h : a ≤ b), IsIso (u.app a b h)) : IsIso (HA.totalMap u) :=
  totalMap_isIso u hu

theorem reindex_emb_isIso (G : HA.Diagram R (Finset κ)) :
    IsIso (reindexTotal Φ.toAtlasMap.intervalEmb Φ.toAtlasMap.intervalEmb.strictMono G) := by
  let e : Finset ι ≃o Finset κ :=
    { toEquiv := Φ.idx.finsetCongr
      map_rel_iff' := fun {_ _} => Finset.map_subset_map }
  exact reindexTotal_isIso e e.strictMono G

theorem phiZ_isIso (Z : KSet X) (Z' : KSet Y) (hZ : Corr Φ Z Z') :
    IsIso (phiZ Φ R hP hQ Z Z' hZ) := by
  have h1 : IsIso (HA.totalMap (diagHom Φ R hP hQ Z Z' hZ)) :=
    comap_total_isIso R _ (fun a b _ => part_isIso Φ R a b Z Z' hZ)
  have h2 := reindex_emb_isIso Φ R (relDiagram Q R hQ Z')
  unfold phiZ
  infer_instance

/-! ### The boundary -/

theorem bpart_iff (I J : Finset ι) (p : ↥(deform P I J)) :
    dmap Φ I J p ∈ boundaryPart Q (emb Φ I) (emb Φ J) ↔ p ∈ boundaryPart P I J := by
  rw [mem_boundaryPart, mem_boundaryPart, deformTo_foot]
  exact Φ.bd_iff _ _ _ _

def bmap (I J : Finset ι) :
    C(↥(boundaryPart P I J), ↥(boundaryPart Q (emb Φ I) (emb Φ J))) where
  toFun p := ⟨dmap Φ I J p.val, (bpart_iff Φ I J p.val).2 p.property⟩
  continuous_toFun := ((dmap Φ I J).continuous.comp continuous_subtype_val).subtype_mk _

def binv (I J : Finset ι) :
    C(↥(boundaryPart Q (emb Φ I) (emb Φ J)), ↥(boundaryPart P I J)) where
  toFun q := ⟨dinv Φ I J q.val, (bpart_iff Φ I J _).1 (by rw [dmap_dinv]; exact q.property)⟩
  continuous_toFun := ((dinv Φ I J).continuous.comp continuous_subtype_val).subtype_mk _

theorem bsupp_iff (I J : Finset ι) (Z : KSet X) (Z' : KSet Y) (hZ : Corr Φ Z Z')
    (p : ↥(boundaryPart P I J)) :
    bmap Φ I J p ∈ boundarySupport Q (emb Φ I) (emb Φ J) Z' ↔ p ∈ boundarySupport P I J Z :=
  supp_iff Φ I J Z Z' hZ p.val

def bdRaw (I J : Finset ι) (Z : KSet X) (Z' : KSet Y) (hZ : Corr Φ Z Z') :
    HA.singularPair R (boundarySupport P I J Z)ᶜ ⟶
      HA.singularPair R (boundarySupport Q (emb Φ I) (emb Φ J) Z')ᶜ :=
  HA.pairMap R _ _ (bmap Φ I J) (fun p hp hq => hp ((bsupp_iff Φ I J Z Z' hZ p).1 hq))

theorem bdRaw_equivariant (I J : Finset ι) (Z : KSet X) (Z' : KSet Y) (hZ : Corr Φ Z Z')
    (g : GA.Gamma P.lab Finset.univ) :
    boundaryChainAct P R I J Z g ≫ bdRaw Φ R I J Z Z' hZ =
      bdRaw Φ R I J Z Z' hZ ≫ boundaryChainAct Q R (emb Φ I) (emb Φ J) Z'
        (gamEq (Φ.toAtlasMap.fin _ _ Φ.toAtlasMap.mem_univ) g) := by
  unfold boundaryChainAct bdRaw
  erw [HA.pairMap_comp, HA.pairMap_comp]
  exact RelativePartial.pairCongr fun p =>
    Subtype.ext (deformTo_act Φ.toAtlasMap I J _ _ (memEmb Φ I) (memEmb Φ J) g p.val)

theorem bdRaw_isIso (I J : Finset ι) (Z : KSet X) (Z' : KSet Y) (hZ : Corr Φ Z Z') :
    IsIso (bdRaw Φ R I J Z Z' hZ) := by
  refine pairMap_isIso _ _ _ (binv Φ I J) _ (fun q hq hp => ?_)
    (fun p => Subtype.ext (dinv_dmap Φ I J p.val)) (fun q => Subtype.ext (dmap_dinv Φ I J q.val))
  have h := (bsupp_iff Φ I J Z Z' hZ (binv Φ I J q)).2 hp
  have e1 : bmap Φ I J (binv Φ I J q) = q := Subtype.ext (dmap_dinv Φ I J q.val)
  rw [e1] at h
  exact hq h

def bdTwisted (I J : Finset ι) (Z : KSet X) (Z' : KSet Y) (hZ : Corr Φ Z Z') :
    boundaryChains P R I J Z ⟶ boundaryChains Q R (emb Φ I) (emb Φ J) Z' :=
  fixedTransport (Φ.toAtlasMap.fin _ _ Φ.toAtlasMap.mem_univ) R _
    (boundaryChainAct P R I J Z) _ (boundaryChainAct Q R (emb Φ I) (emb Φ J) Z')
    (bdRaw Φ R I J Z Z' hZ) (bdRaw_equivariant Φ R I J Z Z' hZ)

theorem bdTwisted_isIso (I J : Finset ι) (Z : KSet X) (Z' : KSet Y) (hZ : Corr Φ Z Z') :
    IsIso (bdTwisted Φ R I J Z Z' hZ) := by
  haveI := bdRaw_isIso Φ R I J Z Z' hZ
  exact fixedTransport_isIso _ R _ _ _ _ _ _

theorem bdTwisted_restrict (I J : Finset ι) (K L : KSet X) (h : L.1 ⊆ K.1) (K' L' : KSet Y)
    (h' : L'.1 ⊆ K'.1) (hK : Corr Φ K K') (hL : Corr Φ L L') :
    bdTwisted Φ R I J K K' hK ≫ boundaryRestrict Q R (emb Φ I) (emb Φ J) K' L' h' =
      boundaryRestrict P R I J K L h ≫ bdTwisted Φ R I J L L' hL := by
  unfold bdTwisted boundaryRestrict
  apply fixedTransport_natural
  unfold bdRaw boundaryRawRestrict
  erw [HA.pairMap_comp, HA.pairMap_comp]
  exact RelativePartial.pairCongr fun _ => rfl

theorem bdTwisted_transfer (I J : Finset ι) {I' J' : Finset ι} (a : I ⊆ I') (b : I' ⊆ J')
    (c : J' ⊆ J) (Z : KSet X) (Z' : KSet Y) (hZ : Corr Φ Z Z') :
    bdTwisted Φ R I J Z Z' hZ ≫
        boundaryChainTransfer Q R (emb Φ I) (emb Φ J) (Φ.toAtlasMap.intervalEmb.monotone a)
          (Φ.toAtlasMap.intervalEmb.monotone b) (Φ.toAtlasMap.intervalEmb.monotone c) Z' =
      boundaryChainTransfer P R I J a b c Z ≫ bdTwisted Φ R I' J' Z Z' hZ := by
  unfold bdTwisted boundaryChainTransfer
  apply fixedTransport_natural
  unfold bdRaw boundaryRawTransfer
  erw [HA.pairMap_comp, HA.pairMap_comp]
  exact RelativePartial.pairCongr
    (fun p => Subtype.ext (deformTo_deformMap Φ.toAtlasMap I J _ _ (memEmb Φ I) (memEmb Φ J)
      (memEmb Φ I') (memEmb Φ J') a b c _ _ _ p.val).symm)

def bdPart (I J : Finset ι) (Z : KSet X) (Z' : KSet Y) (hZ : Corr Φ Z Z') :
    (boundaryK P R I J).obj Z ⟶ (boundaryK Q R (emb Φ I) (emb Φ J)).obj Z' :=
  (HA.regradeFunctor R (d + (GA.dimE P.lab Finset.univ : ℤ))).map (bdTwisted Φ R I J Z Z' hZ) ≫
    eqToHom (congrArg (fun n : ℤ => (HA.regradeFunctor R n).obj
      (boundaryChains Q R (emb Φ I) (emb Φ J) Z')) Φ.toAtlasMap.total_eq)

theorem bdPart_isIso (I J : Finset ι) (Z : KSet X) (Z' : KSet Y) (hZ : Corr Φ Z Z') :
    IsIso (bdPart Φ R I J Z Z' hZ) := by
  haveI := bdTwisted_isIso Φ R I J Z Z' hZ
  unfold bdPart
  infer_instance

theorem bdPart_restrict (I J : Finset ι) (K L : KSet X) (h : L.1 ⊆ K.1) (K' L' : KSet Y)
    (h' : L'.1 ⊆ K'.1) (hK : Corr Φ K K') (hL : Corr Φ L L') :
    (boundaryK P R I J).res K L h ≫ bdPart Φ R I J L L' hL =
      bdPart Φ R I J K K' hK ≫ (boundaryK Q R (emb Φ I) (emb Φ J)).res K' L' h' := by
  have e1 := congrArg (HA.regradeFunctor R (d + (GA.dimE P.lab Finset.univ : ℤ))).map
    (bdTwisted_restrict Φ R I J K L h K' L' h' hK hL)
  rw [Functor.map_comp, Functor.map_comp] at e1
  have e2 := regradeMap_eqToHom R
    (boundaryRestrict Q R (emb Φ I) (emb Φ J) K' L' h') Φ.toAtlasMap.total_eq
  unfold bdPart
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (congrArg (fun m => m ≫ eqToHom (congrArg (fun n : ℤ => (HA.regradeFunctor R n).obj
    (boundaryChains Q R (emb Φ I) (emb Φ J) L')) Φ.toAtlasMap.total_eq)) e1.symm).trans ?_
  refine (Category.assoc _ _ _).trans ?_
  refine Eq.trans ?_ (Category.assoc _ _ _).symm
  exact congrArg (fun m => (HA.regradeFunctor R (d + (GA.dimE P.lab Finset.univ : ℤ))).map
    (bdTwisted Φ R I J K K' hK) ≫ m) e2

theorem bdPart_transfer (I J : Finset ι) {I' J' : Finset ι} (a : I ⊆ I') (b : I' ⊆ J')
    (c : J' ⊆ J) (Z : KSet X) (Z' : KSet Y) (hZ : Corr Φ Z Z') :
    (boundaryTransfer P R I J a b c).app Z ≫ bdPart Φ R I' J' Z Z' hZ =
      bdPart Φ R I J Z Z' hZ ≫ (boundaryTransfer Q R (emb Φ I) (emb Φ J)
        (Φ.toAtlasMap.intervalEmb.monotone a) (Φ.toAtlasMap.intervalEmb.monotone b)
        (Φ.toAtlasMap.intervalEmb.monotone c)).app Z' := by
  have e1 := congrArg (HA.regradeFunctor R (d + (GA.dimE P.lab Finset.univ : ℤ))).map
    (bdTwisted_transfer Φ R I J a b c Z Z' hZ)
  rw [Functor.map_comp, Functor.map_comp] at e1
  have e2 := regradeMap_eqToHom R
    (boundaryChainTransfer Q R (emb Φ I) (emb Φ J) (Φ.toAtlasMap.intervalEmb.monotone a)
      (Φ.toAtlasMap.intervalEmb.monotone b) (Φ.toAtlasMap.intervalEmb.monotone c) Z')
    Φ.toAtlasMap.total_eq
  change (HA.regradeFunctor R (d + (GA.dimE P.lab Finset.univ : ℤ))).map
        (boundaryChainTransfer P R I J a b c Z) ≫ bdPart Φ R I' J' Z Z' hZ =
      bdPart Φ R I J Z Z' hZ ≫ (HA.regradeFunctor R (e + (GA.dimE Q.lab Finset.univ : ℤ))).map
        (boundaryChainTransfer Q R (emb Φ I) (emb Φ J) (Φ.toAtlasMap.intervalEmb.monotone a)
          (Φ.toAtlasMap.intervalEmb.monotone b) (Φ.toAtlasMap.intervalEmb.monotone c) Z')
  unfold bdPart
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (congrArg (fun m => m ≫ eqToHom (congrArg (fun n : ℤ => (HA.regradeFunctor R n).obj
    (boundaryChains Q R (emb Φ I') (emb Φ J') Z')) Φ.toAtlasMap.total_eq)) e1.symm).trans ?_
  refine (Category.assoc _ _ _).trans ?_
  refine Eq.trans ?_ (Category.assoc _ _ _).symm
  exact congrArg (fun m => (HA.regradeFunctor R (d + (GA.dimE P.lab Finset.univ : ℤ))).map
    (bdTwisted Φ R I J Z Z' hZ) ≫ m) e2

def bdDiagHom (Z : KSet X) (Z' : KSet Y) (hZ : Corr Φ Z Z') :
    HA.DiagramHom (bdDiagram P R hP Z)
      (comapDiagram Φ.toAtlasMap.intervalEmb Φ.toAtlasMap.intervalEmb.strictMono
        (bdDiagram Q R hQ Z')) where
  app I J _ := bdPart Φ R I J Z Z' hZ
  naturality {I J I' J'} h i l r := by
    change (transitionWeight P.lab R hP J J' • (boundaryTransfer P R I J l i r).app Z) ≫
        bdPart Φ R I' J' Z Z' hZ =
      bdPart Φ R I J Z Z' hZ ≫
        (transitionWeight Q.lab R hQ (emb Φ J) (emb Φ J') •
          (boundaryTransfer Q R (emb Φ I) (emb Φ J) (Φ.toAtlasMap.intervalEmb.monotone l)
            (Φ.toAtlasMap.intervalEmb.monotone i) (Φ.toAtlasMap.intervalEmb.monotone r)).app Z')
    rw [Linear.smul_comp, Linear.comp_smul,
      ← transitionWeight_transport Φ.toAtlasMap R hP hQ J J' _ _ (memEmb Φ J) (memEmb Φ J'),
      bdPart_transfer Φ R I J l i r Z Z' hZ]

def bdPhiZ (Z : KSet X) (Z' : KSet Y) (hZ : Corr Φ Z Z') :
    (virtualBd P R hP).obj Z ⟶ (virtualBd Q R hQ).obj Z' :=
  HA.totalMap (bdDiagHom Φ R hP hQ Z Z' hZ) ≫
    reindexTotal Φ.toAtlasMap.intervalEmb Φ.toAtlasMap.intervalEmb.strictMono
      (bdDiagram Q R hQ Z')

theorem bdPhiZ_res (K L : KSet X) (h : L.1 ⊆ K.1) (K' L' : KSet Y) (h' : L'.1 ⊆ K'.1)
    (hK : Corr Φ K K') (hL : Corr Φ L L') :
    (virtualBd P R hP).res K L h ≫ bdPhiZ Φ R hP hQ L L' hL =
      bdPhiZ Φ R hP hQ K K' hK ≫ (virtualBd Q R hQ).res K' L' h' := by
  have hsq : HA.DiagramHom.comp (bdDiagramRes P R hP K L h) (bdDiagHom Φ R hP hQ L L' hL) =
      HA.DiagramHom.comp (bdDiagHom Φ R hP hQ K K' hK)
        (comapHom Φ.toAtlasMap.intervalEmb Φ.toAtlasMap.intervalEmb.strictMono
          (bdDiagramRes Q R hQ K' L' h')) :=
    HA.DiagramHom.ext _ _ fun I J _ => bdPart_restrict Φ R I J K L h K' L' h' hK hL
  change HA.totalMap (bdDiagramRes P R hP K L h) ≫
      HA.totalMap (bdDiagHom Φ R hP hQ L L' hL) ≫
        reindexTotal Φ.toAtlasMap.intervalEmb Φ.toAtlasMap.intervalEmb.strictMono
          (bdDiagram Q R hQ L') =
    (HA.totalMap (bdDiagHom Φ R hP hQ K K' hK) ≫
        reindexTotal Φ.toAtlasMap.intervalEmb Φ.toAtlasMap.intervalEmb.strictMono
          (bdDiagram Q R hQ K')) ≫
      HA.totalMap (bdDiagramRes Q R hQ K' L' h')
  rw [← Category.assoc, ← HA.totalMap_comp, hsq, HA.totalMap_comp, Category.assoc,
    Category.assoc, reindexTotal_natural]

theorem bdPhiZ_vertex (Z : KSet X) (Z' : KSet Y) (hZ : Corr Φ Z Z') (I : Finset ι) :
    HA.vertexIncl (bdDiagram P R hP Z) I ≫ bdPhiZ Φ R hP hQ Z Z' hZ =
      bdPart Φ R I I Z Z' hZ ≫ HA.vertexIncl (bdDiagram Q R hQ Z') (emb Φ I) := by
  have h1 : HA.vertexIncl (bdDiagram P R hP Z) I ≫ HA.totalMap (bdDiagHom Φ R hP hQ Z Z' hZ) =
      bdPart Φ R I I Z Z' hZ ≫ HA.vertexIncl
        (comapDiagram Φ.toAtlasMap.intervalEmb Φ.toAtlasMap.intervalEmb.strictMono
          (bdDiagram Q R hQ Z')) I :=
    (HA.vertexIncl_naturality (bdDiagHom Φ R hP hQ Z Z' hZ) I).symm
  unfold bdPhiZ
  rw [← Category.assoc, h1, Category.assoc, vertex_reindex]

theorem bdPhiZ_isIso (Z : KSet X) (Z' : KSet Y) (hZ : Corr Φ Z Z') :
    IsIso (bdPhiZ Φ R hP hQ Z Z' hZ) := by
  have h1 : IsIso (HA.totalMap (bdDiagHom Φ R hP hQ Z Z' hZ)) :=
    comap_total_isIso R _ (fun a b _ => bdPart_isIso Φ R a b Z Z' hZ)
  have h2 := reindex_emb_isIso Φ R (bdDiagram Q R hQ Z')
  unfold bdPhiZ
  infer_instance

/-! ### The boundary arrow -/

theorem chainIncl_natural (I J : Finset ι) (Z : KSet X) (Z' : KSet Y) (hZ : Corr Φ Z Z') :
    boundaryChainIncl P R I J Z ≫ twisted Φ R I J Z Z' hZ =
      bdTwisted Φ R I J Z Z' hZ ≫ boundaryChainIncl Q R (emb Φ I) (emb Φ J) Z' := by
  unfold boundaryChainIncl twisted bdTwisted
  refine Eq.symm ?_
  apply fixedTransport_natural
  unfold bdRaw raw rawBoundaryIncl
  erw [HA.pairMap_comp, HA.pairMap_comp]
  exact RelativePartial.pairCongr fun _ => rfl

theorem boundaryArrow_natural (I J : Finset ι) (Z : KSet X) (Z' : KSet Y) (hZ : Corr Φ Z Z') :
    (boundaryArrow P R I J).app Z ≫ part Φ R I J Z Z' hZ =
      bdPart Φ R I J Z Z' hZ ≫ (boundaryArrow Q R (emb Φ I) (emb Φ J)).app Z' := by
  have e1 := congrArg (HA.regradeFunctor R (d + (GA.dimE P.lab Finset.univ : ℤ))).map
    (chainIncl_natural Φ R I J Z Z' hZ)
  rw [Functor.map_comp, Functor.map_comp] at e1
  have e2 := regradeMap_eqToHom R
    (boundaryChainIncl Q R (emb Φ I) (emb Φ J) Z') Φ.toAtlasMap.total_eq
  change (HA.regradeFunctor R (d + (GA.dimE P.lab Finset.univ : ℤ))).map
        (boundaryChainIncl P R I J Z) ≫ part Φ R I J Z Z' hZ =
      bdPart Φ R I J Z Z' hZ ≫ (HA.regradeFunctor R (e + (GA.dimE Q.lab Finset.univ : ℤ))).map
        (boundaryChainIncl Q R (emb Φ I) (emb Φ J) Z')
  unfold bdPart part
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (congrArg (fun m => m ≫ eqToHom (congrArg (fun n : ℤ => (HA.regradeFunctor R n).obj
    (twistedChains Q R (emb Φ I) (emb Φ J) Z')) Φ.toAtlasMap.total_eq)) e1).trans ?_
  refine (Category.assoc _ _ _).trans ?_
  refine Eq.trans ?_ (Category.assoc _ _ _).symm
  exact congrArg (fun m => (HA.regradeFunctor R (d + (GA.dimE P.lab Finset.univ : ℤ))).map
    (bdTwisted Φ R I J Z Z' hZ) ≫ m) e2

theorem virtualArrow_natural (Z : KSet X) (Z' : KSet Y) (hZ : Corr Φ Z Z') :
    (virtualBoundaryArrow P R hP).app Z ≫ phiZ Φ R hP hQ Z Z' hZ =
      bdPhiZ Φ R hP hQ Z Z' hZ ≫ (virtualBoundaryArrow Q R hQ).app Z' := by
  have hsq : HA.DiagramHom.comp (bdDiagramArrow P R hP Z) (diagHom Φ R hP hQ Z Z' hZ) =
      HA.DiagramHom.comp (bdDiagHom Φ R hP hQ Z Z' hZ)
        (comapHom Φ.toAtlasMap.intervalEmb Φ.toAtlasMap.intervalEmb.strictMono
          (bdDiagramArrow Q R hQ Z')) :=
    HA.DiagramHom.ext _ _ fun I J _ => boundaryArrow_natural Φ R I J Z Z' hZ
  change HA.totalMap (bdDiagramArrow P R hP Z) ≫
      HA.totalMap (diagHom Φ R hP hQ Z Z' hZ) ≫
        reindexTotal Φ.toAtlasMap.intervalEmb Φ.toAtlasMap.intervalEmb.strictMono
          (relDiagram Q R hQ Z') =
    (HA.totalMap (bdDiagHom Φ R hP hQ Z Z' hZ) ≫
        reindexTotal Φ.toAtlasMap.intervalEmb Φ.toAtlasMap.intervalEmb.strictMono
          (bdDiagram Q R hQ Z')) ≫
      HA.totalMap (bdDiagramArrow Q R hQ Z')
  rw [← Category.assoc, ← HA.totalMap_comp, hsq, HA.totalMap_comp, Category.assoc,
    Category.assoc, reindexTotal_natural]

end Rel

end ImplicitAtlas.Full.FA.AugmentedCoherence.AugAction

end

import ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.Defs
import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.AugQiso.AugEnlarge.Good
import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.AugQiso.AugEnlarge.TensorQiso
import ImplicitAtlas.Impl.Full.FA.AugmentedFlow.Flow
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.DiagramGluing.Filtration.Proof
import ImplicitAtlas.Impl.Full.XP.Completion.UniversalFunctional.Enlargement.Reindex.Transport

/-!
# Single point version of the enlargement (Pardon (4.2.14), (4.3.1))

`extendMap` is injective on `H^0` at a point of the open stratum.  The first factor
`virtualTransport (restrMap ..)` is defined over every compact matched by the base maps, commutes
with the restrictions and is a quasi-isomorphism there (it has a two-sided inverse, as in
`AugQiso/AugEnlarge/Transport.lean`); the second factor is a quasi-isomorphism on stalks.
-/

open CategoryTheory
open scoped TensorProduct DirectSum Classical

noncomputable section

namespace ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.Point

open ImplicitAtlas.Full
open ImplicitAtlas.Full.FA
open ImplicitAtlas.Full.VA
open ImplicitAtlas.Full.VA.StratumTotal
open ImplicitAtlas.Full.FA.AugmentedFlow
open ImplicitAtlas.Full.FA.AugmentedCoherence
open ImplicitAtlas.Full.FA.AugmentedCoherence.AugQiso
open ImplicitAtlas.Full.FA.AugmentedCoherence.CornerValue
open ImplicitAtlas.Impl.Full.XP.HocolimFiltration
open ImplicitAtlas.Impl.Full.XP.Completion.UniversalFunctional.Enlargement.Reindex
  (comapHom reindexTotal_natural)

set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 1000000
set_option linter.unusedSectionVars false

/-! ### Basic quasi-isomorphism helpers -/

section QuasiIsoHelpers

variable {R : Type} [CommRing R]

private theorem isQuasiIso_comp' {C D E : HA.ComplexOf R} {f : C ⟶ D} {g : D ⟶ E}
    (hf : HA.isQuasiIso f) (hg : HA.isQuasiIso g) : HA.isQuasiIso (f ≫ g) := by
  intro q
  rw [HomologicalComplex.homologyMap_comp]
  exact (hg q).comp (hf q)

private theorem isQuasiIso_of_inv {C D : HA.ComplexOf R} (f : C ⟶ D) (g : D ⟶ C)
    (hfg : f ≫ g = 𝟙 C) (hgf : g ≫ f = 𝟙 D) : HA.isQuasiIso f := by
  intro q
  refine Function.bijective_iff_has_inverse.mpr ⟨(HomologicalComplex.homologyMap g q).hom, ?_, ?_⟩
  · intro x
    have e := congrArg (fun m : C.homology q ⟶ C.homology q => m.hom x)
      ((HomologicalComplex.homologyMap_comp f g q).symm.trans
        ((congrArg (fun k => HomologicalComplex.homologyMap k q) hfg).trans
          (HomologicalComplex.homologyMap_id C q)))
    exact e
  · intro y
    have e := congrArg (fun m : D.homology q ⟶ D.homology q => m.hom y)
      ((HomologicalComplex.homologyMap_comp g f q).symm.trans
        ((congrArg (fun k => HomologicalComplex.homologyMap k q) hgf).trans
          (HomologicalComplex.homologyMap_id D q)))
    exact e

private theorem isQuasiIso_of_bijective_components {C D : HA.ComplexOf R} (f : C ⟶ D)
    (hf : ∀ q, Function.Bijective (f.f q).hom) : HA.isQuasiIso f := by
  let eqv : ∀ q, ↥(C.X q) ≃ₗ[R] ↥(D.X q) := fun q => LinearEquiv.ofBijective (f.f q).hom (hf q)
  let g : D ⟶ C :=
    { f := fun q => ModuleCat.ofHom (eqv q).symm.toLinearMap
      comm' := fun i j _ => by
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro y
        apply (eqv j).injective
        have hc := congrArg (fun m : C.X i ⟶ D.X j => m.hom ((eqv i).symm y)) (f.comm i j)
        change D.d i j ((eqv i) ((eqv i).symm y)) = (eqv j) (C.d i j ((eqv i).symm y)) at hc
        rw [LinearEquiv.apply_symm_apply] at hc
        change (eqv j) (C.d i j ((eqv i).symm y)) = (eqv j) ((eqv j).symm (D.d i j y))
        rw [LinearEquiv.apply_symm_apply, hc] }
  refine isQuasiIso_of_inv f g ?_ ?_
  · ext q : 1
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact (eqv q).symm_apply_apply x
  · ext q : 1
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro y
    exact (eqv q).apply_symm_apply y

end QuasiIsoHelpers

/-! ### `reindexTotal` along an order isomorphism is a quasi-isomorphism -/

section ReindexIso

variable {R : Type} [CommRing R] {S T : Type} [PartialOrder S] [Fintype S]
  [PartialOrder T] [Fintype T]

private theorem pushFlag_injective_of_inj (φ : S → T) (hφ : StrictMono φ)
    (hinj : Function.Injective φ) (p : ℕ) :
    Function.Injective (pushFlag φ hφ (p := p)) := by
  intro σ₁ σ₂ h
  refine DFunLike.ext _ _ fun i => hinj ?_
  exact congrArg (fun f : HA.BarFlag T p => f i) h

private theorem pushFlag_surjective_of_inv (φ : S → T) (hφ : StrictMono φ)
    (ψ : T → S) (hψ : StrictMono ψ) (hφψ : ∀ y, φ (ψ y) = y) (p : ℕ) :
    Function.Surjective (pushFlag φ hφ (p := p)) := by
  intro τ
  refine ⟨OrderEmbedding.ofStrictMono (fun i => ψ (τ i)) (hψ.comp τ.strictMono), ?_⟩
  refine DFunLike.ext _ _ fun i => ?_
  exact hφψ (τ i)

private theorem reindexColumn_apply_push (φ : S → T) (hφ : StrictMono φ)
    (hinj : Function.Injective φ) (G : HA.Diagram R T)
    (p : ℕ) (a : ℤ) (x : HA.flagColumn (comapDiagram φ hφ G) p a) (σ : HA.BarFlag S p) :
    reindexColumn φ hφ G p a x (pushFlag φ hφ σ) = x σ := by
  conv_lhs => rw [← column_sum (comapDiagram φ hφ G) p a x]
  rw [map_sum, ds_sum_apply, Finset.sum_eq_single σ]
  · rw [reindexColumn_in, flagIn_self]
  · intro σ' _ hne
    rw [reindexColumn_in]
    exact flagIn_ne G p a (pushFlag φ hφ σ') (pushFlag φ hφ σ)
      (fun h => hne (pushFlag_injective_of_inj φ hφ hinj p h)) _
  · intro h
    exact absurd (Finset.mem_univ σ) h

private theorem reindexColumn_bijective (φ : S → T) (hφ : StrictMono φ)
    (ψ : T → S) (hψ : StrictMono ψ) (hψφ : ∀ x, ψ (φ x) = x) (hφψ : ∀ y, φ (ψ y) = y)
    (G : HA.Diagram R T) (p : ℕ) (a : ℤ) :
    Function.Bijective (reindexColumn φ hφ G p a) := by
  have hinj : Function.Injective φ := fun x y hxy => by rw [← hψφ x, ← hψφ y, hxy]
  constructor
  · rw [injective_iff_map_eq_zero]
    intro x hx
    refine column_ext (comapDiagram φ hφ G) p a fun σ => ?_
    have e := congrArg (fun z : HA.flagColumn G p a => z (pushFlag φ hφ σ)) hx
    simp only [DirectSum.zero_apply] at e
    rw [reindexColumn_apply_push φ hφ hinj] at e
    exact e
  · intro y
    rw [← column_sum G p a y]
    refine Submodule.sum_mem (LinearMap.range (reindexColumn φ hφ G p a)) fun τ _ => ?_
    obtain ⟨σ, rfl⟩ := pushFlag_surjective_of_inv φ hφ ψ hψ hφψ p τ
    exact ⟨HA.flagIn (comapDiagram φ hφ G) p a σ (y (pushFlag φ hφ σ)),
      reindexColumn_in φ hφ G p a σ _⟩

private theorem reindexSum_component (φ : S → T) (hφ : StrictMono φ) (G : HA.Diagram R T)
    (q : ℤ) (x : HA.flagSum (comapDiagram φ hφ G) q) (k : ℕ) :
    reindexSum φ hφ G q x k = reindexColumn φ hφ G k (q + (k : ℤ)) (x k) := by
  let L : HA.flagSum (comapDiagram φ hφ G) q →ₗ[R] HA.flagColumn G k (q + (k : ℤ)) :=
    (DirectSum.component R ℕ (fun r => HA.flagColumn G r (q + (r : ℤ))) k).comp
      (reindexSum φ hφ G q)
  let M : HA.flagSum (comapDiagram φ hφ G) q →ₗ[R] HA.flagColumn G k (q + (k : ℤ)) :=
    (reindexColumn φ hφ G k (q + (k : ℤ))).comp
      (DirectSum.component R ℕ (fun r => HA.flagColumn (comapDiagram φ hφ G) r (q + (r : ℤ))) k)
  have key : L = M := by
    refine DirectSum.linearMap_ext R fun n => LinearMap.ext fun y => ?_
    change reindexSum φ hφ G q (HA.flagSumIn (comapDiagram φ hφ G) n q y) k =
      reindexColumn φ hφ G k (q + (k : ℤ)) ((HA.flagSumIn (comapDiagram φ hφ G) n q y) k)
    rw [reindexSum_in]
    by_cases h : n = k
    · subst h
      rw [total_component, total_component]
    · rw [total_component_ne G q n k h,
        total_component_ne (comapDiagram φ hφ G) q n k h, map_zero]
  exact LinearMap.congr_fun key x

private theorem reindexTotal_quasiIso (φ : S → T) (hφ : StrictMono φ)
    (ψ : T → S) (hψ : StrictMono ψ) (hψφ : ∀ x, ψ (φ x) = x) (hφψ : ∀ y, φ (ψ y) = y)
    (G : HA.Diagram R T) :
    HA.isQuasiIso (reindexTotal φ hφ G) := by
  apply isQuasiIso_of_bijective_components
  intro q
  change Function.Bijective (reindexSum φ hφ G q)
  constructor
  · rw [injective_iff_map_eq_zero]
    intro x hx
    refine total_ext (comapDiagram φ hφ G) q fun k => ?_
    have e := congrArg (fun z : HA.flagSum G q => z k) hx
    simp only [DirectSum.zero_apply] at e
    rw [reindexSum_component] at e
    exact (reindexColumn_bijective φ hφ ψ hψ hψφ hφψ G k (q + (k : ℤ))).1
      (e.trans (map_zero _).symm)
  · intro y
    refine DirectSum.induction_on y ?_ ?_ ?_
    · exact ⟨0, map_zero _⟩
    · intro p w
      obtain ⟨v, hv⟩ := (reindexColumn_bijective φ hφ ψ hψ hψφ hφψ G p (q + (p : ℤ))).2 w
      exact ⟨HA.flagSumIn (comapDiagram φ hφ G) p q v,
        (reindexSum_in φ hφ G q p v).trans (congrArg (HA.flagSumIn G p q) hv)⟩
    · rintro y₁ y₂ ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩
      exact ⟨x₁ + x₂, by rw [map_add, hx₁, hx₂]⟩

end ReindexIso

/-! ### Symmetry of `LabelIso` and inverse `AtlasMap` -/

section LabelSymm

variable {ι κ : Type} [DecidableEq ι] [DecidableEq κ]

private def gamCast {M : GA.Labels.{0, 0} κ} {b₁ b₂ : κ} (h : b₁ = b₂) :
    M.Γ b₁ ≃* M.Γ b₂ := by
  subst h
  exact MulEquiv.refl _

private def obsCast {M : GA.Labels.{0, 0} κ} {b₁ b₂ : κ} (h : b₁ = b₂) :
    M.E b₁ ≃L[ℝ] M.E b₂ := by
  subst h
  exact ContinuousLinearEquiv.refl ℝ _

private theorem gamCast_heq {M : GA.Labels.{0, 0} κ} {b₁ b₂ : κ} (h : b₁ = b₂) (g : M.Γ b₁) :
    HEq (gamCast h g) g := by
  subst h
  rfl

private theorem obsCast_heq {M : GA.Labels.{0, 0} κ} {b₁ b₂ : κ} (h : b₁ = b₂) (v : M.E b₁) :
    HEq (obsCast h v) v := by
  subst h
  rfl

private theorem obsCast_rho {M : GA.Labels.{0, 0} κ} {b₁ b₂ : κ} (h : b₁ = b₂)
    (g : M.Γ b₁) (v : M.E b₁) :
    M.ρ b₂ (gamCast h g) (obsCast h v) = obsCast h (M.ρ b₁ g v) := by
  subst h
  rfl

private def labelIsoSymm {L : GA.Labels.{0, 0} ι} {M : GA.Labels.{0, 0} κ}
    (φ : LabelIso L M) : LabelIso M L where
  idx := φ.idx.symm
  gam b := (gamCast (φ.idx.apply_symm_apply b).symm).trans (φ.gam (φ.idx.symm b)).symm
  obs b := (obsCast (φ.idx.apply_symm_apply b).symm).trans (φ.obs (φ.idx.symm b)).symm
  obs_act b g v := by
    apply (φ.obs (φ.idx.symm b)).injective
    dsimp only [ContinuousLinearEquiv.trans_apply, MulEquiv.trans_apply]
    rw [ContinuousLinearEquiv.apply_symm_apply, ← φ.obs_act,
      MulEquiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply,
      obsCast_rho]

private theorem labelIsoSymm_obs_lr {L : GA.Labels.{0, 0} ι} {M : GA.Labels.{0, 0} κ}
    (φ : LabelIso L M) (a : ι) (v : L.E a) :
    HEq ((labelIsoSymm φ).obs (φ.idx a) (φ.obs a v)) v := by
  have aux : ∀ (a' : ι) (ha : a' = a) (hb : φ.idx a' = φ.idx a),
      HEq ((φ.obs a').symm (obsCast hb.symm (φ.obs a v))) v := by
    rintro a' rfl hb
    have h1 : obsCast hb.symm (φ.obs a' v) = φ.obs a' v := eq_of_heq (obsCast_heq hb.symm _)
    rw [h1, ContinuousLinearEquiv.symm_apply_apply]
  exact aux (φ.idx.symm (φ.idx a)) (φ.idx.symm_apply_apply a)
    (φ.idx.apply_symm_apply (φ.idx a))

private theorem labelIsoSymm_obs_rl {L : GA.Labels.{0, 0} ι} {M : GA.Labels.{0, 0} κ}
    (φ : LabelIso L M) (b : κ) (w : M.E b) :
    HEq (φ.obs ((labelIsoSymm φ).idx b) ((labelIsoSymm φ).obs b w)) w := by
  dsimp only [labelIsoSymm, ContinuousLinearEquiv.trans_apply]
  rw [ContinuousLinearEquiv.apply_symm_apply]
  exact obsCast_heq (φ.idx.apply_symm_apply b).symm w

private theorem labelIsoSymm_gam_rl {L : GA.Labels.{0, 0} ι} {M : GA.Labels.{0, 0} κ}
    (φ : LabelIso L M) (b : κ) (g : M.Γ b) :
    HEq (φ.gam ((labelIsoSymm φ).idx b) ((labelIsoSymm φ).gam b g)) g := by
  dsimp only [labelIsoSymm, MulEquiv.trans_apply]
  rw [MulEquiv.apply_symm_apply]
  exact gamCast_heq (φ.idx.apply_symm_apply b).symm g

end LabelSymm

section AtlasInverse

variable {X Y : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
  {ι κ : Type} [DecidableEq ι] [Fintype ι] [DecidableEq κ] [Fintype κ] {d e : ℤ}
  {P : GA.Atlas X ι d} {Q : GA.Atlas Y κ e}

/-- A two-sided inverse pair of `AtlasMap`s induces an isomorphism on `partialTransport`. -/
private structure AtlasMapInv (φ : AtlasMap P Q) (ψ : AtlasMap Q P) : Prop where
  idx_lr : ∀ a, ψ.idx (φ.idx a) = a
  idx_rl : ∀ b, φ.idx (ψ.idx b) = b
  obs_lr : ∀ a v, HEq (ψ.obs (φ.idx a) (φ.obs a v)) v
  obs_rl : ∀ b w, HEq (φ.obs (ψ.idx b) (ψ.obs b w)) w
  chart_lr : ∀ (I : Finset ι) (K : Finset κ) (hIK : ∀ a, a ∈ I ↔ φ.idx a ∈ K)
    (hKI : ∀ b, b ∈ K ↔ ψ.idx b ∈ I) (x : P.charts.space I),
    ψ.chart K I hKI (φ.chart I K hIK x) = x
  chart_rl : ∀ (I : Finset ι) (K : Finset κ) (hIK : ∀ a, a ∈ I ↔ φ.idx a ∈ K)
    (hKI : ∀ b, b ∈ K ↔ ψ.idx b ∈ I) (y : Q.charts.space K),
    φ.chart I K hIK (ψ.chart K I hKI y) = y

section PartialIso

variable {φ : AtlasMap P Q} {ψ : AtlasMap Q P} (hinv : AtlasMapInv φ ψ)

include hinv

private theorem obsEq_univ_lr (v : GA.E P.lab Finset.univ) :
    obsEq (ψ.fin _ _ ψ.mem_univ) (obsEq (φ.fin _ _ φ.mem_univ) v) = v := by
  funext a
  have ha : (ψ.fin _ _ ψ.mem_univ).idx ((φ.fin _ _ φ.mem_univ).idx a) = a :=
    Subtype.ext (hinv.idx_lr a.val)
  refine eq_of_heq ?_
  have h1 : HEq (obsEq (ψ.fin _ _ ψ.mem_univ) (obsEq (φ.fin _ _ φ.mem_univ) v) a)
      (obsEq (ψ.fin _ _ ψ.mem_univ) (obsEq (φ.fin _ _ φ.mem_univ) v)
        ((ψ.fin _ _ ψ.mem_univ).idx ((φ.fin _ _ φ.mem_univ).idx a))) := by
    rw [ha]
  refine h1.trans ?_
  rw [obsEq_apply, obsEq_apply]
  exact hinv.obs_lr a.val (v a)

private theorem obsEq_univ_rl (w : GA.E Q.lab Finset.univ) :
    obsEq (φ.fin _ _ φ.mem_univ) (obsEq (ψ.fin _ _ ψ.mem_univ) w) = w := by
  funext b
  have hb : (φ.fin _ _ φ.mem_univ).idx ((ψ.fin _ _ ψ.mem_univ).idx b) = b :=
    Subtype.ext (hinv.idx_rl b.val)
  refine eq_of_heq ?_
  have h1 : HEq (obsEq (φ.fin _ _ φ.mem_univ) (obsEq (ψ.fin _ _ ψ.mem_univ) w) b)
      (obsEq (φ.fin _ _ φ.mem_univ) (obsEq (ψ.fin _ _ ψ.mem_univ) w)
        ((φ.fin _ _ φ.mem_univ).idx ((ψ.fin _ _ ψ.mem_univ).idx b))) := by
    rw [hb]
  refine h1.trans ?_
  rw [obsEq_apply, obsEq_apply]
  exact hinv.obs_rl b.val (w b)

private theorem obsLineIso_comp_lr (R : Type) [CommRing R] :
    (obsLineIso (φ.fin _ _ φ.mem_univ) R).hom ≫
      (obsLineIso (ψ.fin _ _ ψ.mem_univ) R).hom = 𝟙 _ := by
  unfold obsLineIso
  simp only [Iso.trans_hom, Functor.mapIso_hom, eqToIso.hom, Category.assoc]
  have hdeg := homologyMap_degree_eq R (originPairIso R (obsEq (ψ.fin _ _ ψ.mem_univ))).hom
    (dimE_eq (φ.fin _ _ φ.mem_univ))
  change HomologicalComplex.homologyMap (originPairIso R (obsEq (φ.fin _ _ φ.mem_univ))).hom
        (GA.dimE P.lab Finset.univ) ≫
      eqToHom _ ≫
      HomologicalComplex.homologyMap (originPairIso R (obsEq (ψ.fin _ _ ψ.mem_univ))).hom
        (GA.dimE Q.lab Finset.univ) ≫
      eqToHom _ = _
  rw [← Category.assoc (eqToHom _), ← hdeg, Category.assoc, eqToHom_trans, eqToHom_refl,
    Category.comp_id, ← HomologicalComplex.homologyMap_comp]
  have hp : (originPairIso R (obsEq (φ.fin _ _ φ.mem_univ))).hom ≫
      (originPairIso R (obsEq (ψ.fin _ _ ψ.mem_univ))).hom = 𝟙 _ := by
    dsimp only [originPairIso]
    rw [HA.pairMap_comp]
    refine Eq.trans ?_ (HA.pairMap_id R ({0}ᶜ : Set (GA.E P.lab Finset.univ)) (fun _ h => h))
    exact RelativePartial.pairCongr (obsEq_univ_lr hinv)
  rw [hp, HomologicalComplex.homologyMap_id]; rfl

private theorem obsLineIso_comp_rl (R : Type) [CommRing R] :
    (obsLineIso (ψ.fin _ _ ψ.mem_univ) R).hom ≫
      (obsLineIso (φ.fin _ _ φ.mem_univ) R).hom = 𝟙 _ := by
  unfold obsLineIso
  simp only [Iso.trans_hom, Functor.mapIso_hom, eqToIso.hom, Category.assoc]
  have hdeg := homologyMap_degree_eq R (originPairIso R (obsEq (φ.fin _ _ φ.mem_univ))).hom
    (dimE_eq (ψ.fin _ _ ψ.mem_univ))
  change HomologicalComplex.homologyMap (originPairIso R (obsEq (ψ.fin _ _ ψ.mem_univ))).hom
        (GA.dimE Q.lab Finset.univ) ≫
      eqToHom _ ≫
      HomologicalComplex.homologyMap (originPairIso R (obsEq (φ.fin _ _ φ.mem_univ))).hom
        (GA.dimE P.lab Finset.univ) ≫
      eqToHom _ = _
  rw [← Category.assoc (eqToHom _), ← hdeg, Category.assoc, eqToHom_trans, eqToHom_refl,
    Category.comp_id, ← HomologicalComplex.homologyMap_comp]
  have hp : (originPairIso R (obsEq (ψ.fin _ _ ψ.mem_univ))).hom ≫
      (originPairIso R (obsEq (φ.fin _ _ φ.mem_univ))).hom = 𝟙 _ := by
    dsimp only [originPairIso]
    rw [HA.pairMap_comp]
    refine Eq.trans ?_ (HA.pairMap_id R ({0}ᶜ : Set (GA.E Q.lab Finset.univ)) (fun _ h => h))
    exact RelativePartial.pairCongr (obsEq_univ_rl hinv)
  rw [hp, HomologicalComplex.homologyMap_id]; rfl

private theorem dualObsMap_comp_lr (R : Type) [CommRing R] :
    (dualObsMap (ψ.fin _ _ ψ.mem_univ) R).comp (dualObsMap (φ.fin _ _ φ.mem_univ) R) =
      LinearMap.id := by
  have h1 : (obsLineIso (ψ.fin _ _ ψ.mem_univ) R).inv ≫
      (obsLineIso (φ.fin _ _ φ.mem_univ) R).inv = 𝟙 _ := by
    rw [← cancel_epi (obsLineIso (ψ.fin _ _ ψ.mem_univ) R).hom, Iso.hom_inv_id_assoc,
      Category.comp_id, ← cancel_epi (obsLineIso (φ.fin _ _ φ.mem_univ) R).hom,
      Iso.hom_inv_id]
    exact (obsLineIso_comp_lr hinv R).symm
  refine LinearMap.ext fun f => LinearMap.ext fun x => ?_
  change f (((obsLineIso (ψ.fin _ _ ψ.mem_univ) R).inv ≫
    (obsLineIso (φ.fin _ _ φ.mem_univ) R).inv) x) = f x
  rw [h1]
  rfl

private theorem dualObsMap_comp_rl (R : Type) [CommRing R] :
    (dualObsMap (φ.fin _ _ φ.mem_univ) R).comp (dualObsMap (ψ.fin _ _ ψ.mem_univ) R) =
      LinearMap.id := by
  have h1 : (obsLineIso (φ.fin _ _ φ.mem_univ) R).inv ≫
      (obsLineIso (ψ.fin _ _ ψ.mem_univ) R).inv = 𝟙 _ := by
    rw [← cancel_epi (obsLineIso (φ.fin _ _ φ.mem_univ) R).hom, Iso.hom_inv_id_assoc,
      Category.comp_id, ← cancel_epi (obsLineIso (ψ.fin _ _ ψ.mem_univ) R).hom,
      Iso.hom_inv_id]
    exact (obsLineIso_comp_rl hinv R).symm
  refine LinearMap.ext fun f => LinearMap.ext fun x => ?_
  change f (((obsLineIso (φ.fin _ _ φ.mem_univ) R).inv ≫
    (obsLineIso (ψ.fin _ _ ψ.mem_univ) R).inv) x) = f x
  rw [h1]
  rfl

private theorem deformTo_comp_lr (I J : Finset ι) (K L : Finset κ)
    (hI : ∀ a, a ∈ I ↔ φ.idx a ∈ K) (hJ : ∀ a, a ∈ J ↔ φ.idx a ∈ L)
    (hI' : ∀ b, b ∈ K ↔ ψ.idx b ∈ I) (hJ' : ∀ b, b ∈ L ↔ ψ.idx b ∈ J)
    (p : ↥(deform P I J)) :
    deformTo ψ K L I J hI' hJ' (deformTo φ I J K L hI hJ p) = p := by
  refine Subtype.ext (Prod.ext (obsEq_univ_lr hinv p.val.1) (Prod.ext ?_ ?_))
  · funext a
    show p.val.2.1 (φ.idx.symm (ψ.idx.symm a)) = p.val.2.1 a
    have h1 : φ.idx.symm (ψ.idx.symm a) = a := by
      apply φ.idx.injective
      rw [Equiv.apply_symm_apply]
      apply ψ.idx.injective
      rw [Equiv.apply_symm_apply, hinv.idx_lr]
    rw [h1]
  · exact hinv.chart_lr J L hJ hJ' p.val.2.2

private theorem deformTo_comp_rl (I J : Finset ι) (K L : Finset κ)
    (hI : ∀ a, a ∈ I ↔ φ.idx a ∈ K) (hJ : ∀ a, a ∈ J ↔ φ.idx a ∈ L)
    (hI' : ∀ b, b ∈ K ↔ ψ.idx b ∈ I) (hJ' : ∀ b, b ∈ L ↔ ψ.idx b ∈ J)
    (q : ↥(deform Q K L)) :
    deformTo φ I J K L hI hJ (deformTo ψ K L I J hI' hJ' q) = q := by
  refine Subtype.ext (Prod.ext (obsEq_univ_rl hinv q.val.1) (Prod.ext ?_ ?_))
  · funext b
    show q.val.2.1 (ψ.idx.symm (φ.idx.symm b)) = q.val.2.1 b
    have h1 : ψ.idx.symm (φ.idx.symm b) = b := by
      apply ψ.idx.injective
      rw [Equiv.apply_symm_apply]
      apply φ.idx.injective
      rw [Equiv.apply_symm_apply, hinv.idx_rl]
    rw [h1]
  · exact hinv.chart_rl J L hJ hJ' q.val.2.2

end PartialIso

end AtlasInverse

section RestrInverse

variable {Z : SemiBase.{0}} {P : Generators.{0, 0} Z} {D : FlowCategoryDiagram Z P}
  {A : CornerAtlas D} [∀ t, Finite (A.index t)] {R : Type} [CommRing R]
  (data : AugmentationData A R) (t : FlowTriple P) {s u' u : D.X.Strata t}
  (hs : s ≤ u') (h : u' ≤ u)

private theorem spaceCast_comp_symm {ι : Type} {L : GA.Labels.{0, 0} ι}
    (C : GA.Charts.{0, 0, 0} L) {I J : Finset ι} (e : I = J) (x : C.space I) :
    spaceCast C e.symm (spaceCast C e x) = x := by
  subst e
  rfl

private theorem foot_of_restrict {ι : Type} {L : GA.Labels.{0, 0} ι} {C : GA.Charts.{0, 0, 0} L}
    (P : GA.Footprints C) (S : Set ι) {K M : Finset ↥S}
    (y : C.space (GA.upSet S M)) (x : C.space (GA.upSet S K))
    (hf : GA.Foot (P.restrict S) K M y x) :
    GA.Foot P (GA.upSet S K) (GA.upSet S M) y x := by
  obtain ⟨hKM, z, hz⟩ := hf
  have hKM' : GA.upSet S K ⊆ GA.upSet S M := Finset.map_subset_map.2 hKM
  have z' : y ∈ GA.extraZero C (GA.upSet S K) (GA.upSet S M) := by
    rwa [← GA.extraZero_restrict]
  exact ⟨hKM', z', hz⟩

private theorem coord_heq {κ : Type} {L : GA.Labels.{0, 0} κ} (C : GA.Charts.{0, 0, 0} L)
    (K : Finset κ) {b₁ b₂ : K} (hb : b₁ = b₂) (y : C.space K) :
    HEq (C.coord K b₁ y) (C.coord K b₂ y) := by
  subst hb
  rfl

private theorem obs_heq {ι κ : Type} [DecidableEq ι] [DecidableEq κ]
    {L : GA.Labels.{0, 0} ι} {M : GA.Labels.{0, 0} κ} (ψ : LabelIso M L)
    {b₁ b₂ : κ} (hb : b₁ = b₂) {v₁ : M.E b₁} {v₂ : M.E b₂} (hv : HEq v₁ v₂) :
    HEq (ψ.obs b₁ v₁) (ψ.obs b₂ v₂) := by
  subst hb
  cases eq_of_heq hv
  rfl

private theorem restrMap_hIK_of {I : Finset (cornerIndex D A.index t u)}
    {K : Finset ↥(Set.range (restrIdx A.index h))}
    (hKI : ∀ b, b ∈ K ↔ (restrMap data t hs h).idx.symm b ∈ I) :
    ∀ a, a ∈ I ↔ (restrMap data t hs h).idx a ∈ K := fun a => by
  have ha := hKI ((restrMap data t hs h).idx a)
  rw [Equiv.symm_apply_apply] at ha
  exact ha.symm

/-- The inverse chart map to `(restrMap data t hs h).chart`. -/
private def restrChartInv (K : Finset ↥(Set.range (restrIdx A.index h)))
    (I : Finset (cornerIndex D A.index t u))
    (hKI : ∀ b, b ∈ K ↔ (restrMap data t hs h).idx.symm b ∈ I) :
    C(((closedA data t hs).restrict (Set.range (restrIdx A.index h))
        (data.restrValid t s u u' hs h)).charts.space K,
      (closedA data t (hs.trans h)).charts.space I) :=
  let SA := A.atlas t u
  let SB := A.atlas t u'
  let f := restrIdx A.index h
  let hr := data.ident.restr_isRestriction t u' u h
  let hres := data.ident.restr t u' u h
  let e := (upSet_image_eq SA SB (SA.closedStratumPre ⟨u', h⟩) f _ hres hr I K
    (restrMap_hIK_of data t hs h hKI)).symm
  { toFun := fun z =>
      let z₁ : SB.atlas.charts.space (I.image f) := spaceCast SB.atlas.charts e z.val
      let w := (hres I).symm z₁
      have hlev : SA.chartLevel I w.val ≤ ⟨s, hs.trans h⟩ := by
        have h1 := data.ident.restr_level t u' u h I w
        rw [Homeomorph.apply_symm_apply] at h1
        have h2 : SB.chartLevel (I.image f) z₁ = SB.chartLevel (GA.upSet (Set.range f) K) z.val :=
          chartLevel_spaceCast SB e z.val
        change (SA.chartLevel I w.val).1 ≤ s
        rw [← h1, h2]
        exact z.property
      ⟨w.val, hlev⟩
    continuous_toFun :=
      Continuous.subtype_mk
        (continuous_subtype_val.comp
          ((hres I).symm.continuous.comp
            ((spaceCast SB.atlas.charts e).continuous.comp continuous_subtype_val))) _ }

private theorem restrChartInv_lr (I : Finset (cornerIndex D A.index t u))
    (K : Finset ↥(Set.range (restrIdx A.index h)))
    (hIK : ∀ a, a ∈ I ↔ (restrMap data t hs h).idx a ∈ K)
    (hKI : ∀ b, b ∈ K ↔ (restrMap data t hs h).idx.symm b ∈ I)
    (x : (closedA data t (hs.trans h)).charts.space I) :
    restrChartInv data t hs h K I hKI ((restrMap data t hs h).chart I K hIK x) = x := by
  apply Subtype.ext
  dsimp only [restrChartInv, ContinuousMap.coe_mk, restrMap, restrictAtlasMap, restrictChart]
  rw [spaceCast_comp_symm]
  exact congrArg Subtype.val
    (Homeomorph.symm_apply_apply (data.ident.restr t u' u h I) ⟨x.val, le_trans x.property hs⟩)

private theorem restrChartInv_rl (I : Finset (cornerIndex D A.index t u))
    (K : Finset ↥(Set.range (restrIdx A.index h)))
    (hIK : ∀ a, a ∈ I ↔ (restrMap data t hs h).idx a ∈ K)
    (hKI : ∀ b, b ∈ K ↔ (restrMap data t hs h).idx.symm b ∈ I)
    (y : ((closedA data t hs).restrict (Set.range (restrIdx A.index h))
      (data.restrValid t s u u' hs h)).charts.space K) :
    (restrMap data t hs h).chart I K hIK (restrChartInv data t hs h K I hKI y) = y := by
  apply Subtype.ext
  dsimp only [restrChartInv, ContinuousMap.coe_mk, restrMap, restrictAtlasMap, restrictChart]
  erw [Homeomorph.apply_symm_apply]
  exact spaceCast_comp_symm (A.atlas t u').atlas.charts _ y.val

/-- The inverse `AtlasMap` to `restrMap data t hs h`. -/
private def restrMapInv :
    AtlasMap
      ((closedA data t hs).restrict (Set.range (restrIdx A.index h))
        (data.restrValid t s u u' hs h))
      (closedA data t (hs.trans h)) where
  __ := labelIsoSymm (restrMap data t hs h).toLabelIso
  dim_eq := (restrMap data t hs h).dim_eq.symm
  chart K I hKI := restrChartInv data t hs h K I hKI
  chart_act K I hKI g y := by
    let φ := restrMap data t hs h
    have hIK := restrMap_hIK_of data t hs h hKI
    have hinj : Function.Injective (φ.chart I K hIK) := fun x₁ x₂ hx => by
      have e := congrArg (restrChartInv data t hs h K I hKI) hx
      rw [restrChartInv_lr, restrChartInv_lr] at e
      exact e
    apply hinj
    rw [restrChartInv_rl data t hs h I K hIK hKI,
      φ.chart_act I K hIK,
      restrChartInv_rl data t hs h I K hIK hKI]
    congr 1
    funext b
    have hb : (φ.fin I K hIK).idx (((labelIsoSymm φ.toLabelIso).fin K I hKI).idx b) = b :=
      Subtype.ext (φ.idx.apply_symm_apply b.val)
    refine (eq_of_heq ?_).symm
    have h1 : HEq (gamEq (φ.fin I K hIK) (gamEq ((labelIsoSymm φ.toLabelIso).fin K I hKI) g) b)
        (gamEq (φ.fin I K hIK) (gamEq ((labelIsoSymm φ.toLabelIso).fin K I hKI) g)
          ((φ.fin I K hIK).idx (((labelIsoSymm φ.toLabelIso).fin K I hKI).idx b))) := by
      rw [hb]
    refine h1.trans ?_
    rw [gamEq_apply, gamEq_apply]
    exact labelIsoSymm_gam_rl φ.toLabelIso b.val (g b)
  chart_coord K I hKI b y := by
    let φ := restrMap data t hs h
    have hIK := restrMap_hIK_of data t hs h hKI
    let a : I := memEquiv (labelIsoSymm φ.toLabelIso).idx K I hKI b
    have hba : memEquiv φ.idx I K hIK a = b := Subtype.ext (φ.idx.apply_symm_apply b.val)
    have h1 := φ.chart_coord I K hIK a (restrChartInv data t hs h K I hKI y)
    rw [restrChartInv_rl data t hs h I K hIK hKI] at h1
    have h2 : HEq (((closedA data t hs).restrict (Set.range (restrIdx A.index h))
        (data.restrValid t s u u' hs h)).charts.coord K b y)
        (φ.obs a.val ((closedA data t (hs.trans h)).charts.coord I a
          (restrChartInv data t hs h K I hKI y))) :=
      (coord_heq _ K hba.symm y).trans (heq_of_eq h1)
    have h3 : HEq ((labelIsoSymm φ.toLabelIso).obs b.val
        (((closedA data t hs).restrict (Set.range (restrIdx A.index h))
          (data.restrValid t s u u' hs h)).charts.coord K b y))
        ((labelIsoSymm φ.toLabelIso).obs (φ.idx a.val)
          (φ.obs a.val ((closedA data t (hs.trans h)).charts.coord I a
            (restrChartInv data t hs h K I hKI y)))) :=
      obs_heq (labelIsoSymm φ.toLabelIso) (φ.idx.apply_symm_apply b.val).symm h2
    exact eq_of_heq ((labelIsoSymm_obs_lr φ.toLabelIso a.val _).symm.trans h3.symm)
  chart_reg K I hKI y hy := by
    have hIK := restrMap_hIK_of data t hs h hKI
    have hEq := (restrChartInv_rl data t hs h I K hIK hKI y).symm
    have hy' : (restrMap data t hs h).chart I K hIK (restrChartInv data t hs h K I hKI y) ∈
        ((closedA data t hs).restrict (Set.range (restrIdx A.index h))
          (data.restrValid t s u u' hs h)).charts.reg K := hEq ▸ hy
    have hregSB : spaceCast (A.atlas t u').atlas.charts
        (upSet_image_eq (A.atlas t u) (A.atlas t u') ((A.atlas t u).closedStratumPre ⟨u', h⟩)
          (restrIdx A.index h) _ (data.ident.restr t u' u h)
          (data.ident.restr_isRestriction t u' u h) I K hIK)
        (data.ident.restr t u' u h I
          ⟨(restrChartInv data t hs h K I hKI y).val,
            le_trans (restrChartInv data t hs h K I hKI y).property hs⟩) ∈
        (A.atlas t u').atlas.charts.reg _ := hy'
    have hregImg := (spaceCast_reg (A.atlas t u').atlas.charts _ _).1 hregSB
    exact ((data.ident.restr_isRestriction t u' u h).2.2.2.2.2.1 I _).2 hregImg
  chart_foot K I hKI L J hLJ y x hf := by
    have hIK := restrMap_hIK_of data t hs h hKI
    have hJL := restrMap_hIK_of data t hs h hLJ
    let y' := restrChartInv data t hs h L J hLJ y
    let x' := restrChartInv data t hs h K I hKI x
    have hyEq : (restrMap data t hs h).chart J L hJL y' = y :=
      restrChartInv_rl data t hs h J L hJL hLJ y
    have hxEq : (restrMap data t hs h).chart I K hIK x' = x :=
      restrChartInv_rl data t hs h I K hIK hKI x
    have hf1 : GA.Foot (closedA data t hs).transitions
        (GA.upSet (Set.range (restrIdx A.index h)) K)
        (GA.upSet (Set.range (restrIdx A.index h)) L) y x :=
      foot_of_restrict (closedA data t hs).transitions (Set.range (restrIdx A.index h)) y x hf
    have hf2 : GA.Foot (A.atlas t u').atlas.transitions
        (GA.upSet (Set.range (restrIdx A.index h)) K)
        (GA.upSet (Set.range (restrIdx A.index h)) L) y.val x.val :=
      (foot_closed (A.atlas t u') (data.valid t u') ⟨s, hs⟩ _ _ y x).1 hf1
    rw [← hyEq, ← hxEq] at hf2
    have eI := upSet_image_eq (A.atlas t u) (A.atlas t u') ((A.atlas t u).closedStratumPre ⟨u', h⟩)
      (restrIdx A.index h) _ (data.ident.restr t u' u h)
      (data.ident.restr_isRestriction t u' u h) I K hIK
    have eJ := upSet_image_eq (A.atlas t u) (A.atlas t u') ((A.atlas t u).closedStratumPre ⟨u', h⟩)
      (restrIdx A.index h) _ (data.ident.restr t u' u h)
      (data.ident.restr_isRestriction t u' u h) J L hJL
    have hf3 := spaceCast_foot (A.atlas t u').atlas.charts (A.atlas t u').atlas.transitions
      eI.symm eJ.symm _ _ hf2
    dsimp only [restrMap, restrictAtlasMap, restrictChart, ContinuousMap.coe_mk] at hf3
    rw [spaceCast_comp_symm, spaceCast_comp_symm] at hf3
    have hf4 : GA.Foot ((A.atlas t u).closedStratumPre ⟨u', h⟩).transitions I J
        ⟨y'.val, le_trans y'.property hs⟩ ⟨x'.val, le_trans x'.property hs⟩ :=
      ((data.ident.restr_isRestriction t u' u h).2.2.2.2.2.2.2.1 I J _ _).2 hf3
    have hf5 : GA.Foot (A.atlas t u).atlas.transitions I J y'.val x'.val :=
      (foot_closed (A.atlas t u) (data.valid t u) ⟨u', h⟩ I J _ _).1 hf4
    exact (foot_closed (A.atlas t u) (data.valid t u) ⟨s, hs.trans h⟩ I J y' x').2 hf5

private theorem restrMap_inv : AtlasMapInv (restrMap data t hs h) (restrMapInv data t hs h) where
  idx_lr a := (restrMap data t hs h).idx.symm_apply_apply a
  idx_rl b := (restrMap data t hs h).idx.apply_symm_apply b
  obs_lr a v := labelIsoSymm_obs_lr (restrMap data t hs h).toLabelIso a v
  obs_rl b w := labelIsoSymm_obs_rl (restrMap data t hs h).toLabelIso b w
  chart_lr I K hIK hKI x := restrChartInv_lr data t hs h I K hIK hKI x
  chart_rl I K hIK hKI y := restrChartInv_rl data t hs h I K hIK hKI y

end RestrInverse

/-! ### The transport over matched compacts -/

section Compact

variable {X Y : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
  {ι κ : Type} [DecidableEq ι] [Fintype ι] [DecidableEq κ] [Fintype κ] {d e : ℤ}
  {P : GA.Atlas X ι d} {Q : GA.Atlas Y κ e} (φ : AtlasMap P Q)

/-- `deformTo` matches the supports over `K0` and `K1`. -/
private def SuppMatch (K0 : KSet X) (K1 : KSet Y) : Prop :=
  ∀ (I J : Finset ι) (K L : Finset κ) (hI : ∀ a, a ∈ I ↔ φ.idx a ∈ K)
    (hJ : ∀ a, a ∈ J ↔ φ.idx a ∈ L) (p : ↥(deform P I J)),
    deformTo φ I J K L hI hJ p ∈ supp Q K L K1 ↔ p ∈ supp P I J K0

variable (K0 : KSet X) (K1 : KSet Y) (hs : SuppMatch φ K0 K1)
  (R : Type) [CommRing R]

private def rawT (I J : Finset ι) (K L : Finset κ) (hI : ∀ a, a ∈ I ↔ φ.idx a ∈ K)
    (hJ : ∀ a, a ∈ J ↔ φ.idx a ∈ L) :
    HA.singularPair R (supp P I J K0)ᶜ ⟶ HA.singularPair R (supp Q K L K1)ᶜ :=
  HA.pairMap R _ _ (deformTo φ I J K L hI hJ)
    (fun p hp hq => hp ((hs I J K L hI hJ p).1 hq))

private theorem rawT_equivariant (I J : Finset ι) (K L : Finset κ)
    (hI : ∀ a, a ∈ I ↔ φ.idx a ∈ K) (hJ : ∀ a, a ∈ J ↔ φ.idx a ∈ L)
    (g : GA.Gamma P.lab Finset.univ) :
    deformChainAct P R I J K0 g ≫ rawT φ K0 K1 hs R I J K L hI hJ =
      rawT φ K0 K1 hs R I J K L hI hJ ≫
        deformChainAct Q R K L K1 (gamEq (φ.fin _ _ φ.mem_univ) g) := by
  unfold deformChainAct rawT
  erw [HA.pairMap_comp, HA.pairMap_comp]
  exact RelativePartial.pairCongr (deformTo_act φ I J K L hI hJ g)

private def twistedT (I J : Finset ι) (K L : Finset κ) (hI : ∀ a, a ∈ I ↔ φ.idx a ∈ K)
    (hJ : ∀ a, a ∈ J ↔ φ.idx a ∈ L) :
    twistedChains P R I J K0 ⟶ twistedChains Q R K L K1 :=
  fixedTransport (φ.fin _ _ φ.mem_univ) R _
    (deformChainAct P R I J K0) _ (deformChainAct Q R K L K1)
    (rawT φ K0 K1 hs R I J K L hI hJ) (rawT_equivariant φ K0 K1 hs R I J K L hI hJ)

private theorem twistedT_transfer (I J : Finset ι) (K L : Finset κ)
    (hI : ∀ a, a ∈ I ↔ φ.idx a ∈ K) (hJ : ∀ a, a ∈ J ↔ φ.idx a ∈ L)
    {I' J' : Finset ι} {K' L' : Finset κ}
    (hI' : ∀ a, a ∈ I' ↔ φ.idx a ∈ K') (hJ' : ∀ a, a ∈ J' ↔ φ.idx a ∈ L')
    (a : I ⊆ I') (b : I' ⊆ J') (c : J' ⊆ J) (a' : K ⊆ K') (b' : K' ⊆ L') (c' : L' ⊆ L) :
    twistedT φ K0 K1 hs R I J K L hI hJ ≫
        twistedTransfer Q R K L a' b' c' K1 =
      twistedTransfer P R I J a b c K0 ≫
        twistedT φ K0 K1 hs R I' J' K' L' hI' hJ' := by
  unfold twistedT twistedTransfer
  apply fixedTransport_natural
  unfold rawT rawTransfer
  erw [HA.pairMap_comp, HA.pairMap_comp]
  exact RelativePartial.pairCongr
    (fun p => (deformTo_deformMap φ I J K L hI hJ hI' hJ' a b c a' b' c' p).symm)

private def partialT (I J : Finset ι) (K L : Finset κ) (hI : ∀ a, a ∈ I ↔ φ.idx a ∈ K)
    (hJ : ∀ a, a ∈ J ↔ φ.idx a ∈ L) :
    (partialRel P R I J).obj K0 ⟶ (partialRel Q R K L).obj K1 :=
  (HA.regradeFunctor R (d + (GA.dimE P.lab Finset.univ : ℤ))).map
      (twistedT φ K0 K1 hs R I J K L hI hJ) ≫
    eqToHom (congrArg (fun n : ℤ => (HA.regradeFunctor R n).obj
      (twistedChains Q R K L K1)) φ.total_eq)

private theorem partialT_transfer (I J : Finset ι) (K L : Finset κ)
    (hI : ∀ a, a ∈ I ↔ φ.idx a ∈ K) (hJ : ∀ a, a ∈ J ↔ φ.idx a ∈ L)
    {I' J' : Finset ι} {K' L' : Finset κ}
    (hI' : ∀ a, a ∈ I' ↔ φ.idx a ∈ K') (hJ' : ∀ a, a ∈ J' ↔ φ.idx a ∈ L')
    (a : I ⊆ I') (b : I' ⊆ J') (c : J' ⊆ J) (a' : K ⊆ K') (b' : K' ⊆ L') (c' : L' ⊆ L) :
    partialT φ K0 K1 hs R I J K L hI hJ ≫ (relTransfer Q R K L a' b' c').app K1 =
      (relTransfer P R I J a b c).app K0 ≫ partialT φ K0 K1 hs R I' J' K' L' hI' hJ' := by
  unfold partialT
  rw [relTransfer_app, relTransfer_app, Category.assoc,
    ← regradeMap_eqToHom R _ φ.total_eq.symm.symm]
  have key := congrArg (fun k => (HA.regradeFunctor R
    (d + (GA.dimE P.lab Finset.univ : ℤ))).map k)
    (twistedT_transfer φ K0 K1 hs R I J K L hI hJ hI' hJ' a b c a' b' c')
  simp only [Functor.map_comp] at key
  refine (Category.assoc _ _ _).symm.trans ?_
  refine Eq.trans ?_ (Category.assoc _ _ _)
  exact congrArg (fun m => m ≫ _) key

private def relDiagramT (hP : GA.UnitsAt P.lab R) (hQ : GA.UnitsAt Q.lab R) :
    HA.DiagramHom (relDiagram P R hP K0)
      (comapDiagram φ.intervalEmb φ.intervalEmb.strictMono (relDiagram Q R hQ K1)) where
  app I J _ := partialT φ K0 K1 hs R I J (φ.intervalEmb I) (φ.intervalEmb J)
    (φ.mem_intervalEmb I) (φ.mem_intervalEmb J)
  naturality {I J I' J'} h i l r := by
    change (transitionWeight P.lab R hP J J' • (relTransfer P R I J l i r).app K0) ≫
        partialT φ K0 K1 hs R I' J' _ _ (φ.mem_intervalEmb I') (φ.mem_intervalEmb J') =
      partialT φ K0 K1 hs R I J _ _ (φ.mem_intervalEmb I) (φ.mem_intervalEmb J) ≫
        (transitionWeight Q.lab R hQ (φ.intervalEmb J) (φ.intervalEmb J') •
          (relTransfer Q R (φ.intervalEmb I) (φ.intervalEmb J) (φ.intervalEmb.monotone l)
            (φ.intervalEmb.monotone i) (φ.intervalEmb.monotone r)).app K1)
    rw [Linear.smul_comp, Linear.comp_smul,
      ← transitionWeight_transport φ R hP hQ J J' _ _ (φ.mem_intervalEmb J)
        (φ.mem_intervalEmb J'),
      partialT_transfer φ K0 K1 hs R I J _ _ (φ.mem_intervalEmb I) (φ.mem_intervalEmb J)
        (φ.mem_intervalEmb I') (φ.mem_intervalEmb J') l i r]

private def vtK (hP : GA.UnitsAt P.lab R) (hQ : GA.UnitsAt Q.lab R) :
    (virtualRel P R hP).obj K0 ⟶ (virtualRel Q R hQ).obj K1 :=
  HA.totalMap (relDiagramT φ K0 K1 hs R hP hQ) ≫
    reindexTotal φ.intervalEmb φ.intervalEmb.strictMono (relDiagram Q R hQ K1)

/-! #### Restriction -/

variable (K0' : KSet X) (K1' : KSet Y) (hs' : SuppMatch φ K0' K1')
  (h0 : K0'.1 ⊆ K0.1) (h1 : K1'.1 ⊆ K1.1)

private theorem twistedT_res (I J : Finset ι) (K L : Finset κ)
    (hI : ∀ a, a ∈ I ↔ φ.idx a ∈ K) (hJ : ∀ a, a ∈ J ↔ φ.idx a ∈ L) :
    twistedT φ K0 K1 hs R I J K L hI hJ ≫ twistedRestrict Q R K L K1 K1' h1 =
      twistedRestrict P R I J K0 K0' h0 ≫ twistedT φ K0' K1' hs' R I J K L hI hJ := by
  unfold twistedT twistedRestrict
  apply fixedTransport_natural
  unfold rawT rawRestrict
  erw [HA.pairMap_comp, HA.pairMap_comp]
  exact RelativePartial.pairCongr (fun p => rfl)

private theorem partialT_res (I J : Finset ι) (K L : Finset κ)
    (hI : ∀ a, a ∈ I ↔ φ.idx a ∈ K) (hJ : ∀ a, a ∈ J ↔ φ.idx a ∈ L) :
    partialT φ K0 K1 hs R I J K L hI hJ ≫ (partialRel Q R K L).res K1 K1' h1 =
      (partialRel P R I J).res K0 K0' h0 ≫ partialT φ K0' K1' hs' R I J K L hI hJ := by
  change ((HA.regradeFunctor R (d + (GA.dimE P.lab Finset.univ : ℤ))).map
        (twistedT φ K0 K1 hs R I J K L hI hJ) ≫
      eqToHom (congrArg (fun n : ℤ => (HA.regradeFunctor R n).obj
        (twistedChains Q R K L K1)) φ.total_eq)) ≫
      (HA.regradeFunctor R (e + (GA.dimE Q.lab Finset.univ : ℤ))).map
        (twistedRestrict Q R K L K1 K1' h1) =
    (HA.regradeFunctor R (d + (GA.dimE P.lab Finset.univ : ℤ))).map
        (twistedRestrict P R I J K0 K0' h0) ≫
      ((HA.regradeFunctor R (d + (GA.dimE P.lab Finset.univ : ℤ))).map
          (twistedT φ K0' K1' hs' R I J K L hI hJ) ≫
        eqToHom (congrArg (fun n : ℤ => (HA.regradeFunctor R n).obj
          (twistedChains Q R K L K1')) φ.total_eq))
  have key := congrArg (fun k => (HA.regradeFunctor R
      (d + (GA.dimE P.lab Finset.univ : ℤ))).map k)
    (twistedT_res φ K0 K1 hs R K0' K1' hs' h0 h1 I J K L hI hJ)
  simp only [Functor.map_comp] at key
  rw [Category.assoc, ← regradeMap_eqToHom R (twistedRestrict Q R K L K1 K1' h1) φ.total_eq]
  refine (Category.assoc _ _ _).symm.trans ?_
  refine Eq.trans ?_ (Category.assoc _ _ _)
  exact congrArg (fun m => m ≫ _) key

private theorem vtK_res (hP : GA.UnitsAt P.lab R) (hQ : GA.UnitsAt Q.lab R) :
    (virtualRel P R hP).res K0 K0' h0 ≫ vtK φ K0' K1' hs' R hP hQ =
      vtK φ K0 K1 hs R hP hQ ≫ (virtualRel Q R hQ).res K1 K1' h1 := by
  have hd : (relDiagramRes P R hP K0 K0' h0).comp (relDiagramT φ K0' K1' hs' R hP hQ) =
      (relDiagramT φ K0 K1 hs R hP hQ).comp
        (comapHom φ.intervalEmb φ.intervalEmb.strictMono (relDiagramRes Q R hQ K1 K1' h1)) := by
    refine HA.DiagramHom.ext _ _ fun I J _ => ?_
    exact (partialT_res φ K0 K1 hs R K0' K1' hs' h0 h1 I J _ _ (φ.mem_intervalEmb I)
      (φ.mem_intervalEmb J)).symm
  unfold vtK
  rw [virtualRel_res, virtualRel_res, Category.assoc,
    ← reindexTotal_natural φ.intervalEmb φ.intervalEmb.strictMono,
    ← Category.assoc, ← Category.assoc, ← HA.totalMap_comp, ← HA.totalMap_comp, hd]

end Compact

/-! #### The transport over matched compacts is a quasi-isomorphism -/

section CompactIso

variable {X Y : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
  {ι κ : Type} [DecidableEq ι] [Fintype ι] [DecidableEq κ] [Fintype κ] {d e : ℤ}
  {P : GA.Atlas X ι d} {Q : GA.Atlas Y κ e} {φ : AtlasMap P Q} {ψ : AtlasMap Q P}
  (hinv : AtlasMapInv φ ψ) (K0 : KSet X) (K1 : KSet Y) (hs : SuppMatch φ K0 K1)
  (R : Type) [CommRing R]

include hinv hs in
private theorem suppMatch_symm : SuppMatch ψ K1 K0 := by
  intro K L I J hK hL q
  have hI : ∀ a, a ∈ I ↔ φ.idx a ∈ K := fun a => by
    have ha := hK (φ.idx a)
    rw [hinv.idx_lr a] at ha
    exact ha.symm
  have hJ : ∀ a, a ∈ J ↔ φ.idx a ∈ L := fun a => by
    have ha := hL (φ.idx a)
    rw [hinv.idx_lr a] at ha
    exact ha.symm
  have h := hs I J K L hI hJ (deformTo ψ K L I J hK hL q)
  rw [deformTo_comp_rl hinv I J K L hI hJ hK hL q] at h
  exact h.symm

include hinv in
private theorem partialT_quasiIso (I J : Finset ι) (K L : Finset κ)
    (hI : ∀ a, a ∈ I ↔ φ.idx a ∈ K) (hJ : ∀ a, a ∈ J ↔ φ.idx a ∈ L) :
    HA.isQuasiIso (partialT φ K0 K1 hs R I J K L hI hJ) := by
  have hI' : ∀ b, b ∈ K ↔ ψ.idx b ∈ I := fun b => by
    have hb := hI (ψ.idx b)
    rw [hinv.idx_rl b] at hb
    exact hb.symm
  have hJ' : ∀ b, b ∈ L ↔ ψ.idx b ∈ J := fun b => by
    have hb := hJ (ψ.idx b)
    rw [hinv.idx_rl b] at hb
    exact hb.symm
  have ht := suppMatch_symm hinv K0 K1 hs
  have hraw_lr : rawT φ K0 K1 hs R I J K L hI hJ ≫ rawT ψ K1 K0 ht R K L I J hI' hJ' = 𝟙 _ := by
    unfold rawT
    rw [HA.pairMap_comp]
    refine Eq.trans ?_ (HA.pairMap_id R (supp P I J K0)ᶜ (fun _ h => h))
    exact RelativePartial.pairCongr (deformTo_comp_lr hinv I J K L hI hJ hI' hJ')
  have hraw_rl : rawT ψ K1 K0 ht R K L I J hI' hJ' ≫ rawT φ K0 K1 hs R I J K L hI hJ = 𝟙 _ := by
    unfold rawT
    rw [HA.pairMap_comp]
    refine Eq.trans ?_ (HA.pairMap_id R (supp Q K L K1)ᶜ (fun _ h => h))
    exact RelativePartial.pairCongr (deformTo_comp_rl hinv I J K L hI hJ hI' hJ')
  have htw_lr : twistedT φ K0 K1 hs R I J K L hI hJ ≫ twistedT ψ K1 K0 ht R K L I J hI' hJ' =
      𝟙 _ := by
    apply HomologicalComplex.Hom.ext
    funext n
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    apply fixedVal_injective R P.lab Finset.univ _ _ n
    rw [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply,
      HomologicalComplex.id_f, ModuleCat.hom_id, LinearMap.id_apply]
    unfold twistedT
    change twistMap (ψ.fin _ _ ψ.mem_univ) R _ _ (rawT ψ K1 K0 ht R K L I J hI' hJ') n
      (twistMap (φ.fin _ _ φ.mem_univ) R _ _ (rawT φ K0 K1 hs R I J K L hI hJ) n
        (fixedVal R P.lab Finset.univ _ _ n z)) =
      fixedVal R P.lab Finset.univ _ _ n z
    have key : (twistMap (ψ.fin _ _ ψ.mem_univ) R _ _
          (rawT ψ K1 K0 ht R K L I J hI' hJ') n).comp
        (twistMap (φ.fin _ _ φ.mem_univ) R _ _ (rawT φ K0 K1 hs R I J K L hI hJ) n) =
          LinearMap.id := by
      unfold twistMap
      rw [← TensorProduct.map_comp, dualObsMap_comp_lr hinv R]
      have hf : ((rawT ψ K1 K0 ht R K L I J hI' hJ').f n).hom.comp
          ((rawT φ K0 K1 hs R I J K L hI hJ).f n).hom = LinearMap.id :=
        congrArg (fun m => (m.f n).hom) hraw_lr
      rw [hf, TensorProduct.map_id]
    exact LinearMap.congr_fun key (fixedVal R P.lab Finset.univ _ _ n z)
  have htw_rl : twistedT ψ K1 K0 ht R K L I J hI' hJ' ≫ twistedT φ K0 K1 hs R I J K L hI hJ =
      𝟙 _ := by
    apply HomologicalComplex.Hom.ext
    funext n
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    apply fixedVal_injective R Q.lab Finset.univ _ _ n
    rw [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply,
      HomologicalComplex.id_f, ModuleCat.hom_id, LinearMap.id_apply]
    unfold twistedT
    change twistMap (φ.fin _ _ φ.mem_univ) R _ _ (rawT φ K0 K1 hs R I J K L hI hJ) n
      (twistMap (ψ.fin _ _ ψ.mem_univ) R _ _ (rawT ψ K1 K0 ht R K L I J hI' hJ') n
        (fixedVal R Q.lab Finset.univ _ _ n z)) =
      fixedVal R Q.lab Finset.univ _ _ n z
    have key : (twistMap (φ.fin _ _ φ.mem_univ) R _ _ (rawT φ K0 K1 hs R I J K L hI hJ) n).comp
        (twistMap (ψ.fin _ _ ψ.mem_univ) R _ _
          (rawT ψ K1 K0 ht R K L I J hI' hJ') n) = LinearMap.id := by
      unfold twistMap
      rw [← TensorProduct.map_comp, dualObsMap_comp_rl hinv R]
      have hf : ((rawT φ K0 K1 hs R I J K L hI hJ).f n).hom.comp
          ((rawT ψ K1 K0 ht R K L I J hI' hJ').f n).hom = LinearMap.id :=
        congrArg (fun m => (m.f n).hom) hraw_rl
      rw [hf, TensorProduct.map_id]
    exact LinearMap.congr_fun key (fixedVal R Q.lab Finset.univ _ _ n z)
  refine isQuasiIso_of_inv (partialT φ K0 K1 hs R I J K L hI hJ)
    (partialT ψ K1 K0 ht R K L I J hI' hJ') ?_ ?_
  · unfold partialT
    rw [Category.assoc, ← Category.assoc (eqToHom _),
      ← regradeMap_eqToHom R (twistedT ψ K1 K0 ht R K L I J hI' hJ') φ.total_eq,
      Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id,
      ← CategoryTheory.Functor.map_comp, htw_lr, CategoryTheory.Functor.map_id]
    rfl
  · unfold partialT
    rw [Category.assoc, ← Category.assoc (eqToHom _),
      ← regradeMap_eqToHom R (twistedT φ K0 K1 hs R I J K L hI hJ) ψ.total_eq,
      Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id,
      ← CategoryTheory.Functor.map_comp, htw_rl, CategoryTheory.Functor.map_id]
    rfl

include hinv in
private theorem vtK_quasiIso (hP : GA.UnitsAt P.lab R) (hQ : GA.UnitsAt Q.lab R) :
    HA.isQuasiIso (vtK φ K0 K1 hs R hP hQ) := by
  unfold vtK
  refine isQuasiIso_comp' ?_ ?_
  · apply totalMap_quasiIso
    intro I J _
    exact partialT_quasiIso hinv K0 K1 hs R I J (φ.intervalEmb I) (φ.intervalEmb J)
      (φ.mem_intervalEmb I) (φ.mem_intervalEmb J)
  · refine reindexTotal_quasiIso φ.intervalEmb φ.intervalEmb.strictMono
      (Finset.mapEmbedding φ.idx.symm.toEmbedding)
      (Finset.mapEmbedding φ.idx.symm.toEmbedding).strictMono ?_ ?_ _
    · intro I
      ext a
      simp [AtlasMap.intervalEmb]
    · intro K
      ext b
      simp [AtlasMap.intervalEmb]

end CompactIso

/-! ### Lifting a cycle through a quasi-isomorphism -/

private theorem preimage_of_quasiIso {R : Type} [CommRing R] {C D : HA.ComplexOf R} (f : C ⟶ D)
    (hf : HA.isQuasiIso f) (a : C.X 0) (ha : (C.d 0 1).hom a = 0) (b : D.X (-1))
    (hb : (D.d (-1) 0).hom b = (f.f 0).hom a) :
    ∃ c : C.X (-1), (C.d (-1) 0).hom c = a := by
  obtain ⟨z, hz⟩ : ∃ z : C.cycles 0, (C.iCycles 0).hom z = a := by
    let za : ModuleCat.of R R ⟶ C.X 0 := ModuleCat.ofHom (LinearMap.toSpanSingleton R _ a)
    have hza : za ≫ C.d 0 1 = 0 := by
      apply ModuleCat.hom_ext
      refine LinearMap.ext_ring ?_
      change (C.d 0 1).hom ((1 : R) • a) = 0
      rw [one_smul]
      exact ha
    refine ⟨(C.liftCycles za 1 (by simp) hza).hom (1 : R), ?_⟩
    have h := congrArg (fun φ => φ.hom (1 : R)) (C.liftCycles_i za 1 (by simp) hza)
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h
    exact h.trans (one_smul R a)
  have hz0 : (C.homologyπ 0).hom z = 0 := by
    apply (hf 0).1
    rw [map_zero]
    have h1 : HomologicalComplex.cyclesMap f 0 z = (D.toCycles (-1) 0).hom b := by
      apply (ModuleCat.mono_iff_injective (D.iCycles 0)).1 inferInstance
      have h2 := congrArg (fun φ => φ.hom z) (HomologicalComplex.cyclesMap_i f 0)
      simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h2
      have h3 := congrArg (fun φ => φ.hom b) (D.toCycles_i (-1) 0)
      simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h3
      refine h2.trans (Eq.trans ?_ h3.symm)
      exact (congrArg (f.f 0).hom hz).trans hb.symm
    have h4 := congrArg (fun φ => φ.hom z) (HomologicalComplex.homologyπ_naturality f 0)
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h4
    refine h4.trans ?_
    rw [h1]
    have h5 := congrArg (fun φ => φ.hom b) (D.toCycles_comp_homologyπ (-1) 0)
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h5
    exact h5
  have hex : (ShortComplex.mk (C.toCycles (-1) 0) (C.homologyπ 0)
      (C.toCycles_comp_homologyπ (-1) 0)).Exact :=
    ShortComplex.exact_of_g_is_cokernel _ (C.homologyIsCokernel (-1) 0 (by simp))
  obtain ⟨c, hc⟩ := (ShortComplex.moduleCat_exact_iff _).1 hex z hz0
  refine ⟨c, ?_⟩
  have h3 := congrArg (fun φ => φ.hom c) (C.toCycles_i (-1) 0)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h3
  exact h3.symm.trans ((congrArg (C.iCycles 0).hom hc).trans hz)

/-! ### The enlargement factor on stalks (from `AugQiso/AugEnlarge/TensorQiso.lean`) -/

private lemma tensorCycle_natural' {R : Type} [CommRing R] {C C' V : HA.ComplexOf R} (f : C ⟶ C')
    (z : V.X 0) (hz : (V.d 0 1).hom z = 0) :
    f ≫ tensorCycle C' V z hz = tensorCycle C V z hz ≫ HA.tensorMap f (𝟙 V) := by
  ext n x
  change HA.tensorIn C' V n n 0 (add_zero n) ((f.f n).hom x ⊗ₜ[R] z) =
    HA.tensorMapAux f (𝟙 V) n (HA.tensorIn C V n n 0 (add_zero n) (x ⊗ₜ[R] z))
  rw [HA.tensorMapAux_in]
  rfl

private lemma isQuasiIso_of_comp_left' {R : Type} [CommRing R] {C D E : HA.ComplexOf R}
    {a : C ⟶ D} {b : D ⟶ E} (ha : HA.isQuasiIso a) (hab : HA.isQuasiIso (a ≫ b)) :
    HA.isQuasiIso b := by
  intro q
  have h := hab q
  rw [HomologicalComplex.homologyMap_comp] at h
  exact (Function.Bijective.of_comp_iff _ (ha q)).mp h

section Enlarge

variable {Z : SemiBase.{0}} {P : Generators.{0, 0} Z} {D : FlowCategoryDiagram Z P}
  {A : CornerAtlas D} [∀ t, Finite (A.index t)] {R : Type} [CommRing R]
  (data : AugmentationData A R) (t : FlowTriple P) {s u' u : D.X.Strata t}
  (hs : s ≤ u') (h : u' ≤ u)

private def enlU :
    HA.KArrow
      (virtualRel ((closedA data t hs).restrict (Set.range (restrIdx A.index h))
          (data.restrValid t s u u' hs h)) R (fun a => data.units t u' a.val))
      (virtualRel (closedA data t hs) R (data.units t u')) where
  app K := tensorCycle _
      (vectorMinus R (closedA data t hs).lab
        (Finset.univ \ GA.upSet (Set.range (restrIdx A.index h)) Finset.univ))
      (data.restrCycle t u' u h).val (data.restrCycle t u' u h).closed ≫
    extendVirtualRel (closedA data t hs) R (data.units t u') (Set.range (restrIdx A.index h))
      (data.restrValid t s u u' hs h) (fun a => data.units t u' a.val) K
  naturality K L hKL := by
    refine (Category.assoc _ _ _).symm.trans ?_
    refine (congrArg (· ≫ extendVirtualRel (closedA data t hs) R (data.units t u')
      (Set.range (restrIdx A.index h)) (data.restrValid t s u u' hs h)
      (fun a => data.units t u' a.val) L)
      (tensorCycle_natural' _ (data.restrCycle t u' u h).val
        (data.restrCycle t u' u h).closed)).trans ?_
    refine (Category.assoc _ _ _).trans ?_
    refine (congrArg (tensorCycle _ _ (data.restrCycle t u' u h).val
      (data.restrCycle t u' u h).closed ≫ ·)
      (extendVirtualRel_res (closedA data t hs) R (data.units t u')
        (Set.range (restrIdx A.index h)) (data.restrValid t s u u' hs h)
        (fun a => data.units t u' a.val) K L hKL)).trans ?_
    exact (Category.assoc _ _ _).symm

private theorem enlU_point (x : ↥(VA.closedStratum (A.atlas t u').baseStrata ⟨s, hs⟩)) :
    HA.isQuasiIso ((enlU data t hs h).app (pointK x)) := by
  have hGood := @good_vertex_bundle
  obtain ⟨-, hMax, hSub, hRes⟩ := hGood
  let Q := closedA data t hs
  let S := Set.range (restrIdx A.index h)
  let g := data.restrValid t s u u' hs h
  let B := Q.restrict S g
  let uB : GA.UnitsAt B.lab R := fun a => data.units t u' a.val
  let z := data.restrCycle t u' u h
  obtain ⟨N, hN, -, hNq⟩ := hMax B uB x
  obtain ⟨M, hM, hMmax, hMq⟩ := hMax Q (data.units t u') x
  have hNreg : x ∈ B.regularImage N :=
    (ImplicitAtlas.Impl.Full.XP.TerminalAtlas.BoundaryOrientation.mem_regularImage_iff_good
      B N x).mpr hN
  have hUp : x ∈ Q.regularImage (GA.upSet S N) := (hRes Q S g x N).mp hNreg
  have hUpGood : ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence.Good Q x (GA.upSet S N) :=
    (ImplicitAtlas.Impl.Full.XP.TerminalAtlas.BoundaryOrientation.mem_regularImage_iff_good
      Q _ x).mp hUp
  have hUq := hSub Q (data.units t u') x (hMmax _ hUpGood) hUpGood hM hMq
  have hAd := adjoin_quasiIso Q R (data.units t u') S g N x hNreg z
  have key : HA.vertexIncl (relDiagram B R uB (pointK x)) N ≫ (enlU data t hs h).app (pointK x) =
      (tensorCycle _ _ z.val z.closed ≫
          adjoinRel Q R S g N N (Finset.Subset.refl N) (pointK x)) ≫
        HA.vertexIncl (relDiagram Q R (data.units t u') (pointK x)) (GA.upSet S N) := by
    refine (Category.assoc _ _ _).symm.trans ?_
    refine (congrArg (· ≫ extendVirtualRel Q R (data.units t u') S g uB (pointK x))
      (tensorCycle_natural' (HA.vertexIncl (relDiagram B R uB (pointK x)) N)
        z.val z.closed)).trans ?_
    refine (Category.assoc _ _ _).trans ?_
    refine (congrArg (tensorCycle _ _ z.val z.closed ≫ ·)
      (extendVirtualRel_vertex Q R (data.units t u') S g uB (pointK x) N)).trans ?_
    exact (Category.assoc _ _ _).symm
  refine isQuasiIso_of_comp_left' hNq ?_
  rw [key]
  exact isQuasiIso_comp' hAd hUq

end Enlarge

/-! ### The base points of `restrMap` -/

private theorem spaceCast_heq' {ι : Type} {L : GA.Labels.{0, 0} ι}
    (C : GA.Charts.{0, 0, 0} L) {I J : Finset ι} (e : I = J) (x : C.space I) :
    HEq (spaceCast C e x) x := by
  subst e
  rfl

section Base

variable {Z : SemiBase.{0}} {P : Generators.{0, 0} Z} {D : FlowCategoryDiagram Z P}
  {A : CornerAtlas D} [∀ t, Finite (A.index t)] {R : Type} [CommRing R]
  (data : AugmentationData A R) (t : FlowTriple P) {s u : D.X.Strata t} (h : s ≤ u)
  (x : ↥(VA.closedStratum (A.atlas t u).baseStrata ⟨s, h⟩))
  (x' : ↥(VA.closedStratum (A.atlas t s).baseStrata ⟨s, le_refl s⟩))
  (hxx : x'.val.val = x.val.val)

include hxx in
private theorem restrMap_base
    (hE : ∀ a, a ∈ (∅ : Finset (cornerIndex D A.index t u)) ↔
      (restrMap data t (le_refl s) h).idx a ∈
        (∅ : Finset ↥(Set.range (restrIdx A.index h)))) :
    (restrMap data t (le_refl s) h).chart ∅ ∅ hE ((closedA data t h).base x) =
      ((closedA data t (le_refl s)).restrict (Set.range (restrIdx A.index h))
        (data.restrValid t s u s (le_refl s) h)).base x' := by
  apply Subtype.ext
  have hb := (data.ident.restr_isRestriction t s u h).2.2.2.2.2.2.2.2.2.2 x x'.val hxx
  dsimp only [restrMap, restrictAtlasMap, restrictChart, ContinuousMap.coe_mk]
  exact eq_of_heq ((spaceCast_heq' _ _ _).trans hb)

include hxx in
private theorem restrMap_suppMatch :
    SuppMatch (restrMap data t (le_refl s) h) (pointK x) (pointK x') := by
  intro I J K L hI hJ p
  have hE : ∀ a, a ∈ (∅ : Finset (cornerIndex D A.index t u)) ↔
      (restrMap data t (le_refl s) h).idx a ∈
        (∅ : Finset ↥(Set.range (restrIdx A.index h))) := fun a => by simp
  have hKI : ∀ b, b ∈ (∅ : Finset ↥(Set.range (restrIdx A.index h))) ↔
      (restrMap data t (le_refl s) h).idx.symm b ∈
        (∅ : Finset (cornerIndex D A.index t u)) := fun b => by simp
  have hbase := restrMap_base data t h x x' hxx hE
  have hinj : Function.Injective
      ((restrMap data t (le_refl s) h).chart ∅ ∅ hE) :=
    Function.LeftInverse.injective (restrChartInv_lr data t (le_refl s) h ∅ ∅ hE hKI)
  set φ := restrMap data t (le_refl s) h with hφ
  rw [mem_supp, mem_supp, deformTo_vec, deformTo_foot]
  constructor
  · rintro ⟨h0, x0, hx0, hf⟩
    have h0' : p.val.1 = 0 := (obsEq (φ.fin _ _ φ.mem_univ)).map_eq_zero_iff.mp h0
    have hz : p.val.2.2 ∈ GA.extraZero (closedA data t h).charts ∅ J := by
      intro a _
      have hc := GA.Foot.mem_extraZero
        ((closedA data t (le_refl s)).restrict (Set.range (restrIdx A.index h))
          (data.restrValid t s u s (le_refl s) h)).transitions hf
        (memEquiv φ.idx J L hJ a) (by simp)
      rw [φ.chart_coord] at hc
      exact (φ.obs a.val).map_eq_zero_iff.mp hc
    refine ⟨h0', x, Set.mem_singleton _, ?_⟩
    have hf1 : GA.Foot (closedA data t h).transitions ∅ J p.val.2.2
        ((closedA data t h).base ((closedA data t h).base.symm
          ((closedA data t h).transitions.psi ∅ J (Finset.empty_subset _)
            ⟨p.val.2.2, hz⟩).val)) := by
      refine ⟨Finset.empty_subset _, hz, ?_⟩
      rw [Homeomorph.apply_symm_apply]
    have hf2 := φ.chart_foot ∅ ∅ hE J L hJ _ _ hf1
    rw [Set.mem_singleton_iff.1 hx0] at hf
    have e := ImplicitAtlas.Full.VA.foot_unique _ hf2 hf
    have e' := hinj (e.trans hbase.symm)
    exact e' ▸ hf1
  · rintro ⟨h0, x0, hx0, hf⟩
    refine ⟨by rw [h0, map_zero], x', Set.mem_singleton _, ?_⟩
    rw [Set.mem_singleton_iff.1 hx0] at hf
    rw [← hbase]
    exact φ.chart_foot ∅ ∅ hE J L hJ _ _ hf

end Base

/-! ### The statement -/

theorem extendMapPointInjective : ExtendMapPointInjectiveStatement := by
  intro c t s u h x x' hxx _ y hy hb
  obtain ⟨b', hb'⟩ := hb
  set φ := restrMap c.data t (le_refl s) h with hφ
  have hfull : SuppMatch φ (fullSupport _) (fullSupport _) :=
    fun I J K L hI hJ p => deformTo_mem_supp_iff φ I J K L hI hJ p
  have hpt : SuppMatch φ (pointK x) (pointK x') :=
    restrMap_suppMatch c.data t h x x' hxx
  have hP := c.data.units t u
  have hQ : GA.UnitsAt ((closedA c.data t (le_refl s)).restrict
      (Set.range (restrIdx c.subB.index h))
      (c.data.restrValid t s u s (le_refl s) h)).lab c.R := fun a => c.data.units t s a.val
  have hres := vtK_res φ (fullSupport _) (fullSupport _) hfull c.R (pointK x) (pointK x') hpt
    (Set.subset_univ _) (Set.subset_univ _) (c.data.units t u)
    (fun a => c.data.units t s a.val)
  have hq := vtK_quasiIso (restrMap_inv c.data t (le_refl s) h) (pointK x) (pointK x') hpt c.R
    (c.data.units t u) (fun a => c.data.units t s a.val)
  have hu := enlU_point c.data t (le_refl s) h x'
  have hvt : vtK φ (fullSupport _) (fullSupport _) hfull c.R (c.data.units t u)
      (fun a => c.data.units t s a.val) =
      virtualTransport φ c.R (c.data.units t u) (fun a => c.data.units t s a.val) := rfl
  have key : extendMap c.data t (le_refl s) h ≫
        (virtualRel (closedA c.data t (le_refl s)) c.R (c.data.units t s)).res
          (fullSupport _) (pointK x') (Set.subset_univ _) =
      (virtualRel (closedA c.data t h) c.R (c.data.units t u)).res
          (fullSupport _) (pointK x) (Set.subset_univ _) ≫
        (vtK φ (pointK x) (pointK x') hpt c.R (c.data.units t u)
            (fun a => c.data.units t s a.val) ≫
          (enlU c.data t (le_refl s) h).app (pointK x')) := by
    have e1 : extendMap c.data t (le_refl s) h =
        virtualTransport φ c.R (c.data.units t u) (fun a => c.data.units t s a.val) ≫
          (enlU c.data t (le_refl s) h).app (fullSupport _) := rfl
    rw [e1, Category.assoc,
      ← (enlU c.data t (le_refl s) h).naturality (fullSupport _) (pointK x') (Set.subset_univ _),
      ← Category.assoc, ← hvt, ← hres, Category.assoc]
  have hkey := congrArg (fun m => (m.f 0).hom y) key
  exact preimage_of_quasiIso _ (isQuasiIso_comp' hq hu) _ hy b' (hb'.trans hkey)

end ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.Point

end

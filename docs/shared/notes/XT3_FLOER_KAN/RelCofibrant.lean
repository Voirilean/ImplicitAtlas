import ImplicitAtlas.Impl.Full.FA.CofibrantExists.Solve.Main
import ImplicitAtlas.Impl.Full.FA.CofibrantExists.Props.Main
import ImplicitAtlas.Impl.Full.FA.FundamentalToOneRegression.Main

/-!
# Relative equivariant cofibrant replacement (Pardon, Def. 7.4.5 & Prop. 7.5.5)

Given an `H`-equivariant F-module `W`, a downward-closed `H`-invariant predicate
`S : FlowTriple P → Prop`, and an initial `H`-equivariant F-module `A₀` over `W` which
already satisfies the cofibrant-replacement properties on `S` and equals `W` outside `S`,
this module constructs an `H`-equivariant cofibrant replacement `(r, act')` of `W` that
agrees literally with `(A₀, π₀, act₀)` on `S`.
-/

noncomputable section
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 1000000

namespace ImplicitAtlas.Full.FA.ResolutionKan.RelCofibrant

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory Opposite
open scoped ZeroObject Classical
open ImplicitAtlas.Full.FA ImplicitAtlas.Full.FA.FModule ImplicitAtlas.Full.FA.FlowFactors
open ImplicitAtlas.Full.FA.CofibrantExists ImplicitAtlas.Full.FA.CofibrantExists.Solve

variable {Z : SemiBase.{0}} {P : Generators.{0, 0} Z}
variable {R : Type} [CommRing R]

/-! ## Lifting property of a flow cofibration -/

theorem flowCofibration_lifting {K L M N : ModuleCat.{0} R}
    (f : K ⟶ L) (hf : flowCofibration (lmap f))
    (p : M ⟶ N) (hp : Function.Surjective p.hom)
    (g : K ⟶ M) (h : L ⟶ N) (hcomm : g ≫ p = f ≫ h) :
    ∃ k : L ⟶ M, f ≫ k = g ∧ k ≫ p = h := by
  haveI : Module.Projective R (↥L ⧸ LinearMap.range f.hom) := hf.2
  let q := Submodule.mkQ (LinearMap.range f.hom)
  obtain ⟨s, hs⟩ := Module.projective_lifting_property q LinearMap.id
    (Submodule.mkQ_surjective _)
  -- Lift `h ∘ s` along `p` using projectivity of `L ⧸ range f`
  obtain ⟨ℓ, hℓ⟩ := Module.projective_lifting_property p.hom (h.hom.comp s) hp
  -- For every `x : L`, `x - s (q x) ∈ range f`
  have hmem : ∀ x : ↥L, x - s (q x) ∈ LinearMap.range f.hom := by
    intro x
    have hker : x - s (q x) ∈ LinearMap.ker q := by
      rw [LinearMap.mem_ker, map_sub]
      have hqs : q (s (q x)) = q x := LinearMap.congr_fun hs (q x)
      rw [hqs, sub_self]
    rwa [Submodule.ker_mkQ] at hker
  let e : ↥K ≃ₗ[R] LinearMap.range f.hom := LinearEquiv.ofInjective f.hom hf.1
  let r : ↥L →ₗ[R] ↥K :=
    { toFun := fun x => e.symm ⟨x - s (q x), hmem x⟩
      map_add' := fun x y => by
        apply e.injective
        apply Subtype.ext
        simp only [map_add, LinearEquiv.apply_symm_apply, Submodule.coe_add]
        abel
      map_smul' := fun c x => by
        apply e.injective
        apply Subtype.ext
        simp only [map_smul, LinearEquiv.apply_symm_apply, SetLike.val_smul, RingHom.id_apply]
        rw [smul_sub] }
  have hr_f : ∀ a : ↥K, r (f.hom a) = a := by
    intro a
    apply e.injective
    apply Subtype.ext
    simp only [r, LinearMap.coe_mk, AddHom.coe_mk, LinearEquiv.apply_symm_apply]
    have hq0 : q (f.hom a) = 0 := (Submodule.mkQ_apply _ _).trans
      ((Submodule.Quotient.mk_eq_zero _).mpr ⟨a, rfl⟩)
    rw [hq0, map_zero, sub_zero]
    rfl
  have hf_r : ∀ x : ↥L, f.hom (r x) = x - s (q x) := fun x =>
    congrArg Subtype.val (e.apply_symm_apply ⟨x - s (q x), hmem x⟩)
  let k : L ⟶ M := ModuleCat.ofHom (g.hom.comp r + ℓ.comp q)
  refine ⟨k, ?_, ?_⟩
  · refine ModuleCat.hom_ext (LinearMap.ext fun a => ?_)
    have hq0 : q (f.hom a) = 0 := (Submodule.mkQ_apply _ _).trans
      ((Submodule.Quotient.mk_eq_zero _).mpr ⟨a, rfl⟩)
    show g.hom (r (f.hom a)) + ℓ (q (f.hom a)) = g.hom a
    rw [hr_f a, hq0, map_zero, add_zero]
  · refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
    show p.hom (g.hom (r x) + ℓ (q x)) = h.hom x
    rw [map_add]
    have h1 : p.hom (g.hom (r x)) = h.hom (f.hom (r x)) :=
      congrArg (fun φ : K ⟶ N => φ.hom (r x)) hcomm
    have h2 : p.hom (ℓ (q x)) = h.hom (s (q x)) := LinearMap.congr_fun hℓ (q x)
    rw [h1, h2, hf_r x, map_sub, sub_add_cancel]

/-! ## Relative cylinder step `PhiRel` -/

section RelTower

variable (S : FlowTriple P → Prop) (W : FModule (SuperComplex R) P)

/-- Next-stage object: frozen to `A.obj t` on `S`, mapping cylinder `Phi W π t` outside `S`. -/
def PhiRel {A : FModule (SuperComplex R) P} (π : TMor (Reindex.idR P) A W) (t : FlowTriple P) :
    SuperComplex R :=
  if S t then A.obj t else Phi W π t

def phiRelPos {A : FModule (SuperComplex R) P} (π : TMor (Reindex.idR P) A W)
    {t : FlowTriple P} (ht : S t) : PhiRel S W π t ≅ A.obj t :=
  eqToIso (if_pos ht)

def phiRelNeg {A : FModule (SuperComplex R) P} (π : TMor (Reindex.idR P) A W)
    {t : FlowTriple P} (ht : ¬S t) : PhiRel S W π t ≅ Phi W π t :=
  eqToIso (if_neg ht)

theorem isZero_PhiRel {A : FModule (SuperComplex R) P} (π : TMor (Reindex.idR P) A W)
    (hA0 : ∀ t, ¬W.Supp t → IsZero (A.obj t)) (t : FlowTriple P) (h : ¬W.Supp t) :
    IsZero (PhiRel S W π t) := by
  by_cases ht : S t
  · exact (hA0 t h).of_iso (phiRelPos S W π ht)
  · exact (isZero_Phi W π t h).of_iso (phiRelNeg S W π ht)

/-- Projection `PhiRel S W π t ⟶ W.obj t`. -/
def phiProjRel {A : FModule (SuperComplex R) P} (π : TMor (Reindex.idR P) A W)
    (t : FlowTriple P) : PhiRel S W π t ⟶ W.obj t :=
  if ht : S t then (phiRelPos S W π ht).hom ≫ π.app t
  else (phiRelNeg S W π ht).hom ≫ phiProj W π t

theorem phiProjRel_pos {A : FModule (SuperComplex R) P} (π : TMor (Reindex.idR P) A W)
    {t : FlowTriple P} (ht : S t) :
    phiProjRel S W π t = (phiRelPos S W π ht).hom ≫ π.app t :=
  dif_pos ht

theorem phiProjRel_neg {A : FModule (SuperComplex R) P} (π : TMor (Reindex.idR P) A W)
    {t : FlowTriple P} (ht : ¬S t) :
    phiProjRel S W π t = (phiRelNeg S W π ht).hom ≫ phiProj W π t :=
  dif_neg ht

/-- Attaching map `A.tensorFactors u ⟶ PhiRel S W π t`. -/
def phiJRel {A : FModule (SuperComplex R) P} (π : TMor (Reindex.idR P) A W)
    {t : FlowTriple P} (u : FlowFactors t) (hu : ∀ i, W.Supp (u.factor i)) (h0 : u.codim ≠ 0) :
    A.tensorFactors u ⟶ PhiRel S W π t :=
  if ht : S t then A.compose u ≫ (phiRelPos S W π ht).inv
  else phiJ W π u hu h0 ≫ (phiRelNeg S W π ht).inv

theorem phiJRel_pos {A : FModule (SuperComplex R) P} (π : TMor (Reindex.idR P) A W)
    {t : FlowTriple P} (ht : S t) (u : FlowFactors t) (hu : ∀ i, W.Supp (u.factor i))
    (h0 : u.codim ≠ 0) :
    phiJRel S W π u hu h0 = A.compose u ≫ (phiRelPos S W π ht).inv :=
  dif_pos ht

theorem phiJRel_neg {A : FModule (SuperComplex R) P} (π : TMor (Reindex.idR P) A W)
    {t : FlowTriple P} (ht : ¬S t) (u : FlowFactors t) (hu : ∀ i, W.Supp (u.factor i))
    (h0 : u.codim ≠ 0) :
    phiJRel S W π u hu h0 = phiJ W π u hu h0 ≫ (phiRelNeg S W π ht).inv :=
  dif_neg ht

theorem phiJRel_proj {A : FModule (SuperComplex R) P} (π : TMor (Reindex.idR P) A W)
    {t : FlowTriple P} (u : FlowFactors t) (hu : ∀ i, W.Supp (u.factor i)) (h0 : u.codim ≠ 0) :
    phiJRel S W π u hu h0 ≫ phiProjRel S W π t =
      (word π u : A.tensorFactors u ⟶ W.tensorFactors u) ≫ W.compose u := by
  by_cases ht : S t
  · rw [phiJRel_pos S W π ht, phiProjRel_pos S W π ht, Category.assoc,
      Iso.inv_hom_id_assoc]
    exact (word_compose π u).symm
  · rw [phiJRel_neg S W π ht, phiProjRel_neg S W π ht, Category.assoc,
      Iso.inv_hom_id_assoc]
    exact phiJ_proj W π u hu h0

theorem phiJRel_block {A : FModule (SuperComplex R) P} (π : TMor (Reindex.idR P) A W)
    {t : FlowTriple P} {u v : FlowFactors t} (c : Coarsens u v)
    (hu : ∀ i, W.Supp (u.factor i)) (hv : ∀ i, W.Supp (v.factor i))
    (hu0 : u.codim ≠ 0) (hv0 : v.codim ≠ 0) :
    A.blockArrow c ≫ phiJRel S W π v hv hv0 = phiJRel S W π u hu hu0 := by
  by_cases ht : S t
  · rw [phiJRel_pos S W π ht, phiJRel_pos S W π ht, ← Category.assoc,
      (A.blockArrow_laws c).1]
  · rw [phiJRel_neg S W π ht, phiJRel_neg S W π ht, ← Category.assoc,
      phiJ_block W π c hu hv hu0 hv0]

/-- Functoriality of `PhiRel` along a reindexing preserving `S` and `W.Supp`. -/
def phiMapRel {τ : Reindex P} (hS_inv : ∀ t, S (τ.tri t) ↔ S t)
    (hW : ∀ t, W.Supp t → W.Supp (τ.tri t))
    {A B : FModule (SuperComplex R) P} (φ : TMor τ A B)
    (πA : TMor (Reindex.idR P) A W) (πB : TMor (Reindex.idR P) B W) (ψ : TMor τ W W)
    (hφ : ∀ t, φ.app t ≫ πB.app (τ.tri t) = πA.app t ≫ ψ.app t) (t : FlowTriple P) :
    PhiRel S W πA t ⟶ PhiRel S W πB (τ.tri t) :=
  if ht : S t then
    (phiRelPos S W πA ht).hom ≫ φ.app t ≫ (phiRelPos S W πB ((hS_inv t).mpr ht)).inv
  else
    (phiRelNeg S W πA ht).hom ≫ phiMap W hW φ πA πB ψ hφ t ≫
      (phiRelNeg S W πB (fun h => ht ((hS_inv t).mp h))).inv

theorem phiMapRel_pos {τ : Reindex P} (hS_inv : ∀ t, S (τ.tri t) ↔ S t)
    (hW : ∀ t, W.Supp t → W.Supp (τ.tri t))
    {A B : FModule (SuperComplex R) P} (φ : TMor τ A B)
    (πA : TMor (Reindex.idR P) A W) (πB : TMor (Reindex.idR P) B W) (ψ : TMor τ W W)
    (hφ : ∀ t, φ.app t ≫ πB.app (τ.tri t) = πA.app t ≫ ψ.app t) {t : FlowTriple P} (ht : S t) :
    phiMapRel S W hS_inv hW φ πA πB ψ hφ t =
      (phiRelPos S W πA ht).hom ≫ φ.app t ≫ (phiRelPos S W πB ((hS_inv t).mpr ht)).inv :=
  dif_pos ht

theorem phiMapRel_neg {τ : Reindex P} (hS_inv : ∀ t, S (τ.tri t) ↔ S t)
    (hW : ∀ t, W.Supp t → W.Supp (τ.tri t))
    {A B : FModule (SuperComplex R) P} (φ : TMor τ A B)
    (πA : TMor (Reindex.idR P) A W) (πB : TMor (Reindex.idR P) B W) (ψ : TMor τ W W)
    (hφ : ∀ t, φ.app t ≫ πB.app (τ.tri t) = πA.app t ≫ ψ.app t) {t : FlowTriple P} (ht : ¬S t) :
    phiMapRel S W hS_inv hW φ πA πB ψ hφ t =
      (phiRelNeg S W πA ht).hom ≫ phiMap W hW φ πA πB ψ hφ t ≫
        (phiRelNeg S W πB (fun h => ht ((hS_inv t).mp h))).inv :=
  dif_neg ht

theorem phiJRel_phiMapRel {τ : Reindex P} (hS_inv : ∀ t, S (τ.tri t) ↔ S t)
    (hW : ∀ t, W.Supp t → W.Supp (τ.tri t))
    {A B : FModule (SuperComplex R) P} (φ : TMor τ A B)
    (πA : TMor (Reindex.idR P) A W) (πB : TMor (Reindex.idR P) B W) (ψ : TMor τ W W)
    (hφ : ∀ t, φ.app t ≫ πB.app (τ.tri t) = πA.app t ≫ ψ.app t)
    {t : FlowTriple P} (u : FlowFactors t) (hu : ∀ i, W.Supp (u.factor i)) (h0 : u.codim ≠ 0)
    (hu' : ∀ i, W.Supp ((τ.fac u).factor i)) (h0' : (τ.fac u).codim ≠ 0) :
    phiJRel S W πA u hu h0 ≫ phiMapRel S W hS_inv hW φ πA πB ψ hφ t =
      (word φ u : A.tensorFactors u ⟶ B.tensorFactors (τ.fac u)) ≫
        phiJRel S W πB (τ.fac u) hu' h0' := by
  by_cases ht : S t
  · rw [phiJRel_pos S W πA ht, phiMapRel_pos S W hS_inv hW φ πA πB ψ hφ ht,
      phiJRel_pos S W πB ((hS_inv t).mpr ht), Category.assoc, Iso.inv_hom_id_assoc,
      ← Category.assoc, ← word_compose φ u, Category.assoc]
  · rw [phiJRel_neg S W πA ht, phiMapRel_neg S W hS_inv hW φ πA πB ψ hφ ht,
      phiJRel_neg S W πB (fun h => ht ((hS_inv t).mp h)), Category.assoc, Iso.inv_hom_id_assoc,
      ← Category.assoc, phiJ_phiMap W hW φ πA πB ψ hφ u hu h0 hu' h0', Category.assoc]

theorem phiMapRel_proj {τ : Reindex P} (hS_inv : ∀ t, S (τ.tri t) ↔ S t)
    (hW : ∀ t, W.Supp t → W.Supp (τ.tri t))
    {A B : FModule (SuperComplex R) P} (φ : TMor τ A B)
    (πA : TMor (Reindex.idR P) A W) (πB : TMor (Reindex.idR P) B W) (ψ : TMor τ W W)
    (hφ : ∀ t, φ.app t ≫ πB.app (τ.tri t) = πA.app t ≫ ψ.app t) (t : FlowTriple P) :
    phiMapRel S W hS_inv hW φ πA πB ψ hφ t ≫ phiProjRel S W πB (τ.tri t) =
      phiProjRel S W πA t ≫ ψ.app t := by
  by_cases ht : S t
  · rw [phiMapRel_pos S W hS_inv hW φ πA πB ψ hφ ht,
      phiProjRel_pos S W πB ((hS_inv t).mpr ht), phiProjRel_pos S W πA ht,
      Category.assoc, Category.assoc, Iso.inv_hom_id_assoc, hφ t, Category.assoc]
  · rw [phiMapRel_neg S W hS_inv hW φ πA πB ψ hφ ht,
      phiProjRel_neg S W πB (fun h => ht ((hS_inv t).mp h)), phiProjRel_neg S W πA ht,
      Category.assoc, Category.assoc, Iso.inv_hom_id_assoc,
      phiMap_proj W hW φ πA πB ψ hφ t, Category.assoc]

/-! ## Relative stages -/

structure RelStage where
  A : FModule (SuperComplex R) P
  π : TMor (Reindex.idR P) A W
  hA0 : ∀ t, ¬W.Supp t → IsZero (A.obj t)
  ρ : ∀ t, PhiRel S W π t ⟶ A.obj t
  hρ_pos : ∀ t (ht : S t), ρ t = (phiRelPos S W π ht).hom
  J_ρ : ∀ {t : FlowTriple P} (u : FlowFactors t) (hu : ∀ i, W.Supp (u.factor i))
    (h0 : u.codim ≠ 0), phiJRel S W π u hu h0 ≫ ρ t = A.compose u
  ρ_π : ∀ t, ρ t ≫ π.app t = phiProjRel S W π t

def relStage0 (A₀ : FModule (SuperComplex R) P) (π₀ : TMor (Reindex.idR P) A₀ W)
    (hA₀0 : ∀ t, ¬W.Supp t → IsZero (A₀.obj t))
    (hA₀_out : ∀ t, ¬S t → A₀.obj t = W.obj t)
    (hπ₀_out : ∀ t (ht : ¬S t), π₀.app t = eqToHom (hA₀_out t ht)) : RelStage S W where
  A := A₀
  π := π₀
  hA0 := hA₀0
  ρ t := if ht : S t then (phiRelPos S W π₀ ht).hom
         else (phiRelNeg S W π₀ ht).hom ≫ phiProj W π₀ t ≫ eqToHom (hA₀_out t ht).symm
  hρ_pos t ht := dif_pos ht
  J_ρ {t} u hu h0 := by
    dsimp only
    by_cases ht : S t
    · rw [phiJRel_pos S W π₀ ht, dif_pos ht, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    · rw [phiJRel_neg S W π₀ ht, dif_neg ht, Category.assoc, Iso.inv_hom_id_assoc,
        ← Category.assoc, phiJ_proj W π₀ u hu h0]
      have hw := word_compose π₀ u
      have hcomp := congrArg (fun f => f ≫ eqToHom (hA₀_out t ht).symm) hw
      dsimp only at hcomp
      rw [hπ₀_out t ht, Category.assoc (A₀.compose u), eqToHom_trans, eqToHom_refl,
        Category.comp_id] at hcomp
      exact hcomp
  ρ_π t := by
    dsimp only
    by_cases ht : S t
    · rw [dif_pos ht, phiProjRel_pos S W π₀ ht]
    · rw [dif_neg ht, phiProjRel_neg S W π₀ ht, Category.assoc, Category.assoc,
        hπ₀_out t ht, eqToHom_trans, eqToHom_refl, Category.comp_id]

namespace RelStage

variable {S W} (st : RelStage S W)

def liftData : LiftData st.A where
  S := W.Supp
  Sprod d hX hY := FModule.Supp.of_prodDatum W d hX hY
  Sface d hX := FModule.Supp.of_faceDatum W d hX
  X t := PhiRel S W st.π t
  hzero M N h := h.elim (fun h => SuperComplex.isZero_tensor_left R h N)
    (fun h => SuperComplex.isZero_tensor_right R M h)
  hA0 := st.hA0
  ρ := st.ρ
  J u hu h0 := phiJRel S W st.π u hu h0
  J_block c hu hv hu0 hv0 := phiJRel_block S W st.π c hu hv hu0 hv0
  J_ρ u hu h0 := st.J_ρ u hu h0

theorem piM_proj {T X Y : FlowTriple P} (d : ProdDatum T X Y) :
    (st.liftData.piM d : st.A.obj X ⊗ st.A.obj Y ⟶ PhiRel S W st.π T) ≫
        phiProjRel S W st.π T =
      (st.π.app X ⊗ st.π.app Y) ≫ W.toFModuleData.prodMap d := by
  by_cases h : W.Supp X ∧ W.Supp Y
  swap
  · exact (st.liftData.hzero _ _ ((not_and_or.mp h).imp (st.hA0 X) (st.hA0 Y))).eq_of_src _ _
  have e : st.liftData.piM d =
      (kap2 st.A (LiftData.Pc d) (LiftData.Pm d) (LiftData.Pf0 d) (LiftData.Pf1 d)).inv ≫
        phiJRel S W st.π (LiftData.Pc d) (st.liftData.Psupp d h.1 h.2) (LiftData.Pcodim d) :=
    dif_pos h
  have nat : (word st.π (LiftData.Pc d) :
        st.A.tensorFactors (LiftData.Pc d) ⟶ W.tensorFactors (LiftData.Pc d)) ≫
      (kap2 W (LiftData.Pc d) (LiftData.Pm d) (LiftData.Pf0 d) (LiftData.Pf1 d)).hom =
      (kap2 st.A (LiftData.Pc d) (LiftData.Pm d) (LiftData.Pf0 d) (LiftData.Pf1 d)).hom ≫
        (st.π.app X ⊗ st.π.app Y) :=
    kap2_natural st.π (LiftData.Pc d) (LiftData.Pm d) (L := X) (R := Y) (LiftData.Pf0 d)
      (LiftData.Pf1 d) (LiftData.Pf0 d) (LiftData.Pf1 d)
  rw [e, Category.assoc, phiJRel_proj, compose_Pc W d, ← Category.assoc (word _ _), nat,
    Category.assoc, Iso.inv_hom_id_assoc]

theorem sg_proj {T X : FlowTriple P} (d : FaceDatum T X) :
    (st.liftData.sg d : st.A.obj X ⟶ PhiRel S W st.π T) ≫ phiProjRel S W st.π T =
      st.π.app X ≫ W.toFModuleData.faceMap d := by
  by_cases h : W.Supp X
  swap
  · exact (st.hA0 X h).eq_of_src _ _
  have e : st.liftData.sg d =
      (kap1 st.A (LiftData.Fc d) (LiftData.Fm d) (LiftData.Ff d)).inv ≫
        phiJRel S W st.π (LiftData.Fc d) (st.liftData.Fsupp d h) (LiftData.Fcodim d) :=
    dif_pos h
  have nat : (word st.π (LiftData.Fc d) :
        st.A.tensorFactors (LiftData.Fc d) ⟶ W.tensorFactors (LiftData.Fc d)) ≫
      (kap1 W (LiftData.Fc d) (LiftData.Fm d) (LiftData.Ff d)).hom =
      (kap1 st.A (LiftData.Fc d) (LiftData.Fm d) (LiftData.Ff d)).hom ≫ st.π.app X :=
    kap1_natural st.π (LiftData.Fc d) (LiftData.Fm d) (T := X) (LiftData.Ff d) (LiftData.Ff d)
  rw [e, Category.assoc, phiJRel_proj, compose_Fc W d, ← Category.assoc (word _ _), nat,
    Category.assoc, Iso.inv_hom_id_assoc]

def nextπ : TMor (Reindex.idR P) st.liftData.module W where
  app t := phiProjRel S W st.π t
  prod {T X Y} d := by
    change st.liftData.data.prodMap d ≫ phiProjRel S W st.π T =
      (phiProjRel S W st.π X ⊗ phiProjRel S W st.π Y) ≫ W.toFModuleData.prodMap d
    rw [st.liftData.data_prodMap d, Category.assoc, st.piM_proj d, ← Category.assoc]
    refine congrArg (fun z => z ≫ _) ?_
    refine (tensor_comp _ _ _ _).symm.trans ?_
    exact congrArg₂ (fun a b => MonoidalCategory.tensorHom a b) (st.ρ_π X) (st.ρ_π Y)
  face {T X} d := by
    change st.liftData.data.faceMap d ≫ phiProjRel S W st.π T =
      phiProjRel S W st.π X ≫ W.toFModuleData.faceMap d
    rw [st.liftData.data_faceMap d, Category.assoc, st.sg_proj d, ← Category.assoc]
    exact congrArg (fun z => z ≫ _) (st.ρ_π X)

theorem proj_comp_π (t : FlowTriple P) :
    st.liftData.proj.app t ≫ st.π.app t = st.nextπ.app t ≫ (idTMor W).app t :=
  (st.ρ_π t).trans (Category.comp_id _).symm

def nextρ (t : FlowTriple P) : PhiRel S W st.nextπ t ⟶ PhiRel S W st.π t :=
  if ht : S t then (phiRelPos S W st.nextπ ht).hom
  else
    (phiRelNeg S W st.nextπ ht).hom ≫
      phiMap W (τ := Reindex.idR P) (fun _ h => h) st.liftData.proj st.nextπ st.π (idTMor W)
        st.proj_comp_π t ≫ (phiRelNeg S W st.π ht).inv

def next : RelStage S W where
  A := st.liftData.module
  π := st.nextπ
  hA0 t ht := isZero_PhiRel S W st.π st.hA0 t ht
  ρ t := phiMapRel S W (τ := Reindex.idR P) (fun _ => Iff.rfl) (fun _ h => h) st.liftData.proj
    st.nextπ st.π (idTMor W) st.proj_comp_π t
  hρ_pos t ht := by
    dsimp only
    rw [phiMapRel_pos S W (τ := Reindex.idR P) (fun _ => Iff.rfl) (fun _ h => h) st.liftData.proj
      st.nextπ st.π (idTMor W) st.proj_comp_π ht]
    change (phiRelPos S W st.nextπ ht).hom ≫ st.ρ t ≫ (phiRelPos S W st.π ht).inv = _
    rw [st.hρ_pos t ht, Iso.hom_inv_id, Category.comp_id]
  J_ρ {t} u hu h0 := by
    refine (phiJRel_phiMapRel S W (τ := Reindex.idR P) (fun _ => Iff.rfl) (fun _ h => h)
      st.liftData.proj st.nextπ st.π (idTMor W) st.proj_comp_π u hu h0 hu h0).trans ?_
    exact (st.liftData.module_compose u hu h0).symm
  ρ_π t := (phiMapRel_proj S W (τ := Reindex.idR P) (fun _ => Iff.rfl) (fun _ h => h)
    st.liftData.proj st.nextπ st.π (idTMor W) st.proj_comp_π t).trans (Category.comp_id _)

end RelStage

section LimitTower

variable (A₀ : FModule (SuperComplex R) P) (π₀ : TMor (Reindex.idR P) A₀ W)
variable (hA₀0 : ∀ t, ¬W.Supp t → IsZero (A₀.obj t))
variable (hA₀_out : ∀ t, ¬S t → A₀.obj t = W.obj t)
variable (hπ₀_out : ∀ t (ht : ¬S t), π₀.app t = eqToHom (hA₀_out t ht))

def relStage : ℕ → RelStage S W
  | 0 => relStage0 S W A₀ π₀ hA₀0 hA₀_out hπ₀_out
  | n + 1 => (relStage n).next

def relBond (n : ℕ) : TMor (Reindex.idR P) (relStage S W A₀ π₀ hA₀0 hA₀_out hπ₀_out (n + 1)).A
    (relStage S W A₀ π₀ hA₀0 hA₀_out hπ₀_out n).A :=
  (relStage S W A₀ π₀ hA₀0 hA₀_out hπ₀_out n).liftData.proj

def QmRel : FModule (SuperComplex R) P :=
  limMod (fun n => (relStage S W A₀ π₀ hA₀0 hA₀_out hπ₀_out n).A)
    (relBond S W A₀ π₀ hA₀0 hA₀_out hπ₀_out)

def qProjRel (n : ℕ) : TMor (Reindex.idR P) (QmRel S W A₀ π₀ hA₀0 hA₀_out hπ₀_out)
    (relStage S W A₀ π₀ hA₀0 hA₀_out hπ₀_out n).A :=
  limProj (fun n => (relStage S W A₀ π₀ hA₀0 hA₀_out hπ₀_out n).A)
    (relBond S W A₀ π₀ hA₀0 hA₀_out hπ₀_out) n

def qπRel : TMor (Reindex.idR P) (QmRel S W A₀ π₀ hA₀0 hA₀_out hπ₀_out) W where
  app t := (qProjRel S W A₀ π₀ hA₀0 hA₀_out hπ₀_out 0).app t ≫ π₀.app t
  prod {T X Y} d := by
    have h1 : (QmRel S W A₀ π₀ hA₀0 hA₀_out hπ₀_out).toFModuleData.prodMap d ≫
          (qProjRel S W A₀ π₀ hA₀0 hA₀_out hπ₀_out 0).app T =
        ((qProjRel S W A₀ π₀ hA₀0 hA₀_out hπ₀_out 0).app X ⊗
          (qProjRel S W A₀ π₀ hA₀0 hA₀_out hπ₀_out 0).app Y) ≫ A₀.toFModuleData.prodMap d := by
      have h := (qProjRel S W A₀ π₀ hA₀0 hA₀_out hπ₀_out 0).prod d
      have hid : (Reindex.idR P).prodDatum d = d := by obtain ⟨k, q, hl, hr, rfl, rfl⟩ := d; rfl
      rw [hid] at h; exact h
    have h2 : A₀.toFModuleData.prodMap d ≫ π₀.app T = (π₀.app X ⊗ π₀.app Y) ≫ W.toFModuleData.prodMap d := by
      have h := π₀.prod d
      have hid : (Reindex.idR P).prodDatum d = d := by obtain ⟨k, q, hl, hr, rfl, rfl⟩ := d; rfl
      rw [hid] at h; exact h
    have hid : (Reindex.idR P).prodDatum d = d := by obtain ⟨k, q, hl, hr, rfl, rfl⟩ := d; rfl
    change (QmRel S W A₀ π₀ hA₀0 hA₀_out hπ₀_out).toFModuleData.prodMap d ≫
        ((qProjRel S W A₀ π₀ hA₀0 hA₀_out hπ₀_out 0).app T ≫ π₀.app T) =
      (((qProjRel S W A₀ π₀ hA₀0 hA₀_out hπ₀_out 0).app X ≫ π₀.app X) ⊗
        ((qProjRel S W A₀ π₀ hA₀0 hA₀_out hπ₀_out 0).app Y ≫ π₀.app Y)) ≫
        W.toFModuleData.prodMap ((Reindex.idR P).prodDatum d)
    rw [hid, ← Category.assoc, h1, Category.assoc, h2, ← Category.assoc, ← tensor_comp]
  face {T X} d := by
    have h1 : (QmRel S W A₀ π₀ hA₀0 hA₀_out hπ₀_out).toFModuleData.faceMap d ≫
          (qProjRel S W A₀ π₀ hA₀0 hA₀_out hπ₀_out 0).app T =
        (qProjRel S W A₀ π₀ hA₀0 hA₀_out hπ₀_out 0).app X ≫ A₀.toFModuleData.faceMap d := by
      have h := (qProjRel S W A₀ π₀ hA₀0 hA₀_out hπ₀_out 0).face d
      have hid : (Reindex.idR P).faceDatum d = d := by obtain ⟨k, h0, hn, rfl⟩ := d; rfl
      rw [hid] at h; exact h
    have h2 : A₀.toFModuleData.faceMap d ≫ π₀.app T = π₀.app X ≫ W.toFModuleData.faceMap d := by
      have h := π₀.face d
      have hid : (Reindex.idR P).faceDatum d = d := by obtain ⟨k, h0, hn, rfl⟩ := d; rfl
      rw [hid] at h; exact h
    have hid : (Reindex.idR P).faceDatum d = d := by obtain ⟨k, h0, hn, rfl⟩ := d; rfl
    change (QmRel S W A₀ π₀ hA₀0 hA₀_out hπ₀_out).toFModuleData.faceMap d ≫
        ((qProjRel S W A₀ π₀ hA₀0 hA₀_out hπ₀_out 0).app T ≫ π₀.app T) =
      ((qProjRel S W A₀ π₀ hA₀0 hA₀_out hπ₀_out 0).app X ≫ π₀.app X) ≫
        W.toFModuleData.faceMap ((Reindex.idR P).faceDatum d)
    rw [hid, ← Category.assoc, h1, Category.assoc, h2, ← Category.assoc]

theorem qProjRel_w (n : ℕ) (t : FlowTriple P) :
    (qProjRel S W A₀ π₀ hA₀0 hA₀_out hπ₀_out (n + 1)).app t ≫
      (relBond S W A₀ π₀ hA₀0 hA₀_out hπ₀_out n).app t =
      (qProjRel S W A₀ π₀ hA₀0 hA₀_out hπ₀_out n).app t :=
  tow_w (fun n => (relStage S W A₀ π₀ hA₀0 hA₀_out hπ₀_out n).A)
    (relBond S W A₀ π₀ hA₀0 hA₀_out hπ₀_out) t n

theorem qProjRel_π (n : ℕ) (t : FlowTriple P) :
    (qProjRel S W A₀ π₀ hA₀0 hA₀_out hπ₀_out n).app t ≫
      (relStage S W A₀ π₀ hA₀0 hA₀_out hπ₀_out n).π.app t =
      (qπRel S W A₀ π₀ hA₀0 hA₀_out hπ₀_out).app t := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have e : (relStage S W A₀ π₀ hA₀0 hA₀_out hπ₀_out (n + 1)).π.app t =
        (relBond S W A₀ π₀ hA₀0 hA₀_out hπ₀_out n).app t ≫
          (relStage S W A₀ π₀ hA₀0 hA₀_out hπ₀_out n).π.app t :=
      ((relStage S W A₀ π₀ hA₀0 hA₀_out hπ₀_out n).ρ_π t).symm
    rw [e, ← Category.assoc, qProjRel_w, ih]

theorem isIso_relBond_pos (t : FlowTriple P) (ht : S t) (n : ℕ) :
    IsIso ((relBond S W A₀ π₀ hA₀0 hA₀_out hπ₀_out n).app t) := by
  change IsIso ((relStage S W A₀ π₀ hA₀0 hA₀_out hπ₀_out n).ρ t)
  rw [(relStage S W A₀ π₀ hA₀0 hA₀_out hπ₀_out n).hρ_pos t ht]
  infer_instance

theorem isIso_qProjRel (t : FlowTriple P) (N : ℕ)
    (h : ∀ n, N ≤ n → IsIso ((relBond S W A₀ π₀ hA₀0 hA₀_out hπ₀_out n).app t)) :
    IsIso ((qProjRel S W A₀ π₀ hA₀0 hA₀_out hπ₀_out N).app t) := by
  refine isIso_limit_π_of_stable (towF (fun n => (relStage S W A₀ π₀ hA₀0 hA₀_out hπ₀_out n).A)
    (relBond S W A₀ π₀ hA₀0 hA₀_out hπ₀_out) t) N (fun n hn => ?_)
  rw [towF_map]
  exact h n hn

theorem isIso_qProjRel_zero_pos (t : FlowTriple P) (ht : S t) :
    IsIso ((qProjRel S W A₀ π₀ hA₀0 hA₀_out hπ₀_out 0).app t) :=
  isIso_qProjRel S W A₀ π₀ hA₀0 hA₀_out hπ₀_out t 0 (fun n _ => isIso_relBond_pos S W A₀ π₀ hA₀0 hA₀_out hπ₀_out t ht n)

theorem relStable (hw : W.ReplacementInput) (t : FlowTriple P) :
    ∃ N, ∀ n, N ≤ n → IsIso ((relBond S W A₀ π₀ hA₀0 hA₀_out hπ₀_out n).app t) := by
  obtain ⟨wf, earlier⟩ := replacementOrder W hw
  induction t using wf.induction with
  | h t ih =>
    by_cases ht : S t
    · exact ⟨0, fun n _ => isIso_relBond_pos S W A₀ π₀ hA₀0 hA₀_out hπ₀_out t ht n⟩
    by_cases h : W.Supp t
    swap
    · refine ⟨0, fun n _ => ?_⟩
      have h1 : IsZero ((relStage S W A₀ π₀ hA₀0 hA₀_out hπ₀_out (n + 1)).A.obj t) :=
        (relStage S W A₀ π₀ hA₀0 hA₀_out hπ₀_out (n + 1)).hA0 t h
      have h2 : IsZero ((relStage S W A₀ π₀ hA₀0 hA₀_out hπ₀_out n).A.obj t) :=
        (relStage S W A₀ π₀ hA₀0 hA₀_out hπ₀_out n).hA0 t h
      exact ⟨0, h1.eq_of_src _ _, h2.eq_of_src _ _⟩
    haveI := hw.2 t
    have hf : ∀ x : Σ s : Strata.Boundary W t h, Fin s.1.1.m,
        ∃ N, ∀ n, N ≤ n → IsIso ((relBond S W A₀ π₀ hA₀0 hA₀_out hπ₀_out n).app (x.1.1.1.factor x.2)) :=
      fun x => ih _ (earlier t h x.1 x.2)
    choose N hN using hf
    haveI := Fintype.ofFinite (Σ s : Strata.Boundary W t h, Fin s.1.1.m)
    refine ⟨Finset.univ.sup N + 1, fun n hn => ?_⟩
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have hm : ∀ (s : Strata.Boundary W t h) (i : Fin s.1.1.m),
        IsIso ((relBond S W A₀ π₀ hA₀0 hA₀_out hπ₀_out m).app (s.1.1.factor i)) := fun s i =>
      hN ⟨s, i⟩ m (le_trans (Finset.le_sup (Finset.mem_univ (⟨s, i⟩ :
        Σ s : Strata.Boundary W t h, Fin s.1.1.m))) (by omega))
    haveI := isIso_colimW W (relBond S W A₀ π₀ hA₀0 hA₀_out hπ₀_out m) t h hm
    have e : (relBond S W A₀ π₀ hA₀0 hA₀_out hπ₀_out (m + 1)).app t =
        (phiRelNeg S W (relStage S W A₀ π₀ hA₀0 hA₀_out hπ₀_out (m + 1)).π ht).hom ≫
          ((PhiIso W (relStage S W A₀ π₀ hA₀0 hA₀_out hπ₀_out (m + 1)).π t h).hom ≫
            cylMap (colimW W (τ := Reindex.idR P) (fun _ h => h)
              (relBond S W A₀ π₀ hA₀0 hA₀_out hπ₀_out m) t h) (𝟙 (W.obj t))
              (colimW_diag W (τ := Reindex.idR P) (fun _ h => h)
                (relBond S W A₀ π₀ hA₀0 hA₀_out hπ₀_out m)
                (relStage S W A₀ π₀ hA₀0 hA₀_out hπ₀_out (m + 1)).π
                (relStage S W A₀ π₀ hA₀0 hA₀_out hπ₀_out m).π (idTMor W)
                (relStage S W A₀ π₀ hA₀0 hA₀_out hπ₀_out m).proj_comp_π t h) ≫
            (PhiIso W (relStage S W A₀ π₀ hA₀0 hA₀_out hπ₀_out m).π t h).inv) ≫
          (phiRelNeg S W (relStage S W A₀ π₀ hA₀0 hA₀_out hπ₀_out m).π ht).inv := by
      change phiMapRel S W (τ := Reindex.idR P) (fun _ => Iff.rfl) (fun _ h => h)
        (relBond S W A₀ π₀ hA₀0 hA₀_out hπ₀_out m)
        (relStage S W A₀ π₀ hA₀0 hA₀_out hπ₀_out (m + 1)).π
        (relStage S W A₀ π₀ hA₀0 hA₀_out hπ₀_out m).π (idTMor W)
        (relStage S W A₀ π₀ hA₀0 hA₀_out hπ₀_out m).proj_comp_π t = _
      rw [phiMapRel_neg S W (τ := Reindex.idR P) (fun _ => Iff.rfl) (fun _ h => h) _ _ _ _ _ ht,
        phiMap_pos W (τ := Reindex.idR P) (fun _ h => h) _ _ _ _ _ t h]
      rfl
    rw [e]
    haveI := isIso_cylMap (colimW W (τ := Reindex.idR P) (fun _ h => h)
      (relBond S W A₀ π₀ hA₀0 hA₀_out hπ₀_out m) t h) (𝟙 (W.obj t))
      (colimW_diag W (τ := Reindex.idR P) (fun _ h => h)
        (relBond S W A₀ π₀ hA₀0 hA₀_out hπ₀_out m)
        (relStage S W A₀ π₀ hA₀0 hA₀_out hπ₀_out (m + 1)).π
        (relStage S W A₀ π₀ hA₀0 hA₀_out hπ₀_out m).π (idTMor W)
        (relStage S W A₀ π₀ hA₀0 hA₀_out hπ₀_out m).proj_comp_π t h)
    infer_instance

/-- Outside `S`, `QmRel` satisfies the replacement equations. -/
theorem relEquations (hw : W.ReplacementInput) :
    (∀ u, ¬W.Supp u → IsZero ((QmRel S W A₀ π₀ hA₀0 hA₀_out hπ₀_out).obj u)) ∧
    ∀ u (hu : W.Supp u), ¬S u →
      ∃ (_ : HasColimit (replacementBoundary W (QmRel S W A₀ π₀ hA₀0 hA₀_out hπ₀_out) u hu))
        (_ : HasColimit (W.boundaryDiagram u hu))
        (v : replacementBoundary W (QmRel S W A₀ π₀ hA₀0 hA₀_out hπ₀_out) u hu ⟶
          W.boundaryDiagram u hu),
        (∀ s : Strata.Boundary W u hu,
          v.app s = (tensorFamMap s.1.1.m fun i =>
            (qπRel S W A₀ π₀ hA₀0 hA₀_out hπ₀_out).app (s.1.1.factor i))) ∧
        ∃ e : (QmRel S W A₀ π₀ hA₀0 hA₀_out hπ₀_out).obj u ≅
            mappingCylinder (replacementDiagonal W (QmRel S W A₀ π₀ hA₀0 hA₀_out hπ₀_out) u hu v),
          e.hom ≫ cylProj _ = (qπRel S W A₀ π₀ hA₀0 hA₀_out hπ₀_out).app u ∧
          ∀ s : Strata.Boundary W u hu,
            (QmRel S W A₀ π₀ hA₀0 hA₀_out hπ₀_out).compose s.1.1 ≫ e.hom =
              colimit.ι (replacementBoundary W (QmRel S W A₀ π₀ hA₀0 hA₀_out hπ₀_out) u hu) s ≫
                cylIncl _ := by
  constructor
  · intro u hu
    obtain ⟨N, hN⟩ := relStable S W A₀ π₀ hA₀0 hA₀_out hπ₀_out hw u
    haveI := isIso_qProjRel S W A₀ π₀ hA₀0 hA₀_out hπ₀_out u N hN
    exact ((relStage S W A₀ π₀ hA₀0 hA₀_out hπ₀_out N).hA0 u hu).of_iso
      (asIso ((qProjRel S W A₀ π₀ hA₀0 hA₀_out hπ₀_out N).app u))
  · intro u hu hnu
    haveI := hw.2 u
    have hf : ∀ x : Σ s : Strata.Boundary W u hu, Fin s.1.1.m,
        ∃ N, ∀ n, N ≤ n → IsIso ((relBond S W A₀ π₀ hA₀0 hA₀_out hπ₀_out n).app (x.1.1.1.factor x.2)) :=
      fun x => relStable S W A₀ π₀ hA₀0 hA₀_out hπ₀_out hw _
    choose N hN using hf
    obtain ⟨Nt, hNt⟩ := relStable S W A₀ π₀ hA₀0 hA₀_out hπ₀_out hw u
    haveI := Fintype.ofFinite (Σ s : Strata.Boundary W u hu, Fin s.1.1.m)
    let M := max (Finset.univ.sup N) Nt
    have hMb : ∀ (s : Strata.Boundary W u hu) (i : Fin s.1.1.m),
        IsIso ((qProjRel S W A₀ π₀ hA₀0 hA₀_out hπ₀_out M).app (s.1.1.factor i)) := fun s i =>
      isIso_qProjRel S W A₀ π₀ hA₀0 hA₀_out hπ₀_out (s.1.1.factor i) M (fun n hn =>
        hN ⟨s, i⟩ n (le_trans (le_trans (Finset.le_sup (Finset.mem_univ (⟨s, i⟩ :
          Σ s : Strata.Boundary W u hu, Fin s.1.1.m))) (le_max_left _ _)) hn))
    have hMt : IsIso ((qProjRel S W A₀ π₀ hA₀0 hA₀_out hπ₀_out (M + 1)).app u) :=
      isIso_qProjRel S W A₀ π₀ hA₀0 hA₀_out hπ₀_out u (M + 1) (fun n hn =>
        hNt n (le_trans (le_trans (le_max_right (Finset.univ.sup N) Nt) (Nat.le_succ M)) hn))
    have hq : ∀ t, (qProjRel S W A₀ π₀ hA₀0 hA₀_out hπ₀_out M).app t ≫
        (relStage S W A₀ π₀ hA₀0 hA₀_out hπ₀_out M).π.app t =
        (qπRel S W A₀ π₀ hA₀0 hA₀_out hπ₀_out).app t ≫ (idTMor W).app t := fun t =>
      (qProjRel_π S W A₀ π₀ hA₀0 hA₀_out hπ₀_out M t).trans (Category.comp_id _).symm
    let f : PhiRel S W (qπRel S W A₀ π₀ hA₀0 hA₀_out hπ₀_out) u ⟶
        PhiRel S W (relStage S W A₀ π₀ hA₀0 hA₀_out hπ₀_out M).π u :=
      phiMapRel S W (τ := Reindex.idR P) (fun _ => Iff.rfl) (fun _ h => h)
        (qProjRel S W A₀ π₀ hA₀0 hA₀_out hπ₀_out M)
        (qπRel S W A₀ π₀ hA₀0 hA₀_out hπ₀_out)
        (relStage S W A₀ π₀ hA₀0 hA₀_out hπ₀_out M).π (idTMor W) hq u
    have hf_iso : IsIso f := by
      haveI := isIso_colimW W (qProjRel S W A₀ π₀ hA₀0 hA₀_out hπ₀_out M) u hu hMb
      have ef : f = (phiRelNeg S W (qπRel S W A₀ π₀ hA₀0 hA₀_out hπ₀_out) hnu).hom ≫
          ((PhiIso W (qπRel S W A₀ π₀ hA₀0 hA₀_out hπ₀_out) u hu).hom ≫
            cylMap (colimW W (τ := Reindex.idR P) (fun _ h => h)
              (qProjRel S W A₀ π₀ hA₀0 hA₀_out hπ₀_out M) u hu) (𝟙 (W.obj u))
              (colimW_diag W (τ := Reindex.idR P) (fun _ h => h)
                (qProjRel S W A₀ π₀ hA₀0 hA₀_out hπ₀_out M)
                (qπRel S W A₀ π₀ hA₀0 hA₀_out hπ₀_out)
                (relStage S W A₀ π₀ hA₀0 hA₀_out hπ₀_out M).π (idTMor W) hq u hu) ≫
            (PhiIso W (relStage S W A₀ π₀ hA₀0 hA₀_out hπ₀_out M).π u hu).inv) ≫
          (phiRelNeg S W (relStage S W A₀ π₀ hA₀0 hA₀_out hπ₀_out M).π hnu).inv := by
        show phiMapRel S W (τ := Reindex.idR P) (fun _ => Iff.rfl) (fun _ h => h) _ _ _ _ _ u = _
        rw [phiMapRel_neg S W (τ := Reindex.idR P) (fun _ => Iff.rfl) (fun _ h => h) _ _ _ _ _ hnu,
          phiMap_pos W (τ := Reindex.idR P) (fun _ h => h) _ _ _ _ _ u hu]
        rfl
      rw [ef]
      haveI := isIso_cylMap (colimW W (τ := Reindex.idR P) (fun _ h => h)
        (qProjRel S W A₀ π₀ hA₀0 hA₀_out hπ₀_out M) u hu) (𝟙 (W.obj u))
        (colimW_diag W (τ := Reindex.idR P) (fun _ h => h)
          (qProjRel S W A₀ π₀ hA₀0 hA₀_out hπ₀_out M)
          (qπRel S W A₀ π₀ hA₀0 hA₀_out hπ₀_out)
          (relStage S W A₀ π₀ hA₀0 hA₀_out hπ₀_out M).π (idTMor W) hq u hu)
      infer_instance
    haveI := hMt
    haveI := hf_iso
    let top : (QmRel S W A₀ π₀ hA₀0 hA₀_out hπ₀_out).obj u ⟶
        PhiRel S W (relStage S W A₀ π₀ hA₀0 hA₀_out hπ₀_out M).π u :=
      (qProjRel S W A₀ π₀ hA₀0 hA₀_out hπ₀_out (M + 1)).app u
    let e : (QmRel S W A₀ π₀ hA₀0 hA₀_out hπ₀_out).obj u ≅
        mappingCylinder (diag W (qπRel S W A₀ π₀ hA₀0 hA₀_out hπ₀_out) u hu) :=
      asIso top ≪≫ (asIso f).symm ≪≫
        phiRelNeg S W (qπRel S W A₀ π₀ hA₀0 hA₀_out hπ₀_out) hnu ≪≫
        PhiIso W (qπRel S W A₀ π₀ hA₀0 hA₀_out hπ₀_out) u hu
    refine ⟨inferInstance, inferInstance, vMap W (qπRel S W A₀ π₀ hA₀0 hA₀_out hπ₀_out) u hu,
      fun s => word_idR (qπRel S W A₀ π₀ hA₀0 hA₀_out hπ₀_out) s.1.1, e, ?_, ?_⟩
    · have hp1 : top ≫ phiProjRel S W (relStage S W A₀ π₀ hA₀0 hA₀_out hπ₀_out M).π u =
          (qπRel S W A₀ π₀ hA₀0 hA₀_out hπ₀_out).app u :=
        qProjRel_π S W A₀ π₀ hA₀0 hA₀_out hπ₀_out (M + 1) u
      have hp2 : f ≫ phiProjRel S W (relStage S W A₀ π₀ hA₀0 hA₀_out hπ₀_out M).π u =
          phiProjRel S W (qπRel S W A₀ π₀ hA₀0 hA₀_out hπ₀_out) u :=
        (phiMapRel_proj S W (τ := Reindex.idR P) (fun _ => Iff.rfl) (fun _ h => h)
          (qProjRel S W A₀ π₀ hA₀0 hA₀_out hπ₀_out M)
          (qπRel S W A₀ π₀ hA₀0 hA₀_out hπ₀_out)
          (relStage S W A₀ π₀ hA₀0 hA₀_out hπ₀_out M).π (idTMor W) hq u).trans (Category.comp_id _)
      have hp3 : inv f ≫ phiProjRel S W (qπRel S W A₀ π₀ hA₀0 hA₀_out hπ₀_out) u =
          phiProjRel S W (relStage S W A₀ π₀ hA₀0 hA₀_out hπ₀_out M).π u := by
        rw [IsIso.inv_comp_eq, hp2]
      change top ≫ inv f ≫ (phiRelNeg S W _ hnu).hom ≫ (PhiIso W _ u hu).hom ≫ cylProj _ = _
      have hpr : (phiRelNeg S W (qπRel S W A₀ π₀ hA₀0 hA₀_out hπ₀_out) hnu).hom ≫
          (PhiIso W (qπRel S W A₀ π₀ hA₀0 hA₀_out hπ₀_out) u hu).hom ≫
            cylProj (diag W (qπRel S W A₀ π₀ hA₀0 hA₀_out hπ₀_out) u hu) =
          phiProjRel S W (qπRel S W A₀ π₀ hA₀0 hA₀_out hπ₀_out) u := by
        rw [phiProjRel_neg S W _ hnu, phiProj_pos W _ u hu]
      rw [hpr, hp3, hp1]
    · intro s
      have h0 : s.1.1.codim ≠ 0 := fun h =>
        s.2 (Subtype.ext ((FlowFactors.codim_eq_zero_iff _).mp h))
      have c1 : (QmRel S W A₀ π₀ hA₀0 hA₀_out hπ₀_out).compose s.1.1 ≫ top =
          (word (qProjRel S W A₀ π₀ hA₀0 hA₀_out hπ₀_out M) s.1.1 :
            (QmRel S W A₀ π₀ hA₀0 hA₀_out hπ₀_out).tensorFactors s.1.1 ⟶
              (relStage S W A₀ π₀ hA₀0 hA₀_out hπ₀_out M).A.tensorFactors s.1.1) ≫
            phiJRel S W (relStage S W A₀ π₀ hA₀0 hA₀_out hπ₀_out M).π s.1.1 s.1.2 h0 := by
        have w1 : (word (qProjRel S W A₀ π₀ hA₀0 hA₀_out hπ₀_out (M + 1)) s.1.1 :
              (QmRel S W A₀ π₀ hA₀0 hA₀_out hπ₀_out).tensorFactors s.1.1 ⟶
                (relStage S W A₀ π₀ hA₀0 hA₀_out hπ₀_out (M + 1)).A.tensorFactors s.1.1) ≫
            (relStage S W A₀ π₀ hA₀0 hA₀_out hπ₀_out (M + 1)).A.compose s.1.1 =
            (QmRel S W A₀ π₀ hA₀0 hA₀_out hπ₀_out).compose s.1.1 ≫ top :=
          word_compose (qProjRel S W A₀ π₀ hA₀0 hA₀_out hπ₀_out (M + 1)) s.1.1
        have w2 : (relStage S W A₀ π₀ hA₀0 hA₀_out hπ₀_out (M + 1)).A.compose s.1.1 =
            (word (relBond S W A₀ π₀ hA₀0 hA₀_out hπ₀_out M) s.1.1 :
              (relStage S W A₀ π₀ hA₀0 hA₀_out hπ₀_out (M + 1)).A.tensorFactors s.1.1 ⟶
                (relStage S W A₀ π₀ hA₀0 hA₀_out hπ₀_out M).A.tensorFactors s.1.1) ≫
              phiJRel S W (relStage S W A₀ π₀ hA₀0 hA₀_out hπ₀_out M).π s.1.1 s.1.2 h0 :=
          (relStage S W A₀ π₀ hA₀0 hA₀_out hπ₀_out M).liftData.module_compose s.1.1 s.1.2 h0
        refine w1.symm.trans ?_
        rw [w2, ← Category.assoc]
        refine congrArg (fun z => z ≫ _) ?_
        exact word_trans (qProjRel S W A₀ π₀ hA₀0 hA₀_out hπ₀_out (M + 1))
          (relBond S W A₀ π₀ hA₀0 hA₀_out hπ₀_out M)
          (qProjRel S W A₀ π₀ hA₀0 hA₀_out hπ₀_out M)
          (qProjRel_w S W A₀ π₀ hA₀0 hA₀_out hπ₀_out M) s.1.1
      have c2 : phiJRel S W (qπRel S W A₀ π₀ hA₀0 hA₀_out hπ₀_out) s.1.1 s.1.2 h0 ≫ f =
          (word (qProjRel S W A₀ π₀ hA₀0 hA₀_out hπ₀_out M) s.1.1 :
            (QmRel S W A₀ π₀ hA₀0 hA₀_out hπ₀_out).tensorFactors s.1.1 ⟶
              (relStage S W A₀ π₀ hA₀0 hA₀_out hπ₀_out M).A.tensorFactors s.1.1) ≫
            phiJRel S W (relStage S W A₀ π₀ hA₀0 hA₀_out hπ₀_out M).π s.1.1 s.1.2 h0 :=
        phiJRel_phiMapRel S W (τ := Reindex.idR P) (fun _ => Iff.rfl) (fun _ h => h)
          (qProjRel S W A₀ π₀ hA₀0 hA₀_out hπ₀_out M)
          (qπRel S W A₀ π₀ hA₀0 hA₀_out hπ₀_out)
          (relStage S W A₀ π₀ hA₀0 hA₀_out hπ₀_out M).π (idTMor W) hq s.1.1 s.1.2 h0 s.1.2 h0
      have c3 : (QmRel S W A₀ π₀ hA₀0 hA₀_out hπ₀_out).compose s.1.1 ≫ top ≫ inv f =
          phiJRel S W (qπRel S W A₀ π₀ hA₀0 hA₀_out hπ₀_out) s.1.1 s.1.2 h0 := by
        rw [← Category.assoc, IsIso.comp_inv_eq, c1, c2]
      change (QmRel S W A₀ π₀ hA₀0 hA₀_out hπ₀_out).compose s.1.1 ≫
          (top ≫ inv f ≫ (phiRelNeg S W _ hnu).hom ≫ (PhiIso W _ u hu).hom) =
        colimit.ι (replacementBoundary W (QmRel S W A₀ π₀ hA₀0 hA₀_out hπ₀_out) u hu) s ≫
          cylIncl (diag W (qπRel S W A₀ π₀ hA₀0 hA₀_out hπ₀_out) u hu)
      have c4 : (QmRel S W A₀ π₀ hA₀0 hA₀_out hπ₀_out).compose s.1.1 ≫
          top ≫ inv f ≫ (phiRelNeg S W _ hnu).hom ≫ (PhiIso W _ u hu).hom =
          phiJRel S W (qπRel S W A₀ π₀ hA₀0 hA₀_out hπ₀_out) s.1.1 s.1.2 h0 ≫
            (phiRelNeg S W _ hnu).hom ≫ (PhiIso W _ u hu).hom := by
        rw [← c3]; simp only [Category.assoc]
      rw [c4, phiJRel_neg S W _ hnu]
      simp only [Category.assoc, Iso.inv_hom_id_assoc]
      unfold phiJ
      simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
      rfl

/-! ## Equivariance of the relative tower -/

section RelAction

variable {τ : Reindex P} (hS_inv : ∀ t, S (τ.tri t) ↔ S t)
variable (hW : ∀ t, W.Supp t → W.Supp (τ.tri t)) (ψ : TMor τ W W)

structure RelAct (st : RelStage S W) where
  a : TMor τ st.A st.A
  hπ : ∀ t, a.app t ≫ st.π.app (τ.tri t) = st.π.app t ≫ ψ.app t
  hρ : ∀ t, phiMapRel S W hS_inv hW a st.π st.π ψ hπ t ≫ st.ρ (τ.tri t) = st.ρ t ≫ a.app t

def relAct0 (ψ₀ : TMor τ A₀ A₀)
    (hψ₀ : ∀ t, ψ₀.app t ≫ π₀.app (τ.tri t) = π₀.app t ≫ ψ.app t) :
    RelAct S W hS_inv hW ψ (relStage0 S W A₀ π₀ hA₀0 hA₀_out hπ₀_out) where
  a := ψ₀
  hπ := hψ₀
  hρ t := by
    by_cases ht : S t
    · have ht' : S (τ.tri t) := (hS_inv t).mpr ht
      change phiMapRel S W hS_inv hW ψ₀ π₀ π₀ ψ hψ₀ t ≫
          (relStage0 S W A₀ π₀ hA₀0 hA₀_out hπ₀_out).ρ (τ.tri t) =
        (relStage0 S W A₀ π₀ hA₀0 hA₀_out hπ₀_out).ρ t ≫ ψ₀.app t
      rw [phiMapRel_pos S W hS_inv hW ψ₀ π₀ π₀ ψ hψ₀ ht,
        (relStage0 S W A₀ π₀ hA₀0 hA₀_out hπ₀_out).hρ_pos (τ.tri t) ht',
        (relStage0 S W A₀ π₀ hA₀0 hA₀_out hπ₀_out).hρ_pos t ht]
      dsimp only [relStage0]
      rw [Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    · have ht' : ¬S (τ.tri t) := fun h => ht ((hS_inv t).mp h)
      change phiMapRel S W hS_inv hW ψ₀ π₀ π₀ ψ hψ₀ t ≫
          (relStage0 S W A₀ π₀ hA₀0 hA₀_out hπ₀_out).ρ (τ.tri t) =
        (relStage0 S W A₀ π₀ hA₀0 hA₀_out hπ₀_out).ρ t ≫ ψ₀.app t
      rw [phiMapRel_neg S W hS_inv hW ψ₀ π₀ π₀ ψ hψ₀ ht]
      change ((phiRelNeg S W π₀ ht).hom ≫ phiMap W hW ψ₀ π₀ π₀ ψ hψ₀ t ≫
          (phiRelNeg S W π₀ ht').inv) ≫
          (if h : S (τ.tri t) then (phiRelPos S W π₀ h).hom
           else (phiRelNeg S W π₀ h).hom ≫ phiProj W π₀ (τ.tri t) ≫
             eqToHom (hA₀_out (τ.tri t) h).symm) =
        (if h : S t then (phiRelPos S W π₀ h).hom
         else (phiRelNeg S W π₀ h).hom ≫ phiProj W π₀ t ≫
           eqToHom (hA₀_out t h).symm) ≫ ψ₀.app t
      rw [dif_neg ht', dif_neg ht]
      simp only [Category.assoc, Iso.inv_hom_id_assoc]
      rw [← Category.assoc (phiMap _ _ _ _ _ _ _ _), phiMap_proj W hW ψ₀ π₀ π₀ ψ hψ₀ t,
        Category.assoc]
      congr 2
      have h1 := hψ₀ t
      rw [hπ₀_out t ht, hπ₀_out (τ.tri t) ht'] at h1
      have h2 := congrArg (fun f => eqToHom (hA₀_out t ht).symm ≫ f ≫ eqToHom (hA₀_out (τ.tri t) ht').symm) h1
      dsimp only at h2
      simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id,
        eqToHom_trans_assoc, Category.id_comp] at h2
      exact h2.symm

variable {st : RelStage S W} (x : RelAct S W hS_inv hW ψ st)

theorem relPiM_map {T X Y : FlowTriple P} (d : ProdDatum T X Y) :
    (st.liftData.piM d : st.A.obj X ⊗ st.A.obj Y ⟶ PhiRel S W st.π T) ≫
        phiMapRel S W hS_inv hW x.a st.π st.π ψ x.hπ T =
      (x.a.app X ⊗ x.a.app Y) ≫ st.liftData.piM (τ.prodDatum d) := by
  by_cases h : W.Supp X ∧ W.Supp Y
  swap
  · exact (st.liftData.hzero _ _ ((not_and_or.mp h).imp (st.hA0 X) (st.hA0 Y))).eq_of_src _ _
  have hX' : W.Supp (τ.tri X) := hW X h.1
  have hY' : W.Supp (τ.tri Y) := hW Y h.2
  have e : st.liftData.piM d =
      (kap2 st.A (LiftData.Pc d) (LiftData.Pm d) (LiftData.Pf0 d) (LiftData.Pf1 d)).inv ≫
        phiJRel S W st.π (LiftData.Pc d) (st.liftData.Psupp d h.1 h.2) (LiftData.Pcodim d) :=
    dif_pos h
  have e' : st.liftData.piM (τ.prodDatum d) =
      (kap2 st.A (LiftData.Pc (τ.prodDatum d)) (LiftData.Pm _) (LiftData.Pf0 _)
        (LiftData.Pf1 _)).inv ≫
        phiJRel S W st.π (LiftData.Pc (τ.prodDatum d))
          (st.liftData.Psupp (τ.prodDatum d) hX' hY') (LiftData.Pcodim _) :=
    dif_pos ⟨hX', hY'⟩
  have hm : (τ.fac (LiftData.Pc d)).m = 2 := LiftData.Pm d
  have hL' : (τ.fac (LiftData.Pc d)).factor ⟨0, by omega⟩ = τ.tri X :=
    (τ.factor_fac _ _).trans (congrArg τ.tri (LiftData.Pf0 d))
  have hR' : (τ.fac (LiftData.Pc d)).factor ⟨1, by omega⟩ = τ.tri Y :=
    (τ.factor_fac _ _).trans (congrArg τ.tri (LiftData.Pf1 d))
  have hu' : ∀ i, W.Supp ((τ.fac (LiftData.Pc d)).factor i) := fun i => by
    rw [τ.factor_fac]; exact hW _ (st.liftData.Psupp d h.1 h.2 i)
  have h0' : (τ.fac (LiftData.Pc d)).codim ≠ 0 := LiftData.Pcodim d
  have nat := kap2_natural x.a (LiftData.Pc d) (LiftData.Pm d) (L := X) (R := Y)
    (LiftData.Pf0 d) (LiftData.Pf1 d) hL' hR'
  have key : ∀ (v : FlowFactors (τ.tri T)) (hv : τ.fac (LiftData.Pc d) = v) (vm : v.m = 2)
      (vX : v.factor ⟨0, by omega⟩ = τ.tri X) (vY : v.factor ⟨1, by omega⟩ = τ.tri Y)
      (vs : ∀ i, W.Supp (v.factor i)) (vc : v.codim ≠ 0),
      (kap2 st.A (τ.fac (LiftData.Pc d)) hm hL' hR').inv ≫
          phiJRel S W st.π (τ.fac (LiftData.Pc d)) hu' h0' =
        (kap2 st.A v vm vX vY).inv ≫ phiJRel S W st.π v vs vc := by
    intro v hv vm vX vY vs vc; subst hv; rfl
  have k := key _ (fac_Pc τ d) (LiftData.Pm _) (LiftData.Pf0 _) (LiftData.Pf1 _)
    (st.liftData.Psupp (τ.prodDatum d) hX' hY') (LiftData.Pcodim _)
  have nat' : (kap2 st.A (LiftData.Pc d) (LiftData.Pm d) (LiftData.Pf0 d) (LiftData.Pf1 d)).inv ≫
      (word x.a (LiftData.Pc d) : st.A.tensorFactors (LiftData.Pc d) ⟶
        st.A.tensorFactors (τ.fac (LiftData.Pc d))) =
      (x.a.app X ⊗ x.a.app Y) ≫ (kap2 st.A (τ.fac (LiftData.Pc d)) hm hL' hR').inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]; exact nat
  rw [e, e', Category.assoc, phiJRel_phiMapRel S W hS_inv hW x.a st.π st.π ψ x.hπ _ _ _ hu' h0',
    ← Category.assoc (kap2 st.A _ _ _ _).inv, nat', Category.assoc, k]

theorem relSg_map {T X : FlowTriple P} (d : FaceDatum T X) :
    (st.liftData.sg d : st.A.obj X ⟶ PhiRel S W st.π T) ≫
        phiMapRel S W hS_inv hW x.a st.π st.π ψ x.hπ T =
      x.a.app X ≫ st.liftData.sg (τ.faceDatum d) := by
  by_cases h : W.Supp X
  swap
  · exact (st.hA0 X h).eq_of_src _ _
  have hX' : W.Supp (τ.tri X) := hW X h
  have e : st.liftData.sg d =
      (kap1 st.A (LiftData.Fc d) (LiftData.Fm d) (LiftData.Ff d)).inv ≫
        phiJRel S W st.π (LiftData.Fc d) (st.liftData.Fsupp d h) (LiftData.Fcodim d) :=
    dif_pos h
  have e' : st.liftData.sg (τ.faceDatum d) =
      (kap1 st.A (LiftData.Fc (τ.faceDatum d)) (LiftData.Fm _) (LiftData.Ff _)).inv ≫
        phiJRel S W st.π (LiftData.Fc (τ.faceDatum d))
          (st.liftData.Fsupp (τ.faceDatum d) hX') (LiftData.Fcodim _) :=
    dif_pos hX'
  have hm : (τ.fac (LiftData.Fc d)).m = 1 := LiftData.Fm d
  have hL' : (τ.fac (LiftData.Fc d)).factor ⟨0, by omega⟩ = τ.tri X :=
    (τ.factor_fac _ _).trans (congrArg τ.tri (LiftData.Ff d))
  have hu' : ∀ i, W.Supp ((τ.fac (LiftData.Fc d)).factor i) := fun i => by
    rw [τ.factor_fac]; exact hW _ (st.liftData.Fsupp d h i)
  have h0' : (τ.fac (LiftData.Fc d)).codim ≠ 0 := LiftData.Fcodim d
  have nat := kap1_natural x.a (LiftData.Fc d) (LiftData.Fm d) (T := X) (LiftData.Ff d) hL'
  have key : ∀ (v : FlowFactors (τ.tri T)) (hv : τ.fac (LiftData.Fc d) = v) (vm : v.m = 1)
      (vX : v.factor ⟨0, by omega⟩ = τ.tri X) (vs : ∀ i, W.Supp (v.factor i))
      (vc : v.codim ≠ 0),
      (kap1 st.A (τ.fac (LiftData.Fc d)) hm hL').inv ≫
          phiJRel S W st.π (τ.fac (LiftData.Fc d)) hu' h0' =
        (kap1 st.A v vm vX).inv ≫ phiJRel S W st.π v vs vc := by
    intro v hv vm vX vs vc; subst hv; rfl
  have k := key _ (fac_Fc τ d) (LiftData.Fm _) (LiftData.Ff _)
    (st.liftData.Fsupp (τ.faceDatum d) hX') (LiftData.Fcodim _)
  have nat' : (kap1 st.A (LiftData.Fc d) (LiftData.Fm d) (LiftData.Ff d)).inv ≫
      (word x.a (LiftData.Fc d) : st.A.tensorFactors (LiftData.Fc d) ⟶
        st.A.tensorFactors (τ.fac (LiftData.Fc d))) =
      x.a.app X ≫ (kap1 st.A (τ.fac (LiftData.Fc d)) hm hL').inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]; exact nat
  rw [e, e', Category.assoc, phiJRel_phiMapRel S W hS_inv hW x.a st.π st.π ψ x.hπ _ _ _ hu' h0',
    ← Category.assoc (kap1 st.A _ _ _).inv, nat', Category.assoc, k]

def relNextA : TMor τ st.liftData.module st.liftData.module where
  app t := phiMapRel S W hS_inv hW x.a st.π st.π ψ x.hπ t
  prod {T X Y} d := by
    change st.liftData.data.prodMap d ≫ phiMapRel S W hS_inv hW x.a st.π st.π ψ x.hπ T =
      (phiMapRel S W hS_inv hW x.a st.π st.π ψ x.hπ X ⊗
        phiMapRel S W hS_inv hW x.a st.π st.π ψ x.hπ Y) ≫
        st.liftData.data.prodMap (τ.prodDatum d)
    rw [st.liftData.data_prodMap d, st.liftData.data_prodMap (τ.prodDatum d), Category.assoc,
      relPiM_map S W hS_inv hW ψ x d, ← Category.assoc]
    refine (Eq.trans ?_ (Category.assoc _ _ _))
    refine congrArg (fun z => z ≫ _) ?_
    refine (tensor_comp _ _ _ _).symm.trans (Eq.trans ?_ (tensor_comp _ _ _ _))
    exact congrArg₂ (fun a b => MonoidalCategory.tensorHom a b) (x.hρ X).symm (x.hρ Y).symm
  face {T X} d := by
    change st.liftData.data.faceMap d ≫ phiMapRel S W hS_inv hW x.a st.π st.π ψ x.hπ T =
      phiMapRel S W hS_inv hW x.a st.π st.π ψ x.hπ X ≫ st.liftData.data.faceMap (τ.faceDatum d)
    rw [st.liftData.data_faceMap d, st.liftData.data_faceMap (τ.faceDatum d), Category.assoc,
      relSg_map S W hS_inv hW ψ x d, ← Category.assoc]
    refine Eq.trans ?_ (Category.assoc _ _ _)
    exact congrArg (fun z => z ≫ _) (x.hρ X).symm

theorem relNextA_π (t : FlowTriple P) :
    (relNextA S W hS_inv hW ψ x).app t ≫ st.next.π.app (τ.tri t) =
      st.next.π.app t ≫ ψ.app t :=
  phiMapRel_proj S W hS_inv hW x.a st.π st.π ψ x.hπ t

theorem relNextA_ρ (t : FlowTriple P) :
    phiMapRel S W hS_inv hW (relNextA S W hS_inv hW ψ x) st.next.π st.next.π ψ
        (relNextA_π S W hS_inv hW ψ x) t ≫ st.next.ρ (τ.tri t) =
      st.next.ρ t ≫ (relNextA S W hS_inv hW ψ x).app t := by
  by_cases ht : S t
  · have ht' : S (τ.tri t) := (hS_inv t).mpr ht
    rw [phiMapRel_pos S W hS_inv hW _ _ _ _ _ ht,
      st.next.hρ_pos (τ.tri t) ht', st.next.hρ_pos t ht,
      Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  · have ht' : ¬S (τ.tri t) := fun h => ht ((hS_inv t).mp h)
    by_cases h : W.Supp t
    swap
    · exact (isZero_PhiRel S W st.next.π st.next.hA0 t h).eq_of_src _ _
    rw [phiMapRel_neg S W hS_inv hW _ _ _ _ _ ht]
    change ((phiRelNeg S W st.nextπ ht).hom ≫
        phiMap W hW (relNextA S W hS_inv hW ψ x) st.nextπ st.nextπ ψ
          (relNextA_π S W hS_inv hW ψ x) t ≫
        (phiRelNeg S W st.nextπ ht').inv) ≫
        phiMapRel S W (τ := Reindex.idR P) (fun _ => Iff.rfl) (fun _ h => h) st.liftData.proj
          st.nextπ st.π (idTMor W) st.proj_comp_π (τ.tri t) =
      phiMapRel S W (τ := Reindex.idR P) (fun _ => Iff.rfl) (fun _ h => h) st.liftData.proj
        st.nextπ st.π (idTMor W) st.proj_comp_π t ≫
        phiMapRel S W hS_inv hW x.a st.π st.π ψ x.hπ t
    rw [phiMapRel_neg S W (τ := Reindex.idR P) (fun _ => Iff.rfl) (fun _ h => h) _ _ _ _ _ ht',
      phiMapRel_neg S W (τ := Reindex.idR P) (fun _ => Iff.rfl) (fun _ h => h) _ _ _ _ _ ht,
      phiMapRel_neg S W hS_inv hW x.a st.π st.π ψ x.hπ ht]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    rw [phiMap_pos W hW (relNextA S W hS_inv hW ψ x) st.nextπ st.nextπ ψ
        (relNextA_π S W hS_inv hW ψ x) t h,
      phiMap_pos W hW x.a st.π st.π ψ x.hπ t h,
      phiMap_pos W (τ := Reindex.idR P) (fun _ h => h) st.liftData.proj st.nextπ st.π (idTMor W)
        st.proj_comp_π t h,
      phiMap_pos W (τ := Reindex.idR P) (fun _ h => h) st.liftData.proj st.nextπ st.π (idTMor W)
        st.proj_comp_π (τ.tri t) (hW t h)]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    congr 2
    erw [Iso.inv_hom_id_assoc]
    rw [← Category.assoc (cylMap _ _ _), ← Category.assoc (cylMap _ _ _)]
    refine congrArg (fun z => z ≫ (PhiIso W st.π (τ.tri t) (hW t h)).inv ≫
      (phiRelNeg S W st.π ht').inv) ?_
    have sq : colimW W hW (relNextA S W hS_inv hW ψ x) t h ≫
        colimW W (τ := Reindex.idR P) (fun _ h => h) st.liftData.proj (τ.tri t) (hW t h) =
        colimW W (τ := Reindex.idR P) (fun _ h => h) st.liftData.proj t h ≫
          colimW W hW x.a t h := by
      refine colimit.hom_ext fun s => ?_
      have ws : (word (relNextA S W hS_inv hW ψ x) s.1.1 :
            st.liftData.module.tensorFactors s.1.1 ⟶
              st.liftData.module.tensorFactors (τ.fac s.1.1)) ≫
          (word st.liftData.proj (τ.fac s.1.1) :
            st.liftData.module.tensorFactors (τ.fac s.1.1) ⟶ st.A.tensorFactors (τ.fac s.1.1)) =
          (word st.liftData.proj s.1.1 :
            st.liftData.module.tensorFactors s.1.1 ⟶ st.A.tensorFactors s.1.1) ≫
            word x.a s.1.1 :=
        word_square (relNextA S W hS_inv hW ψ x) x.a st.liftData.proj (fun u => x.hρ u) s.1.1
      rw [← Category.assoc, ← Category.assoc, ι_colimW, ι_colimW, Category.assoc, Category.assoc]
      refine (congrArg (fun z => _ ≫ z) (ι_colimW W (τ := Reindex.idR P) (fun _ h => h)
        st.liftData.proj _ _ (facB W hW t h s))).trans ?_
      refine Eq.trans ?_ (congrArg (fun z => _ ≫ z) (ι_colimW W hW x.a t h s)).symm
      refine (Category.assoc _ _ _).symm.trans (Eq.trans ?_ (Category.assoc _ _ _))
      exact congrArg (fun z => z ≫ _) ws
    have hb : ψ.app t ≫ 𝟙 (W.obj (τ.tri t)) = 𝟙 (W.obj t) ≫ ψ.app t := by
      rw [Category.comp_id, Category.id_comp]
    have hsq1 : (colimW W hW (relNextA S W hS_inv hW ψ x) t h ≫
          colimW W (τ := Reindex.idR P) (fun _ h => h) st.liftData.proj (τ.tri t) (hW t h)) ≫
          diag W st.π (τ.tri t) (hW t h) =
        diag W st.nextπ t h ≫ (ψ.app t ≫ (idTMor W).app (τ.tri t)) := by
      have a := colimW_diag W (τ := Reindex.idR P) (fun _ h => h) st.liftData.proj st.nextπ st.π
        (idTMor W) st.proj_comp_π (τ.tri t) (hW t h)
      have b := colimW_diag W hW (relNextA S W hS_inv hW ψ x) st.nextπ st.nextπ ψ
        (relNextA_π S W hS_inv hW ψ x) t h
      rw [Category.assoc]
      erw [a]
      rw [← Category.assoc, b, Category.assoc]
    have hsq2 : (colimW W (τ := Reindex.idR P) (fun _ h => h) st.liftData.proj t h ≫
          colimW W hW x.a t h) ≫ diag W st.π (τ.tri t) (hW t h) =
        diag W st.nextπ t h ≫ ((idTMor W).app t ≫ ψ.app t) := by
      have a := colimW_diag W hW x.a st.π st.π ψ x.hπ t h
      have b := colimW_diag W (τ := Reindex.idR P) (fun _ h => h) st.liftData.proj st.nextπ st.π
        (idTMor W) st.proj_comp_π t h
      rw [Category.assoc, a, ← Category.assoc]
      erw [b]
      rw [Category.assoc]
    refine (cylMap_comp (g'' := diag W st.π (τ.tri t) (hW t h)) _ _ _ _ _ _ hsq1).trans ?_
    refine Eq.trans ?_ (cylMap_comp _ _ _ _ _ _ hsq2).symm
    exact cylMap_congr sq hb _ _

def relActNext : RelAct S W hS_inv hW ψ st.next where
  a := relNextA S W hS_inv hW ψ x
  hπ := relNextA_π S W hS_inv hW ψ x
  hρ := relNextA_ρ S W hS_inv hW ψ x

def relActLevel (ψ₀ : TMor τ A₀ A₀)
    (hψ₀ : ∀ t, ψ₀.app t ≫ π₀.app (τ.tri t) = π₀.app t ≫ ψ.app t) :
    ∀ n, RelAct S W hS_inv hW ψ (relStage S W A₀ π₀ hA₀0 hA₀_out hπ₀_out n)
  | 0 => relAct0 S W A₀ π₀ hA₀0 hA₀_out hπ₀_out hS_inv hW ψ ψ₀ hψ₀
  | n + 1 => relActNext S W hS_inv hW ψ (relActLevel ψ₀ hψ₀ n)

def relActQ (ψ₀ : TMor τ A₀ A₀)
    (hψ₀ : ∀ t, ψ₀.app t ≫ π₀.app (τ.tri t) = π₀.app t ≫ ψ.app t) :
    TMor τ (QmRel S W A₀ π₀ hA₀0 hA₀_out hπ₀_out) (QmRel S W A₀ π₀ hA₀0 hA₀_out hπ₀_out) :=
  limMap (fun n => (relStage S W A₀ π₀ hA₀0 hA₀_out hπ₀_out n).A)
    (relBond S W A₀ π₀ hA₀0 hA₀_out hπ₀_out)
    (fun n => (relActLevel S W A₀ π₀ hA₀0 hA₀_out hπ₀_out hS_inv hW ψ ψ₀ hψ₀ n).a)
    (fun n t => (relActLevel S W A₀ π₀ hA₀0 hA₀_out hπ₀_out hS_inv hW ψ ψ₀ hψ₀ n).hρ t)

theorem relActQ_π (ψ₀ : TMor τ A₀ A₀)
    (hψ₀ : ∀ t, ψ₀.app t ≫ π₀.app (τ.tri t) = π₀.app t ≫ ψ.app t) (n : ℕ) (t : FlowTriple P) :
    (relActQ S W A₀ π₀ hA₀0 hA₀_out hπ₀_out hS_inv hW ψ ψ₀ hψ₀).app t ≫
        (qProjRel S W A₀ π₀ hA₀0 hA₀_out hπ₀_out n).app (τ.tri t) =
      (qProjRel S W A₀ π₀ hA₀0 hA₀_out hπ₀_out n).app t ≫
        (relActLevel S W A₀ π₀ hA₀0 hA₀_out hπ₀_out hS_inv hW ψ ψ₀ hψ₀ n).a.app t :=
  limApp_π (fun n => (relStage S W A₀ π₀ hA₀0 hA₀_out hπ₀_out n).A)
    (relBond S W A₀ π₀ hA₀0 hA₀_out hπ₀_out)
    (fun n => (relActLevel S W A₀ π₀ hA₀0 hA₀_out hπ₀_out hS_inv hW ψ ψ₀ hψ₀ n).a)
    (fun n t => (relActLevel S W A₀ π₀ hA₀0 hA₀_out hπ₀_out hS_inv hW ψ ψ₀ hψ₀ n).hρ t) t n

theorem relActQ_ext {t u : FlowTriple P}
    {f g : (QmRel S W A₀ π₀ hA₀0 hA₀_out hπ₀_out).obj t ⟶
      (QmRel S W A₀ π₀ hA₀0 hA₀_out hπ₀_out).obj u}
    (h : ∀ n, f ≫ (qProjRel S W A₀ π₀ hA₀0 hA₀_out hπ₀_out n).app u =
      g ≫ (qProjRel S W A₀ π₀ hA₀0 hA₀_out hπ₀_out n).app u) : f = g :=
  limit.hom_ext fun k => h k.unop

theorem relActLevel_id (hS_inv : ∀ t, S ((Reindex.idR P).tri t) ↔ S t)
    (hW : ∀ t, W.Supp t → W.Supp ((Reindex.idR P).tri t))
    (ψ : TMor (Reindex.idR P) W W) (hψ : ∀ t, ψ.app t = 𝟙 (W.obj t))
    (ψ₀ : TMor (Reindex.idR P) A₀ A₀) (hψ₀_eq : ∀ t, ψ₀.app t = 𝟙 (A₀.obj t))
    (hψ₀ : ∀ t, ψ₀.app t ≫ π₀.app t = π₀.app t ≫ ψ.app t) :
    ∀ n t, (relActLevel S W A₀ π₀ hA₀0 hA₀_out hπ₀_out hS_inv hW ψ ψ₀ hψ₀ n).a.app t =
      𝟙 ((relStage S W A₀ π₀ hA₀0 hA₀_out hπ₀_out n).A.obj t)
  | 0, t => hψ₀_eq t
  | n + 1, t => by
    have ih := relActLevel_id hS_inv hW ψ hψ ψ₀ hψ₀_eq hψ₀ n
    by_cases ht : S t
    · show phiMapRel S W hS_inv hW _ _ _ _ _ t = _
      rw [phiMapRel_pos S W hS_inv hW _ _ _ _ _ ht, ih t, Category.id_comp]
      exact (phiRelPos S W (relStage S W A₀ π₀ hA₀0 hA₀_out hπ₀_out n).π ht).hom_inv_id
    · show phiMapRel S W hS_inv hW _ _ _ _ _ t = _
      rw [phiMapRel_neg S W hS_inv hW _ _ _ _ _ ht]
      by_cases h : W.Supp t
      swap
      · exact (isZero_PhiRel S W _ (relStage S W A₀ π₀ hA₀0 hA₀_out hπ₀_out n).hA0 t h).eq_of_src _ _
      rw [phiMap_pos W hW _ _ _ _ _ t h]
      have ea : (relActLevel S W A₀ π₀ hA₀0 hA₀_out hπ₀_out hS_inv hW ψ ψ₀ hψ₀ n).a =
          idTMor (relStage S W A₀ π₀ hA₀0 hA₀_out hπ₀_out n).A := TMor.ext' ih
      have ec : colimW W hW (relActLevel S W A₀ π₀ hA₀0 hA₀_out hπ₀_out hS_inv hW ψ ψ₀ hψ₀ n).a t h =
          𝟙 _ := by
        refine colimit.hom_ext fun s => ?_
        have w : (word (relActLevel S W A₀ π₀ hA₀0 hA₀_out hπ₀_out hS_inv hW ψ ψ₀ hψ₀ n).a s.1.1 :
            (relStage S W A₀ π₀ hA₀0 hA₀_out hπ₀_out n).A.tensorFactors s.1.1 ⟶
              (relStage S W A₀ π₀ hA₀0 hA₀_out hπ₀_out n).A.tensorFactors s.1.1) = 𝟙 _ := by
          rw [ea]
          exact word_id _ _
        refine (ι_colimW W hW _ t h s).trans (Eq.trans ?_ (Category.comp_id _).symm)
        exact (congrArg (fun z => z ≫ _) w).trans (Category.id_comp _)
      have hcm : cylMap (colimW W hW (relActLevel S W A₀ π₀ hA₀0 hA₀_out hπ₀_out hS_inv hW ψ ψ₀ hψ₀ n).a t h)
          (ψ.app t) (colimW_diag W hW (relActLevel S W A₀ π₀ hA₀0 hA₀_out hπ₀_out hS_inv hW ψ ψ₀ hψ₀ n).a
            (relStage S W A₀ π₀ hA₀0 hA₀_out hπ₀_out n).π
            (relStage S W A₀ π₀ hA₀0 hA₀_out hπ₀_out n).π ψ
            (relActLevel S W A₀ π₀ hA₀0 hA₀_out hπ₀_out hS_inv hW ψ ψ₀ hψ₀ n).hπ t h) = 𝟙 _ :=
        (cylMap_congr ec (hψ t) _ (by rw [Category.id_comp, Category.comp_id]; rfl)).trans (cylMap_id _)
      rw [hcm, Category.id_comp]
      change (phiRelNeg S W (relStage S W A₀ π₀ hA₀0 hA₀_out hπ₀_out n).π ht).hom ≫
          ((PhiIso W (relStage S W A₀ π₀ hA₀0 hA₀_out hπ₀_out n).π t h).hom ≫
            (PhiIso W (relStage S W A₀ π₀ hA₀0 hA₀_out hπ₀_out n).π t h).inv) ≫
          (phiRelNeg S W (relStage S W A₀ π₀ hA₀0 hA₀_out hπ₀_out n).π ht).inv = _
      rw [Iso.hom_inv_id, Category.id_comp]
      exact (phiRelNeg S W (relStage S W A₀ π₀ hA₀0 hA₀_out hπ₀_out n).π ht).hom_inv_id

theorem relActLevel_comp {τ₁ τ₂ : Reindex P}
    (hS₁ : ∀ t, S (τ₁.tri t) ↔ S t) (hS₂ : ∀ t, S (τ₂.tri t) ↔ S t)
    (hS₃ : ∀ t, S ((τ₁.comp τ₂).tri t) ↔ S t)
    (hW₁ : ∀ t, W.Supp t → W.Supp (τ₁.tri t)) (hW₂ : ∀ t, W.Supp t → W.Supp (τ₂.tri t))
    (hW₃ : ∀ t, W.Supp t → W.Supp ((τ₁.comp τ₂).tri t))
    (ψ₁ : TMor τ₁ W W) (ψ₂ : TMor τ₂ W W) (ψ₃ : TMor (τ₁.comp τ₂) W W)
    (hψ : ∀ t, ψ₃.app t = ψ₁.app t ≫ ψ₂.app (τ₁.tri t))
    (ψ₀₁ : TMor τ₁ A₀ A₀) (ψ₀₂ : TMor τ₂ A₀ A₀) (ψ₀₃ : TMor (τ₁.comp τ₂) A₀ A₀)
    (hψ₀_eq : ∀ t, ψ₀₃.app t = ψ₀₁.app t ≫ ψ₀₂.app (τ₁.tri t))
    (h₁ : ∀ t, ψ₀₁.app t ≫ π₀.app (τ₁.tri t) = π₀.app t ≫ ψ₁.app t)
    (h₂ : ∀ t, ψ₀₂.app t ≫ π₀.app (τ₂.tri t) = π₀.app t ≫ ψ₂.app t)
    (h₃ : ∀ t, ψ₀₃.app t ≫ π₀.app ((τ₁.comp τ₂).tri t) = π₀.app t ≫ ψ₃.app t) :
    ∀ n t, (relActLevel S W A₀ π₀ hA₀0 hA₀_out hπ₀_out hS₃ hW₃ ψ₃ ψ₀₃ h₃ n).a.app t =
      (relActLevel S W A₀ π₀ hA₀0 hA₀_out hπ₀_out hS₁ hW₁ ψ₁ ψ₀₁ h₁ n).a.app t ≫
        (relActLevel S W A₀ π₀ hA₀0 hA₀_out hπ₀_out hS₂ hW₂ ψ₂ ψ₀₂ h₂ n).a.app (τ₁.tri t)
  | 0, t => hψ₀_eq t
  | n + 1, t => by
    have ih := relActLevel_comp hS₁ hS₂ hS₃ hW₁ hW₂ hW₃ ψ₁ ψ₂ ψ₃ hψ ψ₀₁ ψ₀₂ ψ₀₃ hψ₀_eq h₁ h₂ h₃ n
    let x₁ := relActLevel S W A₀ π₀ hA₀0 hA₀_out hπ₀_out hS₁ hW₁ ψ₁ ψ₀₁ h₁ n
    let x₂ := relActLevel S W A₀ π₀ hA₀0 hA₀_out hπ₀_out hS₂ hW₂ ψ₂ ψ₀₂ h₂ n
    let x₃ := relActLevel S W A₀ π₀ hA₀0 hA₀_out hπ₀_out hS₃ hW₃ ψ₃ ψ₀₃ h₃ n
    by_cases ht : S t
    · have ht₁ : S (τ₁.tri t) := (hS₁ t).mpr ht
      show phiMapRel S W hS₃ hW₃ x₃.a _ _ ψ₃ x₃.hπ t =
        phiMapRel S W hS₁ hW₁ x₁.a _ _ ψ₁ x₁.hπ t ≫
          phiMapRel S W hS₂ hW₂ x₂.a _ _ ψ₂ x₂.hπ (τ₁.tri t)
      rw [phiMapRel_pos S W hS₃ hW₃ _ _ _ _ _ ht,
        phiMapRel_pos S W hS₁ hW₁ _ _ _ _ _ ht,
        phiMapRel_pos S W hS₂ hW₂ _ _ _ _ _ ht₁,
        Category.assoc, Category.assoc, Iso.inv_hom_id_assoc, ← Category.assoc (x₁.a.app t), ← ih t]
    · have ht₁ : ¬S (τ₁.tri t) := fun h => ht ((hS₁ t).mp h)
      show phiMapRel S W hS₃ hW₃ x₃.a _ _ ψ₃ x₃.hπ t =
        phiMapRel S W hS₁ hW₁ x₁.a _ _ ψ₁ x₁.hπ t ≫
          phiMapRel S W hS₂ hW₂ x₂.a _ _ ψ₂ x₂.hπ (τ₁.tri t)
      by_cases h : W.Supp t
      swap
      · exact (isZero_PhiRel S W _ (relStage S W A₀ π₀ hA₀0 hA₀_out hπ₀_out n).hA0 t h).eq_of_src _ _
      rw [phiMapRel_neg S W hS₃ hW₃ _ _ _ _ _ ht,
        phiMapRel_neg S W hS₁ hW₁ _ _ _ _ _ ht,
        phiMapRel_neg S W hS₂ hW₂ _ _ _ _ _ ht₁,
        Category.assoc, Category.assoc, Iso.inv_hom_id_assoc]
      rw [phiMap_pos W hW₃ x₃.a _ _ ψ₃ x₃.hπ t h,
        phiMap_pos W hW₁ x₁.a _ _ ψ₁ x₁.hπ t h,
        phiMap_pos W hW₂ x₂.a _ _ ψ₂ x₂.hπ (τ₁.tri t) (hW₁ t h)]
      simp only [Category.assoc, Iso.inv_hom_id_assoc]
      refine congrArg (fun z => (phiRelNeg S W (relStage S W A₀ π₀ hA₀0 hA₀_out hπ₀_out n).π ht).hom ≫ z) ?_
      refine congrArg (fun z => (PhiIso W (relStage S W A₀ π₀ hA₀0 hA₀_out hπ₀_out n).π t h).hom ≫ z) ?_
      rw [← Category.assoc (cylMap _ _ _) (cylMap _ _ _)]
      refine congrArg (fun z => z ≫
        (PhiIso W (relStage S W A₀ π₀ hA₀0 hA₀_out hπ₀_out n).π ((τ₁.comp τ₂).tri t) (hW₃ t h)).inv ≫
        (phiRelNeg S W (relStage S W A₀ π₀ hA₀0 hA₀_out hπ₀_out n).π
          (fun h' => ht ((hS₃ t).mp h'))).inv) ?_
      have ea : x₃.a = x₁.a.comp' x₂.a := TMor.ext' ih
      have ec : colimW W hW₃ x₃.a t h =
          colimW W hW₁ x₁.a t h ≫ colimW W hW₂ x₂.a (τ₁.tri t) (hW₁ t h) := by
        refine colimit.hom_ext fun s => ?_
        have w : (word x₃.a s.1.1 :
              (relStage S W A₀ π₀ hA₀0 hA₀_out hπ₀_out n).A.tensorFactors s.1.1 ⟶
                (relStage S W A₀ π₀ hA₀0 hA₀_out hπ₀_out n).A.tensorFactors ((τ₁.comp τ₂).fac s.1.1)) =
            (word x₁.a s.1.1 :
              (relStage S W A₀ π₀ hA₀0 hA₀_out hπ₀_out n).A.tensorFactors s.1.1 ⟶
                (relStage S W A₀ π₀ hA₀0 hA₀_out hπ₀_out n).A.tensorFactors (τ₁.fac s.1.1)) ≫
              (word x₂.a (τ₁.fac s.1.1) :
                (relStage S W A₀ π₀ hA₀0 hA₀_out hπ₀_out n).A.tensorFactors (τ₁.fac s.1.1) ⟶
                  (relStage S W A₀ π₀ hA₀0 hA₀_out hπ₀_out n).A.tensorFactors (τ₂.fac (τ₁.fac s.1.1))) := by
          rw [ea]
          exact word_comp _ _ _
        refine (ι_colimW W hW₃ x₃.a t h s).trans ?_
        rw [← Category.assoc, ι_colimW, Category.assoc]
        refine Eq.trans ?_ (congrArg (fun z => _ ≫ z) (ι_colimW W hW₂ x₂.a (τ₁.tri t)
          (hW₁ t h) (facB W hW₁ t h s))).symm
        rw [← Category.assoc]
        exact congrArg (fun z => z ≫ _) w
      refine Eq.trans ?_ (cylMap_comp
        (g'' := diag W (relStage S W A₀ π₀ hA₀0 hA₀_out hπ₀_out n).π (τ₂.tri (τ₁.tri t))
          (hW₂ _ (hW₁ t h))) _ _
        (colimW_diag W hW₁ x₁.a _ _ ψ₁ x₁.hπ t h) _ _
        (colimW_diag W hW₂ x₂.a _ _ ψ₂ x₂.hπ (τ₁.tri t) (hW₁ t h))
        (by rw [Category.assoc, colimW_diag W hW₂ x₂.a _ _ ψ₂ x₂.hπ (τ₁.tri t) (hW₁ t h),
              ← Category.assoc, colimW_diag W hW₁ x₁.a _ _ ψ₁ x₁.hπ t h, Category.assoc])).symm
      exact cylMap_congr ec (hψ t) _ _

theorem relActQ_id (hS_inv : ∀ t, S ((Reindex.idR P).tri t) ↔ S t)
    (hW : ∀ t, W.Supp t → W.Supp ((Reindex.idR P).tri t))
    (ψ : TMor (Reindex.idR P) W W) (hψ : ∀ t, ψ.app t = 𝟙 (W.obj t))
    (ψ₀ : TMor (Reindex.idR P) A₀ A₀) (hψ₀_eq : ∀ t, ψ₀.app t = 𝟙 (A₀.obj t))
    (hψ₀ : ∀ t, ψ₀.app t ≫ π₀.app t = π₀.app t ≫ ψ.app t) (t : FlowTriple P) :
    (relActQ S W A₀ π₀ hA₀0 hA₀_out hπ₀_out hS_inv hW ψ ψ₀ hψ₀).app t =
      𝟙 ((QmRel S W A₀ π₀ hA₀0 hA₀_out hπ₀_out).obj t) := by
  refine relActQ_ext S W A₀ π₀ hA₀0 hA₀_out hπ₀_out fun n => ?_
  refine (relActQ_π S W A₀ π₀ hA₀0 hA₀_out hπ₀_out hS_inv hW ψ ψ₀ hψ₀ n t).trans ?_
  rw [relActLevel_id S W A₀ π₀ hA₀0 hA₀_out hπ₀_out hS_inv hW ψ hψ ψ₀ hψ₀_eq hψ₀ n t]
  exact (Category.comp_id _).trans (Category.id_comp _).symm

theorem relActQ_comp {τ₁ τ₂ : Reindex P}
    (hS₁ : ∀ t, S (τ₁.tri t) ↔ S t) (hS₂ : ∀ t, S (τ₂.tri t) ↔ S t)
    (hS₃ : ∀ t, S ((τ₁.comp τ₂).tri t) ↔ S t)
    (hW₁ : ∀ t, W.Supp t → W.Supp (τ₁.tri t)) (hW₂ : ∀ t, W.Supp t → W.Supp (τ₂.tri t))
    (hW₃ : ∀ t, W.Supp t → W.Supp ((τ₁.comp τ₂).tri t))
    (ψ₁ : TMor τ₁ W W) (ψ₂ : TMor τ₂ W W) (ψ₃ : TMor (τ₁.comp τ₂) W W)
    (hψ : ∀ t, ψ₃.app t = ψ₁.app t ≫ ψ₂.app (τ₁.tri t))
    (ψ₀₁ : TMor τ₁ A₀ A₀) (ψ₀₂ : TMor τ₂ A₀ A₀) (ψ₀₃ : TMor (τ₁.comp τ₂) A₀ A₀)
    (hψ₀_eq : ∀ t, ψ₀₃.app t = ψ₀₁.app t ≫ ψ₀₂.app (τ₁.tri t))
    (h₁ : ∀ t, ψ₀₁.app t ≫ π₀.app (τ₁.tri t) = π₀.app t ≫ ψ₁.app t)
    (h₂ : ∀ t, ψ₀₂.app t ≫ π₀.app (τ₂.tri t) = π₀.app t ≫ ψ₂.app t)
    (h₃ : ∀ t, ψ₀₃.app t ≫ π₀.app ((τ₁.comp τ₂).tri t) = π₀.app t ≫ ψ₃.app t) (t : FlowTriple P) :
    (relActQ S W A₀ π₀ hA₀0 hA₀_out hπ₀_out hS₃ hW₃ ψ₃ ψ₀₃ h₃).app t =
      (relActQ S W A₀ π₀ hA₀0 hA₀_out hπ₀_out hS₁ hW₁ ψ₁ ψ₀₁ h₁).app t ≫
        (relActQ S W A₀ π₀ hA₀0 hA₀_out hπ₀_out hS₂ hW₂ ψ₂ ψ₀₂ h₂).app (τ₁.tri t) := by
  refine relActQ_ext S W A₀ π₀ hA₀0 hA₀_out hπ₀_out fun n => ?_
  refine (relActQ_π S W A₀ π₀ hA₀0 hA₀_out hπ₀_out hS₃ hW₃ ψ₃ ψ₀₃ h₃ n t).trans ?_
  rw [relActLevel_comp S W A₀ π₀ hA₀0 hA₀_out hπ₀_out hS₁ hS₂ hS₃ hW₁ hW₂ hW₃
    ψ₁ ψ₂ ψ₃ hψ ψ₀₁ ψ₀₂ ψ₀₃ hψ₀_eq h₁ h₂ h₃ n t]
  refine Eq.trans ?_ (Category.assoc _ _ _).symm
  refine Eq.trans ?_ (congrArg (fun z => _ ≫ z)
    (relActQ_π S W A₀ π₀ hA₀0 hA₀_out hπ₀_out hS₂ hW₂ ψ₂ ψ₀₂ h₂ n (τ₁.tri t))).symm
  refine (Category.assoc _ _ _).symm.trans (Eq.trans ?_ (Category.assoc _ _ _))
  exact congrArg (fun z => z ≫ _)
    (relActQ_π S W A₀ π₀ hA₀0 hA₀_out hπ₀_out hS₁ hW₁ ψ₁ ψ₀₁ h₁ n t).symm

end RelAction

end LimitTower

end RelTower

/-! ## Transporting `QmRel` so that `Q = A₀` literally on `S` -/

section Transport

variable {S : FlowTriple P → Prop} (W : FModule (SuperComplex R) P)
variable (A₀ Qm : FModule (SuperComplex R) P) (p₀ : Qm ⟶ A₀)
variable (hp₀ : ∀ t, S t → IsIso (p₀.app t))

def transObj (t : FlowTriple P) : SuperComplex R :=
  if S t then A₀.obj t else Qm.obj t

def transIso (t : FlowTriple P) : transObj A₀ Qm (S := S) t ≅ Qm.obj t :=
  if ht : S t then
    eqToIso (if_pos ht) ≪≫ (@asIso _ _ _ _ (p₀.app t) (hp₀ t ht)).symm
  else eqToIso (if_neg ht)

def transFModuleData : FModuleData (SuperComplex R) P where
  obj := transObj A₀ Qm (S := S)
  prod t k q hl hr :=
    ((transIso A₀ Qm p₀ hp₀ (t.left k q hl)).hom ⊗
      (transIso A₀ Qm p₀ hp₀ (t.right k q hr)).hom) ≫
      Qm.prod t k q hl hr ≫ (transIso A₀ Qm p₀ hp₀ t).inv
  face t k h0 hn :=
    (transIso A₀ Qm p₀ hp₀ (t.omit k h0 hn)).hom ≫
      Qm.face t k h0 hn ≫ (transIso A₀ Qm p₀ hp₀ t).inv

theorem transData_prodMap {T A B : FlowTriple P} (d : ProdDatum T A B) :
    (transFModuleData A₀ Qm p₀ hp₀).prodMap d =
      ((transIso A₀ Qm p₀ hp₀ A).hom ⊗ (transIso A₀ Qm p₀ hp₀ B).hom) ≫
        Qm.toFModuleData.prodMap d ≫ (transIso A₀ Qm p₀ hp₀ T).inv := by
  obtain ⟨k, q, hl, hr, rfl, rfl⟩ := d
  simp only [FModuleData.prodMap, transFModuleData, eqToHom_refl, tensor_id, Category.id_comp]

theorem transData_faceMap {T X : FlowTriple P} (d : FaceDatum T X) :
    (transFModuleData A₀ Qm p₀ hp₀).faceMap d =
      (transIso A₀ Qm p₀ hp₀ X).hom ≫ Qm.toFModuleData.faceMap d ≫
        (transIso A₀ Qm p₀ hp₀ T).inv := by
  obtain ⟨k, h0, hn, rfl⟩ := d
  simp only [FModuleData.faceMap, transFModuleData, eqToHom_refl, Category.id_comp]

def transFModule : FModule (SuperComplex R) P where
  toFModuleData := transFModuleData A₀ Qm p₀ hp₀
  assoc {T T1 T2 A B D} d1 d2 d3 d4 := by
    change ((transFModuleData A₀ Qm p₀ hp₀).prodMap d1 ▷ transObj A₀ Qm (S := S) D) ≫
        (transFModuleData A₀ Qm p₀ hp₀).prodMap d2 =
      (α_ (transObj A₀ Qm (S := S) A) (transObj A₀ Qm (S := S) B) (transObj A₀ Qm (S := S) D)).hom ≫
        (transObj A₀ Qm (S := S) A ◁ (transFModuleData A₀ Qm p₀ hp₀).prodMap d3) ≫
        (transFModuleData A₀ Qm p₀ hp₀).prodMap d4
    rw [transData_prodMap, transData_prodMap, transData_prodMap, transData_prodMap]
    have hq := Qm.assoc d1 d2 d3 d4
    have hL : ((((transIso A₀ Qm p₀ hp₀ A).hom ⊗ (transIso A₀ Qm p₀ hp₀ B).hom) ≫
          Qm.toFModuleData.prodMap d1 ≫ (transIso A₀ Qm p₀ hp₀ T1).inv) ▷
          transObj A₀ Qm (S := S) D) ≫
          ((transIso A₀ Qm p₀ hp₀ T1).hom ⊗ (transIso A₀ Qm p₀ hp₀ D).hom) =
        (((transIso A₀ Qm p₀ hp₀ A).hom ⊗ (transIso A₀ Qm p₀ hp₀ B).hom) ⊗
          (transIso A₀ Qm p₀ hp₀ D).hom) ≫ (Qm.toFModuleData.prodMap d1 ▷ Qm.obj D) := by
      rw [← tensorHom_id, ← tensorHom_id, ← tensor_comp, Category.id_comp]
      simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
      rw [← tensor_comp, Category.comp_id]
    have hR : (transObj A₀ Qm (S := S) A ◁ (((transIso A₀ Qm p₀ hp₀ B).hom ⊗
          (transIso A₀ Qm p₀ hp₀ D).hom) ≫ Qm.toFModuleData.prodMap d3 ≫
          (transIso A₀ Qm p₀ hp₀ T2).inv)) ≫
          ((transIso A₀ Qm p₀ hp₀ A).hom ⊗ (transIso A₀ Qm p₀ hp₀ T2).hom) =
        ((transIso A₀ Qm p₀ hp₀ A).hom ⊗ ((transIso A₀ Qm p₀ hp₀ B).hom ⊗
          (transIso A₀ Qm p₀ hp₀ D).hom)) ≫ (Qm.obj A ◁ Qm.toFModuleData.prodMap d3) := by
      rw [← id_tensorHom, ← id_tensorHom, ← tensor_comp, Category.id_comp]
      simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
      rw [← tensor_comp, Category.comp_id]
    rw [← Category.assoc, hL, Category.assoc, ← Category.assoc (Qm.toFModuleData.prodMap d1 ▷ Qm.obj D),
      hq]
    simp only [← Category.assoc]
    rw [associator_naturality]
    simp only [Category.assoc]
    congr 1
    rw [← Category.assoc ((transIso A₀ Qm p₀ hp₀ A).hom ⊗ _), ← hR, Category.assoc]
  face_face {T X Y V} a b c d hab hcb hda := by
    change (transFModuleData A₀ Qm p₀ hp₀).faceMap c ≫ (transFModuleData A₀ Qm p₀ hp₀).faceMap a =
      (transFModuleData A₀ Qm p₀ hp₀).faceMap d ≫ (transFModuleData A₀ Qm p₀ hp₀).faceMap b
    rw [transData_faceMap, transData_faceMap, transData_faceMap, transData_faceMap]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    rw [← Category.assoc (Qm.toFModuleData.faceMap c), Qm.face_face a b c d hab hcb hda,
      Category.assoc]
  prod_face_left {T A B A' T'} d e d' e' he hd := by
    change ((transFModuleData A₀ Qm p₀ hp₀).faceMap e ▷ transObj A₀ Qm (S := S) B) ≫
        (transFModuleData A₀ Qm p₀ hp₀).prodMap d =
      (transFModuleData A₀ Qm p₀ hp₀).prodMap d' ≫ (transFModuleData A₀ Qm p₀ hp₀).faceMap e'
    rw [transData_prodMap, transData_faceMap, transData_prodMap, transData_faceMap]
    have hL : (((transIso A₀ Qm p₀ hp₀ A').hom ≫ Qm.toFModuleData.faceMap e ≫
          (transIso A₀ Qm p₀ hp₀ A).inv) ▷ transObj A₀ Qm (S := S) B) ≫
          ((transIso A₀ Qm p₀ hp₀ A).hom ⊗ (transIso A₀ Qm p₀ hp₀ B).hom) =
        ((transIso A₀ Qm p₀ hp₀ A').hom ⊗ (transIso A₀ Qm p₀ hp₀ B).hom) ≫
          (Qm.toFModuleData.faceMap e ▷ Qm.obj B) := by
      rw [← tensorHom_id, ← tensorHom_id, ← tensor_comp, Category.id_comp]
      simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
      rw [← tensor_comp, Category.comp_id]
    rw [← Category.assoc, hL, Category.assoc, ← Category.assoc (Qm.toFModuleData.faceMap e ▷ Qm.obj B),
      Qm.prod_face_left d e d' e' he hd]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
  prod_face_right {T A B B' T'} d e d' e' hd he := by
    change (transObj A₀ Qm (S := S) A ◁ (transFModuleData A₀ Qm p₀ hp₀).faceMap e) ≫
        (transFModuleData A₀ Qm p₀ hp₀).prodMap d =
      (transFModuleData A₀ Qm p₀ hp₀).prodMap d' ≫ (transFModuleData A₀ Qm p₀ hp₀).faceMap e'
    rw [transData_prodMap, transData_faceMap, transData_prodMap, transData_faceMap]
    have hL : (transObj A₀ Qm (S := S) A ◁ ((transIso A₀ Qm p₀ hp₀ B').hom ≫
          Qm.toFModuleData.faceMap e ≫ (transIso A₀ Qm p₀ hp₀ B).inv)) ≫
          ((transIso A₀ Qm p₀ hp₀ A).hom ⊗ (transIso A₀ Qm p₀ hp₀ B).hom) =
        ((transIso A₀ Qm p₀ hp₀ A).hom ⊗ (transIso A₀ Qm p₀ hp₀ B').hom) ≫
          (Qm.obj A ◁ Qm.toFModuleData.faceMap e) := by
      rw [← id_tensorHom, ← id_tensorHom, ← tensor_comp, Category.id_comp]
      simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
      rw [← tensor_comp, Category.comp_id]
    rw [← Category.assoc, hL, Category.assoc, ← Category.assoc (Qm.obj A ◁ Qm.toFModuleData.faceMap e),
      Qm.prod_face_right d e d' e' hd he]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]

def transFModuleIso : transFModule A₀ Qm p₀ hp₀ ≅ Qm where
  hom :=
    { app := fun t => (transIso A₀ Qm p₀ hp₀ t).hom
      comm_prod := fun t k q hl hr => by
        change ((transIso A₀ Qm p₀ hp₀ _).hom ⊗ (transIso A₀ Qm p₀ hp₀ _).hom) ≫
            Qm.prod t k q hl hr =
          (((transIso A₀ Qm p₀ hp₀ _).hom ⊗ (transIso A₀ Qm p₀ hp₀ _).hom) ≫
            Qm.prod t k q hl hr ≫ (transIso A₀ Qm p₀ hp₀ t).inv) ≫
            (transIso A₀ Qm p₀ hp₀ t).hom
        simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
      comm_face := fun t k h0 hn => by
        change (transIso A₀ Qm p₀ hp₀ _).hom ≫ Qm.face t k h0 hn =
          ((transIso A₀ Qm p₀ hp₀ _).hom ≫ Qm.face t k h0 hn ≫
            (transIso A₀ Qm p₀ hp₀ t).inv) ≫ (transIso A₀ Qm p₀ hp₀ t).hom
        simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id] }
  inv :=
    { app := fun t => (transIso A₀ Qm p₀ hp₀ t).inv
      comm_prod := fun t k q hl hr => by
        change ((transIso A₀ Qm p₀ hp₀ _).inv ⊗ (transIso A₀ Qm p₀ hp₀ _).inv) ≫
            (((transIso A₀ Qm p₀ hp₀ _).hom ⊗ (transIso A₀ Qm p₀ hp₀ _).hom) ≫
              Qm.prod t k q hl hr ≫ (transIso A₀ Qm p₀ hp₀ t).inv) =
          Qm.prod t k q hl hr ≫ (transIso A₀ Qm p₀ hp₀ t).inv
        rw [← Category.assoc, ← tensor_comp, Iso.inv_hom_id, Iso.inv_hom_id, tensor_id,
          Category.id_comp]
      comm_face := fun t k h0 hn => by
        change (transIso A₀ Qm p₀ hp₀ _).inv ≫
            ((transIso A₀ Qm p₀ hp₀ _).hom ≫ Qm.face t k h0 hn ≫
              (transIso A₀ Qm p₀ hp₀ t).inv) =
          Qm.face t k h0 hn ≫ (transIso A₀ Qm p₀ hp₀ t).inv
        rw [← Category.assoc, Iso.inv_hom_id, Category.id_comp] }
  hom_inv_id := FModule.hom_ext fun t => (transIso A₀ Qm p₀ hp₀ t).hom_inv_id
  inv_hom_id := FModule.hom_ext fun t => (transIso A₀ Qm p₀ hp₀ t).inv_hom_id

theorem transObj_pos (t : FlowTriple P) (ht : S t) :
    (transFModule A₀ Qm p₀ hp₀).obj t = A₀.obj t :=
  if_pos ht

theorem transIso_pos (t : FlowTriple P) (ht : S t) :
    (transIso A₀ Qm p₀ hp₀ t).hom ≫ p₀.app t = eqToHom (transObj_pos A₀ Qm p₀ hp₀ t ht) := by
  simp only [transIso, dif_pos ht, Iso.trans_hom, Iso.symm_hom, Category.assoc]
  have hi : (@asIso _ _ _ _ (p₀.app t) (hp₀ t ht)).inv ≫ p₀.app t = 𝟙 (A₀.obj t) :=
    (@asIso _ _ _ _ (p₀.app t) (hp₀ t ht)).inv_hom_id
  rw [hi, Category.comp_id]
  rfl

theorem transFModule_prodMap_pos
    (hS_prod : ∀ T A B, ProdDatum T A B → S T → S A ∧ S B)
    {T A B : FlowTriple P} (d : ProdDatum T A B) (hT : S T) :
    (transFModule A₀ Qm p₀ hp₀).toFModuleData.prodMap d =
      (eqToHom (transObj_pos A₀ Qm p₀ hp₀ A (hS_prod T A B d hT).1) ⊗
        eqToHom (transObj_pos A₀ Qm p₀ hp₀ B (hS_prod T A B d hT).2)) ≫
        A₀.toFModuleData.prodMap d ≫ eqToHom (transObj_pos A₀ Qm p₀ hp₀ T hT).symm := by
  have hAB := hS_prod T A B d hT
  rw [show (transFModule A₀ Qm p₀ hp₀).toFModuleData.prodMap d =
        (transFModuleData A₀ Qm p₀ hp₀).prodMap d from rfl, transData_prodMap]
  have hp : Qm.toFModuleData.prodMap d ≫ p₀.app T =
      (p₀.app A ⊗ p₀.app B) ≫ A₀.toFModuleData.prodMap d := by
    obtain ⟨k, q, hl, hr, rfl, rfl⟩ := d
    simp only [FModuleData.prodMap, eqToHom_refl, tensor_id, Category.id_comp]
    exact (p₀.comm_prod T k q hl hr).symm
  have hinvT : (transIso A₀ Qm p₀ hp₀ T).inv =
      p₀.app T ≫ eqToHom (transObj_pos A₀ Qm p₀ hp₀ T hT).symm := by
    simp only [transIso, dif_pos hT, Iso.trans_inv, Iso.symm_inv]
    rfl
  rw [hinvT, ← Category.assoc (Qm.toFModuleData.prodMap d), hp, ← Category.assoc,
    ← Category.assoc, ← tensor_comp, transIso_pos A₀ Qm p₀ hp₀ A hAB.1,
    transIso_pos A₀ Qm p₀ hp₀ B hAB.2, Category.assoc]

theorem transFModule_faceMap_pos
    (hS_face : ∀ T X, FaceDatum T X → S T → S X)
    {T X : FlowTriple P} (d : FaceDatum T X) (hT : S T) :
    (transFModule A₀ Qm p₀ hp₀).toFModuleData.faceMap d =
      eqToHom (transObj_pos A₀ Qm p₀ hp₀ X (hS_face T X d hT)) ≫
        A₀.toFModuleData.faceMap d ≫ eqToHom (transObj_pos A₀ Qm p₀ hp₀ T hT).symm := by
  have hX := hS_face T X d hT
  rw [show (transFModule A₀ Qm p₀ hp₀).toFModuleData.faceMap d =
        (transFModuleData A₀ Qm p₀ hp₀).faceMap d from rfl, transData_faceMap]
  have hp : Qm.toFModuleData.faceMap d ≫ p₀.app T = p₀.app X ≫ A₀.toFModuleData.faceMap d := by
    obtain ⟨k, h0, hn, rfl⟩ := d
    simp only [FModuleData.faceMap, eqToHom_refl, Category.id_comp]
    exact (p₀.comm_face T k h0 hn).symm
  have hinvT : (transIso A₀ Qm p₀ hp₀ T).inv =
      p₀.app T ≫ eqToHom (transObj_pos A₀ Qm p₀ hp₀ T hT).symm := by
    simp only [transIso, dif_pos hT, Iso.trans_inv, Iso.symm_inv]
    rfl
  rw [hinvT, ← Category.assoc (Qm.toFModuleData.faceMap d), hp, ← Category.assoc,
    ← Category.assoc, transIso_pos A₀ Qm p₀ hp₀ X hX, Category.assoc]

end Transport

/-! ## Relative cofibrant-replacement properties -/

section RelProps

variable (W Q A₀ : FModule (SuperComplex R) P) (π : Q ⟶ W) (π₀ : A₀ ⟶ W)
variable (S : FlowTriple P → Prop)

/-- `Q` maps globally to `A₀` via `p₀`, which is an isomorphism on `S`, and satisfies
`ReplacementEquations` outside `S`. -/
structure RelReplacementEquations where
  h0 : ∀ u, ¬W.Supp u → IsZero (Q.obj u)
  p₀ : TMor (Reindex.idR P) Q A₀
  hp₀_iso : ∀ u, S u → IsIso (p₀.app u)
  hp₀_π : ∀ u, p₀.app u ≫ π₀.app u = π.app u
  hout : ∀ u (hu : W.Supp u), ¬S u →
    ∃ (_ : HasColimit (replacementBoundary W Q u hu))
      (_ : HasColimit (W.boundaryDiagram u hu))
      (v : replacementBoundary W Q u hu ⟶ W.boundaryDiagram u hu),
      (∀ s : Strata.Boundary W u hu,
        v.app s = (tensorFamMap s.1.1.m fun i => π.app (s.1.1.factor i))) ∧
      ∃ e : Q.obj u ≅ mappingCylinder (replacementDiagonal W Q u hu v),
        e.hom ≫ cylProj _ = π.app u ∧
        ∀ s : Strata.Boundary W u hu,
          Q.compose s.1.1 ≫ e.hom =
            colimit.ι (replacementBoundary W Q u hu) s ≫ cylIncl _

variable {W Q A₀ π π₀ S}

def RelReplacementEquations.hS_iso (he : RelReplacementEquations W Q A₀ π π₀ S)
    (u : FlowTriple P) (hu : S u) : Q.obj u ≅ A₀.obj u :=
  @asIso _ _ _ _ (he.p₀.app u) (he.hp₀_iso u hu)

/-- Support equivalence on `S` between `Q` and `A₀` under `RelReplacementEquations`. -/
theorem supp_S_iff
    (hS_prod : ∀ T A B, ProdDatum T A B → S T → S A ∧ S B)
    (hS_face : ∀ T X, FaceDatum T X → S T → S X)
    (he : RelReplacementEquations W Q A₀ π π₀ S)
    (u : FlowTriple P) (hu : S u) : Q.Supp u ↔ A₀.Supp u := by
  constructor
  · intro h
    have hgen : ∀ v, Q.Supp v → S v → A₀.Supp v := by
      intro v hv
      refine FModule.Supp.minimal Q (fun t => S t → A₀.Supp t) (fun t ht hSt => ?_)
        (fun t k q hl hr a b hSt =>
          have hLR := hS_prod t _ _ (ProdDatum.self t k q hl hr) hSt
          FModule.Supp.prod t k q hl hr (a hLR.1) (b hLR.2))
        (fun t k h0 hn a hSt =>
          FModule.Supp.face t k h0 hn (a (hS_face t _ (FaceDatum.self t k h0 hn) hSt))) v hv
      refine FModule.Supp.nonzero t fun hi => ht ?_
      have h0 : IsZero (A₀.obj t) := (IsZero.iff_id_eq_zero _).mpr (hi.some.hom_ext _ _)
      exact ⟨(h0.of_iso (he.hS_iso t hSt)).isInitial⟩
    exact hgen u h hu
  · intro h
    have hgen : ∀ v, A₀.Supp v → S v → Q.Supp v := by
      intro v hv
      refine FModule.Supp.minimal A₀ (fun t => S t → Q.Supp t) (fun t ht hSt => ?_)
        (fun t k q hl hr a b hSt =>
          have hLR := hS_prod t _ _ (ProdDatum.self t k q hl hr) hSt
          FModule.Supp.prod t k q hl hr (a hLR.1) (b hLR.2))
        (fun t k h0 hn a hSt =>
          FModule.Supp.face t k h0 hn (a (hS_face t _ (FaceDatum.self t k h0 hn) hSt))) v hv
      refine FModule.Supp.nonzero t fun hi => ht ?_
      have h0 : IsZero (Q.obj t) := (IsZero.iff_id_eq_zero _).mpr (hi.some.hom_ext _ _)
      exact ⟨(h0.of_iso (he.hS_iso t hSt).symm).isInitial⟩
    exact hgen u h hu

theorem rel_surj (he : RelReplacementEquations W Q A₀ π π₀ S)
    (hA₀_surj : ∀ u, S u → ∀ i, Function.Surjective ((π₀.app u).f i).hom)
    (u : FlowTriple P) (hu : W.Supp u) (i : ℤ) :
    Function.Surjective (lmap ((π.app u).f i)) := by
  by_cases hSu : S u
  · intro b
    obtain ⟨a, ha⟩ := hA₀_surj u hSu i b
    refine ⟨((he.hS_iso u hSu).inv.f i).hom a, ?_⟩
    have h := congrArg (fun f : Q.obj u ⟶ W.obj u =>
      (f.f i).hom (((he.hS_iso u hSu).inv.f i).hom a)) (he.hp₀_π u).symm
    dsimp only at h
    change ((π.app u).f i).hom (((he.hS_iso u hSu).inv.f i).hom a) = b
    rw [h]
    have h2 : (((he.p₀.app u).f i).hom (((he.hS_iso u hSu).inv.f i).hom a)) = a :=
      congrArg (fun φ : A₀.obj u ⟶ A₀.obj u => (φ.f i).hom a) (he.hS_iso u hSu).inv_hom_id
    show ((π₀.app u).f i).hom (((he.p₀.app u).f i).hom (((he.hS_iso u hSu).inv.f i).hom a)) = b
    rw [h2, ha]
  · obtain ⟨_, _, v, _, e, hp, _⟩ := he.hout u hu hSu
    intro b
    obtain ⟨a, ha⟩ := cylProj_surjective (replacementDiagonal W Q u hu v) i b
    refine ⟨lmap (e.inv.f i) a, ?_⟩
    have h : e.inv ≫ π.app u = cylProj (replacementDiagonal W Q u hu v) := by
      rw [← hp, e.inv_hom_id_assoc]
    have h' := congrArg (fun f : mappingCylinder _ ⟶ W.obj u => lmap (f.f i) a) h
    exact h'.trans ha

theorem rel_supp_eq (he : RelReplacementEquations W Q A₀ π π₀ S)
    (hA₀_surj : ∀ u, S u → ∀ i, Function.Surjective ((π₀.app u).f i).hom)
    (u : FlowTriple P) : Q.Supp u ↔ W.Supp u := by
  constructor
  · intro h
    refine FModule.Supp.minimal Q W.Supp (fun t ht => ?_) (fun t k q hl hr a b =>
      FModule.Supp.prod t k q hl hr a b) (fun t k h0 hn a => FModule.Supp.face t k h0 hn a) u h
    by_contra hc
    exact ht ⟨(he.h0 t hc).isInitial⟩
  · intro h
    refine FModule.Supp.minimal W Q.Supp (fun t ht => ?_) (fun t k q hl hr a b =>
      FModule.Supp.prod t k q hl hr a b) (fun t k h0 hn a => FModule.Supp.face t k h0 hn a) u h
    refine FModule.Supp.nonzero t (fun hi => ht ?_)
    have htW : W.Supp t := FModule.Supp.nonzero t ht
    have hz : IsZero (W.obj t) := by
      rw [IsZero.iff_id_eq_zero]
      refine HomologicalComplex.hom_ext _ _ fun i => ModuleCat.hom_ext (LinearMap.ext fun b => ?_)
      obtain ⟨a, ha⟩ := rel_surj he hA₀_surj t htW i b
      have h0 : a = 0 := by
        have hq : IsZero (Q.obj t) := (IsZero.iff_id_eq_zero _).mpr (hi.some.hom_ext _ _)
        have h1 : 𝟙 (Q.obj t) = 0 := (IsZero.iff_id_eq_zero _).mp hq
        have h2 := congrArg (fun f : Q.obj t ⟶ Q.obj t => (f.f i).hom a) h1
        simpa using h2
      show b = 0
      rw [← ha, h0, map_zero]
    exact ⟨hz.isInitial⟩

/-- Top-stratum latching property on `S`, derived from `A₀`'s boundary cofibration. -/
theorem latch_top_of_S
    (hS_prod : ∀ T A B, ProdDatum T A B → S T → S A ∧ S B)
    (hS_face : ∀ T X, FaceDatum T X → S T → S X)
    (hS_fac : ∀ {t : FlowTriple P} (v : FlowFactors t), S t → ∀ i, S (v.factor i))
    (he : RelReplacementEquations W Q A₀ π π₀ S)
    (hsupp : ∀ u, Q.Supp u ↔ W.Supp u)
    (hA₀_bd : ∀ u (hSu : S u) (h : A₀.Supp u) [HasColimit (A₀.boundaryDiagram u h)],
      IsCofibration R (A₀.boundaryMap u h))
    (u : FlowTriple P) (hu : W.Supp u) (hSu : S u) [Finite (Strata W u)] (n : ℤ) :
    Latch (qFunctor W Q u ⋙ HomologicalComplex.eval _ _ n) (Strata.top W u hu) := by
  have hQu : Q.Supp u := (hsupp u).mpr hu
  have hA₀u : A₀.Supp u := (supp_S_iff hS_prod hS_face he u hSu).mp hQu
  haveI : Finite (Strata A₀ u) := by
    let f : Strata A₀ u → Strata W u := fun s =>
      ⟨s.1, fun i => (hsupp _).mp
        ((supp_S_iff hS_prod hS_face he _ (hS_fac s.1 hSu i)).mpr (s.2 i))⟩
    exact Finite.of_injective f fun a b h =>
      Subtype.ext (congrArg (Subtype.val : Strata W u → FlowFactors u) h)
  haveI : HasColimit (A₀.boundaryDiagram u hA₀u) :=
    hasColimit_boundaryDiagram_of_finite A₀ u hA₀u inferInstance
  let D := A₀.boundaryDiagram u hA₀u
  have hD := isColimitOfPreserves (HomologicalComplex.eval (ModuleCat.{0} R) (ComplexShape.up ℤ) n)
    (colimit.isColimit D)
  have hWordIso : ∀ (v : FlowFactors u), IsIso (word he.p₀ v : Q.tensorFactors v ⟶ A₀.tensorFactors v) :=
    fun v => isIso_word he.p₀ v (fun i => he.hp₀_iso (v.factor i) (hS_fac v hSu i))
  let toW : Strata.Boundary A₀ u hA₀u → Strata W u := fun s =>
    ⟨s.1.1, fun i => (hsupp _).mp
      ((supp_S_iff hS_prod hS_face he _ (hS_fac s.1.1 hSu i)).mpr (s.1.2 i))⟩
  have htoW_lt : ∀ s : Strata.Boundary A₀ u hA₀u, toW s < Strata.top W u hu := fun s =>
    lt_of_le_of_ne (Strata.le_top W u hu (toW s)) fun e => s.2 (Subtype.ext
      (show s.1.1 = FlowFactors.top u from congrArg Subtype.val e))
  intro M N p hp gy f hgy hgf
  let coc : Cocone (D ⋙ HomologicalComplex.eval (ModuleCat.{0} R) (ComplexShape.up ℤ) n) :=
    { pt := M
      ι :=
        { app := fun s =>
            ((@asIso _ _ _ _ (word he.p₀ s.1.1 : Q.tensorFactors s.1.1 ⟶ A₀.tensorFactors s.1.1)
              (hWordIso s.1.1)).inv.f n) ≫ gy (toW s)
          naturality := fun s s' arr => by
            have hle : s.1 ≤ s'.1 := leOfHom arr
            have hleW : toW s ≤ toW s' := hle
            obtain ⟨c⟩ := (Strata.le_iff A₀ s.1 s'.1).mp hle
            have hcomp := word_block he.p₀ c
            have hba : (D.map arr).f n = (A₀.blockArrow c).f n := by
              change (Strata.map (W := A₀) hle).f n = _
              rw [Strata.map_eq hle c]
            have hqmap : ((qFunctor W Q u).map (homOfLE hleW)).f n = (Q.blockArrow c).f n := by
              rw [qFunctor_map W Q u hleW c]
            have h1 : (A₀.blockArrow c).f n ≫
                ((@asIso _ _ _ _ (word he.p₀ s'.1.1 : Q.tensorFactors s'.1.1 ⟶ A₀.tensorFactors s'.1.1)
                  (hWordIso s'.1.1)).inv.f n) =
                ((@asIso _ _ _ _ (word he.p₀ s.1.1 : Q.tensorFactors s.1.1 ⟶ A₀.tensorFactors s.1.1)
                  (hWordIso s.1.1)).inv.f n) ≫ (Q.blockArrow c).f n := by
              have hi : (A₀.blockArrow c) ≫
                  (@asIso _ _ _ _ (word he.p₀ s'.1.1 : Q.tensorFactors s'.1.1 ⟶ A₀.tensorFactors s'.1.1)
                    (hWordIso s'.1.1)).inv =
                  (@asIso _ _ _ _ (word he.p₀ s.1.1 : Q.tensorFactors s.1.1 ⟶ A₀.tensorFactors s.1.1)
                    (hWordIso s.1.1)).inv ≫ (Q.blockArrow c) := by
                rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
                exact hcomp
              exact congrArg (fun φ => φ.f n) hi
            dsimp only [Functor.comp_obj, Functor.comp_map, Functor.const_obj_obj,
              Functor.const_obj_map]
            change (D.map arr).f n ≫ _ = _
            rw [Category.comp_id, hba, ← Category.assoc, h1, Category.assoc, ← hqmap]
            exact congrArg _ (hgy (toW s) (toW s') hleW (htoW_lt s')) } }
  let gColim : (colimit D).X n ⟶ M := hD.desc coc
  have hfac : ∀ s : Strata.Boundary A₀ u hA₀u, (colimit.ι D s).f n ≫ gColim = coc.ι.app s :=
    fun s => hD.fac coc s
  let fA : (A₀.obj u).X n ⟶ N := ((he.hS_iso u hSu).inv.f n) ≫ ((topIso Q u).inv.f n) ≫ f
  have hcomm : gColim ≫ p = (A₀.boundaryMap u hA₀u).f n ≫ fA := by
    refine hD.hom_ext fun s => ?_
    change (colimit.ι D s).f n ≫ gColim ≫ p = (colimit.ι D s).f n ≫ (A₀.boundaryMap u hA₀u).f n ≫ fA
    rw [← Category.assoc, hfac s, Category.assoc, hgf (toW s) (htoW_lt s)]
    rw [← Category.assoc ((colimit.ι D s).f n), ← HomologicalComplex.comp_f, A₀.ι_boundaryMap]
    obtain ⟨d⟩ := (FlowFactors.le_def s.1.1 (FlowFactors.top u)).mp (FlowFactors.le_top s.1.1)
    have hqmap : (qFunctor W Q u).map (homOfLE (htoW_lt s).le) = Q.blockArrow d :=
      qFunctor_map W Q u (htoW_lt s).le d
    have htopQ : Q.blockArrow d ≫ (topIso Q u).hom = Q.compose s.1.1 := by
      rw [topIso_hom]; exact (Q.blockArrow_laws d).1
    have hcomp := word_compose he.p₀ s.1.1
    have hrel : A₀.compose s.1.1 ≫ (he.hS_iso u hSu).inv ≫ (topIso Q u).inv =
        (@asIso _ _ _ _ (word he.p₀ s.1.1 : Q.tensorFactors s.1.1 ⟶ A₀.tensorFactors s.1.1)
          (hWordIso s.1.1)).inv ≫ Q.blockArrow d := by
      rw [← Category.assoc, Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp, ← Category.assoc,
        Iso.comp_inv_eq, htopQ]
      exact hcomp
    change ((@asIso _ _ _ _ (word he.p₀ s.1.1 : Q.tensorFactors s.1.1 ⟶ A₀.tensorFactors s.1.1)
        (hWordIso s.1.1)).inv.f n) ≫ (((qFunctor W Q u).map (homOfLE (htoW_lt s).le)).f n ≫ f) =
      (A₀.compose s.1.1).f n ≫ ((he.hS_iso u hSu).inv.f n ≫ (topIso Q u).inv.f n ≫ f)
    rw [hqmap, ← Category.assoc, ← Category.assoc, ← Category.assoc]
    congr 1
    have hreln := congrArg (fun φ => φ.f n) hrel
    simpa only [HomologicalComplex.comp_f, Category.assoc] using hreln.symm
  obtain ⟨kA, hkA1, hkA2⟩ := flowCofibration_lifting ((A₀.boundaryMap u hA₀u).f n)
    (hA₀_bd u hSu hA₀u n) p hp gColim fA hcomm
  let k : (Q.tensorFactors (FlowFactors.top u)).X n ⟶ M :=
    (topIso Q u).hom.f n ≫ (he.hS_iso u hSu).hom.f n ≫ kA
  refine ⟨k, fun y hy => ?_, ?_⟩
  · have hyA : ∀ i, A₀.Supp (y.1.factor i) := fun i =>
      (supp_S_iff hS_prod hS_face he _ (hS_fac y.1 hSu i)).mp ((hsupp _).mpr (y.2 i))
    let s : Strata.Boundary A₀ u hA₀u := ⟨⟨y.1, hyA⟩, fun e => ne_of_lt hy (Subtype.ext
      (show y.1 = FlowFactors.top u from congrArg Subtype.val e))⟩
    have hsy : toW s = y := Subtype.ext rfl
    obtain ⟨d⟩ := (FlowFactors.le_def y.1 (FlowFactors.top u)).mp (FlowFactors.le_top y.1)
    have hqmap : (qFunctor W Q u).map (homOfLE hy.le) = Q.blockArrow d :=
      qFunctor_map W Q u hy.le d
    have htopQ : Q.blockArrow d ≫ (topIso Q u).hom = Q.compose y.1 := by
      rw [topIso_hom]; exact (Q.blockArrow_laws d).1
    have hcomp := word_compose he.p₀ y.1
    change ((qFunctor W Q u).map (homOfLE hy.le)).f n ≫
        ((topIso Q u).hom.f n ≫ (he.hS_iso u hSu).hom.f n ≫ kA) = gy y
    rw [hqmap, ← Category.assoc, ← Category.assoc, ← HomologicalComplex.comp_f, htopQ,
      ← HomologicalComplex.comp_f]
    have hwc : Q.compose y.1 ≫ (he.hS_iso u hSu).hom =
        (word he.p₀ y.1 : Q.tensorFactors y.1 ⟶ A₀.tensorFactors y.1) ≫ A₀.compose y.1 :=
      hcomp.symm
    rw [hwc, HomologicalComplex.comp_f, Category.assoc]
    have hi : (A₀.compose y.1).f n = (colimit.ι D s).f n ≫ (A₀.boundaryMap u hA₀u).f n := by
      rw [← HomologicalComplex.comp_f, A₀.ι_boundaryMap]
    rw [hi, Category.assoc, hkA1, hfac s]
    dsimp only [coc]
    rw [← Category.assoc, ← HomologicalComplex.comp_f]
    have hcancel : (word he.p₀ y.1 : Q.tensorFactors y.1 ⟶ A₀.tensorFactors y.1) ≫
        (@asIso _ _ _ _ (word he.p₀ s.1.1 : Q.tensorFactors s.1.1 ⟶ A₀.tensorFactors s.1.1)
          (hWordIso s.1.1)).inv = 𝟙 (Q.tensorFactors y.1) :=
      (@asIso _ _ _ _ (word he.p₀ y.1 : Q.tensorFactors y.1 ⟶ A₀.tensorFactors y.1)
        (hWordIso y.1)).hom_inv_id
    rw [hcancel, HomologicalComplex.id_f]
    exact Category.id_comp (gy y)
  · change ((topIso Q u).hom.f n ≫ (he.hS_iso u hSu).hom.f n ≫ kA) ≫ p = f
    rw [Category.assoc, Category.assoc, hkA2]
    dsimp only [fA]
    have h1 : (he.hS_iso u hSu).hom.f n ≫ (he.hS_iso u hSu).inv.f n = 𝟙 _ := by
      rw [← HomologicalComplex.comp_f, Iso.hom_inv_id, HomologicalComplex.id_f]
    have h2 : (topIso Q u).hom.f n ≫ (topIso Q u).inv.f n = 𝟙 _ := by
      rw [← HomologicalComplex.comp_f, Iso.hom_inv_id, HomologicalComplex.id_f]
    rw [← Category.assoc ((he.hS_iso u hSu).hom.f n), h1, Category.id_comp,
      ← Category.assoc ((topIso Q u).hom.f n), h2, Category.id_comp]

theorem latch_top_of_not_S (hW : W.ReplacementInput)
    (he : RelReplacementEquations W Q A₀ π π₀ S)
    (u : FlowTriple P) (hu : W.Supp u) (hnu : ¬S u) [Finite (Strata W u)]
    (hlow : ∀ x : Strata W u, x ≠ Strata.top W u hu → ∀ n,
      Latch (qFunctor W Q u ⋙ HomologicalComplex.eval _ _ n) x) (n : ℤ) :
    Latch (qFunctor W Q u ⋙ HomologicalComplex.eval _ _ n) (Strata.top W u hu) := by
  obtain ⟨h1, h2, v, _, e, _, hcomp⟩ := he.hout u hu hnu
  haveI := h1; haveI := h2
  let D := replacementBoundary W Q u hu
  have hD := isColimitOfPreserves (HomologicalComplex.eval (ModuleCat.{0} R) (ComplexShape.up ℤ) n)
    (colimit.isColimit D)
  have hK : Cofibrant R (colimit D) := boundary_colimit_cofibrant W Q u hu hlow
  have hne : ∀ y : Strata W u, y < Strata.top W u hu → y ≠ Strata.top W u hu :=
    fun _ h => ne_of_lt h
  refine latch_of_cylinder (qFunctor W Q u) (Strata.top W u hu)
    (replacementDiagonal W Q u hu v) hK (hW.1 u) (topIso Q u ≪≫ e :)
    (fun y h => (colimit.ι D ⟨y, hne y h⟩ :)) (fun y h => ?_) n ?_ ?_
  · obtain ⟨d⟩ := (FlowFactors.le_def _ _).mp (FlowFactors.le_top y.1)
    have hm : (qFunctor W Q u).map (homOfLE h.le) = Q.blockArrow d :=
      qFunctor_map W Q u h.le d
    have hb : Q.blockArrow d ≫ (topIso Q u).hom = Q.compose y.1 := by
      rw [topIso_hom]; exact (Q.blockArrow_laws d).1
    rw [hm, Iso.trans_hom, ← Category.assoc]
    exact (congrArg (fun f => f ≫ e.hom) hb).trans (hcomp ⟨y, hne y h⟩)
  · intro M gy hg
    refine ⟨hD.desc
      { pt := M
        ι :=
          { app := fun s => gy s.1
            naturality := fun a b f =>
              (hg a.1 b.1 (leOfHom f) (boundary_lt W u hu b)).trans (Category.comp_id _).symm } },
      fun y h => hD.fac _ ⟨y, hne y h⟩⟩
  · intro M a b h
    refine hD.hom_ext fun s => h s.1 (boundary_lt W u hu s)

theorem rel_qLatch
    (hS_prod : ∀ T A B, ProdDatum T A B → S T → S A ∧ S B)
    (hS_face : ∀ T X, FaceDatum T X → S T → S X)
    (hS_fac : ∀ {t : FlowTriple P} (v : FlowFactors t), S t → ∀ i, S (v.factor i))
    (hW : W.ReplacementInput)
    (he : RelReplacementEquations W Q A₀ π π₀ S)
    (hsupp : ∀ u, Q.Supp u ↔ W.Supp u)
    (hA₀_bd : ∀ u (hSu : S u) (h : A₀.Supp u) [HasColimit (A₀.boundaryDiagram u h)],
      IsCofibration R (A₀.boundaryMap u h)) :
    ∀ u, W.Supp u → QLatch W Q u := by
  obtain ⟨wf, _⟩ := replacementOrder W hW
  intro u
  induction u using wf.induction with
  | h u ih =>
    intro hu x n
    haveI := hW.2 u
    have hlow : ∀ x : Strata W u, x ≠ Strata.top W u hu → ∀ n,
        Latch (qFunctor W Q u ⋙ HomologicalComplex.eval _ _ n) x :=
      fun x hx n => latch_low W Q u hu hW.2 ih x hx n
    by_cases hx : x = Strata.top W u hu
    · subst hx
      by_cases hSu : S u
      · exact latch_top_of_S hS_prod hS_face hS_fac he hsupp hA₀_bd u hu hSu n
      · exact latch_top_of_not_S hW he u hu hSu hlow n
    · exact hlow x hx n

theorem rel_boundary_isCofibration (hW : W.ReplacementInput)
    (hL : ∀ u, W.Supp u → QLatch W Q u) (hsupp : ∀ u, Q.Supp u ↔ W.Supp u)
    (t : FlowTriple P) (h : Q.Supp t) [HasColimit (Q.boundaryDiagram t h)] :
    IsCofibration R (Q.boundaryMap t h) := by
  have ht : W.Supp t := (hsupp t).mp h
  haveI := hW.2 t
  intro n
  refine flowCofibration_of_lifting _ (fun M N p hp g f hgf => ?_)
  let D := Q.boundaryDiagram t h
  have hD := isColimitOfPreserves
    (HomologicalComplex.eval (ModuleCat.{0} R) (ComplexShape.up ℤ) n) (colimit.isColimit D)
  let toQ : ∀ y : Strata W t, y ≠ Strata.top W t ht → Strata.Boundary Q t h := fun y hy =>
    ⟨⟨y.1, fun i => (hsupp _).mpr (y.2 i)⟩, fun e => hy (Subtype.ext
      (show y.1 = FlowFactors.top t from congrArg Subtype.val e))⟩
  let gy : ∀ y : Strata W t,
      (qFunctor W Q t ⋙ HomologicalComplex.eval _ _ n).obj y ⟶ M := fun y =>
    if hy : y ≠ Strata.top W t ht then
      ((colimit.ι D (toQ y hy)).f n ≫ (ModuleCat.ofHom g : (colimit D).X n ⟶ M) :)
    else 0
  have hι : ∀ s : Strata.Boundary Q t h, (colimit.ι D s).f n ≫ (Q.boundaryMap t h).f n =
      (Q.compose s.1.1).f n := fun s => by
    rw [← HomologicalComplex.comp_f, Q.ι_boundaryMap]
  have hgf' : (ModuleCat.ofHom g : (colimit D).X n ⟶ M) ≫ p =
      (Q.boundaryMap t h).f n ≫ (ModuleCat.ofHom f : (Q.obj t).X n ⟶ N) :=
    ModuleCat.hom_ext hgf
  have hmap : ∀ (y : Strata W t) (d : Coarsens y.1 (FlowFactors.top t)),
      (Q.blockArrow d).f n ≫ (topIso Q t).hom.f n = (Q.compose y.1).f n := fun y d => by
    rw [← HomologicalComplex.comp_f, topIso_hom, (Q.blockArrow_laws d).1]
  obtain ⟨k0, k1, k2⟩ := hL t ht (Strata.top W t ht) n M N p hp gy
    ((topIso Q t).hom.f n ≫ (ModuleCat.ofHom f : (Q.obj t).X n ⟶ N))
    (fun y z hyz hz => by
      have hz' : z ≠ Strata.top W t ht := ne_of_lt hz
      have hy' : y ≠ Strata.top W t ht := fun e => hz' (le_antisymm (Strata.le_top W t ht z) (e ▸ hyz))
      change (((qFunctor W Q t).map (homOfLE hyz)).f n) ≫ gy z = gy y
      simp only [gy, dif_pos hz', dif_pos hy']
      obtain ⟨c⟩ := (Strata.le_iff W y z).mp hyz
      have h1 : (qFunctor W Q t).map (homOfLE hyz) = Q.blockArrow c := qFunctor_map W Q t hyz c
      have h2 : D.map (homOfLE (show (toQ y hy').1 ≤ (toQ z hz').1 from hyz)) = Q.blockArrow c :=
        Strata.map_eq (W := Q) (show (toQ y hy').1 ≤ (toQ z hz').1 from hyz) c
      have h3 := colimit.w D (homOfLE (show (toQ y hy').1 ≤ (toQ z hz').1 from hyz))
      rw [h1, ← Category.assoc, ← h2, ← HomologicalComplex.comp_f, h3])
    (fun y hy => by
      have hy' : y ≠ Strata.top W t ht := ne_of_lt hy
      simp only [gy, dif_pos hy']
      obtain ⟨d⟩ := (FlowFactors.le_def _ _).mp (FlowFactors.le_top y.1)
      have hm : (qFunctor W Q t).map (homOfLE hy.le) = Q.blockArrow d :=
        qFunctor_map W Q t hy.le d
      change ((colimit.ι D (toQ y hy')).f n ≫ (ModuleCat.ofHom g : (colimit D).X n ⟶ M)) ≫ p =
        (((qFunctor W Q t).map (homOfLE hy.le)).f n) ≫
          ((topIso Q t).hom.f n ≫ (ModuleCat.ofHom f : (Q.obj t).X n ⟶ N))
      rw [hm, Category.assoc, hgf', ← Category.assoc, hι (toQ y hy'), ← Category.assoc]
      exact (congrArg (fun a => a ≫ (ModuleCat.ofHom f : (Q.obj t).X n ⟶ N)) (hmap y d)).symm)
  have htinv : (topIso Q t).inv.f n ≫ (topIso Q t).hom.f n = 𝟙 _ := by
    rw [← HomologicalComplex.comp_f, Iso.inv_hom_id, HomologicalComplex.id_f]
  let k : (Q.obj t).X n ⟶ M := (topIso Q t).inv.f n ≫ k0
  have hk1 : (Q.boundaryMap t h).f n ≫ k = (ModuleCat.ofHom g : (colimit D).X n ⟶ M) := by
    refine hD.hom_ext fun s => ?_
    have hs : ∀ i, W.Supp (s.1.1.factor i) := fun i => (hsupp _).mp (s.1.2 i)
    let y : Strata W t := ⟨s.1.1, hs⟩
    have hy' : y ≠ Strata.top W t ht := fun e => s.2 (Subtype.ext
      (show s.1.1 = FlowFactors.top t from congrArg Subtype.val e))
    have hy : y < Strata.top W t ht := lt_of_le_of_ne (Strata.le_top W t ht y) hy'
    have hsy : toQ y hy' = s := rfl
    obtain ⟨d⟩ := (FlowFactors.le_def _ _).mp (FlowFactors.le_top y.1)
    have hm : (qFunctor W Q t).map (homOfLE hy.le) = Q.blockArrow d :=
      qFunctor_map W Q t hy.le d
    have hk := k1 y hy
    change (((qFunctor W Q t).map (homOfLE hy.le)).f n) ≫ k0 = gy y at hk
    rw [hm] at hk
    simp only [gy, dif_pos hy', hsy] at hk
    show (colimit.ι D s).f n ≫ (Q.boundaryMap t h).f n ≫ k =
      (colimit.ι D s).f n ≫ (ModuleCat.ofHom g : (colimit D).X n ⟶ M)
    refine (Category.assoc _ _ _).symm.trans ?_
    rw [hι s]
    refine (congrArg (fun a => a ≫ k) (hmap y d)).symm.trans ?_
    show ((Q.blockArrow d).f n ≫ (topIso Q t).hom.f n) ≫ (topIso Q t).inv.f n ≫ k0 = _
    have hinv : (topIso Q t).hom.f n ≫ (topIso Q t).inv.f n = 𝟙 _ := by
      rw [← HomologicalComplex.comp_f, Iso.hom_inv_id, HomologicalComplex.id_f]
    rw [Category.assoc, ← Category.assoc ((topIso Q t).hom.f n), hinv]
    exact (congrArg (fun a => (Q.blockArrow d).f n ≫ a) (Category.id_comp k0)).trans hk
  have hk2 : k ≫ p = (ModuleCat.ofHom f : (Q.obj t).X n ⟶ N) := by
    show ((topIso Q t).inv.f n ≫ k0) ≫ p = _
    rw [Category.assoc, k2, ← Category.assoc, htinv]
    exact Category.id_comp _
  exact ⟨k.hom, congrArg ModuleCat.Hom.hom hk1, congrArg ModuleCat.Hom.hom hk2⟩

def rel_cofibrantReplacement
    (hS_prod : ∀ T A B, ProdDatum T A B → S T → S A ∧ S B)
    (hS_face : ∀ T X, FaceDatum T X → S T → S X)
    (hS_fac : ∀ {t : FlowTriple P} (v : FlowFactors t), S t → ∀ i, S (v.factor i))
    (hW : W.ReplacementInput)
    (he : RelReplacementEquations W Q A₀ π π₀ S)
    (hA₀_cof : ∀ u, S u → Cofibrant R (A₀.obj u))
    (hA₀_bd : ∀ u (hSu : S u) (h : A₀.Supp u) [HasColimit (A₀.boundaryDiagram u h)],
      IsCofibration R (A₀.boundaryMap u h))
    (hA₀_surj : ∀ u, S u → ∀ i, Function.Surjective ((π₀.app u).f i).hom)
    (hA₀_qis : ∀ u, S u → ∀ i, IsIso ((Hf R i).map (π₀.app u)))
    (hA₀_cyl : ∀ u, S u → ∃ K : SuperComplex R, Cofibrant R K ∧
      ∃ (g : K ⟶ W.obj u) (e : A₀.obj u ≅ mappingCylinder g), e.hom ≫ cylProj g = π₀.app u) :
    W.CofibrantReplacement := by
  have hsupp := rel_supp_eq he hA₀_surj
  have hL := rel_qLatch hS_prod hS_face hS_fac hW he hsupp hA₀_bd
  have hK : ∀ (u : FlowTriple P) (hu : W.Supp u)
      [HasColimit (replacementBoundary W Q u hu)],
      Cofibrant R (colimit (replacementBoundary W Q u hu)) := by
    intro u hu _
    haveI := hW.2 u
    exact boundary_colimit_cofibrant W Q u hu (fun x _ n => hL u hu x n)
  have hqc : Q.IsCofibrant :=
    { obj := fun u i => by
        by_cases hSu : S u
        · haveI := hA₀_cof u hSu i
          let f : (A₀.obj u).X i ≃ₗ[R] (Q.obj u).X i :=
            ((HomologicalComplex.eval _ _ i).mapIso (he.hS_iso u hSu).symm).toLinearEquiv
          exact Module.Projective.of_equiv f
        · by_cases hu : W.Supp u
          · obtain ⟨h1, h2, v, _, e, _, _⟩ := he.hout u hu hSu
            haveI := h1; haveI := h2
            haveI := projective_cylinder (replacementDiagonal W Q u hu v) (hK u hu) (hW.1 u) i
            let f : (mappingCylinder (replacementDiagonal W Q u hu v)).X i ≃ₗ[R] (Q.obj u).X i :=
              ((HomologicalComplex.eval _ _ i).mapIso e.symm).toLinearEquiv
            exact Module.Projective.of_equiv f
          · have hz : IsZero ((Q.obj u).X i) :=
              (HomologicalComplex.eval (ModuleCat.{0} R) (ComplexShape.up ℤ) i).map_isZero
                (he.h0 u hu)
            haveI := subsingleton_of_zero _ hz
            exact inferInstance
      boundary := fun t h _ => rel_boundary_isCofibration hW hL hsupp t h }
  refine ⟨Q, hqc, π, fun u i => ?_, fun u i => ?_, hsupp, fun u => ?_⟩
  · by_cases hu : W.Supp u
    · exact rel_surj he hA₀_surj u hu i
    · have hz : IsZero ((W.obj u).X i) :=
        (HomologicalComplex.eval (ModuleCat.{0} R) (ComplexShape.up ℤ) i).map_isZero
          (isZero_of_not_supp W u hu)
      haveI := subsingleton_of_zero _ hz
      exact fun b => ⟨0, Subsingleton.elim _ _⟩
  · by_cases hSu : S u
    · have hpi : π.app u = (he.hS_iso u hSu).hom ≫ π₀.app u := (he.hp₀_π u).symm
      haveI := hA₀_qis u hSu i
      rw [hpi, Functor.map_comp]
      infer_instance
    · by_cases hu : W.Supp u
      · obtain ⟨_, _, v, _, e, hp, _⟩ := he.hout u hu hSu
        haveI := cylProj_isIso (replacementDiagonal W Q u hu v) i
        rw [← hp, Functor.map_comp]
        infer_instance
      · exact ⟨⟨0, ((Hf R i).map_isZero (he.h0 u hu)).eq_of_src _ _,
          ((Hf R i).map_isZero (isZero_of_not_supp W u hu)).eq_of_src _ _⟩⟩
  · by_cases hSu : S u
    · obtain ⟨K, hKc, g, e, heq⟩ := hA₀_cyl u hSu
      refine ⟨K, hKc, g, he.hS_iso u hSu ≪≫ e, ?_⟩
      rw [Iso.trans_hom, Category.assoc, heq]
      exact he.hp₀_π u
    · by_cases hu : W.Supp u
      · obtain ⟨h1, h2, v, _, e, hp, _⟩ := he.hout u hu hSu
        haveI := h1; haveI := h2
        exact ⟨_, hK u hu, replacementDiagonal W Q u hu v, e, hp⟩
      · have hQ : IsZero (Q.obj u) := he.h0 u hu
        have hW0 : IsZero (W.obj u) := isZero_of_not_supp W u hu
        have hc : IsZero (mappingCylinder (0 : Q.obj u ⟶ W.obj u)) :=
          ImplicitAtlas.Impl.Full.FA.FundamentalToOneRegression.isZero_mappingCylinder _ hQ hW0
        exact ⟨Q.obj u, hqc.obj u, 0, hQ.iso hc, hQ.eq_of_src _ _⟩

end RelProps

/-! ## Main relative equivariant cofibrant replacement theorem -/

theorem exists_equivariant_rel {H : Type} [Group H]
    (ρ : GeneratorAction Z P H) (W : FModule (SuperComplex R) P)
    (hcof : ∀ t, Cofibrant R (W.obj t)) (hfin : ∀ t, Finite (FModule.Strata W t))
    (act : ∀ (g : H) (t : FlowTriple P), W.obj t ⟶ W.obj (ρ.triple g t))
    (h1 : ∀ t, HEq (act 1 t) (𝟙 (W.obj t)))
    (h2 : ∀ g h t, HEq (act (g * h) t) (act h t ≫ act g (ρ.triple h t)))
    (h3 : ∀ (g : H) (T U : FlowTriple P) (d : FaceDatum T U)
      (d' : FaceDatum (ρ.triple g T) (ρ.triple g U)), d'.k.val = d.k.val →
      W.toFModuleData.faceMap d ≫ act g T = act g U ≫ W.toFModuleData.faceMap d')
    (h4 : ∀ (g : H) (T U V : FlowTriple P) (d : ProdDatum T U V)
      (d' : ProdDatum (ρ.triple g T) (ρ.triple g U) (ρ.triple g V)),
      d'.k.val = d.k.val → HEq d'.q (ρ.act _ g d.q) →
      W.toFModuleData.prodMap d ≫ act g T = (act g U ⊗ act g V) ≫ W.toFModuleData.prodMap d')
    (S : FlowTriple P → Prop)
    (hS_act : ∀ g t, S (ρ.triple g t) ↔ S t)
    (hS_prod : ∀ T A B, ProdDatum T A B → S T → S A ∧ S B)
    (hS_face : ∀ T X, FaceDatum T X → S T → S X)
    (hS_fac : ∀ {t : FlowTriple P} (v : FlowFactors t), S t → ∀ i, S (v.factor i))
    (A₀ : FModule (SuperComplex R) P) (π₀ : A₀ ⟶ W)
    (act₀ : ∀ (g : H) (t : FlowTriple P), A₀.obj t ⟶ A₀.obj (ρ.triple g t))
    (hA₀0 : ∀ t, ¬W.Supp t → IsZero (A₀.obj t))
    (hA₀_out : ∀ t, ¬S t → A₀.obj t = W.obj t)
    (hπ₀_out : ∀ t (ht : ¬S t), π₀.app t = eqToHom (hA₀_out t ht))
    (hA₀_1 : ∀ t, HEq (act₀ 1 t) (𝟙 (A₀.obj t)))
    (hA₀_2 : ∀ g h t, HEq (act₀ (g * h) t) (act₀ h t ≫ act₀ g (ρ.triple h t)))
    (hA₀_3 : ∀ (g : H) (T U : FlowTriple P) (d : FaceDatum T U)
      (d' : FaceDatum (ρ.triple g T) (ρ.triple g U)), d'.k.val = d.k.val →
      A₀.toFModuleData.faceMap d ≫ act₀ g T = act₀ g U ≫ A₀.toFModuleData.faceMap d')
    (hA₀_4 : ∀ (g : H) (T U V : FlowTriple P) (d : ProdDatum T U V)
      (d' : ProdDatum (ρ.triple g T) (ρ.triple g U) (ρ.triple g V)),
      d'.k.val = d.k.val → HEq d'.q (ρ.act _ g d.q) →
      A₀.toFModuleData.prodMap d ≫ act₀ g T = (act₀ g U ⊗ act₀ g V) ≫ A₀.toFModuleData.prodMap d')
    (hA₀_π : ∀ g t, π₀.app t ≫ act g t = act₀ g t ≫ π₀.app (ρ.triple g t))
    (hA₀_cof : ∀ u, S u → Cofibrant R (A₀.obj u))
    (hA₀_bd : ∀ u (hSu : S u) (h : A₀.Supp u) [HasColimit (A₀.boundaryDiagram u h)],
      IsCofibration R (A₀.boundaryMap u h))
    (hA₀_surj : ∀ u, S u → ∀ i, Function.Surjective ((π₀.app u).f i).hom)
    (hA₀_qis : ∀ u, S u → ∀ i, IsIso ((Hf R i).map (π₀.app u)))
    (hA₀_cyl : ∀ u, S u → ∃ K : SuperComplex R, Cofibrant R K ∧
      ∃ (g : K ⟶ W.obj u) (e : A₀.obj u ≅ mappingCylinder g), e.hom ≫ cylProj g = π₀.app u) :
    ∃ (r : FModule.CofibrantReplacement W)
      (act' : ∀ (g : H) (t : FlowTriple P), r.Q.obj t ⟶ r.Q.obj (ρ.triple g t)),
      (∀ t, S t → r.Q.obj t = A₀.obj t) ∧
      (∀ T A B (d : ProdDatum T A B), S T →
        HEq (r.Q.toFModuleData.prodMap d) (A₀.toFModuleData.prodMap d)) ∧
      (∀ T X (d : FaceDatum T X), S T →
        HEq (r.Q.toFModuleData.faceMap d) (A₀.toFModuleData.faceMap d)) ∧
      (∀ t, S t → HEq (r.π.app t) (π₀.app t)) ∧
      (∀ g t, S t → HEq (act' g t) (act₀ g t)) ∧
      (∀ t, HEq (act' 1 t) (𝟙 (r.Q.obj t))) ∧
      (∀ g h t, HEq (act' (g * h) t) (act' h t ≫ act' g (ρ.triple h t))) ∧
      (∀ (g : H) (T U : FlowTriple P) (d : FaceDatum T U)
        (d' : FaceDatum (ρ.triple g T) (ρ.triple g U)), d'.k.val = d.k.val →
        r.Q.toFModuleData.faceMap d ≫ act' g T = act' g U ≫ r.Q.toFModuleData.faceMap d') ∧
      (∀ (g : H) (T U V : FlowTriple P) (d : ProdDatum T U V)
        (d' : ProdDatum (ρ.triple g T) (ρ.triple g U) (ρ.triple g V)),
        d'.k.val = d.k.val → HEq d'.q (ρ.act _ g d.q) →
        r.Q.toFModuleData.prodMap d ≫ act' g T =
          (act' g U ⊗ act' g V) ≫ r.Q.toFModuleData.prodMap d') ∧
      (∀ g t, r.π.app t ≫ act g t = act' g t ≫ r.π.app (ρ.triple g t)) := by
  let π₀T : TMor (Reindex.idR P) A₀ W :=
    { app := fun t => π₀.app t
      prod := fun {T X Y} d => by
        obtain ⟨k, q, hl, hr, rfl, rfl⟩ := d
        simp only [FModuleData.prodMap, eqToHom_refl, tensor_id, Category.id_comp]
        exact (π₀.comm_prod T k q hl hr).symm
      face := fun {T X} d => by
        obtain ⟨k, h0, hn, rfl⟩ := d
        simp only [FModuleData.faceMap, eqToHom_refl, Category.id_comp]
        exact (π₀.comm_face T k h0 hn).symm }
  let τ : H → Reindex P := fun g =>
    ⟨fun z p => ρ.act z g p, ρ.a g, fun z p => ρ.action_act z g p⟩
  have τ_tri : ∀ g t, (τ g).tri t = ρ.triple g t := fun _ _ => rfl
  have τ_one : τ 1 = Reindex.idR P := by
    refine Reindex.ext' (funext fun z => funext fun p => ρ.act_one z p) ?_
    have := ρ.a_hom 1 1; rw [one_mul] at this; change ρ.a 1 = 0; linarith
  have τ_mul : ∀ g h, τ (g * h) = (τ h).comp (τ g) := fun g h =>
    Reindex.ext' (funext fun z => funext fun p => ρ.act_mul z g h p) (ρ.a_hom g h)
  have fd : ∀ g {T U : FlowTriple P} (d : FaceDatum T U)
      (d' : FaceDatum ((τ g).tri T) ((τ g).tri U)), d'.k.val = d.k.val →
      d' = (τ g).faceDatum d := by
    intro g T U d d' hk; obtain ⟨k, h0, hn, e⟩ := d'; obtain rfl : k = d.k := Fin.ext hk; rfl
  have pd : ∀ g {T U V : FlowTriple P} (d : ProdDatum T U V)
      (d' : ProdDatum ((τ g).tri T) ((τ g).tri U) ((τ g).tri V)), d'.k.val = d.k.val →
      HEq d'.q (ρ.act _ g d.q) → d' = (τ g).prodDatum d := by
    intro g T U V d d' hk hq
    obtain ⟨k, q, hl, hr, e1, e2⟩ := d'
    obtain rfl : k = d.k := Fin.ext hk
    obtain rfl : q = (τ g).lab _ d.q := eq_of_heq hq
    rfl
  let ψ : ∀ g, TMor (τ g) W W := fun g =>
    { app := fun t => act g t
      prod := fun {T U V} d => h4 g T U V d ((τ g).prodDatum d) rfl HEq.rfl
      face := fun {T U} d => h3 g T U d ((τ g).faceDatum d) rfl }
  let ψ₀ : ∀ g, TMor (τ g) A₀ A₀ := fun g =>
    { app := fun t => act₀ g t
      prod := fun {T U V} d => hA₀_4 g T U V d ((τ g).prodDatum d) rfl HEq.rfl
      face := fun {T U} d => hA₀_3 g T U d ((τ g).faceDatum d) rfl }
  have hW_act : ∀ g t, W.Supp t → W.Supp ((τ g).tri t) := by
    intro g t ht
    refine FModule.Supp.minimal W (fun t => W.Supp ((τ g).tri t)) (fun t ht => ?_)
      (fun t k q hl hr a b => FModule.Supp.of_prodDatum W
        ((τ g).prodDatum (ProdDatum.self t k q hl hr)) a b)
      (fun t k h0 hn a => FModule.Supp.of_faceDatum W
        ((τ g).faceDatum (FaceDatum.self t k h0 hn)) a) t ht
    refine FModule.Supp.nonzero _ (fun hi => ht ?_)
    have hz : IsZero (W.obj ((τ g).tri t)) :=
      (IsZero.iff_id_eq_zero _).mpr (hi.some.hom_ext _ _)
    have inverse : ∀ (s : FlowTriple P), s = t → ∀ f : W.obj t ⟶ W.obj s,
        HEq f (𝟙 (W.obj t)) → f = 0 → IsZero (W.obj t) := by
      intro s hs f hf h0; subst hs; rw [eq_of_heq hf] at h0; exact (IsZero.iff_id_eq_zero _).mpr h0
    have back : (τ g⁻¹).tri ((τ g).tri t) = t := by
      have e : (τ g).comp (τ g⁻¹) = Reindex.idR P := by rw [← τ_mul, inv_mul_cancel, τ_one]
      exact congrArg (fun σ : Reindex P => σ.tri t) e
    have comp : HEq (act g t ≫ act g⁻¹ (ρ.triple g t)) (𝟙 (W.obj t)) := by
      have h' := h2 g⁻¹ g t; rw [inv_mul_cancel] at h'; exact h'.symm.trans (h1 t)
    have zero : act g t = 0 := hz.eq_of_tgt _ _
    exact ⟨(inverse _ back _ comp (by rw [zero, zero_comp])).isInitial⟩
  have hψ₀ : ∀ g t, (ψ₀ g).app t ≫ π₀T.app ((τ g).tri t) = π₀T.app t ≫ (ψ g).app t := fun g t =>
    (hA₀_π g t).symm
  let Qm := QmRel S W A₀ π₀T hA₀0 hA₀_out hπ₀_out
  let p₀ : Qm ⟶ A₀ := (qProjRel S W A₀ π₀T hA₀0 hA₀_out hπ₀_out 0).toHom
  have hp₀ : ∀ t, S t → IsIso (p₀.app t) := fun t ht =>
    isIso_qProjRel_zero_pos S W A₀ π₀T hA₀0 hA₀_out hπ₀_out t ht
  let Q := transFModule (S := S) A₀ Qm p₀ hp₀
  let isoQ : Q ≅ Qm := transFModuleIso (S := S) A₀ Qm p₀ hp₀
  let πQ : Q ⟶ W := isoQ.hom ≫ (qπRel S W A₀ π₀T hA₀0 hA₀_out hπ₀_out).toHom
  let p₀Q : TMor (Reindex.idR P) Q A₀ :=
    { app := fun t => (isoQ.hom ≫ p₀).app t
      prod := fun {T X Y} d => by
        obtain ⟨k, q, hl, hr, rfl, rfl⟩ := d
        simp only [FModuleData.prodMap, eqToHom_refl, tensor_id, Category.id_comp]
        exact ((isoQ.hom ≫ p₀).comm_prod T k q hl hr).symm
      face := fun {T X} d => by
        obtain ⟨k, h0, hn, rfl⟩ := d
        simp only [FModuleData.faceMap, eqToHom_refl, Category.id_comp]
        exact ((isoQ.hom ≫ p₀).comm_face T k h0 hn).symm }
  have hw : W.ReplacementInput := ⟨hcof, hfin⟩
  have heQm := relEquations S W A₀ π₀T hA₀0 hA₀_out hπ₀_out hw
  -- Transport `relEquations` from `Qm` to `Q` along `isoQ`
  have heQ : RelReplacementEquations W Q A₀ πQ π₀ S :=
    { h0 := fun u hu => (heQm.1 u hu).of_iso (transIso A₀ Qm p₀ hp₀ u)
      p₀ := p₀Q
      hp₀_iso := fun u hu => by
        haveI := hp₀ u hu
        change IsIso ((transIso A₀ Qm p₀ hp₀ u).hom ≫ p₀.app u)
        infer_instance
      hp₀_π := fun u => Category.assoc _ _ _
      hout := fun u hu hnu => by
        obtain ⟨h1c, h2c, v, hv, e, hp, hcomp⟩ := heQm.2 u hu hnu
        haveI := h1c; haveI := h2c
        haveI : Finite (Strata W u) := hfin u
        -- Natural isomorphism `replacementBoundary W Q u hu ≅ replacementBoundary W Qm u hu`
        let α : replacementBoundary W Q u hu ≅ replacementBoundary W Qm u hu :=
          NatIso.ofComponents
            (fun s =>
              { hom := tensorFamMap s.1.1.m fun i => (transIso A₀ Qm p₀ hp₀ (s.1.1.factor i)).hom
                inv := tensorFamMap s.1.1.m fun i => (transIso A₀ Qm p₀ hp₀ (s.1.1.factor i)).inv
                hom_inv_id := by
                  rw [ImplicitAtlas.Full.FA.tensorFamMap_comp]
                  exact (congrArg (tensorFamMap s.1.1.m) (funext fun i => Iso.hom_inv_id _)).trans
                    (ImplicitAtlas.Full.FA.tensorFamMap_id _ _)
                inv_hom_id := by
                  rw [ImplicitAtlas.Full.FA.tensorFamMap_comp]
                  exact (congrArg (tensorFamMap s.1.1.m) (funext fun i => Iso.inv_hom_id _)).trans
                    (ImplicitAtlas.Full.FA.tensorFamMap_id _ _) })
            (fun {s s'} f => by
              have le : s.1 ≤ s'.1 := leOfHom f
              obtain ⟨c⟩ := (Strata.le_iff W s.1 s'.1).mp le
              change factorArrow W Q u le ≫ _ = _ ≫ factorArrow W Qm u le
              rw [factorArrow_eq W Q u le c, factorArrow_eq W Qm u le c]
              let φ : TMor (Reindex.idR P) Q Qm :=
                { app := fun t => isoQ.hom.app t
                  prod := fun {T X Y} d => by
                    obtain ⟨k, q, hl, hr, rfl, rfl⟩ := d
                    simp only [FModuleData.prodMap, eqToHom_refl, tensor_id, Category.id_comp]
                    exact (isoQ.hom.comm_prod T k q hl hr).symm
                  face := fun {T X} d => by
                    obtain ⟨k, h0, hn, rfl⟩ := d
                    simp only [FModuleData.faceMap, eqToHom_refl, Category.id_comp]
                    exact (isoQ.hom.comm_face T k h0 hn).symm }
              have hwb := word_block φ c
              rw [word_idR, word_idR] at hwb
              exact hwb.symm)
        haveI : HasColimit (replacementBoundary W Q u hu) := Limits.hasColimitOfIso α
        let vQ : replacementBoundary W Q u hu ⟶ W.boundaryDiagram u hu := α.hom ≫ v
        have hvQ : ∀ s : Strata.Boundary W u hu,
            vQ.app s = tensorFamMap s.1.1.m fun i => πQ.app (s.1.1.factor i) := fun s => by
          change (tensorFamMap s.1.1.m fun i => (transIso A₀ Qm p₀ hp₀ (s.1.1.factor i)).hom) ≫
              v.app s = _
          rw [hv s, ImplicitAtlas.Full.FA.tensorFamMap_comp]
          rfl
        have hdiag : colimMap α.hom ≫ replacementDiagonal W Qm u hu v =
            replacementDiagonal W Q u hu vQ := by
          refine colimit.hom_ext fun s => ?_
          unfold replacementDiagonal
          rw [← Category.assoc, ι_colimMap, Category.assoc, ι_colimMap_assoc, ι_colimMap_assoc]
          rfl
        have hα1 : colimMap α.hom ≫ colimMap α.inv = 𝟙 (colimit (replacementBoundary W Q u hu)) := by
          refine colimit.hom_ext fun s => ?_
          rw [← Category.assoc, ι_colimMap, Category.assoc, ι_colimMap, ← Category.assoc,
            Iso.hom_inv_id_app, Category.id_comp, Category.comp_id]
        have hα2 : colimMap α.inv ≫ colimMap α.hom = 𝟙 (colimit (replacementBoundary W Qm u hu)) := by
          refine colimit.hom_ext fun s => ?_
          rw [← Category.assoc, ι_colimMap, Category.assoc, ι_colimMap, ← Category.assoc,
            Iso.inv_hom_id_app, Category.id_comp, Category.comp_id]
        have hdiag' : colimMap α.inv ≫ replacementDiagonal W Q u hu vQ =
            replacementDiagonal W Qm u hu v ≫ 𝟙 (W.obj u) := by
          rw [Category.comp_id, ← hdiag, ← Category.assoc, hα2, Category.id_comp]
        let cIso : mappingCylinder (replacementDiagonal W Q u hu vQ) ≅
            mappingCylinder (replacementDiagonal W Qm u hu v) :=
          { hom := cylMap (colimMap α.hom) (𝟙 (W.obj u)) (by rw [hdiag, Category.comp_id])
            inv := cylMap (colimMap α.inv) (𝟙 (W.obj u)) hdiag'
            hom_inv_id := by
              refine (cylMap_comp _ _ _ _ _ _
                (by rw [Category.assoc, hdiag', ← Category.assoc, hdiag, Category.comp_id,
                      Category.comp_id, Category.comp_id])).trans ?_
              refine (cylMap_congr hα1 (Category.id_comp _) _ (by rw [Category.id_comp, Category.comp_id])).trans ?_
              exact cylMap_id _
            inv_hom_id := by
              refine (cylMap_comp _ _ _ _ _ _
                (by rw [Category.assoc, hdiag, hdiag', Category.comp_id,
                      Category.comp_id, Category.comp_id])).trans ?_
              refine (cylMap_congr hα2 (Category.id_comp _) _ (by rw [Category.id_comp, Category.comp_id])).trans ?_
              exact cylMap_id _ }
        let eQ : Q.obj u ≅ mappingCylinder (replacementDiagonal W Q u hu vQ) :=
          transIso A₀ Qm p₀ hp₀ u ≪≫ e ≪≫ cIso.symm
        refine ⟨inferInstance, inferInstance, vQ, hvQ, eQ, ?_, ?_⟩
        · change (transIso A₀ Qm p₀ hp₀ u).hom ≫ e.hom ≫ cIso.inv ≫ cylProj _ = _
          have hcp : cIso.inv ≫ cylProj _ = cylProj _ ≫ 𝟙 (W.obj u) :=
            cylMap_cylProj (colimMap α.inv) (𝟙 (W.obj u)) hdiag'
          rw [hcp, Category.comp_id, hp]
          rfl
        · intro s
          let φ : TMor (Reindex.idR P) Q Qm :=
            { app := fun t => isoQ.hom.app t
              prod := fun {T X Y} d => by
                obtain ⟨k, q, hl, hr, rfl, rfl⟩ := d
                simp only [FModuleData.prodMap, eqToHom_refl, tensor_id, Category.id_comp]
                exact (isoQ.hom.comm_prod T k q hl hr).symm
              face := fun {T X} d => by
                obtain ⟨k, h0, hn, rfl⟩ := d
                simp only [FModuleData.faceMap, eqToHom_refl, Category.id_comp]
                exact (isoQ.hom.comm_face T k h0 hn).symm }
          have hwc : Q.compose s.1.1 ≫ (transIso A₀ Qm p₀ hp₀ u).hom =
              α.hom.app s ≫ Qm.compose s.1.1 := by
            have h := word_compose φ s.1.1
            rw [word_idR] at h
            exact h.symm
          change Q.compose s.1.1 ≫ (transIso A₀ Qm p₀ hp₀ u).hom ≫ e.hom ≫ cIso.inv =
            colimit.ι (replacementBoundary W Q u hu) s ≫ cylIncl _
          rw [← Category.assoc, hwc, Category.assoc, ← Category.assoc (Qm.compose s.1.1),
            hcomp s, Category.assoc, cylIncl_cylMap, ← Category.assoc, ← Category.assoc]
          congr 1
          have hi := ι_colimMap α.inv s
          have h1 : α.hom.app s ≫ colimit.ι (replacementBoundary W Qm u hu) s ≫ colimMap α.inv =
              α.hom.app s ≫ α.inv.app s ≫ colimit.ι (replacementBoundary W Q u hu) s := by
            rw [hi]
          simpa only [Category.assoc, Iso.hom_inv_id_app_assoc] using h1 }
  let r : FModule.CofibrantReplacement W :=
    rel_cofibrantReplacement hS_prod hS_face hS_fac hw heQ
      hA₀_cof hA₀_bd hA₀_surj hA₀_qis hA₀_cyl
  have hrQ : r.Q = Q := rfl
  have hrπ : r.π = πQ := rfl
  let actQm : ∀ g, TMor (τ g) Qm Qm := fun g =>
    relActQ S W A₀ π₀T hA₀0 hA₀_out hπ₀_out (hS_act g) (hW_act g) (ψ g) (ψ₀ g) (hψ₀ g)
  let act' : ∀ (g : H) (t : FlowTriple P), r.Q.obj t ⟶ r.Q.obj (ρ.triple g t) := fun g t =>
    (transIso A₀ Qm p₀ hp₀ t).hom ≫ (actQm g).app t ≫ (transIso A₀ Qm p₀ hp₀ (ρ.triple g t)).inv
  refine ⟨r, act',
    fun t ht => transObj_pos A₀ Qm p₀ hp₀ t ht,
    fun T A B d hT => ?_,
    fun T X d hT => ?_,
    fun t ht => ?_,
    fun g t ht => ?_,
    ?_, ?_, ?_, ?_, ?_⟩
  · -- `prodMap` HEq on `S`
    have hAB := hS_prod T A B d hT
    have heq := transFModule_prodMap_pos A₀ Qm p₀ hp₀ hS_prod d hT
    change HEq ((transFModule (S := S) A₀ Qm p₀ hp₀).toFModuleData.prodMap d)
      (A₀.toFModuleData.prodMap d)
    rw [heq]
    have key : ∀ {X₁ X₂ Y₁ Y₂ Z₁ Z₂ : SuperComplex R}
        (eX : X₁ = X₂) (eY : Y₁ = Y₂) (eZ : Z₁ = Z₂) (f : X₂ ⊗ Y₂ ⟶ Z₂),
        HEq ((eqToHom eX ⊗ eqToHom eY) ≫ f ≫ eqToHom eZ.symm) f := by
      intro _ _ _ _ _ _ eX eY eZ f; subst eX eY eZ; simp
    exact key (transObj_pos A₀ Qm p₀ hp₀ A hAB.1) (transObj_pos A₀ Qm p₀ hp₀ B hAB.2)
      (transObj_pos A₀ Qm p₀ hp₀ T hT) (A₀.toFModuleData.prodMap d)
  · -- `faceMap` HEq on `S`
    have heq := transFModule_faceMap_pos A₀ Qm p₀ hp₀ hS_face d hT
    change HEq ((transFModule (S := S) A₀ Qm p₀ hp₀).toFModuleData.faceMap d)
      (A₀.toFModuleData.faceMap d)
    rw [heq]
    have key : ∀ {X₁ X₂ Z₁ Z₂ : SuperComplex R}
        (eX : X₁ = X₂) (eZ : Z₁ = Z₂) (f : X₂ ⟶ Z₂),
        HEq (eqToHom eX ≫ f ≫ eqToHom eZ.symm) f := by
      intro _ _ _ _ eX eZ f; subst eX eZ; simp
    exact key (transObj_pos A₀ Qm p₀ hp₀ X (hS_face T X d hT))
      (transObj_pos A₀ Qm p₀ hp₀ T hT) (A₀.toFModuleData.faceMap d)
  · -- `π` HEq on `S`
    change HEq ((transIso A₀ Qm p₀ hp₀ t).hom ≫ p₀.app t ≫ π₀.app t) (π₀.app t)
    rw [← Category.assoc, transIso_pos A₀ Qm p₀ hp₀ t ht]
    have key : ∀ {X₁ X₂ Y : SuperComplex R} (eX : X₁ = X₂) (f : X₂ ⟶ Y),
        HEq (eqToHom eX ≫ f) f := by
      intro _ _ _ eX f; subst eX; simp
    exact key (transObj_pos A₀ Qm p₀ hp₀ t ht) (π₀.app t)
  · -- `act'` HEq on `S`
    have hgt : S (ρ.triple g t) := (hS_act g t).mpr ht
    have hinv : (transIso A₀ Qm p₀ hp₀ (ρ.triple g t)).inv =
        p₀.app (ρ.triple g t) ≫ eqToHom (transObj_pos A₀ Qm p₀ hp₀ (ρ.triple g t) hgt).symm := by
      simp only [transIso, dif_pos hgt, Iso.trans_inv, Iso.symm_inv]; rfl
    have hcomm0 : (actQm g).app t ≫ p₀.app (ρ.triple g t) = p₀.app t ≫ act₀ g t :=
      relActQ_π (τ := τ g) S W A₀ π₀T hA₀0 hA₀_out hπ₀_out (hS_act g) (hW_act g) (ψ g) (ψ₀ g)
        (hψ₀ g) 0 t
    change HEq ((transIso A₀ Qm p₀ hp₀ t).hom ≫ (actQm g).app t ≫
        (transIso A₀ Qm p₀ hp₀ (ρ.triple g t)).inv) (act₀ g t)
    rw [hinv, ← Category.assoc ((actQm g).app t), hcomm0, ← Category.assoc, ← Category.assoc,
      transIso_pos A₀ Qm p₀ hp₀ t ht, Category.assoc]
    have key : ∀ {X₁ X₂ Z₁ Z₂ : SuperComplex R}
        (eX : X₁ = X₂) (eZ : Z₁ = Z₂) (f : X₂ ⟶ Z₂),
        HEq (eqToHom eX ≫ f ≫ eqToHom eZ.symm) f := by
      intro _ _ _ _ eX eZ f; subst eX eZ; simp
    exact key (transObj_pos A₀ Qm p₀ hp₀ t ht)
      (transObj_pos A₀ Qm p₀ hp₀ (ρ.triple g t) hgt) (act₀ g t)
  · -- `act' 1 = id`
    have hQm1 : ∀ t, HEq ((actQm 1).app t) (𝟙 (Qm.obj t)) := by
      have key : ∀ (σ : Reindex P), σ = Reindex.idR P →
          ∀ (φ : TMor σ W W) (φ₀ : TMor σ A₀ A₀)
            (hSσ : ∀ t, S (σ.tri t) ↔ S t) (hWσ : ∀ t, W.Supp t → W.Supp (σ.tri t))
            (hφ : ∀ t, HEq (φ.app t) (𝟙 (W.obj t)))
            (hφ₀ : ∀ t, HEq (φ₀.app t) (𝟙 (A₀.obj t)))
            (hφπ : ∀ t, φ₀.app t ≫ π₀T.app (σ.tri t) = π₀T.app t ≫ φ.app t),
          ∀ t, HEq ((relActQ S W A₀ π₀T hA₀0 hA₀_out hπ₀_out hSσ hWσ φ φ₀ hφπ).app t)
            (𝟙 (Qm.obj t)) := by
        intro σ e φ φ₀ hSσ hWσ hφ hφ₀ hφπ t; subst e
        exact heq_of_eq (relActQ_id S W A₀ π₀T hA₀0 hA₀_out hπ₀_out hSσ hWσ φ
          (fun t => eq_of_heq (hφ t)) φ₀ (fun t => eq_of_heq (hφ₀ t)) hφπ t)
      exact key (τ 1) τ_one (ψ 1) (ψ₀ 1) (hS_act 1) (hW_act 1) h1 hA₀_1 (hψ₀ 1)
    intro t
    have ht1 : ρ.triple 1 t = t := ρ.triple_one t
    have key2 : ∀ (u : FlowTriple P) (hu : u = t) (f : Qm.obj t ⟶ Qm.obj u),
        HEq f (𝟙 (Qm.obj t)) →
        HEq ((transIso A₀ Qm p₀ hp₀ t).hom ≫ f ≫ (transIso A₀ Qm p₀ hp₀ u).inv)
          (𝟙 (Q.obj t)) := by
      intro u hu f hf; subst hu; rw [eq_of_heq hf, Category.id_comp, Iso.hom_inv_id]; exact HEq.rfl
    exact key2 (ρ.triple 1 t) ht1 ((actQm 1).app t) (hQm1 t)
  · -- `act' (g * h) = act' h ≫ act' g`
    have hQmMul : ∀ g h t, HEq ((actQm (g * h)).app t)
        ((actQm h).app t ≫ (actQm g).app (ρ.triple h t)) := by
      intro g h t
      have key : ∀ (σ₁ σ₂ σ₃ : Reindex P), σ₃ = σ₁.comp σ₂ →
          ∀ (φ₁ : TMor σ₁ W W) (φ₂ : TMor σ₂ W W) (φ₃ : TMor σ₃ W W)
            (φ₀₁ : TMor σ₁ A₀ A₀) (φ₀₂ : TMor σ₂ A₀ A₀) (φ₀₃ : TMor σ₃ A₀ A₀)
            (hS₁ : ∀ t, S (σ₁.tri t) ↔ S t) (hS₂ : ∀ t, S (σ₂.tri t) ↔ S t)
            (hS₃ : ∀ t, S (σ₃.tri t) ↔ S t)
            (hW₁ : ∀ t, W.Supp t → W.Supp (σ₁.tri t))
            (hW₂ : ∀ t, W.Supp t → W.Supp (σ₂.tri t))
            (hW₃ : ∀ t, W.Supp t → W.Supp (σ₃.tri t))
            (hφ : ∀ t, HEq (φ₃.app t) (φ₁.app t ≫ φ₂.app (σ₁.tri t)))
            (hφ₀ : ∀ t, HEq (φ₀₃.app t) (φ₀₁.app t ≫ φ₀₂.app (σ₁.tri t)))
            (hp1 : ∀ t, φ₀₁.app t ≫ π₀T.app (σ₁.tri t) = π₀T.app t ≫ φ₁.app t)
            (hp2 : ∀ t, φ₀₂.app t ≫ π₀T.app (σ₂.tri t) = π₀T.app t ≫ φ₂.app t)
            (hp3 : ∀ t, φ₀₃.app t ≫ π₀T.app (σ₃.tri t) = π₀T.app t ≫ φ₃.app t),
          ∀ t, HEq ((relActQ S W A₀ π₀T hA₀0 hA₀_out hπ₀_out hS₃ hW₃ φ₃ φ₀₃ hp3).app t)
            ((relActQ S W A₀ π₀T hA₀0 hA₀_out hπ₀_out hS₁ hW₁ φ₁ φ₀₁ hp1).app t ≫
              (relActQ S W A₀ π₀T hA₀0 hA₀_out hπ₀_out hS₂ hW₂ φ₂ φ₀₂ hp2).app (σ₁.tri t)) := by
        intro σ₁ σ₂ σ₃ e φ₁ φ₂ φ₃ φ₀₁ φ₀₂ φ₀₃ hS₁ hS₂ hS₃ hW₁ hW₂ hW₃ hφ hφ₀ hp1 hp2 hp3 t
        subst e
        exact heq_of_eq (relActQ_comp S W A₀ π₀T hA₀0 hA₀_out hπ₀_out hS₁ hS₂ hS₃ hW₁ hW₂ hW₃
          φ₁ φ₂ φ₃ (fun t => eq_of_heq (hφ t)) φ₀₁ φ₀₂ φ₀₃ (fun t => eq_of_heq (hφ₀ t))
          hp1 hp2 hp3 t)
      exact key (τ h) (τ g) (τ (g * h)) (τ_mul g h) (ψ h) (ψ g) (ψ (g * h))
        (ψ₀ h) (ψ₀ g) (ψ₀ (g * h)) (hS_act h) (hS_act g) (hS_act (g * h))
        (hW_act h) (hW_act g) (hW_act (g * h)) (fun t => h2 g h t) (fun t => hA₀_2 g h t)
        (hψ₀ h) (hψ₀ g) (hψ₀ (g * h)) t
    intro g h t
    have htm : ρ.triple (g * h) t = ρ.triple g (ρ.triple h t) := ρ.triple_mul g h t
    have key2 : ∀ (u : FlowTriple P) (hu : u = ρ.triple g (ρ.triple h t))
        (f : Qm.obj t ⟶ Qm.obj u),
        HEq f ((actQm h).app t ≫ (actQm g).app (ρ.triple h t)) →
        HEq ((transIso A₀ Qm p₀ hp₀ t).hom ≫ f ≫ (transIso A₀ Qm p₀ hp₀ u).inv)
          (((transIso A₀ Qm p₀ hp₀ t).hom ≫ (actQm h).app t ≫
              (transIso A₀ Qm p₀ hp₀ (ρ.triple h t)).inv) ≫
            ((transIso A₀ Qm p₀ hp₀ (ρ.triple h t)).hom ≫ (actQm g).app (ρ.triple h t) ≫
              (transIso A₀ Qm p₀ hp₀ (ρ.triple g (ρ.triple h t))).inv)) := by
      intro u hu f hf; subst hu; rw [eq_of_heq hf]
      simp only [Category.assoc, Iso.inv_hom_id_assoc]
      exact HEq.rfl
    exact key2 (ρ.triple (g * h) t) htm ((actQm (g * h)).app t) (hQmMul g h t)
  · -- `faceMap` equivariance
    intro g T U d d' hk
    obtain rfl := fd g d d' hk
    change (transFModuleData (S := S) A₀ Qm p₀ hp₀).faceMap d ≫ act' g T =
      act' g U ≫ (transFModuleData (S := S) A₀ Qm p₀ hp₀).faceMap ((τ g).faceDatum d)
    rw [transData_faceMap, transData_faceMap]
    dsimp only [act']
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    rw [← Category.assoc (Qm.toFModuleData.faceMap d), (actQm g).face d, Category.assoc]
    rfl
  · -- `prodMap` equivariance
    intro g T U V d d' hk hq
    obtain rfl := pd g d d' hk hq
    change (transFModuleData (S := S) A₀ Qm p₀ hp₀).prodMap d ≫ act' g T =
      (act' g U ⊗ act' g V) ≫ (transFModuleData (S := S) A₀ Qm p₀ hp₀).prodMap ((τ g).prodDatum d)
    rw [transData_prodMap, transData_prodMap]
    dsimp only [act']
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    rw [← Category.assoc (Qm.toFModuleData.prodMap d), (actQm g).prod d, Category.assoc]
    rw [← Category.assoc ((transIso A₀ Qm p₀ hp₀ U).hom ⊗ (transIso A₀ Qm p₀ hp₀ V).hom),
      ← tensor_comp]
    have hten : ((transIso A₀ Qm p₀ hp₀ U).hom ≫ (actQm g).app U ≫
          (transIso A₀ Qm p₀ hp₀ (ρ.triple g U)).inv ⊗
        (transIso A₀ Qm p₀ hp₀ V).hom ≫ (actQm g).app V ≫
          (transIso A₀ Qm p₀ hp₀ (ρ.triple g V)).inv) ≫
        ((transIso A₀ Qm p₀ hp₀ (ρ.triple g U)).hom ⊗ (transIso A₀ Qm p₀ hp₀ (ρ.triple g V)).hom) =
        ((transIso A₀ Qm p₀ hp₀ U).hom ≫ (actQm g).app U ⊗
          (transIso A₀ Qm p₀ hp₀ V).hom ≫ (actQm g).app V) := by
      rw [← tensor_comp]
      simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    symm
    rw [← Category.assoc _ ((transIso A₀ Qm p₀ hp₀ (ρ.triple g U)).hom ⊗
        (transIso A₀ Qm p₀ hp₀ (ρ.triple g V)).hom), hten]
    rfl
  · -- `π` equivariance
    intro g t
    change ((transIso A₀ Qm p₀ hp₀ t).hom ≫ p₀.app t ≫ π₀.app t) ≫ act g t =
      ((transIso A₀ Qm p₀ hp₀ t).hom ≫ (actQm g).app t ≫
        (transIso A₀ Qm p₀ hp₀ (ρ.triple g t)).inv) ≫
        ((transIso A₀ Qm p₀ hp₀ (ρ.triple g t)).hom ≫ p₀.app (ρ.triple g t) ≫
          π₀.app (ρ.triple g t))
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    have hcomm0 : (actQm g).app t ≫ p₀.app (ρ.triple g t) = p₀.app t ≫ act₀ g t :=
      relActQ_π (τ := τ g) S W A₀ π₀T hA₀0 hA₀_out hπ₀_out (hS_act g) (hW_act g) (ψ g) (ψ₀ g)
        (hψ₀ g) 0 t
    rw [← Category.assoc ((actQm g).app t), hcomm0, Category.assoc, hA₀_π g t]

end ImplicitAtlas.Full.FA.ResolutionKan.RelCofibrant
end


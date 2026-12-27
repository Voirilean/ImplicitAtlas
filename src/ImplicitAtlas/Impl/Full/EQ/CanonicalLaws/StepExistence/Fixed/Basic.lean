import ImplicitAtlas.Specs.Full.EQ.StepExistenceSpec
import ImplicitAtlas.Impl.Full.EQ.CanonicalLaws.ChainMap.Basic
import ImplicitAtlas.Impl.Full.EQ.CanonicalLaws.Enumeration.Basic
import ImplicitAtlas.Impl.Full.EQ.MFWellPosed.Face.Basic
import ImplicitAtlas.Impl.Full.EQ.MFChainOps.Push

/-! # Existence of the fixed-chain step formula

The canonical chain-level formula of a step, read through the models of the two pairs, sends
invariant chains to invariant chains and commutes with the differentials.  It therefore defines
the map between the regraded fixed-chain complexes pinned by `FixedStepFormula`. -/

noncomputable section
open CategoryTheory CategoryTheory.Limits Set
open scoped TensorProduct Classical

namespace ImplicitAtlas.Impl.Full.EQ.CanonicalLaws.StepExistence.Fixed

open ImplicitAtlas.Full ImplicitAtlas.Full.EQ ImplicitAtlas.Full.VA ImplicitAtlas.Full.VA.StratumTotal
open ImplicitAtlas.Full.FA.AugmentedFlow ImplicitAtlas.Full.EQ.MFChainOps
open ImplicitAtlas.Full.EQ.MFChainOps.Canonical
open ImplicitAtlas.Full.EQ.StepExistenceSpec

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 1000000
attribute [local instance] ImplicitAtlas.Full.FA.IndexLabel.group
  ImplicitAtlas.Full.FA.IndexLabel.finiteGroup ImplicitAtlas.Full.FA.IndexLabel.normed
  ImplicitAtlas.Full.FA.IndexLabel.normedSpace

/-! ## Regrading a family of maps which raises the chain degree -/

section Lift

variable {R : Type} [CommRing R] (K K' : ChainComplex (ModuleCat.{0} R) ℕ)
  (col col' δ : ℤ) (e : ℕ) (hc : col' = col + δ + (e : ℤ))
  (f : ∀ n, K.X n ⟶ K'.X (n + e))

/-- The component in cochain degree `q` of the regraded family. -/
def liftF (q : ℤ) : ((HA.regradeFunctor R col).obj K).X q ⟶
    ((HA.regradeFunctor R col').obj K').X (q - -δ) :=
  if h : q ≤ col then
    (K.extendXIso (ImplicitAtlas.chainIndex col) (i := (col - q).toNat) (i' := q)
        (show col - (((col - q).toNat : ℕ) : ℤ) = q by omega)).hom ≫ f (col - q).toNat ≫
      (K'.extendXIso (ImplicitAtlas.chainIndex col') (i := (col - q).toNat + e) (i' := q - -δ)
        (show col' - ((((col - q).toNat + e : ℕ)) : ℤ) = q - -δ by push_cast; omega)).inv
  else 0

include hc in
theorem liftF_at (n : ℕ) (q : ℤ) (h1 : (ImplicitAtlas.chainIndex col).f n = q)
    (h2 : (ImplicitAtlas.chainIndex col').f (n + e) = q - -δ) :
    liftF K K' col col' δ e hc f q =
      (K.extendXIso (ImplicitAtlas.chainIndex col) h1).hom ≫ f n ≫
        (K'.extendXIso (ImplicitAtlas.chainIndex col') h2).inv := by
  have h1' : col - (n : ℤ) = q := h1
  have hq : q ≤ col := by omega
  have key : ∀ (m : ℕ) (_ : m = n) (a : (ImplicitAtlas.chainIndex col).f m = q)
      (b : (ImplicitAtlas.chainIndex col').f (m + e) = q - -δ),
      (K.extendXIso (ImplicitAtlas.chainIndex col) a).hom ≫ f m ≫
          (K'.extendXIso (ImplicitAtlas.chainIndex col') b).inv =
        (K.extendXIso (ImplicitAtlas.chainIndex col) h1).hom ≫ f n ≫
          (K'.extendXIso (ImplicitAtlas.chainIndex col') h2).inv := by
    intro m hm a b
    subst hm
    rfl
  unfold liftF
  rw [dif_pos hq]
  exact key _ (by omega) _ _

/-- A family commuting with the differentials, and killing the differential in chain degree zero,
is a chain map of the regraded complexes. -/
def liftHom (h1 : ∀ n, f (n + 1) ≫ K'.d (n + 1 + e) (n + e) = K.d (n + 1) n ≫ f n)
    (h0 : ∀ m, f 0 ≫ K'.d (0 + e) m = 0) :
    (HA.regradeFunctor R col).obj K ⟶ shiftCx (-δ) ((HA.regradeFunctor R col').obj K') where
  f q := liftF K K' col col' δ e hc f q
  comm' i j hij := by
    rw [ComplexShape.up_Rel] at hij
    change liftF K K' col col' δ e hc f i ≫
        (K'.extend (ImplicitAtlas.chainIndex col')).d (i - -δ) (j - -δ) =
      (K.extend (ImplicitAtlas.chainIndex col)).d i j ≫ liftF K K' col col' δ e hc f j
    by_cases hj : j ≤ col
    · obtain ⟨n, rfl⟩ : ∃ n : ℕ, j = col - (n : ℤ) := ⟨(col - j).toNat, by omega⟩
      obtain rfl : i = col - ((n + 1 : ℕ) : ℤ) := by push_cast; omega
      have a1 : (ImplicitAtlas.chainIndex col).f (n + 1) = col - ((n + 1 : ℕ) : ℤ) := rfl
      have a0 : (ImplicitAtlas.chainIndex col).f n = col - (n : ℤ) := rfl
      have b1 : (ImplicitAtlas.chainIndex col').f (n + 1 + e) =
          col - ((n + 1 : ℕ) : ℤ) - -δ := by
        change col' - ((n + 1 + e : ℕ) : ℤ) = _
        push_cast
        omega
      have b0 : (ImplicitAtlas.chainIndex col').f (n + e) = col - (n : ℤ) - -δ := by
        change col' - ((n + e : ℕ) : ℤ) = _
        push_cast
        omega
      rw [liftF_at K K' col col' δ e hc f (n + 1) _ a1 b1,
        liftF_at K K' col col' δ e hc f n _ a0 b0,
        K'.extend_d_eq (ImplicitAtlas.chainIndex col') b1 b0,
        K.extend_d_eq (ImplicitAtlas.chainIndex col) a1 a0]
      simp only [Category.assoc, Iso.inv_hom_id_assoc]
      rw [reassoc_of% (h1 n)]
    · rw [show liftF K K' col col' δ e hc f j = 0 from dif_neg hj, comp_zero]
      by_cases hi : i ≤ col
      · have a : (ImplicitAtlas.chainIndex col).f 0 = i := by
          change col - ((0 : ℕ) : ℤ) = i
          omega
        have b : (ImplicitAtlas.chainIndex col').f (0 + e) = i - -δ := by
          change col' - ((0 + e : ℕ) : ℤ) = i - -δ
          push_cast
          omega
        rw [liftF_at K K' col col' δ e hc f 0 i a b]
        rcases Nat.eq_zero_or_pos e with he | he
        · have hz : IsZero ((K'.extend (ImplicitAtlas.chainIndex col')).X (j - -δ)) :=
            HA.regrade_isZero_of_lt R col' _ K' (by omega)
          rw [hz.eq_of_tgt ((K'.extend (ImplicitAtlas.chainIndex col')).d (i - -δ) (j - -δ)) 0,
            comp_zero]
        · have b' : (ImplicitAtlas.chainIndex col').f (e - 1) = j - -δ := by
            change col' - ((e - 1 : ℕ) : ℤ) = j - -δ
            omega
          rw [K'.extend_d_eq (ImplicitAtlas.chainIndex col') b b']
          simp only [Category.assoc, Iso.inv_hom_id_assoc]
          rw [reassoc_of% (h0 (e - 1)), zero_comp, comp_zero]
      · rw [show liftF K K' col col' δ e hc f i = 0 from dif_neg hi, zero_comp]

/-- Changing the cochain degree of a regraded chain. -/
theorem cast_extend_inv (m : ℤ) (n : ℕ) {a b : ℤ} (h : a = b)
    (ha : (ImplicitAtlas.chainIndex m).f n = a) (hb : (ImplicitAtlas.chainIndex m).f n = b)
    (y : K.X n) :
    HA.castX ((HA.regradeFunctor R m).obj K) h
        ((K.extendXIso (ImplicitAtlas.chainIndex m) ha).inv.hom y) =
      (K.extendXIso (ImplicitAtlas.chainIndex m) hb).inv.hom y := by
  subst h
  rfl

end Lift

/-! ## The models: group action and differential on pair chains -/

/-- The action of `g` on the obstruction space, as a linear equivalence. -/
def rhoCLE {ι : Type} [DecidableEq ι] [Fintype ι] (L : GA.Labels.{0,0} ι)
    (g : GA.Gamma L Finset.univ) : GA.E L Finset.univ ≃L[ℝ] GA.E L Finset.univ :=
  ContinuousLinearEquiv.equivOfInverse (GA.rhoI L Finset.univ g) (GA.rhoI L Finset.univ g⁻¹)
    (fun x => by
      rw [← ContinuousLinearMap.mul_apply, ← map_mul, inv_mul_cancel, map_one]
      rfl)
    (fun x => by
      rw [← ContinuousLinearMap.mul_apply, ← map_mul, mul_inv_cancel, map_one]
      rfl)

/-- The pushforward along the identity of the MF-set is the postcomposition of generators. -/
theorem push_id_eq {I : Type} (Y : MFSet I) (A : Type) {X V : Type} [TopologicalSpace X]
    [TopologicalSpace V] (f : C(X, V)) (n : ℕ) :
    augmentedPush Y Y A X V (FaceIndex.Hom.id Y.toFaceIndex) f n = mfPostcompose Y A f n := by
  refine augChain_hom_ext _ _ fun g x hg => ?_
  rw [augmentedPush_augGen (FaceIndex.Hom.id Y.toFaceIndex) (valid_id Y) f, pushOr_id,
    augGen_of_degree hg,
    augGen_of_degree (by rw [degree_pushG]; exact hg)]
  unfold mfPostcompose
  rw [DirectSum.toModule_lof]
  rfl

section Model

variable {R : Type} [CommRing R] {I : Type} {Y : MFSet I} {A X : Type} [TopologicalSpace X]
  {T : Set X} (M : MFPairModel Y A T R)

/-- An induced chain map is the pushforward of pair chains. -/
theorem rep_induced (f : C(X, X)) (hf : MapsTo f T T) (a : M.C ⟶ M.C) (ha : M.Induced M f a)
    (n : ℕ) (y : M.C.X n) :
    M.rep n ((a.f n).hom y) = pushSpace R f hf n (M.rep n y) := by
  have key : ∀ z : PairChain R Y A X T n,
      M.rep n ((a.f n).hom ((M.rep n).symm z)) = pushSpace R f hf n z := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => rw [map_zero, map_zero, map_zero, map_zero]
    | tmul r c =>
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ c
      unfold pushSpace
      rw [pairLift_tmul, push_id_eq]
      exact ha n r x
    | add u v hu hv =>
      rw [map_add (M.rep n).symm, map_add (a.f n).hom, map_add (M.rep n),
        map_add (pushSpace R f hf n)]
      exact congrArg₂ (· + ·) hu hv
  have h := key (M.rep n y)
  rwa [LinearEquiv.symm_apply_apply] at h

/-- The differential of a model is the total differential of pair chains. -/
theorem rep_d (m : ℕ) (y : M.C.X (m + 1)) :
    letI := M.horiz.indexOrder
    M.rep m ((M.C.d (m + 1) m).hom y) = pairDiff R T m (M.rep (m + 1) y) := by
  letI := M.horiz.indexOrder
  have key : ∀ z : PairChain R Y A X T (m + 1),
      M.rep m ((M.C.d (m + 1) m).hom ((M.rep (m + 1)).symm z)) = pairDiff R T m z := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => rw [map_zero, map_zero, map_zero, map_zero]
    | tmul r c =>
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ c
      unfold pairDiff
      rw [pairLift_tmul, ← M.horiz.d_eq m]
      exact M.differential m r x
    | add u v hu hv =>
      rw [map_add (M.rep (m + 1)).symm, map_add (M.C.d (m + 1) m).hom, map_add (M.rep m),
        map_add (pairDiff R T m)]
      exact congrArg₂ (· + ·) hu hv
  have h := key (M.rep (m + 1) y)
  rwa [LinearEquiv.symm_apply_apply] at h

variable {ι : Type} [DecidableEq ι] [Fintype ι] (L : GA.Labels.{0,0} ι)
  (act : GA.Gamma L Finset.univ → (M.C ⟶ M.C))

/-- `rep ⊗ id`. -/
abbrev rd (n : ℕ) : M.C.X n ⊗[R] Module.Dual R (GA.ObsLine L Finset.univ R) ≃ₗ[R]
    PairChain R Y A X T n ⊗[R] Line R (CellSteps.obsSpace L) :=
  TensorProduct.congr (M.rep n) (LinearEquiv.refl R (Line R (CellSteps.obsSpace L)))

theorem rd_diagonal (σ : GA.Gamma L Finset.univ → C(X, X)) (hσ : ∀ g, MapsTo (σ g) T T)
    (hact : ∀ g, M.Induced M (σ g) (act g)) (n : ℕ) (g : GA.Gamma L Finset.univ)
    (v : M.C.X n ⊗[R] Module.Dual R (GA.ObsLine L Finset.univ R)) :
    rd M L n (VA.diagonal R L Finset.univ M.C act n g v) =
      TensorProduct.map (pushSpace R (σ g) (hσ g) n)
        (lineCast R (CellSteps.obsSpace L) (CellSteps.obsSpace L) (rhoCLE L g))
        (rd M L n v) := by
  have h : (rd M L n).toLinearMap ∘ₗ VA.diagonal R L Finset.univ M.C act n g =
      TensorProduct.map (pushSpace R (σ g) (hσ g) n)
          (lineCast R (CellSteps.obsSpace L) (CellSteps.obsSpace L) (rhoCLE L g)) ∘ₗ
        (rd M L n).toLinearMap := by
    refine TensorProduct.ext' fun c φ => ?_
    change (M.rep n (((act g).f n).hom c)) ⊗ₜ[R] (VA.dualObs R L Finset.univ g φ) =
      (pushSpace R (σ g) (hσ g) n (M.rep n c)) ⊗ₜ[R]
        (lineCast R (CellSteps.obsSpace L) (CellSteps.obsSpace L) (rhoCLE L g) φ)
    rw [rep_induced M (σ g) (hσ g) (act g) (hact g)]
    rfl
  exact LinearMap.congr_fun h v

theorem readFixed_d (n m : ℕ) (h : n = m + 1)
    (z : (VA.fixedChains R L Finset.univ M.C act).X n) :
    letI := M.horiz.indexOrder
    readFixed L M act m (((VA.fixedChains R L Finset.univ M.C act).d n m).hom z) =
      TensorProduct.map (pairDiff R T m) LinearMap.id
        (TensorProduct.map (pairCast R h).toLinearMap LinearMap.id (readFixed L M act n z)) := by
  letI := M.horiz.indexOrder
  subst h
  have k : (rd M L m).toLinearMap ∘ₗ
        TensorProduct.map (M.C.d (m + 1) m).hom
          (LinearMap.id (M := Module.Dual R (GA.ObsLine L Finset.univ R))) =
      TensorProduct.map (pairDiff R T m) LinearMap.id ∘ₗ (rd M L (m + 1)).toLinearMap := by
    refine TensorProduct.ext' fun c φ => ?_
    change (M.rep m ((M.C.d (m + 1) m).hom c)) ⊗ₜ[R] φ =
      (pairDiff R T m (M.rep (m + 1) c)) ⊗ₜ[R] φ
    rw [rep_d M m c]
  rw [pairCast_rfl, LinearEquiv.refl_toLinearMap, TensorProduct.map_id, LinearMap.id_apply]
  exact LinearMap.congr_fun k (VA.fixedVal R L Finset.univ M.C act (m + 1) z)

end Model

/-! ## The step -/

theorem proved : Stmt_FIXED := by
  intro R _ I I' Y Y' A A' X V _ _ T U ι κ _ _ _ _ L L' New _ step M N act act' σ σ' hS hM hN
    δ col col' hcol
  obtain ⟨hσ, hσ', hseed, hcov⟩ := hS
  letI oA : LinearOrder A := M.horiz.indexOrder
  letI oA' : LinearOrder A' := N.horiz.indexOrder
  let en : Fin (Fintype.card New) ≃ New := (Fintype.equivFin New).symm
  -- the canonical formula preserves invariant chains
  have hinv : ∀ (n : ℕ) (x : (VA.fixedChains R L Finset.univ M.C act).X n),
      (rd N L' (n + step.degree)).symm (step.canonical en n (readFixed L M act n x)) ∈
        VA.fixedPart R L' Finset.univ N.C act' (n + step.degree) := by
    intro n x g'
    obtain ⟨g, ρ, htop, hg, hobs⟩ := hcov g'
    change VA.diagonal R L' Finset.univ N.C act' (n + step.degree) g' _ = _
    apply (rd N L' (n + step.degree)).injective
    rw [rd_diagonal N L' act' σ' hσ' hN, LinearEquiv.apply_symm_apply]
    have nat := (ImplicitAtlas.Impl.Full.EQ.CanonicalLaws.ChainMap.proved.1 R Y Y' A A' X V X V
      T U T U (CellSteps.obsSpace L) (CellSteps.obsSpace L') (CellSteps.obsSpace L)
      (CellSteps.obsSpace L') New step step rfl rfl (fun _ => rfl) ρ htop (σ g) (hσ g) (σ' g')
      (hσ' g') (rhoCLE L g) (rhoCLE L' g') (fun x v => hg x v) (fun u v => hobs u v)
      (Fintype.card New) en n rfl)
    have h2 := LinearMap.congr_fun nat (readFixed L M act n x)
    simp only [LinearMap.comp_apply, pairCast_rfl, LinearEquiv.refl_toLinearMap,
      TensorProduct.map_id, LinearMap.id_apply] at h2
    rw [h2]
    refine congrArg (step.canonical en n) ?_
    have hx := rd_diagonal M L act σ hσ hM n g (VA.fixedVal R L Finset.univ M.C act n x)
    rw [VA.fixedVal_invariant] at hx
    exact hx.symm
  let coreL : ∀ n, (VA.fixedChains R L Finset.univ M.C act).X n →ₗ[R]
      (VA.fixedChains R L' Finset.univ N.C act').X (n + step.degree) := fun n =>
    LinearMap.codRestrict
      (VA.fixedPart R L' Finset.univ N.C act' (n + step.degree))
      ((rd N L' (n + step.degree)).symm.toLinearMap ∘ₗ step.canonical en n ∘ₗ
        readFixed L M act n)
      (fun x => hinv n x)
  let core : ∀ n, (VA.fixedChains R L Finset.univ M.C act).X n ⟶
      (VA.fixedChains R L' Finset.univ N.C act').X (n + step.degree) := fun n =>
    letI : AddCommGroup ↥(VA.fixedPart R L Finset.univ M.C act n) :=
      Module.addCommMonoidToAddCommGroup R
    letI : AddCommGroup ↥(VA.fixedPart R L' Finset.univ N.C act' (n + step.degree)) :=
      Module.addCommMonoidToAddCommGroup R
    ModuleCat.ofHom (coreL n)
  have hread : ∀ (n : ℕ) (x : (VA.fixedChains R L Finset.univ M.C act).X n),
      readFixed L' N act' (n + step.degree) ((core n).hom x) =
        step.canonical en n (readFixed L M act n x) := by
    intro n x
    change rd N L' (n + step.degree) ((rd N L' (n + step.degree)).symm _) = _
    exact LinearEquiv.apply_symm_apply _ _
  obtain ⟨hstep, hzero⟩ := ImplicitAtlas.Impl.Full.EQ.CanonicalLaws.ChainMap.proved.2
    ImplicitAtlas.Full.EQ.MFWellPosed.Face.proved R Y Y' A A' X V T U (CellSteps.obsSpace L)
    (CellSteps.obsSpace L') New step hseed (Fintype.card New) en
  have h1 : ∀ n, core (n + 1) ≫
        (VA.fixedChains R L' Finset.univ N.C act').d (n + 1 + step.degree) (n + step.degree) =
      (VA.fixedChains R L Finset.univ M.C act).d (n + 1) n ≫ core n := by
    intro n
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply readFixed_injective L' N act' (n + step.degree)
    change readFixed L' N act' (n + step.degree)
          (((VA.fixedChains R L' Finset.univ N.C act').d (n + 1 + step.degree)
            (n + step.degree)).hom ((core (n + 1)).hom x)) =
        readFixed L' N act' (n + step.degree)
          ((core n).hom (((VA.fixedChains R L Finset.univ M.C act).d (n + 1) n).hom x))
    have h : n + 1 + step.degree = n + step.degree + 1 := by omega
    rw [readFixed_d N L' act' _ _ h, hread, hread, readFixed_d M L act (n + 1) n rfl,
      pairCast_rfl, LinearEquiv.refl_toLinearMap, TensorProduct.map_id, LinearMap.id_apply]
    exact LinearMap.congr_fun (hstep n h) (readFixed L M act (n + 1) x)
  have h0 : ∀ m, core 0 ≫
      (VA.fixedChains R L' Finset.univ N.C act').d (0 + step.degree) m = 0 := by
    intro m
    by_cases hm : m + 1 = 0 + step.degree
    · apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      apply readFixed_injective L' N act' m
      change readFixed L' N act' m
            (((VA.fixedChains R L' Finset.univ N.C act').d (0 + step.degree) m).hom
              ((core 0).hom x)) =
          readFixed L' N act' m 0
      rw [readFixed_d N L' act' _ _ hm.symm, hread, map_zero]
      exact LinearMap.congr_fun (hzero m hm.symm) (readFixed L M act 0 x)
    · rw [(VA.fixedChains R L' Finset.univ N.C act').shape _ _ (by simpa using hm), comp_zero]
  refine ⟨⟨hcol, liftHom _ _ col col' δ step.degree hcol core h1 h0, ?_⟩⟩
  intro k en' n x
  obtain rfl : Fintype.card New = k := by simpa using (Fintype.card_congr en').symm
  have hen : step.canonical en n = step.canonical en' n :=
    ImplicitAtlas.Impl.Full.EQ.CanonicalLaws.Enumeration.proved R Y Y' A A' X V T U
      (CellSteps.obsSpace L) (CellSteps.obsSpace L') New step _ en en' n
  have b : (ImplicitAtlas.chainIndex col').f (n + step.degree) = col - (n : ℤ) - -δ := by
    change col' - ((n + step.degree : ℕ) : ℤ) = _
    push_cast
    omega
  have hv : (HA.regradeIso R col' (VA.fixedChains R L' Finset.univ N.C act')
        (n + step.degree)).hom.hom
      (HA.castX _ (by omega : col - (n : ℤ) - -δ = col' - ((n + step.degree : ℕ) : ℤ))
        (((liftHom _ _ col col' δ step.degree hcol core h1 h0).f (col - (n : ℤ))).hom
          ((HA.regradeIso R col (VA.fixedChains R L Finset.univ M.C act) n).inv.hom x))) =
      (core n).hom x := by
    have hf : (liftHom _ _ col col' δ step.degree hcol core h1 h0).f (col - (n : ℤ)) =
        ((VA.fixedChains R L Finset.univ M.C act).extendXIso (ImplicitAtlas.chainIndex col)
            (i := n) rfl).hom ≫ core n ≫
          ((VA.fixedChains R L' Finset.univ N.C act').extendXIso
            (ImplicitAtlas.chainIndex col') b).inv :=
      liftF_at _ _ col col' δ step.degree hcol core n _ rfl b
    rw [hf]
    change (HA.regradeIso R col' (VA.fixedChains R L' Finset.univ N.C act')
          (n + step.degree)).hom.hom
        (HA.castX ((HA.regradeFunctor R col').obj
            (VA.fixedChains R L' Finset.univ N.C act')) _
          ((((VA.fixedChains R L' Finset.univ N.C act').extendXIso
              (ImplicitAtlas.chainIndex col') b).inv).hom
            ((core n).hom
              (((HA.regradeIso R col (VA.fixedChains R L Finset.univ M.C act) n).hom).hom
                (((HA.regradeIso R col (VA.fixedChains R L Finset.univ M.C act) n).inv).hom
                  x))))) = (core n).hom x
    have hx : ((HA.regradeIso R col (VA.fixedChains R L Finset.univ M.C act) n).hom).hom
        (((HA.regradeIso R col (VA.fixedChains R L Finset.univ M.C act) n).inv).hom x) = x :=
      (HA.regradeIso R col (VA.fixedChains R L Finset.univ M.C act)
        n).toLinearEquiv.apply_symm_apply x
    rw [hx, cast_extend_inv (VA.fixedChains R L' Finset.univ N.C act') col' (n + step.degree)
      (by omega : col - (n : ℤ) - -δ = col' - ((n + step.degree : ℕ) : ℤ)) b
      (show (ImplicitAtlas.chainIndex col').f (n + step.degree) =
        col' - ((n + step.degree : ℕ) : ℤ) from rfl)]
    exact (HA.regradeIso R col' (VA.fixedChains R L' Finset.univ N.C act')
      (n + step.degree)).toLinearEquiv.apply_symm_apply _
  change readFixed L' N act' (n + step.degree)
      ((HA.regradeIso R col' _ (n + step.degree)).hom.hom
        (HA.castX _ _
          (((liftHom _ _ col col' δ step.degree hcol core h1 h0).f (col - (n : ℤ))).hom
            ((HA.regradeIso R col _ n).inv.hom x)))) =
    step.canonical en' n (readFixed L M act n x)
  rw [hv, hread, hen]

end ImplicitAtlas.Impl.Full.EQ.CanonicalLaws.StepExistence.Fixed

end

import ImplicitAtlas.Impl.Full.EQ.MFChainOps.CanonicalProduct
import ImplicitAtlas.Impl.Full.EQ.CanonicalLaws.Enumeration.SameIndex
import ImplicitAtlas.Impl.Full.FA.CycleProduct.Natural

/-!
# The canonical chain-level formula does not depend on the enumeration (Pardon §7.3)

Exchanging two adjacent new indices changes the chain by `(-1)^(m₁·m₂)` and the orientation line by
the same sign, so the pair is unchanged.  A general enumeration is reached by composing such
exchanges.
-/

open CategoryTheory Set
open scoped TensorProduct

noncomputable section

namespace ImplicitAtlas.Impl.Full.EQ.CanonicalLaws.Enumeration

open ImplicitAtlas.Full.EQ ImplicitAtlas.Full.EQ.MFChainOps
open ImplicitAtlas.Full.EQ.MFChainOps.Canonical
open ImplicitAtlas.Full.HA (singularPair singularPairProj singularChain)
open ImplicitAtlas.Full.HA.SmallChains (Pt single)
open ImplicitAtlas.Full.FA.CycleProduct (dualTr pm pm_comp pm_refl prodDual_tr prodDual_comm
  prodDual_assoc)
open ImplicitAtlas.Full.VA.ExteriorDual (prodDual)

set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 1000000

variable (R : Type) [CommRing R]

/-! ### Linear identifications -/

section Lin
variable (E F H : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- `E × F ≃ F × E`. -/
def swapE : (E × F) ≃L[ℝ] (F × E) :=
  { LinearEquiv.prodComm ℝ E F with
    continuous_toFun := continuous_snd.prod_mk continuous_fst
    continuous_invFun := continuous_snd.prod_mk continuous_fst }

/-- `E × (F × H) ≃ (E × F) × H`. -/
def assocE : (E × (F × H)) ≃L[ℝ] ((E × F) × H) :=
  { (LinearEquiv.prodAssoc ℝ E F H).symm with
    continuous_toFun :=
      (continuous_fst.prod_mk continuous_snd.fst).prod_mk continuous_snd.snd
    continuous_invFun :=
      continuous_fst.fst.prod_mk (continuous_fst.snd.prod_mk continuous_snd) }

/-- `(E × F) × H ≃ (E × H) × F`. -/
def rightSwapE : ((E × F) × H) ≃L[ℝ] ((E × H) × F) where
  toFun p := ((p.1.1, p.2), p.1.2)
  invFun p := ((p.1.1, p.2), p.1.2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_fst.fst.prod_mk continuous_snd).prod_mk continuous_fst.snd
  continuous_invFun := (continuous_fst.fst.prod_mk continuous_snd).prod_mk continuous_fst.snd

end Lin

/-! ### Orientation lines -/

theorem neg_one_pow_sq (n : ℕ) : ((-1 : R) ^ n) * (-1) ^ n = 1 := by
  rw [← pow_add]
  exact Even.neg_one_pow ⟨n, rfl⟩

theorem dualTr_refl' {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (p : ℕ) (u : Module.Dual R ((singularPair R ({0}ᶜ : Set E)).homology p)) :
    dualTr R (ContinuousLinearEquiv.refl ℝ E) p u = u := by
  have h : pm R (ContinuousLinearEquiv.refl ℝ E).symm = 𝟙 _ := pm_refl R _ (fun _ => rfl)
  unfold dualTr
  rw [h, HomologicalComplex.homologyMap_id]
  rfl

theorem dualTr_trans' {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
    (α : E ≃L[ℝ] F) (β : F ≃L[ℝ] G) (p : ℕ)
    (u : Module.Dual R ((singularPair R ({0}ᶜ : Set E)).homology p)) :
    dualTr R (α.trans β) p u = dualTr R β p (dualTr R α p u) := by
  have h : pm R (α.trans β).symm = pm R β.symm ≫ pm R α.symm :=
    (pm_comp R β.symm α.symm).symm
  unfold dualTr
  rw [h, HomologicalComplex.homologyMap_comp]
  rfl

theorem lineDeg_dualTr (F G : ObsSpace) (α : F.V ≃L[ℝ] G.V) {p q : ℕ} (h : p = q)
    (u : Module.Dual R ((singularPair R ({0}ᶜ : Set F.V)).homology p)) :
    lineDeg R G h (dualTr R α p u) = dualTr R α q (lineDeg R F h u) := by
  subst h
  rfl

theorem lineDeg_lineDeg (F : ObsSpace) {p q r : ℕ} (h : p = q) (h' : q = r)
    (u : Module.Dual R ((singularPair R ({0}ᶜ : Set F.V)).homology p)) :
    lineDeg R F h' (lineDeg R F h u) = lineDeg R F (h.trans h') u := by
  subst h
  subst h'
  rfl

theorem lineCast_eq (F G : ObsSpace) (ρ : F.V ≃L[ℝ] G.V) (u : Line R F) :
    lineCast R F G ρ u = dualTr R ρ G.dim (lineDeg R F (obsDim_eq ρ) u) :=
  rfl

theorem lineCast_trans (F G H : ObsSpace) (α : F.V ≃L[ℝ] G.V) (β : G.V ≃L[ℝ] H.V)
    (u : Line R F) :
    lineCast R F H (α.trans β) u = lineCast R G H β (lineCast R F G α u) := by
  rw [lineCast_eq R F H, lineCast_eq R G H, lineCast_eq R F G, lineDeg_dualTr, lineDeg_lineDeg,
    dualTr_trans']

theorem lineDeg_prodDual {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (G : ObsSpace) (Φ : (E × F) ≃L[ℝ] G.V) (p q n m : ℕ) (hn : p + q = n) (h : n = m)
    (hp : Module.finrank ℝ E = p) (hq : Module.finrank ℝ F = q)
    (u : Module.Dual R ((singularPair R ({0}ᶜ : Set E)).homology p))
    (v : Module.Dual R ((singularPair R ({0}ᶜ : Set F)).homology q)) :
    lineDeg R G h (prodDual R Φ p q n hn hp hq u v) =
      prodDual R Φ p q m (hn.trans h) hp hq u v := by
  subst h
  rfl

theorem prodDual_deg {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (G : ObsSpace) (Φ : (E × F) ≃L[ℝ] G.V) (p p' q n n' : ℕ) (h₁ : p = p') (h₂ : n = n')
    (hn : p + q = n) (hn' : p' + q = n') (hp : Module.finrank ℝ E = p)
    (hp' : Module.finrank ℝ E = p') (hq : Module.finrank ℝ F = q)
    (u : Module.Dual R ((singularPair R ({0}ᶜ : Set E)).homology p))
    (v : Module.Dual R ((singularPair R ({0}ᶜ : Set F)).homology q))
    (u' : Module.Dual R ((singularPair R ({0}ᶜ : Set E)).homology p'))
    (hu : HEq u u') :
    prodDual R Φ p' q n' hn' hp' hq u' v =
      lineDeg R G h₂ (prodDual R Φ p q n hn hp hq u v) := by
  subst h₁
  subst h₂
  cases hu
  rfl

theorem lineDeg_heq (F : ObsSpace) {p q : ℕ} (h : p = q)
    (u : Module.Dual R ((singularPair R ({0}ᶜ : Set F.V)).homology p)) :
    HEq u (lineDeg R F h u) := by
  subst h
  rfl

/-- Naturality of the product of lines in the first factor. -/
theorem lineMul_natural (F F' E : ObsSpace) (ρ : F.V ≃L[ℝ] F'.V) (l : Line R F)
    (u : Line R E) :
    lineCast R (F.prod E) (F'.prod E) (ρ.prod (ContinuousLinearEquiv.refl ℝ E.V))
        (lineMul R F E l u) =
      lineMul R F' E (lineCast R F F' ρ l) u := by
  have h : F.dim = F'.dim := obsDim_eq ρ
  have hp : Module.finrank ℝ F'.V = F.dim := F'.finrank_eq.trans h.symm
  have key := prodDual_tr R (ContinuousLinearEquiv.refl ℝ (F.V × E.V))
    (ContinuousLinearEquiv.refl ℝ (F'.V × E.V)) ρ (ContinuousLinearEquiv.refl ℝ E.V)
    (ρ.prod (ContinuousLinearEquiv.refl ℝ E.V)) (fun _ _ => rfl) F.dim E.dim (F.dim + E.dim) rfl
    F.finrank_eq E.finrank_eq hp E.finrank_eq l u
  rw [dualTr_refl'] at key
  have hl : HEq (dualTr R ρ F.dim l) (lineCast R F F' ρ l) := by
    rw [lineCast_eq, ← lineDeg_dualTr]
    exact lineDeg_heq R F' _ _
  have h2 : F.dim + E.dim = F'.dim + E.dim := congrArg (· + E.dim) h
  refine Eq.trans ?_ (prodDual_deg R (F'.prod E) (ContinuousLinearEquiv.refl ℝ (F'.V × E.V))
    F.dim F'.dim E.dim (F.dim + E.dim) (F'.dim + E.dim) h h2 rfl rfl hp F'.finrank_eq
    E.finrank_eq (dualTr R ρ F.dim l) u (lineCast R F F' ρ l) hl).symm
  rw [key]
  exact (lineDeg_dualTr R (F.prod E) (F'.prod E) (ρ.prod (ContinuousLinearEquiv.refl ℝ E.V))
    h2 _).symm

/-- **Exchange of two factors in a product of lines.** -/
theorem lineMul_exchange (F E₁ E₂ : ObsSpace) (ω : ((F.prod E₁).prod E₂).V ≃L[ℝ]
      ((F.prod E₂).prod E₁).V) (hω : ∀ x a b, ω ((x, a), b) = ((x, b), a))
    (l : Line R F) (u₁ : Line R E₁) (u₂ : Line R E₂) :
    lineCast R ((F.prod E₁).prod E₂) ((F.prod E₂).prod E₁) ω
        (lineMul R (F.prod E₁) E₂ (lineMul R F E₁ l u₁) u₂) =
      (-1 : R) ^ (E₁.dim * E₂.dim) •
        lineMul R (F.prod E₂) E₁ (lineMul R F E₂ l u₂) u₁ := by
  have hn : F.dim + E₁.dim + E₂.dim = F.dim + E₂.dim + E₁.dim := by omega
  have ht : Module.finrank ℝ (E₁.V × E₂.V) = E₁.dim + E₂.dim := (E₁.prod E₂).finrank_eq
  have ht' : Module.finrank ℝ (E₂.V × E₁.V) = E₁.dim + E₂.dim := by
    rw [Module.finrank_prod, E₁.finrank_eq, E₂.finrank_eq, Nat.add_comm]
  set w := prodDual R (ContinuousLinearEquiv.refl ℝ (E₁.V × E₂.V)) E₁.dim E₂.dim
    (E₁.dim + E₂.dim) rfl E₁.finrank_eq E₂.finrank_eq u₁ u₂ with hw
  -- the left side
  have hL : lineCast R ((F.prod E₁).prod E₂) ((F.prod E₂).prod E₁) ω
        (lineMul R (F.prod E₁) E₂ (lineMul R F E₁ l u₁) u₂) =
      dualTr R ω (F.dim + E₂.dim + E₁.dim)
        (prodDual R (assocE F.V E₁.V E₂.V) F.dim (E₁.dim + E₂.dim) (F.dim + E₂.dim + E₁.dim)
          (by omega) F.finrank_eq ht l w) := by
    rw [lineCast_eq]
    refine congrArg (dualTr R ω (F.dim + E₂.dim + E₁.dim)) ?_
    refine (lineDeg_prodDual R ((F.prod E₁).prod E₂)
      (ContinuousLinearEquiv.refl ℝ ((F.V × E₁.V) × E₂.V)) (F.dim + E₁.dim) E₂.dim
      (F.dim + E₁.dim + E₂.dim) (F.dim + E₂.dim + E₁.dim) rfl hn
      (F.prod E₁).finrank_eq E₂.finrank_eq _ u₂).trans ?_
    exact prodDual_assoc R (ContinuousLinearEquiv.refl ℝ (F.V × E₁.V))
      (ContinuousLinearEquiv.refl ℝ ((F.V × E₁.V) × E₂.V))
      (ContinuousLinearEquiv.refl ℝ (E₁.V × E₂.V)) (assocE F.V E₁.V E₂.V) (fun _ _ _ => rfl)
      F.dim E₁.dim E₂.dim (F.dim + E₁.dim) (E₁.dim + E₂.dim) (F.dim + E₂.dim + E₁.dim) rfl hn
      rfl (by omega) F.finrank_eq E₁.finrank_eq E₂.finrank_eq (F.prod E₁).finrank_eq ht l u₁ u₂
  -- the right side
  have hR : lineMul R (F.prod E₂) E₁ (lineMul R F E₂ l u₂) u₁ =
      prodDual R (assocE F.V E₂.V E₁.V) F.dim (E₁.dim + E₂.dim) (F.dim + E₂.dim + E₁.dim)
        (by omega) F.finrank_eq ht' l
        (prodDual R (ContinuousLinearEquiv.refl ℝ (E₂.V × E₁.V)) E₂.dim E₁.dim
          (E₁.dim + E₂.dim) (Nat.add_comm _ _) E₂.finrank_eq E₁.finrank_eq u₂ u₁) :=
    prodDual_assoc R (ContinuousLinearEquiv.refl ℝ (F.V × E₂.V))
      (ContinuousLinearEquiv.refl ℝ ((F.V × E₂.V) × E₁.V))
      (ContinuousLinearEquiv.refl ℝ (E₂.V × E₁.V)) (assocE F.V E₂.V E₁.V) (fun _ _ _ => rfl)
      F.dim E₂.dim E₁.dim (F.dim + E₂.dim) (E₁.dim + E₂.dim) (F.dim + E₂.dim + E₁.dim) rfl rfl
      (Nat.add_comm _ _) (by omega) F.finrank_eq E₂.finrank_eq E₁.finrank_eq
      (F.prod E₂).finrank_eq ht' l u₂ u₁
  have hcomm : prodDual R (swapE E₂.V E₁.V) E₂.dim E₁.dim (E₁.dim + E₂.dim) (Nat.add_comm _ _)
        E₂.finrank_eq E₁.finrank_eq u₂ u₁ = (-1 : R) ^ (E₁.dim * E₂.dim) • w :=
    prodDual_comm R (ContinuousLinearEquiv.refl ℝ (E₁.V × E₂.V)) (swapE E₂.V E₁.V)
      (fun _ _ => rfl) E₁.dim E₂.dim (E₁.dim + E₂.dim) rfl (Nat.add_comm _ _) E₁.finrank_eq
      E₂.finrank_eq u₁ u₂
  have htr := prodDual_tr R (swapE E₂.V E₁.V) (ContinuousLinearEquiv.refl ℝ (E₂.V × E₁.V))
    (ContinuousLinearEquiv.refl ℝ E₂.V) (ContinuousLinearEquiv.refl ℝ E₁.V) (swapE E₁.V E₂.V)
    (fun _ _ => rfl) E₂.dim E₁.dim (E₁.dim + E₂.dim) (Nat.add_comm _ _) E₂.finrank_eq
    E₁.finrank_eq E₂.finrank_eq E₁.finrank_eq u₂ u₁
  rw [dualTr_refl', dualTr_refl', hcomm, map_smul] at htr
  have houter := prodDual_tr R (assocE F.V E₁.V E₂.V) (assocE F.V E₂.V E₁.V)
    (ContinuousLinearEquiv.refl ℝ F.V) (swapE E₁.V E₂.V) ω
    (fun x p => hω x p.1 p.2) F.dim (E₁.dim + E₂.dim) (F.dim + E₂.dim + E₁.dim) (by omega)
    F.finrank_eq ht F.finrank_eq ht' l w
  rw [dualTr_refl'] at houter
  rw [hL, hR, htr, map_smul, smul_smul, neg_one_pow_sq, one_smul]
  exact houter.symm

/-! ### Chains of pairs -/

section Pair
variable {I : Type} {Y : MFSet I} {A W W' W'' : Type} [TopologicalSpace W] [TopologicalSpace W']
  [TopologicalSpace W''] {T : Set W} {T' : Set W'} {T'' : Set W''}

theorem pairChain_ext {M : Type*} [AddCommGroup M] [Module R M] {n : ℕ}
    (f g : PairChain R Y A W T n →ₗ[R] M)
    (h : ∀ m : augmentedChain Y A W n,
      f (1 ⊗ₜ[ℤ] Submodule.Quotient.mk m) = g (1 ⊗ₜ[ℤ] Submodule.Quotient.mk m)) : f = g := by
  refine LinearMap.ext fun c => ?_
  induction c using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero]
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | tmul r q =>
    obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    have e : (r ⊗ₜ[ℤ] Submodule.Quotient.mk m : PairChain R Y A W T n) =
        r • ((1 : R) ⊗ₜ[ℤ] Submodule.Quotient.mk m) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [e, map_smul, map_smul, h]

theorem pairCast_mk {n n' : ℕ} (h : n = n') (r : R) (c : augmentedChain Y A W n) :
    pairCast R (T := T) h (r ⊗ₜ[ℤ] Submodule.Quotient.mk c) =
      r ⊗ₜ[ℤ] Submodule.Quotient.mk (h ▸ c) := by
  subst h
  rfl

theorem pairCast_push (f : C(W, W')) (hf : MapsTo f T T') {n n' : ℕ} (h : n = n')
    (c : PairChain R Y A W T n) :
    pairCast R h (pushSpace R f hf n c) = pushSpace R f hf n' (pairCast R h c) := by
  subst h
  rfl

theorem pairCast_trans {n n' n'' : ℕ} (h : n = n') (h' : n' = n'') (c : PairChain R Y A W T n) :
    pairCast R h' (pairCast R h c) = pairCast R (h.trans h') c := by
  subst h
  subst h'
  rfl

theorem pushSpace_comp (f : C(W, W')) (hf : MapsTo f T T') (g : C(W', W''))
    (hg : MapsTo g T' T'') (n : ℕ) (c : PairChain R Y A W T n) :
    pushSpace R g hg n (pushSpace R f hf n c) = pushSpace R (g.comp f) (hg.comp hf) n c := by
  have h : (pushSpace R g hg n) ∘ₗ (pushSpace R f hf n) =
      pushSpace R (Y := Y) (A := A) (g.comp f) (hg.comp hf) n := by
    refine pairChain_ext R _ _ fun m => ?_
    change (1 : R) ⊗ₜ[ℤ] Submodule.Quotient.mk (pushC g n (pushC f n m)) =
      (1 : R) ⊗ₜ[ℤ] Submodule.Quotient.mk (pushC (g.comp f) n m)
    rw [pushC_comp]
  exact LinearMap.congr_fun h c

theorem pushSpace_id (hf : MapsTo (ContinuousMap.id W) T T) (n : ℕ)
    (c : PairChain R Y A W T n) : pushSpace R (ContinuousMap.id W) hf n c = c := by
  have h : pushSpace R (Y := Y) (A := A) (ContinuousMap.id W) hf n = LinearMap.id := by
    refine pairChain_ext R _ _ fun m => ?_
    change (1 : R) ⊗ₜ[ℤ] Submodule.Quotient.mk (pushC (ContinuousMap.id W) n m) =
      (1 : R) ⊗ₜ[ℤ] Submodule.Quotient.mk m
    rw [pushC_id]
  exact LinearMap.congr_fun h c

/-- Transport of pair chains with lines along a degree equality, a map of pairs and an
identification of obstruction spaces. -/
def xfer {F F' : ObsSpace} {n n' : ℕ} (h : n = n') (f : C(W, W')) (hf : MapsTo f T T')
    (ρ : F.V ≃L[ℝ] F'.V) :
    PairChain R Y A W T n ⊗[R] Line R F →ₗ[R] PairChain R Y A W' T' n' ⊗[R] Line R F' :=
  TensorProduct.map (pushSpace R f hf n' ∘ₗ (pairCast R h).toLinearMap) (lineCast R F F' ρ)

theorem xfer_tmul {F F' : ObsSpace} {n n' : ℕ} (h : n = n') (f : C(W, W')) (hf : MapsTo f T T')
    (ρ : F.V ≃L[ℝ] F'.V) (c : PairChain R Y A W T n) (l : Line R F) :
    xfer R h f hf ρ (c ⊗ₜ[R] l) =
      pushSpace R f hf n' (pairCast R h c) ⊗ₜ[R] lineCast R F F' ρ l :=
  rfl

theorem xfer_refl {F : ObsSpace} {n : ℕ} (h : n = n) (hf : MapsTo (ContinuousMap.id W) T T)
    (x : PairChain R Y A W T n ⊗[R] Line R F) :
    xfer R h (ContinuousMap.id W) hf (ContinuousLinearEquiv.refl ℝ F.V) x = x := by
  induction x using TensorProduct.induction_on with
  | zero => rw [map_zero]
  | add x y hx hy => rw [map_add, hx, hy]
  | tmul c l =>
    rw [xfer_tmul, lineCast_refl, pushSpace_id]
    rfl

theorem xfer_comp {F F' F'' : ObsSpace} {n n' n'' : ℕ} (h : n = n') (h' : n' = n'')
    (f : C(W, W')) (hf : MapsTo f T T') (g : C(W', W'')) (hg : MapsTo g T' T'')
    (ρ : F.V ≃L[ℝ] F'.V) (ρ' : F'.V ≃L[ℝ] F''.V)
    (x : PairChain R Y A W T n ⊗[R] Line R F) :
    xfer R h' g hg ρ' (xfer R h f hf ρ x) =
      xfer R (h.trans h') (g.comp f) (hg.comp hf) (ρ.trans ρ') x := by
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul c l =>
    rw [xfer_tmul, xfer_tmul, xfer_tmul, pairCast_push, pairCast_trans, pushSpace_comp,
      lineCast_trans]

end Pair

/-! ### Naturality of the crossings -/

theorem mapsTo_prod_id {W W' : Type} [TopologicalSpace W] [TopologicalSpace W'] {T : Set W}
    {T' : Set W'} (f : C(W, W')) (hf : MapsTo f T T') (E : ObsSpace) :
    MapsTo (f.prodMap (ContinuousMap.id E.V)) (crossSub T E) (crossSub T' E) := by
  intro p hp
  rw [mem_crossSub] at hp ⊢
  exact hp.imp (fun h => hf h) id

theorem crossChain_single {I : Type} {Y : MFSet I} {A W : Type} [TopologicalSpace W]
    [LinearOrder A] (a : A) (E : ObsSpace) (T : Set W) (n : ℕ) (σ : C(Pt E.dim, E.V)) (r : R)
    (c : PairChain R Y A W T n) :
    crossChain R (Y := Y) a E T n (single R σ r) c = r • crossSimplex R (Y := Y) a E T n σ c := by
  have h : crossChain R (Y := Y) a E T n (single R σ r) =
      r • crossSimplex R (Y := Y) a E T n σ := by
    change Finsupp.linearCombination R
      (fun σ : C(Pt E.dim, E.V) => crossSimplex R (Y := Y) a E T n σ) (Finsupp.single σ r) = _
    rw [Finsupp.linearCombination_single]
  rw [h]
  rfl

section Natural
variable {I : Type} {Y : MFSet I} {A W W' : Type} [TopologicalSpace W] [TopologicalSpace W']
  [LinearOrder A] {T : Set W} {T' : Set W'}

theorem crossSimplex_natural (a : A) (E : ObsSpace) (f : C(W, W')) (hf : MapsTo f T T') (n : ℕ)
    (σ : C(Pt E.dim, E.V)) (c : PairChain R Y A W T n) :
    pushSpace R (f.prodMap (ContinuousMap.id E.V)) (mapsTo_prod_id f hf E) (n + E.dim)
        (crossSimplex R (Y := Y) a E T n σ c) =
      crossSimplex R (Y := Y) a E T' n σ (pushSpace R f hf n c) := by
  have h : pushSpace R (f.prodMap (ContinuousMap.id E.V)) (mapsTo_prod_id f hf E) (n + E.dim) ∘ₗ
        crossSimplex R (Y := Y) a E T n σ =
      crossSimplex R (Y := Y) a E T' n σ ∘ₗ pushSpace R f hf n := by
    refine pairChain_ext R _ _ fun m => ?_
    change (1 : R) ⊗ₜ[ℤ] Submodule.Quotient.mk (pushC (f.prodMap (ContinuousMap.id E.V))
          (n + E.dim) (augmentedCross a n (n + E.dim) (single ℤ σ 1) m)) =
      (1 : R) ⊗ₜ[ℤ] Submodule.Quotient.mk
        (augmentedCross a n (n + E.dim) (single ℤ σ 1) (pushC f n m))
    have e := augmentedPush_cross (Y := Y) (Y' := Y) (A := A) (FaceIndex.Hom.id Y.toFaceIndex)
      (valid_id Y) f (ContinuousMap.id E.V) a n (n + E.dim) (single ℤ σ 1) m
    rw [push_id] at e
    exact congrArg (fun z => (1 : R) ⊗ₜ[ℤ] Submodule.Quotient.mk z) e
  exact LinearMap.congr_fun h c

theorem crossRel_natural (a : A) (E : ObsSpace) (f : C(W, W')) (hf : MapsTo f T T') (n : ℕ)
    (z : (singularPair R ({0}ᶜ : Set E.V)).X E.dim) (c : PairChain R Y A W T n) :
    pushSpace R (f.prodMap (ContinuousMap.id E.V)) (mapsTo_prod_id f hf E) (n + E.dim)
        (crossRel R (Y := Y) a E T n z c) =
      crossRel R (Y := Y) a E T' n z (pushSpace R f hf n c) := by
  obtain ⟨τ, rfl⟩ : ∃ τ, (((singularPairProj R ({0}ᶜ : Set E.V)).f E.dim).hom) τ = z :=
    ImplicitAtlas.Full.HA.singularPairProj_surjective R ({0}ᶜ : Set E.V) E.dim z
  rw [crossRel_proj, crossRel_proj]
  refine ImplicitAtlas.Full.HA.SmallChains.chain_induction R E.dim
    (P := fun τ => pushSpace R (f.prodMap (ContinuousMap.id E.V)) (mapsTo_prod_id f hf E)
        (n + E.dim) (crossChain R (Y := Y) a E T n τ c) =
      crossChain R (Y := Y) a E T' n τ (pushSpace R f hf n c)) ?_ ?_ ?_ τ
  · simp only [map_zero, LinearMap.zero_apply]
  · intro x y hx hy
    simp only [map_add, LinearMap.add_apply, hx, hy]
  · intro σ r
    rw [crossChain_single, crossChain_single, map_smul, crossSimplex_natural]

theorem step_natural (a : A) (E : ObsSpace) (f : C(W, W')) (hf : MapsTo f T T') (F F' : ObsSpace)
    (ρ : F.V ≃L[ℝ] F'.V) {n n' : ℕ} (h : n = n') (s : ImplicitAtlas.Full.FA.CycleProduct.Top R E.V E.dim)
    (x : PairChain R Y A W T n ⊗[R] Line R F) :
    step R (Y := Y) a E T' n' F' s (xfer R h f hf ρ x) =
      xfer R (F := F.prod E) (F' := F'.prod E) (congrArg (· + E.dim) h)
        (f.prodMap (ContinuousMap.id E.V)) (mapsTo_prod_id f hf E)
        (ρ.prod (ContinuousLinearEquiv.refl ℝ E.V)) (step R (Y := Y) a E T n F s x) := by
  subst h
  induction s using TensorProduct.induction_on with
  | zero => simp only [map_zero, LinearMap.zero_apply]
  | add s t hs ht => simp only [map_add, LinearMap.add_apply, hs, ht]
  | tmul z u =>
    induction x using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul c l =>
      rw [xfer_tmul, step_tmul, step_tmul, xfer_tmul, lineMul_natural]
      exact congrArg (fun z => z ⊗ₜ[R] lineMul R F' E (lineCast R F F' ρ l) u)
        (crossRel_natural R a E f hf n z c).symm

end Natural

theorem collect_succ {A : Type} {k : ℕ} (s : Fin (k + 1) → Seed R A) (W : TopCat.{0})
    (p : spaceAll R (k + 1) s W) :
    collect R (k + 1) s W p =
      ((collect R k (Fin.tail s) (TopCat.of (W × (s 0).obs.V)) p).1.1,
        Fin.cons (α := fun i => (s i).obs.V)
          (collect R k (Fin.tail s) (TopCat.of (W × (s 0).obs.V)) p).1.2
          (collect R k (Fin.tail s) (TopCat.of (W × (s 0).obs.V)) p).2) :=
  rfl

theorem obsCollect_succ {A : Type} {k : ℕ} (s : Fin (k + 1) → Seed R A) (F : ObsSpace)
    (x : (obsAll R (k + 1) s F).V) :
    obsCollect R (k + 1) s F x =
      ((obsCollect R k (Fin.tail s) (F.prod (s 0).obs) x).1.1,
        Fin.cons (α := fun i => (s i).obs.V)
          (obsCollect R k (Fin.tail s) (F.prod (s 0).obs) x).1.2
          (obsCollect R k (Fin.tail s) (F.prod (s 0).obs) x).2) :=
  rfl

theorem crossAll_succ {I : Type} {Y : MFSet I} {A : Type} [LinearOrder A] {k : ℕ}
    (s : Fin (k + 1) → Seed R A) (W : TopCat.{0}) (T : Set W) (F : ObsSpace) (n : ℕ)
    (x : PairChain R Y A W T n ⊗[R] Line R F) :
    crossAll R Y (k + 1) s W T F n x =
      crossAll R Y k (Fin.tail s) (TopCat.of (W × (s 0).obs.V)) (crossSub T (s 0).obs)
        (F.prod (s 0).obs) (n + (s 0).obs.dim)
        (step R (Y := Y) (s 0).idx (s 0).obs T n F (s 0).val x) :=
  rfl

theorem crossAll_cons {I : Type} {Y : MFSet I} {A : Type} [LinearOrder A] {k : ℕ}
    (y : Seed R A) (s : Fin k → Seed R A) (W : TopCat.{0}) (T : Set W) (F : ObsSpace) (n : ℕ)
    (x : PairChain R Y A W T n ⊗[R] Line R F) :
    crossAll R Y (k + 1) (Fin.cons y s) W T F n x =
      crossAll R Y k s (TopCat.of (W × y.obs.V)) (crossSub T y.obs) (F.prod y.obs)
        (n + y.obs.dim) (step R (Y := Y) y.idx y.obs T n F y.val x) :=
  rfl

theorem crossAll_natural {I : Type} {Y : MFSet I} {A : Type} [LinearOrder A] :
    ∀ (k : ℕ) (s : Fin k → Seed R A) (W W' : TopCat.{0}) (T : Set W) (T' : Set W')
      (F F' : ObsSpace) (n n' : ℕ) (h : n = n') (f : C(W, W')) (hf : MapsTo f T T')
      (ρ : F.V ≃L[ℝ] F'.V),
      ∃ (h' : degAll R k s n = degAll R k s n')
        (f' : C(spaceAll R k s W, spaceAll R k s W'))
        (hf' : MapsTo f' (subAll R k s W T) (subAll R k s W' T'))
        (ρ' : (obsAll R k s F).V ≃L[ℝ] (obsAll R k s F').V),
        (∀ p, collect R k s W' (f' p) = (f (collect R k s W p).1, (collect R k s W p).2)) ∧
        (∀ x, obsCollect R k s F' (ρ' x) =
          (ρ (obsCollect R k s F x).1, (obsCollect R k s F x).2)) ∧
        ∀ x, crossAll R Y k s W' T' F' n' (xfer R h f hf ρ x) =
          xfer R h' f' hf' ρ' (crossAll R Y k s W T F n x)
  | 0, s, W, W', T, T', F, F', n, n', h, f, hf, ρ =>
    ⟨h, f, hf, ρ, fun p => Prod.ext rfl (funext fun i : Fin 0 => i.elim0),
      fun x => Prod.ext rfl (funext fun i : Fin 0 => i.elim0), fun _ => rfl⟩
  | k + 1, s, W, W', T, T', F, F', n, n', h, f, hf, ρ => by
    obtain ⟨h', f', hf', ρ', hc, ho, hx⟩ := crossAll_natural (Y := Y) k (Fin.tail s)
      (TopCat.of (W × (s 0).obs.V)) (TopCat.of (W' × (s 0).obs.V)) (crossSub T (s 0).obs)
      (crossSub T' (s 0).obs) (F.prod (s 0).obs) (F'.prod (s 0).obs) (n + (s 0).obs.dim)
      (n' + (s 0).obs.dim) (congrArg (· + (s 0).obs.dim) h)
      (f.prodMap (ContinuousMap.id (s 0).obs.V)) (mapsTo_prod_id f hf (s 0).obs)
      (ρ.prod (ContinuousLinearEquiv.refl ℝ (s 0).obs.V))
    refine ⟨h', f', hf', ρ', fun p => ?_, fun x => ?_, fun x => ?_⟩
    · refine (collect_succ R s W' (f' p)).trans ?_
      exact congrArg (fun q : (W' × (s 0).obs.V) × ((i : Fin k) → (Fin.tail s i).obs.V) =>
        ((q.1.1, Fin.cons (α := fun i => (s i).obs.V) q.1.2 q.2) :
          W' × ((i : Fin (k + 1)) → (s i).obs.V))) (hc p)
    · refine (obsCollect_succ R s F' (ρ' x)).trans ?_
      exact congrArg (fun q : (F'.V × (s 0).obs.V) × ((i : Fin k) → (Fin.tail s i).obs.V) =>
        ((q.1.1, Fin.cons (α := fun i => (s i).obs.V) q.1.2 q.2) :
          F'.V × ((i : Fin (k + 1)) → (s i).obs.V))) (ho x)
    · rw [crossAll_succ R s W', crossAll_succ R s W,
        step_natural R (s 0).idx (s 0).obs f hf F F' ρ h (s 0).val x]
      exact hx _

/-! ### Exchange of two adjacent crossings -/

theorem mapsTo_exchange {W : Type} [TopologicalSpace W] (T : Set W) (E₁ E₂ : ObsSpace) :
    MapsTo (exchangeFactors (X := W) (E := E₁.V) (F := E₂.V))
      (crossSub (crossSub T E₁) E₂) (crossSub (crossSub T E₂) E₁) := by
  intro p hp
  rw [mem_crossSub, mem_crossSub] at hp ⊢
  change (p.1.1 ∈ T ∨ p.2 ≠ 0) ∨ p.1.2 ≠ 0
  tauto

section Exchange
variable {I : Type} {Y : MFSet I} {A W : Type} [TopologicalSpace W] [LinearOrder A] {T : Set W}

theorem crossSimplex_exchange (a b : A) (E₁ E₂ : ObsSpace) (n : ℕ) (σ₁ : C(Pt E₁.dim, E₁.V))
    (σ₂ : C(Pt E₂.dim, E₂.V)) (h : n + E₁.dim + E₂.dim = n + E₂.dim + E₁.dim)
    (c : PairChain R Y A W T n) :
    pushSpace R (exchangeFactors (X := W) (E := E₁.V) (F := E₂.V)) (mapsTo_exchange T E₁ E₂)
        (n + E₂.dim + E₁.dim) (pairCast R h (crossSimplex R (Y := Y) b E₂ (crossSub T E₁)
          (n + E₁.dim) σ₂ (crossSimplex R (Y := Y) a E₁ T n σ₁ c))) =
      (-1 : R) ^ (E₁.dim * E₂.dim) • crossSimplex R (Y := Y) a E₁ (crossSub T E₂) (n + E₂.dim) σ₁
        (crossSimplex R (Y := Y) b E₂ T n σ₂ c) := by
  have key : pushSpace R (exchangeFactors (X := W) (E := E₁.V) (F := E₂.V))
          (mapsTo_exchange T E₁ E₂) (n + E₂.dim + E₁.dim) ∘ₗ (pairCast R h).toLinearMap ∘ₗ
        crossSimplex R (Y := Y) b E₂ (crossSub T E₁) (n + E₁.dim) σ₂ ∘ₗ
        crossSimplex R (Y := Y) a E₁ T n σ₁ =
      (-1 : R) ^ (E₁.dim * E₂.dim) •
        (crossSimplex R (Y := Y) a E₁ (crossSub T E₂) (n + E₂.dim) σ₁ ∘ₗ
          crossSimplex R (Y := Y) b E₂ T n σ₂) := by
    refine pairChain_ext R _ _ fun m => ?_
    have hcast : ∀ (M : ℕ) (hM : n + E₁.dim + E₂.dim = M),
        (hM ▸ augmentedCross b (n + E₁.dim) (n + E₁.dim + E₂.dim) (single ℤ σ₂ 1)
            (augmentedCross a n (n + E₁.dim) (single ℤ σ₁ 1) m) :
          augmentedChain Y A ((W × E₁.V) × E₂.V) M) =
        augmentedCross b (n + E₁.dim) M (single ℤ σ₂ 1)
          (augmentedCross a n (n + E₁.dim) (single ℤ σ₁ 1) m) := by
      intro M hM
      subst hM
      rfl
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearEquiv.coe_coe]
    change pushSpace R (exchangeFactors (X := W) (E := E₁.V) (F := E₂.V))
          (mapsTo_exchange T E₁ E₂) (n + E₂.dim + E₁.dim) (pairCast R h
          ((1 : R) ⊗ₜ[ℤ] Submodule.Quotient.mk
            (augmentedCross b (n + E₁.dim) (n + E₁.dim + E₂.dim) (single ℤ σ₂ 1)
              (augmentedCross a n (n + E₁.dim) (single ℤ σ₁ 1) m)))) =
      (-1 : R) ^ (E₁.dim * E₂.dim) • ((1 : R) ⊗ₜ[ℤ] Submodule.Quotient.mk
        (augmentedCross a (n + E₂.dim) (n + E₂.dim + E₁.dim) (single ℤ σ₁ 1)
          (augmentedCross b n (n + E₂.dim) (single ℤ σ₂ 1) m)))
    rw [pairCast_mk, hcast _ h]
    change (1 : R) ⊗ₜ[ℤ] Submodule.Quotient.mk (pushC (exchangeFactors (X := W) (E := E₁.V)
          (F := E₂.V)) (n + E₂.dim + E₁.dim) (augmentedCross b (n + E₁.dim) (n + E₂.dim + E₁.dim)
          (single ℤ σ₂ 1) (augmentedCross a n (n + E₁.dim) (single ℤ σ₁ 1) m))) = _
    rw [augmented_exchange a b n (n + E₂.dim + E₁.dim) (single ℤ σ₁ 1) (single ℤ σ₂ 1) m,
      Submodule.Quotient.mk_smul, TensorProduct.tmul_smul,
      ← Int.cast_smul_eq_zsmul R, Int.cast_pow, Int.cast_neg, Int.cast_one]
  exact LinearMap.congr_fun key c

theorem crossRel_exchange (a b : A) (E₁ E₂ : ObsSpace) (n : ℕ)
    (z₁ : (singularPair R ({0}ᶜ : Set E₁.V)).X E₁.dim)
    (z₂ : (singularPair R ({0}ᶜ : Set E₂.V)).X E₂.dim)
    (h : n + E₁.dim + E₂.dim = n + E₂.dim + E₁.dim) (c : PairChain R Y A W T n) :
    pushSpace R (exchangeFactors (X := W) (E := E₁.V) (F := E₂.V)) (mapsTo_exchange T E₁ E₂)
        (n + E₂.dim + E₁.dim) (pairCast R h (crossRel R (Y := Y) b E₂ (crossSub T E₁)
          (n + E₁.dim) z₂ (crossRel R (Y := Y) a E₁ T n z₁ c))) =
      (-1 : R) ^ (E₁.dim * E₂.dim) • crossRel R (Y := Y) a E₁ (crossSub T E₂) (n + E₂.dim) z₁
        (crossRel R (Y := Y) b E₂ T n z₂ c) := by
  obtain ⟨τ₁, rfl⟩ : ∃ τ, (((singularPairProj R ({0}ᶜ : Set E₁.V)).f E₁.dim).hom) τ = z₁ :=
    ImplicitAtlas.Full.HA.singularPairProj_surjective R ({0}ᶜ : Set E₁.V) E₁.dim z₁
  obtain ⟨τ₂, rfl⟩ : ∃ τ, (((singularPairProj R ({0}ᶜ : Set E₂.V)).f E₂.dim).hom) τ = z₂ :=
    ImplicitAtlas.Full.HA.singularPairProj_surjective R ({0}ᶜ : Set E₂.V) E₂.dim z₂
  rw [crossRel_proj, crossRel_proj, crossRel_proj, crossRel_proj]
  refine ImplicitAtlas.Full.HA.SmallChains.chain_induction R E₁.dim
    (P := fun τ₁ => pushSpace R (exchangeFactors (X := W) (E := E₁.V) (F := E₂.V))
        (mapsTo_exchange T E₁ E₂) (n + E₂.dim + E₁.dim) (pairCast R h
          (crossChain R (Y := Y) b E₂ (crossSub T E₁) (n + E₁.dim) τ₂
            (crossChain R (Y := Y) a E₁ T n τ₁ c))) =
      (-1 : R) ^ (E₁.dim * E₂.dim) •
        crossChain R (Y := Y) a E₁ (crossSub T E₂) (n + E₂.dim) τ₁
          (crossChain R (Y := Y) b E₂ T n τ₂ c)) ?_ ?_ ?_ τ₁
  · simp only [map_zero, LinearMap.zero_apply, smul_zero]
  · intro x y hx hy
    simp only [map_add, LinearMap.add_apply, smul_add, hx, hy]
  intro σ₁ r
  refine ImplicitAtlas.Full.HA.SmallChains.chain_induction R E₂.dim
    (P := fun τ₂ => pushSpace R (exchangeFactors (X := W) (E := E₁.V) (F := E₂.V))
        (mapsTo_exchange T E₁ E₂) (n + E₂.dim + E₁.dim) (pairCast R h
          (crossChain R (Y := Y) b E₂ (crossSub T E₁) (n + E₁.dim) τ₂
            (crossChain R (Y := Y) a E₁ T n (single R σ₁ r) c))) =
      (-1 : R) ^ (E₁.dim * E₂.dim) •
        crossChain R (Y := Y) a E₁ (crossSub T E₂) (n + E₂.dim) (single R σ₁ r)
          (crossChain R (Y := Y) b E₂ T n τ₂ c)) ?_ ?_ ?_ τ₂
  · simp only [map_zero, LinearMap.zero_apply, smul_zero]
  · intro x y hx hy
    simp only [map_add, LinearMap.add_apply, smul_add, hx, hy]
  intro σ₂ s
  rw [crossChain_single, crossChain_single, crossChain_single, crossChain_single]
  simp only [map_smul, crossSimplex_exchange R a b E₁ E₂ n σ₁ σ₂ h c, smul_smul]
  refine congrArg (fun z : R => z • _) ?_
  ring

/-- **Exchange of two adjacent steps.**  The chain sign and the line sign cancel. -/
theorem step_exchange (a b : A) (E₁ E₂ F : ObsSpace) (n : ℕ)
    (v : ImplicitAtlas.Full.FA.CycleProduct.Top R E₁.V E₁.dim)
    (w : ImplicitAtlas.Full.FA.CycleProduct.Top R E₂.V E₂.dim)
    (h : n + E₁.dim + E₂.dim = n + E₂.dim + E₁.dim)
    (x : PairChain R Y A W T n ⊗[R] Line R F) :
    step R (Y := Y) a E₁ (crossSub T E₂) (n + E₂.dim) (F.prod E₂) v
        (step R (Y := Y) b E₂ T n F w x) =
      xfer R (F := (F.prod E₁).prod E₂) (F' := (F.prod E₂).prod E₁) h
        (exchangeFactors (X := W) (E := E₁.V) (F := E₂.V)) (mapsTo_exchange T E₁ E₂)
        (rightSwapE F.V E₁.V E₂.V)
        (step R (Y := Y) b E₂ (crossSub T E₁) (n + E₁.dim) (F.prod E₁) w
          (step R (Y := Y) a E₁ T n F v x)) := by
  induction v using TensorProduct.induction_on with
  | zero => simp only [map_zero, LinearMap.zero_apply]
  | add s t hs ht => simp only [map_add, LinearMap.add_apply, hs, ht]
  | tmul z₁ u₁ =>
    induction w using TensorProduct.induction_on with
    | zero => simp only [map_zero, LinearMap.zero_apply]
    | add s t hs ht => simp only [map_add, LinearMap.add_apply, hs, ht]
    | tmul z₂ u₂ =>
      induction x using TensorProduct.induction_on with
      | zero => simp only [map_zero]
      | add x y hx hy => simp only [map_add, hx, hy]
      | tmul c l =>
        rw [step_tmul, step_tmul, step_tmul, step_tmul, xfer_tmul,
          crossRel_exchange R a b E₁ E₂ n z₁ z₂ h c,
          lineMul_exchange R F E₁ E₂ (rightSwapE F.V E₁.V E₂.V) (fun _ _ _ => rfl) l u₁ u₂,
          TensorProduct.smul_tmul_smul, neg_one_pow_sq, one_smul]

end Exchange

/-! ### Permutations -/

/-- The crossings in the orders `s` and `s' = s ∘ σ` differ by a canonical transport which
permutes the new coordinates by `σ`. -/
def Exch {I : Type} (Y : MFSet I) {A : Type} [LinearOrder A] {k : ℕ} (s s' : Fin k → Seed R A)
    (σ : Equiv.Perm (Fin k)) : Prop :=
  ∀ (W : TopCat.{0}) (T : Set W) (F : ObsSpace) (n : ℕ),
    ∃ (h : degAll R k s n = degAll R k s' n)
      (θ : C(spaceAll R k s W, spaceAll R k s' W))
      (hθ : MapsTo θ (subAll R k s W T) (subAll R k s' W T))
      (ω : (obsAll R k s F).V ≃L[ℝ] (obsAll R k s' F).V),
      (∀ p, (collect R k s' W (θ p)).1 = (collect R k s W p).1) ∧
      (∀ p i, HEq ((collect R k s' W (θ p)).2 i) ((collect R k s W p).2 (σ i))) ∧
      (∀ x, (obsCollect R k s' F (ω x)).1 = (obsCollect R k s F x).1) ∧
      (∀ x i, HEq ((obsCollect R k s' F (ω x)).2 i) ((obsCollect R k s F x).2 (σ i))) ∧
      ∀ x, crossAll R Y k s' W T F n x = xfer R h θ hθ ω (crossAll R Y k s W T F n x)

theorem heq_apply {ι : Type} {β : ι → Type} (f : ∀ i, β i) {i j : ι} (h : i = j) :
    HEq (f i) (f j) := by
  subst h
  rfl

section Perm
variable {I : Type} {Y : MFSet I} {A : Type} [LinearOrder A]

theorem Exch.refl {k : ℕ} (s : Fin k → Seed R A) : Exch R Y s s 1 := by
  intro W T F n
  exact ⟨rfl, ContinuousMap.id _, fun _ h => h, ContinuousLinearEquiv.refl ℝ _, fun _ => rfl,
    fun _ _ => HEq.rfl, fun _ => rfl, fun _ _ => HEq.rfl, fun x => (xfer_refl R _ _ _).symm⟩

theorem Exch.trans {k : ℕ} {s s' s'' : Fin k → Seed R A} {σ τ : Equiv.Perm (Fin k)}
    (h₁ : Exch R Y s s' σ) (h₂ : Exch R Y s' s'' τ) : Exch R Y s s'' (σ * τ) := by
  intro W T F n
  obtain ⟨h, θ, hθ, ω, c1, c2, o1, o2, m⟩ := h₁ W T F n
  obtain ⟨h', θ', hθ', ω', c1', c2', o1', o2', m'⟩ := h₂ W T F n
  refine ⟨h.trans h', θ'.comp θ, hθ'.comp hθ, ω.trans ω', fun p => ?_, fun p i => ?_,
    fun x => ?_, fun x i => ?_, fun x => ?_⟩
  · exact (c1' (θ p)).trans (c1 p)
  · exact (c2' (θ p) i).trans (c2 p (τ i))
  · exact (o1' (ω x)).trans (o1 x)
  · exact (o2' (ω x) i).trans (o2 x (τ i))
  · rw [m', m, xfer_comp]

theorem Exch.cons {k : ℕ} (x : Seed R A) {s s' : Fin k → Seed R A} {τ : Equiv.Perm (Fin k)}
    (σ : Equiv.Perm (Fin (k + 1))) (h0 : σ 0 = 0) (hs : ∀ j, σ j.succ = (τ j).succ)
    (H : Exch R Y s s' τ) : Exch R Y (Fin.cons x s) (Fin.cons x s') σ := by
  intro W T F n
  obtain ⟨h, θ, hθ, ω, c1, c2, o1, o2, m⟩ :=
    H (TopCat.of (W × x.obs.V)) (crossSub T x.obs) (F.prod x.obs) (n + x.obs.dim)
  refine ⟨h, θ, hθ, ω, fun p => ?_, fun p i => ?_, fun y => ?_, fun y i => ?_, fun y => ?_⟩
  · exact congrArg Prod.fst (c1 p)
  · refine Fin.cases ?_ (fun j => ?_) i
    · refine HEq.trans ?_ (heq_apply (β := fun i => ((Fin.cons x s : Fin (k + 1) → Seed R A)
        i).obs.V) (collect R (k + 1) (Fin.cons x s) W p).2 h0.symm)
      exact heq_of_eq (congrArg Prod.snd (c1 p))
    · refine HEq.trans ?_ (heq_apply (β := fun i => ((Fin.cons x s : Fin (k + 1) → Seed R A)
        i).obs.V) (collect R (k + 1) (Fin.cons x s) W p).2 (hs j).symm)
      exact c2 p j
  · exact congrArg Prod.fst (o1 y)
  · refine Fin.cases ?_ (fun j => ?_) i
    · refine HEq.trans ?_ (heq_apply (β := fun i => ((Fin.cons x s : Fin (k + 1) → Seed R A)
        i).obs.V) (obsCollect R (k + 1) (Fin.cons x s) F y).2 h0.symm)
      exact heq_of_eq (congrArg Prod.snd (o1 y))
    · refine HEq.trans ?_ (heq_apply (β := fun i => ((Fin.cons x s : Fin (k + 1) → Seed R A)
        i).obs.V) (obsCollect R (k + 1) (Fin.cons x s) F y).2 (hs j).symm)
      exact o2 y j
  · exact m _

theorem Exch.swap {k : ℕ} (x y : Seed R A) (s : Fin k → Seed R A)
    (σ : Equiv.Perm (Fin (k + 2))) (h0 : σ 0 = 1) (h1 : σ 1 = 0)
    (h2 : ∀ j : Fin k, σ j.succ.succ = j.succ.succ) :
    Exch R Y (Fin.cons x (Fin.cons y s)) (Fin.cons y (Fin.cons x s)) σ := by
  intro W T F n
  have hn : n + x.obs.dim + y.obs.dim = n + y.obs.dim + x.obs.dim := by omega
  obtain ⟨h, θ, hθ, ω, hc, ho, hx⟩ := crossAll_natural R (Y := Y) k s
    (TopCat.of ((W × x.obs.V) × y.obs.V)) (TopCat.of ((W × y.obs.V) × x.obs.V))
    (crossSub (crossSub T x.obs) y.obs) (crossSub (crossSub T y.obs) x.obs)
    ((F.prod x.obs).prod y.obs) ((F.prod y.obs).prod x.obs) (n + x.obs.dim + y.obs.dim)
    (n + y.obs.dim + x.obs.dim) hn
    (exchangeFactors (X := W) (E := x.obs.V) (F := y.obs.V)) (mapsTo_exchange T x.obs y.obs)
    (rightSwapE F.V x.obs.V y.obs.V)
  have h01 : (0 : Fin k.succ.succ).succ ≠ 0 := Fin.succ_ne_zero _
  refine ⟨h, θ, hθ, ω, fun p => ?_, fun p i => ?_, fun z => ?_, fun z i => ?_, fun z => ?_⟩
  · exact congrArg (fun q => q.1.1.1) (hc p)
  · have hc1 := congrArg Prod.fst (hc p)
    have hc2 := congrArg Prod.snd (hc p)
    refine Fin.cases ?_ (fun i' => ?_) i
    · refine HEq.trans ?_ (heq_apply
        (β := fun i => ((Fin.cons x (Fin.cons y s) : Fin (k + 2) → Seed R A) i).obs.V)
        (collect R (k + 2) (Fin.cons x (Fin.cons y s)) W p).2 h0.symm)
      exact heq_of_eq (congrArg (fun q => q.1.2) hc1)
    · refine Fin.cases ?_ (fun j => ?_) i'
      · refine HEq.trans ?_ (heq_apply
          (β := fun i => ((Fin.cons x (Fin.cons y s) : Fin (k + 2) → Seed R A) i).obs.V)
          (collect R (k + 2) (Fin.cons x (Fin.cons y s)) W p).2 h1.symm)
        exact heq_of_eq (congrArg (fun q => q.2) hc1)
      · refine HEq.trans ?_ (heq_apply
          (β := fun i => ((Fin.cons x (Fin.cons y s) : Fin (k + 2) → Seed R A) i).obs.V)
          (collect R (k + 2) (Fin.cons x (Fin.cons y s)) W p).2 (h2 j).symm)
        exact heq_of_eq (congrFun hc2 j)
  · exact congrArg (fun q => q.1.1.1) (ho z)
  · have ho1 := congrArg Prod.fst (ho z)
    have ho2 := congrArg Prod.snd (ho z)
    refine Fin.cases ?_ (fun i' => ?_) i
    · refine HEq.trans ?_ (heq_apply
        (β := fun i => ((Fin.cons x (Fin.cons y s) : Fin (k + 2) → Seed R A) i).obs.V)
        (obsCollect R (k + 2) (Fin.cons x (Fin.cons y s)) F z).2 h0.symm)
      exact heq_of_eq (congrArg (fun q => q.1.2) ho1)
    · refine Fin.cases ?_ (fun j => ?_) i'
      · refine HEq.trans ?_ (heq_apply
          (β := fun i => ((Fin.cons x (Fin.cons y s) : Fin (k + 2) → Seed R A) i).obs.V)
          (obsCollect R (k + 2) (Fin.cons x (Fin.cons y s)) F z).2 h1.symm)
        exact heq_of_eq (congrArg (fun q => q.2) ho1)
      · refine HEq.trans ?_ (heq_apply
          (β := fun i => ((Fin.cons x (Fin.cons y s) : Fin (k + 2) → Seed R A) i).obs.V)
          (obsCollect R (k + 2) (Fin.cons x (Fin.cons y s)) F z).2 (h2 j).symm)
        exact heq_of_eq (congrFun ho2 j)
  · refine (crossAll_cons R y (Fin.cons x s) W T F n z).trans ?_
    refine (crossAll_cons R x s (TopCat.of (W × y.obs.V)) (crossSub T y.obs) (F.prod y.obs)
      (n + y.obs.dim) _).trans ?_
    rw [step_exchange R x.idx y.idx x.obs y.obs F n x.val y.val hn z]
    refine (hx _).trans ?_
    refine congrArg (xfer R h θ hθ ω) ?_
    refine Eq.trans ?_ (crossAll_cons R x (Fin.cons y s) W T F n z).symm
    exact (crossAll_cons R y s (TopCat.of (W × x.obs.V)) (crossSub T x.obs) (F.prod x.obs)
      (n + x.obs.dim) _).symm

theorem exch_perm : ∀ (k : ℕ) (σ : Equiv.Perm (Fin k)) (s : Fin k → Seed R A),
    Exch R Y s (fun i => s (σ i)) σ := by
  intro k
  induction k with
  | zero =>
    intro σ s
    have hσ : σ = 1 := Equiv.ext fun i => i.elim0
    have hs : (fun i => s (σ i)) = s := funext fun i => i.elim0
    rw [hs, hσ]
    exact Exch.refl R s
  | succ k ih =>
    intro σ
    have hmem : σ ∈ Submonoid.closure
        (Set.range fun i : Fin k => Equiv.swap i.castSucc i.succ) := by
      rw [Equiv.Perm.mclosure_swap_castSucc_succ]
      trivial
    refine Submonoid.closure_induction
      (p := fun σ _ => ∀ s : Fin (k + 1) → Seed R A, Exch R Y s (fun i => s (σ i)) σ)
      ?_ ?_ ?_ hmem
    · rintro _ ⟨i, rfl⟩ s
      cases k with
      | zero => exact i.elim0
      | succ m =>
        refine Fin.cases ?_ (fun j => ?_) i
        · have e1 : (Fin.cons (s 0) (Fin.cons (s 1) (Fin.tail (Fin.tail s))) :
              Fin (m + 2) → Seed R A) = s := by
            have e : (Fin.cons (s 1) (Fin.tail (Fin.tail s)) : Fin (m + 1) → Seed R A) =
                Fin.tail s :=
              Fin.cons_self_tail (Fin.tail s)
            rw [e]
            exact Fin.cons_self_tail s
          have e2 : (Fin.cons (s 1) (Fin.cons (s 0) (Fin.tail (Fin.tail s))) :
              Fin (m + 2) → Seed R A) =
              fun i => s (Equiv.swap (0 : Fin (m + 1)).castSucc (0 : Fin (m + 1)).succ i) := by
            funext i
            refine Fin.cases ?_ (fun i' => ?_) i
            · change s 1 = s (Equiv.swap (0 : Fin (m + 2)) 1 0)
              rw [Equiv.swap_apply_left]
            refine Fin.cases ?_ (fun j => ?_) i'
            · change s 0 = s (Equiv.swap (0 : Fin (m + 2)) 1 1)
              rw [Equiv.swap_apply_right]
            · change s j.succ.succ = s (Equiv.swap (0 : Fin (m + 2)) 1 j.succ.succ)
              rw [Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _)]
              exact fun h => Fin.succ_ne_zero j (Fin.succ_injective _ h)
          have H := Exch.swap R (Y := Y) (s 0) (s 1) (Fin.tail (Fin.tail s))
            (Equiv.swap (0 : Fin (m + 1)).castSucc (0 : Fin (m + 1)).succ)
            (Equiv.swap_apply_left _ _) (Equiv.swap_apply_right _ _)
            (fun j => Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _)
              (fun h => Fin.succ_ne_zero j (Fin.succ_injective _ h)))
          rwa [e1, e2] at H
        · have hcs : (j.succ : Fin (m + 1)).castSucc = (j.castSucc).succ :=
            (Fin.succ_castSucc j).symm
          have h0 : Equiv.swap j.succ.castSucc j.succ.succ (0 : Fin (m + 2)) = 0 := by
            rw [hcs]
            exact Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _).symm
              (Fin.succ_ne_zero _).symm
          have hs : ∀ j' : Fin (m + 1), Equiv.swap j.succ.castSucc j.succ.succ j'.succ =
              (Equiv.swap j.castSucc j.succ j').succ := by
            intro j'
            rw [hcs]
            exact (Fin.succ_injective _).swap_apply _ _ _
          have e1 : (Fin.cons (s 0) (Fin.tail s) : Fin (m + 2) → Seed R A) = s :=
            Fin.cons_self_tail s
          have e2 : (Fin.cons (s 0)
                (fun j' => Fin.tail s (Equiv.swap j.castSucc j.succ j')) :
              Fin (m + 2) → Seed R A) =
              fun i => s (Equiv.swap j.succ.castSucc j.succ.succ i) := by
            funext i
            refine Fin.cases ?_ (fun j' => ?_) i
            · rw [h0]
              rfl
            · rw [hs]
              rfl
          have H := Exch.cons R (Y := Y) (s 0) (Equiv.swap j.succ.castSucc j.succ.succ) h0 hs
            (ih (Equiv.swap j.castSucc j.succ) (Fin.tail s))
          rwa [e1, e2] at H
    · intro s
      exact Exch.refl R s
    · intro x y _ _ hx hy s
      exact Exch.trans R (hx s) (hy (fun i => s (x i)))

end Perm

/-! ### The formula -/

section Formula
variable {I I' : Type} {Y : MFSet I} {Y' : MFSet I'} {A A' X X' : Type} [TopologicalSpace X]
  [TopologicalSpace X'] {T : Set X} {T' : Set X'} {F F' : ObsSpace} {New : Type} [Fintype New]
  (κ : StepData R Y Y' A A' X X' T T' F F' New)

theorem piEnum_apply {k : ℕ} (en : Fin k ≃ New) (v : ∀ i, (κ.seeds en i).obs.V) (i : Fin k) :
    κ.piEnum en v (en i) = v i :=
  Equiv.piCongrLeft_apply_apply (fun c => (κ.seed c).obs.V) en v i

theorem piEnum_congr {k : ℕ} (en en' : Fin k ≃ New) (σ : Equiv.Perm (Fin k))
    (hσ : ∀ i, en (σ i) = en' i) (v : ∀ i, (κ.seeds en i).obs.V)
    (v' : ∀ i, (κ.seeds en' i).obs.V) (h : ∀ i, HEq (v' i) (v (σ i))) :
    κ.piEnum en' v' = κ.piEnum en v := by
  funext c
  obtain ⟨i, rfl⟩ := en'.surjective c
  refine eq_of_heq ?_
  refine (heq_of_eq (piEnum_apply R κ en' v' i)).trans ((h i).trans ?_)
  refine (heq_of_eq (piEnum_apply R κ en v (σ i)).symm).trans ?_
  exact heq_apply (β := fun c => (κ.seed c).obs.V) (κ.piEnum en v) (hσ i)

/-- The pushforward along `φ` and a map `g` of pairs. -/
def gpush {Z : Type} [TopologicalSpace Z] {S : Set Z} (g : C(Z, X')) (hg : MapsTo g S T') (N : ℕ) :
    PairChain R Y A' Z S N →ₗ[R] PairChain R Y' A' X' T' N :=
  pairLift R (augmentedPush Y Y' A' Z X' κ.φ g N)
    (fun c hc => augmentedPush_mem_subspace κ.φ g hg N c hc)

theorem gpush_transfer {Z Z' : Type} [TopologicalSpace Z] [TopologicalSpace Z'] {S : Set Z}
    {S' : Set Z'} (g : C(Z, X')) (hg : MapsTo g S T') (g' : C(Z', X')) (hg' : MapsTo g' S' T')
    (θ : C(Z, Z')) (hθ : MapsTo θ S S') (e : g'.comp θ = g) {N N' M : ℕ} (h : N = N')
    (h₁ : N = M) (h₂ : N' = M) (c : PairChain R Y A' Z S N) :
    pairCast R h₂ (gpush R κ g' hg' N' (pushSpace R θ hθ N' (pairCast R h c))) =
      pairCast R h₁ (gpush R κ g hg N c) := by
  subst h
  subst h₁
  change gpush R κ g' hg' N (pushSpace R θ hθ N c) = gpush R κ g hg N c
  have key : gpush R κ g' hg' N ∘ₗ pushSpace R θ hθ N = gpush R κ g hg N := by
    refine pairChain_ext R _ _ fun m => ?_
    change (1 : R) ⊗ₜ[ℤ] Submodule.Quotient.mk
          (augmentedPush Y Y' A' Z' X' κ.φ g' N (pushC θ N m)) =
      (1 : R) ⊗ₜ[ℤ] Submodule.Quotient.mk (augmentedPush Y Y' A' Z X' κ.φ g N m)
    have hcomp := augmentedPush_comp (Y := Y) (Y' := Y) (Y'' := Y') (A := A')
      (FaceIndex.Hom.id Y.toFaceIndex) (valid_id Y) κ.φ κ.valid θ g' N
    rw [e] at hcomp
    exact congrArg (fun z => (1 : R) ⊗ₜ[ℤ] Submodule.Quotient.mk z)
      (LinearMap.congr_fun hcomp m).symm
  exact LinearMap.congr_fun key c

end Formula

/-- **The canonical formula does not depend on the enumeration of the new indices.** -/
theorem proved : ∀ (R : Type) [CommRing R] {I I' : Type} (Y : MFSet I) (Y' : MFSet I')
    (A A' X X' : Type) [TopologicalSpace X] [TopologicalSpace X'] [LinearOrder A]
    [LinearOrder A'] (T : Set X) (T' : Set X') (F F' : ObsSpace) (New : Type) [Fintype New]
    (κ : StepData R Y Y' A A' X X' T T' F F' New) (k : ℕ) (en en' : Fin k ≃ New) (n : ℕ),
    κ.canonical en n = κ.canonical en' n := by
  intro R _ I I' Y Y' A A' X X' _ _ _ _ T T' F F' New _ κ k en en' n
  set σ : Equiv.Perm (Fin k) := en'.trans en.symm with hσdef
  have hσ : ∀ i, en (σ i) = en' i := fun i => en.apply_symm_apply (en' i)
  have hs : (fun i => κ.seeds en (σ i)) = κ.seeds en' :=
    funext fun i => congrArg κ.seed (hσ i)
  have H : Exch R Y (κ.seeds en) (κ.seeds en') σ := by
    rw [← hs]
    exact exch_perm R k σ (κ.seeds en)
  obtain ⟨h, θ, hθ, ω, c1, c2, o1, o2, m⟩ := H (TopCat.of X) T F n
  have hmap : (κ.enumMap en').comp θ = κ.enumMap en := by
    refine ContinuousMap.ext fun p => ?_
    change κ.g ((collect R k (κ.seeds en') (TopCat.of X) (θ p)).1,
        κ.piEnum en' (collect R k (κ.seeds en') (TopCat.of X) (θ p)).2) =
      κ.g ((collect R k (κ.seeds en) (TopCat.of X) p).1,
        κ.piEnum en (collect R k (κ.seeds en) (TopCat.of X) p).2)
    rw [c1 p, piEnum_congr R κ en en' σ hσ _ _ (c2 p)]
  have hobs : ω.trans (κ.obsEnum en') = κ.obsEnum en := by
    refine ContinuousLinearEquiv.ext (funext fun x => ?_)
    change κ.obsEquiv ((obsCollect R k (κ.seeds en') F (ω x)).1,
        κ.piEnum en' (obsCollect R k (κ.seeds en') F (ω x)).2) =
      κ.obsEquiv ((obsCollect R k (κ.seeds en) F x).1,
        κ.piEnum en (obsCollect R k (κ.seeds en) F x).2)
    rw [o1 x, piEnum_congr R κ en en' σ hσ _ _ (o2 x)]
  have key : ∀ y : PairChain R Y A' (spaceAll R k (κ.seeds en) (TopCat.of X))
        (subAll R k (κ.seeds en) (TopCat.of X) T) (degAll R k (κ.seeds en) n) ⊗[R]
        Line R (obsAll R k (κ.seeds en) F),
      TensorProduct.map
          ((pairCast R (κ.degAll_seeds en' n)).toLinearMap ∘ₗ κ.pushPair en' n)
          (lineCast R (obsAll R k (κ.seeds en') F) F' (κ.obsEnum en'))
          (xfer R h θ hθ ω y) =
        TensorProduct.map
          ((pairCast R (κ.degAll_seeds en n)).toLinearMap ∘ₗ κ.pushPair en n)
          (lineCast R (obsAll R k (κ.seeds en) F) F' (κ.obsEnum en)) y := by
    intro y
    induction y using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul c l =>
      rw [xfer_tmul, TensorProduct.map_tmul, TensorProduct.map_tmul, ← lineCast_trans, hobs]
      exact congrArg (fun z => z ⊗ₜ[R] lineCast R (obsAll R k (κ.seeds en) F) F' (κ.obsEnum en) l)
        (gpush_transfer R κ (κ.enumMap en) (κ.enumMap_mapsTo en) (κ.enumMap en')
          (κ.enumMap_mapsTo en') θ hθ hmap h (κ.degAll_seeds en n) (κ.degAll_seeds en' n) c)
  refine LinearMap.ext fun z => ?_
  unfold StepData.canonical
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply,
    m]
  exact (key _).symm

end ImplicitAtlas.Impl.Full.EQ.CanonicalLaws.Enumeration

end

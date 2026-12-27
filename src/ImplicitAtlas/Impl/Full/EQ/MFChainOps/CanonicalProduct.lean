import ImplicitAtlas.Impl.Full.EQ.MFChainOps.CanonicalStep
import ImplicitAtlas.Impl.Full.EQ.MFChainOps.External
import ImplicitAtlas.Impl.Full.FA.AugmentedFlow.Signs
import ImplicitAtlas.Specs.Full.VA.AtlasProductCore

/-!
The product version of the canonical chain-level formula (Pardon (7.3.6) and (7.3.8)).

The two pair chains are first multiplied by the external product of augmented chains (which carries
its own Koszul sign) and the two orientation lines by `prodDual`; then the canonical step of
`CanonicalStep` crosses with the seeds of the new indices and pushes forward.

The sign in front of the formula is not part of it.  The two signs are recorded at the end; they are
the ones of the singular-chain product of FA.
-/

open CategoryTheory Set
open scoped TensorProduct

noncomputable section

namespace ImplicitAtlas.Full.EQ.MFChainOps.Canonical

open Classical
open ImplicitAtlas.Full.HA (singularPair singularPairProj singularChain pairMap)

set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 1000000

/-! ### Bilinear maps on quotients and base changes -/

/-- A bilinear map of abelian groups descends to quotients. -/
def quotBilin {M1 M2 M : Type} [AddCommGroup M1] [AddCommGroup M2] [AddCommGroup M]
    (S1 : Submodule ℤ M1) (S2 : Submodule ℤ M2) (S : Submodule ℤ M) (f : M1 →ₗ[ℤ] M2 →ₗ[ℤ] M)
    (h1 : ∀ a ∈ S1, ∀ b, f a b ∈ S) (h2 : ∀ a, ∀ b ∈ S2, f a b ∈ S) :
    M1 ⧸ S1 →ₗ[ℤ] M2 ⧸ S2 →ₗ[ℤ] M ⧸ S :=
  S1.liftQ
    { toFun := fun a => S2.liftQ (S.mkQ ∘ₗ f a) fun b hb =>
        LinearMap.mem_ker.2 ((Submodule.Quotient.mk_eq_zero S).2 (h2 a b hb))
      map_add' := fun a a' => Submodule.linearMap_qext _ (LinearMap.ext fun b => by
        show Submodule.Quotient.mk (p := S) (f (a + a') b) =
          Submodule.Quotient.mk (p := S) (f a b) + Submodule.Quotient.mk (p := S) (f a' b)
        rw [map_add, LinearMap.add_apply, Submodule.Quotient.mk_add])
      map_smul' := fun n a => Submodule.linearMap_qext _ (LinearMap.ext fun b => by
        show Submodule.Quotient.mk (p := S) (f (n • a) b) =
          n • Submodule.Quotient.mk (p := S) (f a b)
        rw [map_smul, LinearMap.smul_apply, Submodule.Quotient.mk_smul]) }
    (fun a ha => LinearMap.mem_ker.2 (Submodule.linearMap_qext _ (LinearMap.ext fun b =>
      (Submodule.Quotient.mk_eq_zero S).2 (h1 a ha b))))

theorem quotBilin_mk {M1 M2 M : Type} [AddCommGroup M1] [AddCommGroup M2] [AddCommGroup M]
    (S1 : Submodule ℤ M1) (S2 : Submodule ℤ M2) (S : Submodule ℤ M) (f : M1 →ₗ[ℤ] M2 →ₗ[ℤ] M)
    (h1 : ∀ a ∈ S1, ∀ b, f a b ∈ S) (h2 : ∀ a, ∀ b ∈ S2, f a b ∈ S) (a : M1) (b : M2) :
    quotBilin S1 S2 S f h1 h2 (Submodule.Quotient.mk a) (Submodule.Quotient.mk b) =
      Submodule.Quotient.mk (f a b) :=
  rfl

variable (R : Type) [CommRing R]

/-- The base change of a bilinear map of abelian groups. -/
def baseBilin {M1 M2 M : Type} [AddCommGroup M1] [AddCommGroup M2] [AddCommGroup M]
    (f : M1 →ₗ[ℤ] M2 →ₗ[ℤ] M) : R ⊗[ℤ] M1 →ₗ[R] R ⊗[ℤ] M2 →ₗ[R] R ⊗[ℤ] M :=
  LinearMap.liftBaseChange R (LinearMap.baseChangeHom ℤ R M2 M ∘ₗ f)

theorem baseBilin_tmul {M1 M2 M : Type} [AddCommGroup M1] [AddCommGroup M2] [AddCommGroup M]
    (f : M1 →ₗ[ℤ] M2 →ₗ[ℤ] M) (r s : R) (a : M1) (b : M2) :
    baseBilin R f (r ⊗ₜ[ℤ] a) (s ⊗ₜ[ℤ] b) = (r * s) ⊗ₜ[ℤ] f a b := by
  unfold baseBilin
  rw [LinearMap.liftBaseChange_tmul, LinearMap.smul_apply, LinearMap.comp_apply]
  show r • (LinearMap.baseChange R (f a)) (s ⊗ₜ[ℤ] b) = _
  rw [LinearMap.baseChange_tmul, TensorProduct.smul_tmul', smul_eq_mul]

/-! ### The product before the crossings -/

section Product
variable {I1 I2 K : Type} {Y1 : MFSet I1} {Y2 : MFSet I2} {Z : MFSet K} {A1 A2 X1 X2 : Type}
  [TopologicalSpace X1] [TopologicalSpace X2] [LinearOrder A1] [LinearOrder A2]
  (μ : (Y1.toFaceIndex.prod Y2.toFaceIndex).Hom Z.toFaceIndex) (hμ : μ.Valid)

/-- The subspace of the product of the pairs `(X1, T1)` and `(X2, T2)`. -/
def prodSub (T1 : Set X1) (T2 : Set X2) : Set (X1 × X2) := T1 ×ˢ Set.univ ∪ Set.univ ×ˢ T2

/-- The external product of pair chains. -/
def extPair (T1 : Set X1) (T2 : Set X2) (p q : ℕ) :
    PairChain R Y1 A1 X1 T1 p →ₗ[R] PairChain R Y2 A2 X2 T2 q →ₗ[R]
      PairChain R Z (A1 ⊕ₗ A2) (X1 × X2) (prodSub T1 T2) (p + q) :=
  baseBilin R (quotBilin (augmentedSubspaceChains Y1 A1 T1 p) (augmentedSubspaceChains Y2 A2 T2 q)
    (augmentedSubspaceChains Z (A1 ⊕ₗ A2) (prodSub T1 T2) (p + q))
    (extCross μ hμ p q (p + q))
    (fun a ha b => subspace_mono Set.subset_union_left _
      (extCross_mem_subspace μ hμ p q (p + q) a ha b (mem_subspace_univ q b)))
    (fun a b hb => subspace_mono Set.subset_union_right _
      (extCross_mem_subspace μ hμ p q (p + q) a (mem_subspace_univ p a) b hb)))

omit [LinearOrder A1] [LinearOrder A2] in
theorem extPair_tmul (T1 : Set X1) (T2 : Set X2) (p q : ℕ) (r s : R)
    (a : augmentedChain Y1 A1 X1 p) (b : augmentedChain Y2 A2 X2 q) :
    extPair R μ hμ T1 T2 p q (r ⊗ₜ[ℤ] Submodule.Quotient.mk a)
        (s ⊗ₜ[ℤ] Submodule.Quotient.mk b) =
      (r * s) ⊗ₜ[ℤ] Submodule.Quotient.mk (extCross μ hμ p q (p + q) a b) := by
  unfold extPair
  rw [baseBilin_tmul, quotBilin_mk]

/-- The external product of pair chains with their orientation lines. -/
def prodPre (T1 : Set X1) (T2 : Set X2) (p q : ℕ) (F1 F2 : ObsSpace) :
    (PairChain R Y1 A1 X1 T1 p ⊗[R] Line R F1) ⊗[R]
        (PairChain R Y2 A2 X2 T2 q ⊗[R] Line R F2) →ₗ[R]
      PairChain R Z (A1 ⊕ₗ A2) (X1 × X2) (prodSub T1 T2) (p + q) ⊗[R] Line R (F1.prod F2) :=
  TensorProduct.map (TensorProduct.lift (extPair R μ hμ T1 T2 p q))
      (TensorProduct.lift (lineMul R F1 F2)) ∘ₗ
    (TensorProduct.tensorTensorTensorComm R _ _ _ _).toLinearMap

omit [LinearOrder A1] [LinearOrder A2] in
theorem prodPre_tmul (T1 : Set X1) (T2 : Set X2) (p q : ℕ) (F1 F2 : ObsSpace)
    (c1 : PairChain R Y1 A1 X1 T1 p) (l1 : Line R F1) (c2 : PairChain R Y2 A2 X2 T2 q)
    (l2 : Line R F2) :
    prodPre R μ hμ T1 T2 p q F1 F2 ((c1 ⊗ₜ[R] l1) ⊗ₜ[R] (c2 ⊗ₜ[R] l2)) =
      extPair R μ hμ T1 T2 p q c1 c2 ⊗ₜ[R] lineMul R F1 F2 l1 l2 :=
  rfl

/-! ### The product formula -/

variable {I' : Type} {Y' : MFSet I'} {A' X' : Type} [TopologicalSpace X'] [LinearOrder A']
  {T1 : Set X1} {T2 : Set X2} {T' : Set X'} {F1 F2 F' : ObsSpace} {New : Type} [Fintype New]

/-- **The canonical product formula**: the external product followed by the canonical step. -/
def canonicalProd
    (κ : StepData R Z Y' (A1 ⊕ₗ A2) A' (X1 × X2) X' (prodSub T1 T2) T' (F1.prod F2) F' New)
    {k : ℕ} (en : Fin k ≃ New) (p q : ℕ) :
    (PairChain R Y1 A1 X1 T1 p ⊗[R] Line R F1) ⊗[R]
        (PairChain R Y2 A2 X2 T2 q ⊗[R] Line R F2) →ₗ[R]
      PairChain R Y' A' X' T' (p + q + κ.degree) ⊗[R] Line R F' :=
  κ.canonical en (p + q) ∘ₗ prodPre R μ hμ T1 T2 p q F1 F2

/-- With no new index the product formula is the pushforward of the renamed external product. -/
theorem canonicalProd_nil [IsEmpty New]
    (κ : StepData R Z Y' (A1 ⊕ₗ A2) A' (X1 × X2) X' (prodSub T1 T2) T' (F1.prod F2) F' New)
    (en : Fin 0 ≃ New) (p q : ℕ) (h : p + q = p + q + κ.degree) :
    canonicalProd R μ hμ κ en p q =
      TensorProduct.map ((pairCast R h).toLinearMap ∘ₗ κ.pushRelabel (p + q))
          (lineCast R (F1.prod F2) F' κ.baseObs) ∘ₗ
        prodPre R μ hμ T1 T2 p q F1 F2 := by
  unfold canonicalProd
  rw [κ.canonical_nil en (p + q) h]

end Product

/-! ### The signs -/

/-- The internal sign of the product of twisted chains: the exponent of the sign in
`VA.PartialProductFormula`, for atlases of dimensions `d`, `e`, obstruction dimensions `mX`, `mY`
and a second factor of chain degree `q`.  See `partialProductFormula_prodInternalSign`. -/
def prodInternalSign (d e : ℤ) (mX mY q : ℕ) : R :=
  HA.shiftSign R ((d + (mX : ℤ)) * (e + (mY : ℤ) - (q : ℤ)) + (mX : ℤ) * e)

/-- The sign of the product on the relative models: the internal sign times the orientation sign
`(-1)^{vdim X · codim s'}` of (7.3.6). -/
def relProdSign (d e : ℤ) (mX mY q : ℕ) (V c' : ℤ) : R :=
  prodInternalSign R d e mX mY q * ((FA.AugmentedFlow.prodSignValue V c' : ℤ) : R)

/-- The sign of the product on the obstruction models (7.3.8). -/
def obsProdSign (mX mY q : ℕ) : R :=
  HA.shiftSign R ((mX : ℤ) * ((mY : ℤ) - (q : ℤ))) * ((FA.AugmentedFlow.obsProdSignValue : ℤ) : R)

/-- The obstruction sign is the internal sign of atlases of dimension `0`. -/
theorem obsProdSign_eq (mX mY q : ℕ) : obsProdSign R mX mY q = prodInternalSign R 0 0 mX mY q := by
  unfold obsProdSign prodInternalSign FA.AugmentedFlow.obsProdSignValue
  rw [Units.val_one, Int.cast_one, mul_one]
  congr 1
  ring

section Check
variable {X Y : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
  {ι κ : Type} [DecidableEq ι] [DecidableEq κ] [Fintype ι] [Fintype κ] {d e : ℤ}
  {R : Type} [CommRing R]

open ImplicitAtlas.Full.VA in
/-- The sign of `VA.PartialProductFormula` is `prodInternalSign`.  The statement is that of the
formula with the sign replaced by the definition, so it fails to elaborate if the two differ. -/
theorem partialProductFormula_prodInternalSign (A : GA.Atlas X ι d) (B : GA.Atlas Y κ e)
    (P : GA.Atlas (X × Y) (ι ⊕ κ) (d + e))
    (chart : ∀ (I : Finset ι) (J : Finset κ),
      P.charts.space (productIndex I J) ≃ₜ A.charts.space I × B.charts.space J)
    (partialProduct : ∀ (I₁ J₁ : Finset ι) (I₂ J₂ : Finset κ) (K₁ : KSet X) (K₂ : KSet Y),
      HA.tensorCx ((partialRel A R I₁ J₁).obj K₁) ((partialRel B R I₂ J₂).obj K₂) ⟶
        (partialRel P R (productIndex I₁ I₂) (productIndex J₁ J₂)).obj (productSupport K₁ K₂))
    (h : PartialProductFormula A B P chart partialProduct)
    (I₁ J₁ : Finset ι) (I₂ J₂ : Finset κ) (K₁ : KSet X) (K₂ : KSet Y) :
    ∃ (Φ : (GA.E A.lab Finset.univ × GA.E B.lab Finset.univ) ≃L[ℝ] GA.E P.lab Finset.univ)
      (ψ : C(↥(deform A I₁ J₁) × ↥(deform B I₂ J₂),
        ↥(deform P (productIndex I₁ I₂) (productIndex J₁ J₂))))
      (hψ : Set.MapsTo ψ
        (HA.relativeShuffleSet (supp A I₁ J₁ K₁)ᶜ (supp B I₂ J₂ K₂)ᶜ)
        (supp P (productIndex I₁ I₂) (productIndex J₁ J₂) (productSupport K₁ K₂))ᶜ)
      (hdim : GA.dimE A.lab Finset.univ + GA.dimE B.lab Finset.univ = GA.dimE P.lab Finset.univ),
      IsProductObsEquiv Φ ∧ IsProductDeformMap A B P chart Φ I₁ J₁ I₂ J₂ ψ ∧
      ∀ (p q : ℕ) (x : (twistedChains A R I₁ J₁ K₁).X p) (y : (twistedChains B R I₂ J₂ K₂).X q),
        fixedVal R P.lab Finset.univ _ _ (p + q)
          ((HA.regradeIso R (d + e + (GA.dimE P.lab Finset.univ : ℤ))
              (twistedChains P R (productIndex I₁ I₂) (productIndex J₁ J₂) (productSupport K₁ K₂))
              (p + q)).hom
            ((partialProduct I₁ J₁ I₂ J₂ K₁ K₂).f
              (d + e + (GA.dimE P.lab Finset.univ : ℤ) - ((p + q : ℕ) : ℤ))
              (HA.tensorIn ((partialRel A R I₁ J₁).obj K₁) ((partialRel B R I₂ J₂).obj K₂)
                (d + e + (GA.dimE P.lab Finset.univ : ℤ) - ((p + q : ℕ) : ℤ))
                (d + (GA.dimE A.lab Finset.univ : ℤ) - (p : ℤ))
                (e + (GA.dimE B.lab Finset.univ : ℤ) - (q : ℤ))
                (by have := hdim; push_cast; omega)
                ((HA.regradeIso R (d + (GA.dimE A.lab Finset.univ : ℤ))
                    (twistedChains A R I₁ J₁ K₁) p).inv x ⊗ₜ[R]
                  (HA.regradeIso R (e + (GA.dimE B.lab Finset.univ : ℤ))
                    (twistedChains B R I₂ J₂ K₂) q).inv y)))) =
        prodInternalSign R d e (GA.dimE A.lab Finset.univ) (GA.dimE B.lab Finset.univ) q •
          TensorProduct.map ((HA.pairMap R _ _ ψ hψ).f (p + q)).hom' LinearMap.id
            (TwistedShuffle.tensorPair
              (HA.relativeShuffle R (supp A I₁ J₁ K₁)ᶜ (supp B I₂ J₂ K₂)ᶜ p q)
              (ExteriorDual.prodDual R Φ (GA.dimE A.lab Finset.univ) (GA.dimE B.lab Finset.univ)
                (GA.dimE P.lab Finset.univ) hdim (finrank_obstruction _ _)
                (finrank_obstruction _ _))
              (fixedVal R A.lab Finset.univ _ _ p x) (fixedVal R B.lab Finset.univ _ _ q y)) :=
  h I₁ J₁ I₂ J₂ K₁ K₂

end Check

end ImplicitAtlas.Full.EQ.MFChainOps.Canonical

end

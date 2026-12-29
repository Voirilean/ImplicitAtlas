import ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.Product.PObs

/-!
# The local class of an exterior product representative

The class of the product of two slice representatives at the product point is the product of
their classes, with the Koszul sign of the middle exchange.
-/

noncomputable section

open CategoryTheory TopologicalSpace
open scoped TensorProduct Classical

set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 1000000

namespace ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.Product

open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.VA
open ImplicitAtlas.Full.GA.NormalProduct
open ImplicitAtlas.Impl.Full.VA.PartialOrientationStalk.Coh
open ImplicitAtlas.Full.HA.Impl.LocalCross (pointMap_comp)

section Algebra

variable {R : Type} [CommRing R]

theorem eval_tensorPair {M N Q DA DB DP : Type} [AddCommGroup M] [Module R M] [AddCommGroup N]
    [Module R N] [AddCommGroup Q] [Module R Q] [AddCommGroup DA] [Module R DA] [AddCommGroup DB]
    [Module R DB] [AddCommGroup DP] [Module R DP]
    (sh : M →ₗ[R] N →ₗ[R] Q)
    (g : Module.Dual R DA →ₗ[R] Module.Dual R DB →ₗ[R] Module.Dual R DP)
    (ωA : DA) (ωB : DB) (ω : DP) (s : R) (h : ∀ u v, g u v ω = s * (u ωA * v ωB))
    (a : M ⊗[R] Module.Dual R DA) (b : N ⊗[R] Module.Dual R DB) :
    TensorProduct.rid R Q (TensorProduct.map LinearMap.id (Module.Dual.eval R DP ω)
        (TwistedShuffle.tensorPair sh g a b)) =
      s • sh (TensorProduct.rid R M (TensorProduct.map LinearMap.id (Module.Dual.eval R DA ωA) a))
        (TensorProduct.rid R N (TensorProduct.map LinearMap.id (Module.Dual.eval R DB ωB) b)) := by
  induction a using TensorProduct.induction_on with
  | zero => simp only [map_zero, LinearMap.zero_apply, smul_zero]
  | add a a' ha ha' =>
    simp only [map_add, LinearMap.add_apply, ha, ha', smul_add]
  | tmul x u =>
    induction b using TensorProduct.induction_on with
    | zero => simp only [map_zero, smul_zero]
    | add b b' hb hb' =>
      simp only [map_add, hb, hb', smul_add]
    | tmul y v =>
      rw [TwistedShuffle.tensorPair_tmul]
      simp only [TensorProduct.map_tmul, LinearMap.id_coe, id_eq, TensorProduct.rid_tmul,
        Module.Dual.eval_apply, h, map_smul, LinearMap.smul_apply, smul_smul, mul_assoc]
      rw [mul_comm (v ωB) (u ωA)]

theorem rid_eval_map {M Q D : Type} [AddCommGroup M] [Module R M] [AddCommGroup Q] [Module R Q]
    [AddCommGroup D] [Module R D] (f : M →ₗ[R] Q) (ω : D) (t : M ⊗[R] Module.Dual R D) :
    TensorProduct.rid R Q (TensorProduct.map LinearMap.id (Module.Dual.eval R D ω)
        (TensorProduct.map f LinearMap.id t)) =
      f (TensorProduct.rid R M (TensorProduct.map LinearMap.id (Module.Dual.eval R D ω) t)) := by
  induction t using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add a b ha hb => simp only [map_add, ha, hb]
  | tmul x u =>
    simp only [TensorProduct.map_tmul, LinearMap.id_coe, id_eq, TensorProduct.rid_tmul, map_smul]

end Algebra

section Geometry

variable {X Y : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
  {ι κ : Type} [DecidableEq ι] [DecidableEq κ] [Fintype ι] [Fintype κ] {dA dB : ℤ}
  {A : GA.Atlas X ι dA} {B : GA.Atlas Y κ dB} {P : GA.Atlas (X × Y) (ι ⊕ κ) (dA + dB)}
  {chart : ∀ (I : Finset ι) (J : Finset κ),
    P.charts.space (productIndex I J) ≃ₜ A.charts.space I × B.charts.space J}

/-- The product of two regular chart points. -/
def regProd (hc : IsProductCharts A B P chart) (I : Finset ι) (J : Finset κ) :
    C(A.Regular I × B.Regular J, P.Regular (productIndex I J)) :=
  ⟨fun p => ⟨(chart I J).symm (p.1.val, p.2.val), (hc.reg I J _).2 (by
      rw [Homeomorph.apply_symm_apply]
      exact ⟨p.1.property, p.2.property⟩)⟩,
    Continuous.subtype_mk ((chart I J).symm.continuous.comp
      ((continuous_subtype_val.comp continuous_fst).prod_mk
        (continuous_subtype_val.comp continuous_snd))) _⟩

theorem regProd_injective (hc : IsProductCharts A B P chart) (I : Finset ι) (J : Finset κ) :
    Function.Injective (regProd hc I J) := by
  intro a b h
  have e := (chart I J).symm.injective (congrArg Subtype.val h)
  obtain ⟨e1, e2⟩ := Prod.mk.inj e
  exact Prod.ext (Subtype.ext e1) (Subtype.ext e2)

/-- The middle exchange of slice coordinates. -/
def midSwap (I : Finset ι) (J : Finset κ) :
    C(SliceSpace A I × SliceSpace B J,
      (A.Regular I × B.Regular J) ×
        (GA.E A.lab (Finset.univ \ I) × GA.E B.lab (Finset.univ \ J))) :=
  ⟨fun t => ((t.1.1, t.2.1), (t.1.2, t.2.2)),
    ((continuous_fst.comp continuous_fst).prod_mk
      (continuous_fst.comp continuous_snd)).prod_mk
    ((continuous_snd.comp continuous_fst).prod_mk (continuous_snd.comp continuous_snd))⟩

theorem midSwap_injective (I : Finset ι) (J : Finset κ) :
    Function.Injective (midSwap (A := A) (B := B) I J) := by
  intro a b h
  obtain ⟨h1, h2⟩ := Prod.mk.inj
    (show ((a.1.1, a.2.1), (a.1.2, a.2.2)) = ((b.1.1, b.2.1), (b.1.2, b.2.2)) from h)
  obtain ⟨p, q⟩ := Prod.mk.inj h1
  obtain ⟨r, t⟩ := Prod.mk.inj h2
  exact Prod.ext (Prod.ext p r) (Prod.ext q t)

theorem sliceProd_eq (hc : IsProductCharts A B P chart) (I : Finset ι) (J : Finset κ)
    (Φ : (GA.E A.lab Finset.univ × GA.E B.lab Finset.univ) ≃L[ℝ] GA.E P.lab Finset.univ)
    (hΦ : IsProductObsEquiv Φ) :
    sliceProd hc I J Φ =
      (ContinuousMap.prodMap (regProd hc I J) (prodOut A B P Φ I J)).comp (midSwap I J) := by
  refine ContinuousMap.ext fun m => Prod.ext rfl (funext fun a => ?_)
  have ha := (Finset.mem_sdiff.1 a.2).2
  change Φ (sliceVec A I m.1.1 m.1.2, sliceVec B J m.2.1 m.2.2) ⟨a.val, Finset.mem_univ _⟩ =
    Φ (joinMap A I (0, m.1.2), joinMap B J (0, m.2.2)) ⟨a.val, Finset.mem_univ _⟩
  obtain ⟨s, hs⟩ := a
  cases s with
  | inl α =>
    have hα : α ∉ I := fun h => ha (by simpa [productIndex] using h)
    apply eq_of_heq
    refine (hΦ.1 _ α).trans ((heq_of_eq ?_).trans (hΦ.1 _ α).symm)
    change sliceVec A I m.1.1 m.1.2 ⟨α, Finset.mem_univ _⟩ =
      joinMap A I (0, m.1.2) ⟨α, Finset.mem_univ _⟩
    rw [sliceVec_neg A I _ _ _ hα, joinMap_not_mem A I 0 m.1.2 α hα]
  | inr β =>
    have hβ : β ∉ J := fun h => ha (by simpa [productIndex] using h)
    apply eq_of_heq
    refine (hΦ.2 _ β).trans ((heq_of_eq ?_).trans (hΦ.2 _ β).symm)
    change sliceVec B J m.2.1 m.2.2 ⟨β, Finset.mem_univ _⟩ =
      joinMap B J (0, m.2.2) ⟨β, Finset.mem_univ _⟩
    rw [sliceVec_neg B J _ _ _ hβ, joinMap_not_mem B J 0 m.2.2 β hβ]

theorem sliceProd_injective (hc : IsProductCharts A B P chart) (I : Finset ι) (J : Finset κ)
    (Φ : (GA.E A.lab Finset.univ × GA.E B.lab Finset.univ) ≃L[ℝ] GA.E P.lab Finset.univ)
    (hΦ : IsProductObsEquiv Φ) : Function.Injective (sliceProd hc I J Φ) := by
  intro a b h
  rw [sliceProd_eq hc I J Φ hΦ] at h
  obtain ⟨h1, h2⟩ := Prod.mk.inj
    (show (regProd hc I J (midSwap I J a).1, prodOut A B P Φ I J (midSwap I J a).2) =
      (regProd hc I J (midSwap I J b).1, prodOut A B P Φ I J (midSwap I J b).2) from h)
  exact midSwap_injective I J (Prod.ext (regProd_injective hc I J h1)
    (prodOut_injective A B P Φ hΦ I J h2))

theorem shuffle_mapsTo_of_injective {U V W : Type} (f : U × V → W) (hf : Function.Injective f)
    (x : U) (y : V) (w : W) (h : f (x, y) = w) :
    Set.MapsTo f (HA.relativeShuffleSet ({x}ᶜ : Set U) ({y}ᶜ : Set V)) {w}ᶜ := by
  intro m hm hw
  have e : m = (x, y) := hf (hw.trans h.symm)
  subst e
  rcases hm with hm | hm
  · exact hm.1 rfl
  · exact hm.2 rfl

variable (R : Type) [CommRing R]

/-- The point of a product slice maps to the product point. -/
theorem sliceProd_point (hc : IsProductCharts A B P chart) (I : Finset ι) (J : Finset κ)
    (Φ : (GA.E A.lab Finset.univ × GA.E B.lab Finset.univ) ≃L[ℝ] GA.E P.lab Finset.univ)
    (hΦ : IsProductObsEquiv Φ) (yA : A.Regular I) (yB : B.Regular J) :
    sliceProd hc I J Φ ((yA, 0), (yB, 0)) = (regProd hc I J (yA, yB), 0) := by
  rw [sliceProd_eq hc I J Φ hΦ]
  exact Prod.ext rfl (prodOut_zero A B P Φ I J)

/-- The local class of the product of two slice representatives. -/
theorem prod_class (hc : IsProductCharts A B P chart)
    (uA : GA.NormalProductLaws A R) (uB : GA.NormalProductLaws B R)
    (uP : GA.NormalProductLaws P R) (l : HA.RelativeShuffleLeibniz R)
    (Φ : (GA.E A.lab Finset.univ × GA.E B.lab Finset.univ) ≃L[ℝ] GA.E P.lab Finset.univ)
    (hΦ : IsProductObsEquiv Φ)
    (hdim : GA.dimE A.lab Finset.univ + GA.dimE B.lab Finset.univ = GA.dimE P.lab Finset.univ)
    (I : Finset ι) (J : Finset κ) (K : KSet X) (L : KSet Y)
    (hdI : GA.dimE A.lab I + GA.dimE B.lab J = GA.dimE P.lab (productIndex I J))
    (hdc : GA.dimE A.lab (Finset.univ \ I) + GA.dimE B.lab (Finset.univ \ J) =
      GA.dimE P.lab (Finset.univ \ productIndex I J))
    (hm : Set.MapsTo (sliceProd hc I J Φ)
      (HA.relativeShuffleSet (sliceSupport A I K)ᶜ (sliceSupport B J L)ᶜ)
      (sliceSupport P (productIndex I J) (productSupport K L))ᶜ)
    (yA : A.Regular I) (yB : B.Regular J)
    (hyA : (yA, (0 : GA.E A.lab (Finset.univ \ I))) ∈ sliceSupport A I K)
    (hyB : (yB, (0 : GA.E B.lab (Finset.univ \ J))) ∈ sliceSupport B J L)
    (hyP : (regProd hc I J (yA, yB), (0 : GA.E P.lab (Finset.univ \ productIndex I J))) ∈
      sliceSupport P (productIndex I J) (productSupport K L))
    (wA : GA.ObsLine A.lab I R) (vA : GA.ObsLine A.lab (Finset.univ \ I) R)
    (wB : GA.ObsLine B.lab J R) (vB : GA.ObsLine B.lab (Finset.univ \ J) R)
    (hmI : Set.MapsTo (prodIn A B P Φ I J) {(0, 0)}ᶜ {0}ᶜ)
    (hmc : Set.MapsTo (prodOut A B P Φ I J) {(0, 0)}ᶜ {0}ᶜ)
    (s : R) (hs : s * s = 1)
    (p q : ℕ) (hp : GA.regDim A I + GA.dimE A.lab (Finset.univ \ I) = p)
    (hq : GA.regDim B J + GA.dimE B.lab (Finset.univ \ J) = q)
    (bA : (sliceChains A R I K).X p) (bB : (sliceChains B R J L).X q)
    (bP : (sliceChains P R (productIndex I J) (productSupport K L)).X (p + q))
    (hbP : fixedVal R P.lab Finset.univ
        (HA.singularPair R (sliceSupport P (productIndex I J) (productSupport K L))ᶜ)
        (sliceChainAct P R (productIndex I J) (productSupport K L)) _ bP =
      s • rawProd hc I J Φ hdim K L hm _ _ bA bB)
    (ζA : (slicePair A R I yA).cycles p) (ζB : (slicePair B R J yB).cycles q)
    (hζA : ((slicePair A R I yA).iCycles _).hom ζA =
      ((evalChains A.lab Finset.univ _ (sliceChainAct A R I K) (obsCross A R uA I wA vA) ≫
        toPoint (sliceSupport A I K) (yA, 0) hyA).f _).hom bA)
    (hζB : ((slicePair B R J yB).iCycles _).hom ζB =
      ((evalChains B.lab Finset.univ _ (sliceChainAct B R J L) (obsCross B R uB J wB vB) ≫
        toPoint (sliceSupport B J L) (yB, 0) hyB).f _).hom bB)
    (lA : GA.interiorLine A I yA R) (lB : GA.interiorLine B J yB R)
    (hA : ((slicePair A R I yA).homologyπ _).hom ζA =
      crossN R l yA (0 : GA.E A.lab (Finset.univ \ I)) (GA.regDim A I)
        (GA.dimE A.lab (Finset.univ \ I)) p hp lA vA)
    (hB : ((slicePair B R J yB).homologyπ _).hom ζB =
      crossN R l yB (0 : GA.E B.lab (Finset.univ \ J)) (GA.regDim B J)
        (GA.dimE B.lab (Finset.univ \ J)) q hq lB vB)
    (ζP : (slicePair P R (productIndex I J) (regProd hc I J (yA, yB))).cycles (p + q))
    (hζP : ((slicePair P R (productIndex I J) (regProd hc I J (yA, yB))).iCycles _).hom ζP =
      ((evalChains P.lab Finset.univ _ (sliceChainAct P R (productIndex I J) (productSupport K L))
          (obsCross P R uP (productIndex I J)
            (HA.pointMap R ((0 : GA.E A.lab I), (0 : GA.E B.lab J))
              (0 : GA.E P.lab (productIndex I J)) (GA.dimE P.lab (productIndex I J))
              (prodIn A B P Φ I J) hmI
              (crossN R l (0 : GA.E A.lab I) (0 : GA.E B.lab J) (GA.dimE A.lab I)
                (GA.dimE B.lab J) (GA.dimE P.lab (productIndex I J)) hdI wA wB))
            (HA.pointMap R
              ((0 : GA.E A.lab (Finset.univ \ I)), (0 : GA.E B.lab (Finset.univ \ J)))
              (0 : GA.E P.lab (Finset.univ \ productIndex I J))
              (GA.dimE P.lab (Finset.univ \ productIndex I J)) (prodOut A B P Φ I J) hmc
              (crossN R l (0 : GA.E A.lab (Finset.univ \ I)) (0 : GA.E B.lab (Finset.univ \ J))
                (GA.dimE A.lab (Finset.univ \ I)) (GA.dimE B.lab (Finset.univ \ J))
                (GA.dimE P.lab (Finset.univ \ productIndex I J)) hdc vA vB))) ≫
        toPoint (sliceSupport P (productIndex I J) (productSupport K L))
          (regProd hc I J (yA, yB), 0) hyP).f _).hom bP)
    (hnP : GA.regDim A I + GA.regDim B J = GA.regDim P (productIndex I J))
    (hn : GA.regDim P (productIndex I J) + GA.dimE P.lab (Finset.univ \ productIndex I J) =
      p + q)
    (hmτ : Set.MapsTo (regProd hc I J) {(yA, yB)}ᶜ {regProd hc I J (yA, yB)}ᶜ) :
    ((slicePair P R (productIndex I J) (regProd hc I J (yA, yB))).homologyπ _).hom ζP =
      (s * (-1) ^ (GA.dimE A.lab (Finset.univ \ I) * GA.dimE B.lab J) *
          (-1) ^ (GA.dimE A.lab (Finset.univ \ I) * GA.regDim B J)) •
        crossN R l (regProd hc I J (yA, yB))
          (0 : GA.E P.lab (Finset.univ \ productIndex I J)) (GA.regDim P (productIndex I J))
          (GA.dimE P.lab (Finset.univ \ productIndex I J)) _ hn
          (HA.pointMap R (yA, yB) (regProd hc I J (yA, yB)) (GA.regDim P (productIndex I J))
            (regProd hc I J) hmτ
            (crossN R l yA yB (GA.regDim A I) (GA.regDim B J)
              (GA.regDim P (productIndex I J)) hnP lA lB))
          (HA.pointMap R
            ((0 : GA.E A.lab (Finset.univ \ I)), (0 : GA.E B.lab (Finset.univ \ J)))
            (0 : GA.E P.lab (Finset.univ \ productIndex I J))
            (GA.dimE P.lab (Finset.univ \ productIndex I J)) (prodOut A B P Φ I J) hmc
            (crossN R l (0 : GA.E A.lab (Finset.univ \ I)) (0 : GA.E B.lab (Finset.univ \ J))
              (GA.dimE A.lab (Finset.univ \ I)) (GA.dimE B.lab (Finset.univ \ J))
              (GA.dimE P.lab (Finset.univ \ productIndex I J)) hdc vA vB)) := by
  set ε : R := (-1) ^ (GA.dimE A.lab (Finset.univ \ I) * GA.dimE B.lab J) with hε
  have hεε : ε * ε = 1 := by
    rw [hε, ← mul_pow, neg_one_mul, neg_neg, one_pow]
  have hmΦ : Set.MapsTo (ExteriorDual.prodMapC Φ)
      {((0 : GA.E A.lab Finset.univ), (0 : GA.E B.lab Finset.univ))}ᶜ {0}ᶜ :=
    mapsTo_compl _ Φ.injective _ _ (map_zero Φ)
  -- the product obstruction dual on the product class
  have hdual : ∀ u v, dualProd (A := A) (B := B) (P := P) (R := R) Φ hdim u v
        (obsCross P R uP (productIndex I J)
          (HA.pointMap R ((0 : GA.E A.lab I), (0 : GA.E B.lab J))
            (0 : GA.E P.lab (productIndex I J)) (GA.dimE P.lab (productIndex I J))
            (prodIn A B P Φ I J) hmI
            (crossN R l (0 : GA.E A.lab I) (0 : GA.E B.lab J) (GA.dimE A.lab I)
              (GA.dimE B.lab J) (GA.dimE P.lab (productIndex I J)) hdI wA wB))
          (HA.pointMap R
            ((0 : GA.E A.lab (Finset.univ \ I)), (0 : GA.E B.lab (Finset.univ \ J)))
            (0 : GA.E P.lab (Finset.univ \ productIndex I J))
            (GA.dimE P.lab (Finset.univ \ productIndex I J)) (prodOut A B P Φ I J) hmc
            (crossN R l (0 : GA.E A.lab (Finset.univ \ I)) (0 : GA.E B.lab (Finset.univ \ J))
              (GA.dimE A.lab (Finset.univ \ I)) (GA.dimE B.lab (Finset.univ \ J))
              (GA.dimE P.lab (Finset.univ \ productIndex I J)) hdc vA vB))) =
      ε * (u (obsCross A R uA I wA vA) * v (obsCross B R uB J wB vB)) := by
    intro u v
    have h := obsCross_prod A B P Φ R l uA uB uP hΦ I J hdim hdI hdc wA vA wB vB hmI hmc hmΦ
    have h' := congrArg (fun z => ε • z) h
    simp only [← hε, smul_smul, hεε, one_smul] at h'
    rw [← h', LinearMap.map_smul, dualProd_apply A B P Φ R l hdim u v _ _ hmΦ, smul_eq_mul]
  have hinj := sliceProd_injective hc I J Φ hΦ
  have hpt := sliceProd_point hc I J Φ hΦ yA yB
  have hmpt : Set.MapsTo (sliceProd hc I J Φ) {((yA, 0), (yB, 0))}ᶜ
      {(regProd hc I J (yA, yB), 0)}ᶜ := mapsTo_compl _ hinj _ _ hpt
  have hmsh := shuffle_mapsTo_of_injective _ hinj _ _ _ hpt
  -- the representative as a product chain
  have hX : ((slicePair P R (productIndex I J) (regProd hc I J (yA, yB))).iCycles _).hom ζP =
      (s * ε) • ((HA.pairMap R _ _ (sliceProd hc I J Φ) hmsh).f (p + q)).hom
        (HA.relativeShuffle R ({(yA, (0 : GA.E A.lab (Finset.univ \ I)))}ᶜ)
          ({(yB, (0 : GA.E B.lab (Finset.univ \ J)))}ᶜ) p q
          (((slicePair A R I yA).iCycles p).hom ζA)
          (((slicePair B R J yB).iCycles q).hom ζB)) := by
    set aA : (HA.singularPair R (sliceSupport A I K)ᶜ).X p :=
      TensorProduct.rid R _ (TensorProduct.map LinearMap.id
        (Module.Dual.eval R _ (obsCross A R uA I wA vA))
        (fixedVal R A.lab Finset.univ _ (sliceChainAct A R I K) p bA)) with haA
    set aB : (HA.singularPair R (sliceSupport B J L)ᶜ).X q :=
      TensorProduct.rid R _ (TensorProduct.map LinearMap.id
        (Module.Dual.eval R _ (obsCross B R uB J wB vB))
        (fixedVal R B.lab Finset.univ _ (sliceChainAct B R J L) q bB)) with haB
    have eA : ((slicePair A R I yA).iCycles p).hom ζA =
        ((toPoint (sliceSupport A I K) (yA, 0) hyA).f p).hom aA := hζA
    have eB : ((slicePair B R J yB).iCycles q).hom ζB =
        ((toPoint (sliceSupport B J L) (yB, 0) hyB).f q).hom aB := hζB
    have eP : ((slicePair P R (productIndex I J) (regProd hc I J (yA, yB))).iCycles _).hom ζP =
        ((toPoint (sliceSupport P (productIndex I J) (productSupport K L))
          (regProd hc I J (yA, yB), 0) hyP).f (p + q)).hom
          ((s * ε) • ((HA.pairMap R _ _ (sliceProd hc I J Φ) hm).f (p + q)).hom
            (HA.relativeShuffle R (sliceSupport A I K)ᶜ (sliceSupport B J L)ᶜ p q aA aB)) := by
      refine hζP.trans ?_
      refine congrArg (fun t => ((toPoint (sliceSupport P (productIndex I J) (productSupport K L))
          (regProd hc I J (yA, yB), 0) hyP).f (p + q)).hom t) ?_
      change TensorProduct.rid R _ (TensorProduct.map LinearMap.id (Module.Dual.eval R _ _)
        (fixedVal R P.lab Finset.univ _ (sliceChainAct P R (productIndex I J)
          (productSupport K L)) (p + q) bP)) = _
      rw [hbP]
      unfold rawProd
      rw [LinearMap.map_smul, LinearEquiv.map_smul, rid_eval_map]
      erw [eval_tensorPair (HA.relativeShuffle R (sliceSupport A I K)ᶜ (sliceSupport B J L)ᶜ p q)
        (dualProd Φ hdim) _ _ _ ε hdual]
      rw [map_smul, smul_smul]
      rfl
    have hpush := prod_push (R := R) (sliceSupport A I K)ᶜ (sliceSupport B J L)ᶜ
      ({(yA, (0 : GA.E A.lab (Finset.univ \ I)))}ᶜ)
      ({(yB, (0 : GA.E B.lab (Finset.univ \ J)))}ᶜ)
      ({(regProd hc I J (yA, yB), (0 : GA.E P.lab (Finset.univ \ productIndex I J)))}ᶜ)
      (sliceSupport P (productIndex I J) (productSupport K L))ᶜ
      (ContinuousMap.id _) (fun m hm' h => hm' (by
        have e : m = (yA, 0) := h
        exact e ▸ hyA))
      (ContinuousMap.id _) (fun m hm' h => hm' (by
        have e : m = (yB, 0) := h
        exact e ▸ hyB))
      (sliceProd hc I J Φ) hmsh (sliceProd hc I J Φ) hm (ContinuousMap.id _)
      (fun m hm' h => hm' (by
        have e : m = (regProd hc I J (yA, yB), 0) := h
        exact e ▸ hyP))
      (fun _ => rfl) p q (LinearMap.mul R R) (aA ⊗ₜ[R] (1 : R)) (aB ⊗ₜ[R] (1 : R))
    simp only [TensorProduct.map_tmul, TwistedShuffle.tensorPair_tmul, LinearMap.id_coe,
      id_eq, LinearMap.mul_apply', mul_one] at hpush
    have hpush' := congrArg (TensorProduct.rid R _) hpush
    simp only [TensorProduct.rid_tmul, one_smul] at hpush'
    rw [eP, eA, eB]
    refine (map_smul _ _ _).trans (congrArg (fun t => (s * ε) • t) ?_)
    exact hpush'.symm
  have hσ : (s * ε) * (s * ε) = 1 := by
    rw [mul_mul_mul_comm, hs, hεε, one_mul]
  set c := (s * ε) • ζP with hcdef
  have hc' : ((slicePair P R (productIndex I J) (regProd hc I J (yA, yB))).iCycles (p + q)).hom c =
      ((HA.pairMap R _ _ (sliceProd hc I J Φ) hmsh).f (p + q)).hom
        (HA.relativeShuffle R ({(yA, (0 : GA.E A.lab (Finset.univ \ I)))}ᶜ)
          ({(yB, (0 : GA.E B.lab (Finset.univ \ J)))}ᶜ) p q
          (((slicePair A R I yA).iCycles p).hom ζA)
          (((slicePair B R J yB).iCycles q).hom ζB)) := by
    rw [hcdef]
    refine (map_smul _ _ _).trans ?_
    rw [hX, smul_smul, hσ, one_smul]
  have hclass := eq_of_heq
    (ImplicitAtlas.Impl.Full.XP.Completion.UniversalFunctional.Enlargement.Comparison.SliceProduct.class_push_cross
      R l (yA, (0 : GA.E A.lab (Finset.univ \ I))) (yB, (0 : GA.E B.lab (Finset.univ \ J)))
      (regProd hc I J (yA, yB), (0 : GA.E P.lab (Finset.univ \ productIndex I J)))
      (sliceProd hc I J Φ) hmsh hmpt p q (p + q) rfl ζA ζB c (heq_of_eq hc'))
  have hπ : ((slicePair P R (productIndex I J) (regProd hc I J (yA, yB))).homologyπ (p + q)).hom ζP =
      (s * ε) •
        ((slicePair P R (productIndex I J) (regProd hc I J (yA, yB))).homologyπ (p + q)).hom c := by
    rw [hcdef, map_smul, smul_smul, hσ, one_smul]
  refine hπ.trans ?_
  refine (congrArg (fun t => (s * ε) • t) (hclass.trans (by rw [hA, hB]))).trans ?_
  -- decompose the slice map
  have hmswap : Set.MapsTo (midSwap (A := A) (B := B) I J) {((yA, 0), (yB, 0))}ᶜ
      {((yA, yB), ((0 : GA.E A.lab (Finset.univ \ I)), (0 : GA.E B.lab (Finset.univ \ J))))}ᶜ :=
    mapsTo_compl _ (midSwap_injective I J) _ _ rfl
  have hmko : Set.MapsTo (ContinuousMap.prodMap (regProd hc I J) (prodOut A B P Φ I J))
      {((yA, yB), ((0 : GA.E A.lab (Finset.univ \ I)), (0 : GA.E B.lab (Finset.univ \ J))))}ᶜ
      {(regProd hc I J (yA, yB), (0 : GA.E P.lab (Finset.univ \ productIndex I J)))}ᶜ :=
    mapsTo_compl _ (fun a b h => by
      obtain ⟨h1, h2⟩ := Prod.mk.inj
        (show (regProd hc I J a.1, prodOut A B P Φ I J a.2) =
          (regProd hc I J b.1, prodOut A B P Φ I J b.2) from h)
      exact Prod.ext (regProd_injective hc I J h1) (prodOut_injective A B P Φ hΦ I J h2)) _ _
      (Prod.ext rfl (prodOut_zero A B P Φ I J))
  have hdec : ∀ z, HA.pointMap R _ _ (p + q) (sliceProd hc I J Φ) hmpt z =
      HA.pointMap R _ _ (p + q) (ContinuousMap.prodMap (regProd hc I J) (prodOut A B P Φ I J)) hmko
        (HA.pointMap R _ _ (p + q) (midSwap I J) hmswap z) := by
    intro z
    rw [← pointMap_comp R _ _ _ _ (midSwap I J) _ hmswap hmko]
    exact pointMap_congr_map (sliceProd_eq hc I J Φ hΦ) _ _ _
  rw [hdec]
  have hint := crossN_interchange R l yA (0 : GA.E A.lab (Finset.univ \ I)) yB
    (0 : GA.E B.lab (Finset.univ \ J)) (GA.regDim A I) (GA.dimE A.lab (Finset.univ \ I))
    (GA.regDim B J) (GA.dimE B.lab (Finset.univ \ J)) p q (GA.regDim P (productIndex I J))
    (GA.dimE P.lab (Finset.univ \ productIndex I J)) (p + q) hp hq rfl hnP hdc hn
    lA vA lB vB (midSwap I J) (fun _ => rfl) hmswap
  rw [show HA.pointCross R l (yA, (0 : GA.E A.lab (Finset.univ \ I)))
        (yB, (0 : GA.E B.lab (Finset.univ \ J))) p q
        (crossN R l yA 0 (GA.regDim A I) (GA.dimE A.lab (Finset.univ \ I)) p hp lA vA ⊗ₜ[R]
          crossN R l yB 0 (GA.regDim B J) (GA.dimE B.lab (Finset.univ \ J)) q hq lB vB) =
      crossN R l (yA, (0 : GA.E A.lab (Finset.univ \ I)))
        (yB, (0 : GA.E B.lab (Finset.univ \ J))) p q (p + q) rfl
        (crossN R l yA 0 (GA.regDim A I) (GA.dimE A.lab (Finset.univ \ I)) p hp lA vA)
        (crossN R l yB 0 (GA.regDim B J) (GA.dimE B.lab (Finset.univ \ J)) q hq lB vB)
      from rfl, hint, LinearMap.map_smul, smul_smul]
  congr 1
  exact crossN_natural R l _ _ _ _ (regProd hc I J) (prodOut A B P Φ I J) hmτ hmc hmko _ _ _ hn _ _

end Geometry

end ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.Product

end

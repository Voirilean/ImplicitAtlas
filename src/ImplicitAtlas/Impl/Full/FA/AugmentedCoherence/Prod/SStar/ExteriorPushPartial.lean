import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.Prod.SStar.ExteriorPushBase

open CategoryTheory
open scoped TensorProduct DirectSum

noncomputable section

namespace ImplicitAtlas.Full.FA.AugmentedCoherence.ProdSStar

open ImplicitAtlas.Full ImplicitAtlas.Full.VA ImplicitAtlas.Full.FA.AugmentedFlow

set_option maxHeartbeats 200000

section ExteriorPushPartial

variable {X₁ X₂ : Type} [TopologicalSpace X₁] [CompactSpace X₁] [T2Space X₁]
  [TopologicalSpace X₂] [CompactSpace X₂] [T2Space X₂]
  {ι κ : Type} [DecidableEq ι] [Fintype ι] [DecidableEq κ] [Fintype κ]
  {d e : ℤ} {R : Type} [CommRing R]

private theorem eqToHom_rfl_f_apply {C : HA.ComplexOf R} (h : C = C) (n : ℤ) (x : C.X n) :
    ((eqToHom h).f n).hom x = x := by
  cases h; simp

theorem castX_rfl_eq {C : HA.ComplexOf R} (n : ℤ) (x : C.X n) :
    HA.castX C rfl x = x := by
  simp [HA.castX]

private theorem XIsoOfEq_rfl_apply {C : HA.ComplexOf R} (n : ℤ) (h : n = n) (x : C.X n) :
    ((C.XIsoOfEq h).hom).hom x = x := by
  cases h
  simp

private theorem iso_hom_inv_apply {M N : ModuleCat.{0} R} (e : M ≅ N) (y : N) :
    e.hom.hom (e.inv.hom y) = y :=
  CategoryTheory.congr_fun e.inv_hom_id y

private theorem iso_inv_hom_apply {M N : ModuleCat.{0} R} (e : M ≅ N) (x : M) :
    e.inv.hom (e.hom.hom x) = x :=
  CategoryTheory.congr_fun e.hom_inv_id x

theorem map_castX {C₁ C₂ : HA.ComplexOf R} (f : C₁ ⟶ C₂)
    {p q : ℤ} (h : p = q) (x : C₁.X p) :
    (f.f q).hom (HA.castX C₁ h x) = HA.castX C₂ h ((f.f p).hom x) := by
  subst h
  simp only [castX_rfl_eq]

theorem map_tensorIn_castX {C₁ C₂ C₃ : HA.ComplexOf R}
    (f : HA.tensorCx C₁ C₂ ⟶ C₃)
    {p₁ p₂ p₃ q₁ q₂ q₃ : ℤ}
    (h1 : p₁ = q₁) (h2 : p₂ = q₂) (h3 : p₃ = q₃)
    (hp : p₁ + p₂ = p₃) (hq : q₁ + q₂ = q₃)
    (u : C₁.X p₁) (v : C₂.X p₂) :
    (f.f q₃).hom (HA.tensorIn C₁ C₂ q₃ q₁ q₂ hq (HA.castX C₁ h1 u ⊗ₜ[R] HA.castX C₂ h2 v)) =
    HA.castX C₃ h3 ((f.f p₃).hom (HA.tensorIn C₁ C₂ p₃ p₁ p₂ hp (u ⊗ₜ[R] v))) := by
  subst h1; subst h2; subst h3
  simp only [castX_rfl_eq]

private theorem tensorIn_XIsoOfEq {C₁ C₂ : HA.ComplexOf R}
    {n p₁ p₂ q₁ q₂ : ℤ} (h1 : p₁ = q₁) (h2 : p₂ = q₂)
    (hq : q₁ + q₂ = n) (hp : p₁ + p₂ = n)
    (u : C₁.X p₁) (v : C₂.X p₂) :
    HA.tensorIn C₁ C₂ n q₁ q₂ hq
      (((C₁.XIsoOfEq h1).hom.hom u) ⊗ₜ[R] ((C₂.XIsoOfEq h2).hom.hom v)) =
    HA.tensorIn C₁ C₂ n p₁ p₂ hp (u ⊗ₜ[R] v) := by
  subst h1; subst h2
  simp only [XIsoOfEq_rfl_apply]

private theorem fixedVal_vectorChainsTransport
    {ι' κ' : Type} [DecidableEq ι'] [DecidableEq κ']
    {L : GA.Labels.{0, 0} ι'} {M : GA.Labels.{0, 0} κ'} {I : Finset ι'} {K : Finset κ'}
    (ψ : FinIso L I M K) (k : ℕ) (z : (vectorChains R L I).X k) :
    fixedVal R M K (vectorPair R M K) (vectorAction R M K) k
      (((vectorChainsTransport ψ R).f k).hom z) =
    TensorProduct.map ((originPairIso R (obsEq ψ)).hom.f k).hom' (dualObsMap ψ R)
      (fixedVal R L I (vectorPair R L I) (vectorAction R L I) k z) := rfl

private theorem fixedVal_twistedObstruction
    {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    {ν : Type} [DecidableEq ν] [Fintype ν] {m : ℤ}
    (A : GA.Atlas X ν m) (I : Finset ν) (k : ℕ)
    (z : (twistedChains A R I I (fullSupport X)).X k) :
    fixedVal R A.lab Finset.univ (vectorPair R A.lab Finset.univ)
      (vectorAction R A.lab Finset.univ) k
      (((twistedObstruction A R I I).f k).hom z) =
    TensorProduct.map ((rawObstruction A R I I).f k).hom' LinearMap.id
      (fixedVal R A.lab Finset.univ _ _ k z) := rfl

private theorem partialPush_regrade_castX
    (P : GA.Atlas (X₁ × X₂) (ι ⊕ κ) (d + e)) (I : Finset (ι ⊕ κ)) (k : ℕ)
    (w : ((partialRel P R I I).obj (fullSupport (X₁ × X₂))).X
      (d + e + (GA.dimE P.lab Finset.univ : ℤ) - (k : ℤ))) :
    ((HA.regradeIso R (GA.dimE P.lab Finset.univ : ℤ)
        (vectorChains R P.lab Finset.univ) k).hom).hom
      (((VA.partialPush P R I I).f ((GA.dimE P.lab Finset.univ : ℤ) - (k : ℤ))).hom
        (HA.castX ((partialRel P R I I).obj (fullSupport (X₁ × X₂))) (add_sub_assoc (d + e) _ _) w)) =
    ((twistedObstruction P R I I).f k).hom
      ((HA.regradeIso R (d + e + (GA.dimE P.lab Finset.univ : ℤ))
        (twistedChains P R I I (fullSupport (X₁ × X₂))) k).hom w) := by
  have hinv := iso_inv_hom_apply
    (HA.regradeIso R (d + e + (GA.dimE P.lab Finset.univ : ℤ))
      (twistedChains P R I I (fullSupport (X₁ × X₂))) k) w
  have h1 : HA.castX ((partialRel P R I I).obj (fullSupport (X₁ × X₂))) (add_sub_assoc (d + e) _ _) w =
      HA.castX ((partialRel P R I I).obj (fullSupport (X₁ × X₂))) (add_sub_assoc (d + e) _ _)
        ((HA.regradeIso R (d + e + (GA.dimE P.lab Finset.univ : ℤ))
          (twistedChains P R I I (fullSupport (X₁ × X₂))) k).inv.hom
          ((HA.regradeIso R (d + e + (GA.dimE P.lab Finset.univ : ℤ))
            (twistedChains P R I I (fullSupport (X₁ × X₂))) k).hom.hom w)) :=
    congrArg _ hinv.symm
  refine (congrArg _ (congrArg _ h1)).trans ?_
  refine (congrArg _ (partialPush_component P I k _)).trans ?_
  exact iso_hom_inv_apply (HA.regradeIso R (GA.dimE P.lab Finset.univ : ℤ)
    (vectorChains R P.lab Finset.univ) k) _

private theorem eqToHom_partialRel_comp_tensorIn_castX
    {C₁ C₂ : HA.ComplexOf R}
    (P : GA.Atlas (X₁ × X₂) (ι ⊕ κ) (d + e)) (I : Finset (ι ⊕ κ))
    {K₁ K₂ : KSet (X₁ × X₂)} (hK : K₁ = K₂)
    (f : HA.tensorCx C₁ C₂ ⟶ (partialRel P R I I).obj K₁)
    {p₁ p₂ p₃ q₁ q₂ q₃ : ℤ}
    (h1 : p₁ = q₁) (h2 : p₂ = q₂) (h3 : p₃ = q₃)
    (hp : p₁ + p₂ = p₃) (hq : q₁ + q₂ = q₃)
    (u : C₁.X p₁) (v : C₂.X p₂) :
    ((eqToHom (congrArg (partialRel P R I I).obj hK)).f q₃).hom
      ((f.f q₃).hom
        (HA.tensorIn C₁ C₂ q₃ q₁ q₂ hq (HA.castX C₁ h1 u ⊗ₜ[R] HA.castX C₂ h2 v))) =
    HA.castX ((partialRel P R I I).obj K₂) h3
      (((eqToHom (congrArg (partialRel P R I I).obj hK)).f p₃).hom
        ((f.f p₃).hom
          (HA.tensorIn C₁ C₂ p₃ p₁ p₂ hp (u ⊗ₜ[R] v)))) := by
  subst hK; subst h1; subst h2; subst h3
  simp only [castX_rfl_eq]

private theorem partialPush_lhs_eval
    (A : GA.Atlas X₁ ι d) (B : GA.Atlas X₂ κ e) (P : GA.Atlas (X₁ × X₂) (ι ⊕ κ) (d + e))
    (hA : GA.UnitsAt A.lab R) (hB : GA.UnitsAt B.lab R) (hP : GA.UnitsAt P.lab R)
    (ext : RelativeExteriorProduct A B P hA hB hP) (I₁ : Finset ι) (I₂ : Finset κ)
    (g : (partialRel P R (productIndex I₁ I₂) (productIndex I₁ I₂)).obj
        (productSupport (fullSupport X₁) (fullSupport X₂)) ⟶
      (partialRel P R (productIndex I₁ I₂) (productIndex I₁ I₂)).obj (fullSupport (X₁ × X₂)))
    (hdim : GA.dimE A.lab Finset.univ + GA.dimE B.lab Finset.univ = GA.dimE P.lab Finset.univ)
    (k₁ k₂ : ℕ)
    (u : ((partialRel A R I₁ I₁).obj (fullSupport X₁)).X
      (d + (GA.dimE A.lab Finset.univ : ℤ) - (k₁ : ℤ)))
    (v : ((partialRel B R I₂ I₂).obj (fullSupport X₂)).X
      (e + (GA.dimE B.lab Finset.univ : ℤ) - (k₂ : ℤ))) :
    ((HA.regradeIso R (GA.dimE P.lab Finset.univ : ℤ)
        (vectorChains R P.lab Finset.univ) (k₁ + k₂)).hom).hom
      (((VA.partialPush P R (productIndex I₁ I₂) (productIndex I₁ I₂)).f
          ((GA.dimE P.lab Finset.univ : ℤ) - ((k₁ + k₂ : ℕ) : ℤ))).hom
        ((g.f (d + e + ((GA.dimE P.lab Finset.univ : ℤ) - ((k₁ + k₂ : ℕ) : ℤ)))).hom
          (((ext.partialProduct I₁ I₁ I₂ I₂ (fullSupport X₁) (fullSupport X₂)).f
              (d + e + ((GA.dimE P.lab Finset.univ : ℤ) - ((k₁ + k₂ : ℕ) : ℤ)))).hom
            (HA.tensorIn ((partialRel A R I₁ I₁).obj (fullSupport X₁))
              ((partialRel B R I₂ I₂).obj (fullSupport X₂))
              (d + e + ((GA.dimE P.lab Finset.univ : ℤ) - ((k₁ + k₂ : ℕ) : ℤ)))
              (d + ((GA.dimE A.lab Finset.univ : ℤ) - (k₁ : ℤ)))
              (e + ((GA.dimE B.lab Finset.univ : ℤ) - (k₂ : ℤ)))
              (by have := hdim; push_cast; omega)
              (HA.castX ((partialRel A R I₁ I₁).obj (fullSupport X₁)) (add_sub_assoc d _ _) u ⊗ₜ[R]
                HA.castX ((partialRel B R I₂ I₂).obj (fullSupport X₂)) (add_sub_assoc e _ _) v))))) =
      ((twistedObstruction P R (productIndex I₁ I₂) (productIndex I₁ I₂)).f (k₁ + k₂)).hom
        ((HA.regradeIso R (d + e + (GA.dimE P.lab Finset.univ : ℤ))
            (twistedChains P R (productIndex I₁ I₂) (productIndex I₁ I₂)
              (fullSupport (X₁ × X₂))) (k₁ + k₂)).hom
          ((g.f (d + e + (GA.dimE P.lab Finset.univ : ℤ) - ((k₁ + k₂ : ℕ) : ℤ))).hom
            (((ext.partialProduct I₁ I₁ I₂ I₂ (fullSupport X₁) (fullSupport X₂)).f
                (d + e + (GA.dimE P.lab Finset.univ : ℤ) - ((k₁ + k₂ : ℕ) : ℤ))).hom
              (HA.tensorIn ((partialRel A R I₁ I₁).obj (fullSupport X₁))
                ((partialRel B R I₂ I₂).obj (fullSupport X₂))
                (d + e + (GA.dimE P.lab Finset.univ : ℤ) - ((k₁ + k₂ : ℕ) : ℤ))
                (d + (GA.dimE A.lab Finset.univ : ℤ) - (k₁ : ℤ))
                (e + (GA.dimE B.lab Finset.univ : ℤ) - (k₂ : ℤ))
                (by have := hdim; push_cast; omega)
                (u ⊗ₜ[R] v))))) := by
  have h1 := map_tensorIn_castX (ext.partialProduct I₁ I₁ I₂ I₂ (fullSupport X₁) (fullSupport X₂))
    (add_sub_assoc d (GA.dimE A.lab Finset.univ : ℤ) (k₁ : ℤ))
    (add_sub_assoc e (GA.dimE B.lab Finset.univ : ℤ) (k₂ : ℤ))
    (add_sub_assoc (d + e) (GA.dimE P.lab Finset.univ : ℤ) ((k₁ + k₂ : ℕ) : ℤ))
    (by have := hdim; push_cast; omega) (by have := hdim; push_cast; omega) u v
  have h12 := (congrArg (g.f (d + e + ((GA.dimE P.lab Finset.univ : ℤ) - ((k₁ + k₂ : ℕ) : ℤ)))).hom h1).trans
    (map_castX g (add_sub_assoc (d + e) (GA.dimE P.lab Finset.univ : ℤ) ((k₁ + k₂ : ℕ) : ℤ)) _)
  refine (congrArg ((HA.regradeIso R (GA.dimE P.lab Finset.univ : ℤ)
      (vectorChains R P.lab Finset.univ) (k₁ + k₂)).hom).hom
    (congrArg (((VA.partialPush P R (productIndex I₁ I₂) (productIndex I₁ I₂)).f
        ((GA.dimE P.lab Finset.univ : ℤ) - ((k₁ + k₂ : ℕ) : ℤ))).hom) h12)).trans ?_
  exact partialPush_regrade_castX P (productIndex I₁ I₂) (k₁ + k₂) _

private theorem partialPush_rhs_eval
    (A : GA.Atlas X₁ ι d) (B : GA.Atlas X₂ κ e) (P : GA.Atlas (X₁ × X₂) (ι ⊕ κ) (d + e))
    (hlab : P.lab = productLabels A.lab B.lab) (_I₁ : Finset ι) (_I₂ : Finset κ)
    (k₁ k₂ : ℕ)
    (hij : ((GA.dimE A.lab Finset.univ : ℤ) - (k₁ : ℤ)) +
      ((GA.dimE B.lab Finset.univ : ℤ) - (k₂ : ℤ)) =
      (GA.dimE P.lab Finset.univ : ℤ) - ((k₁ + k₂ : ℕ) : ℤ))
    (a : (vectorChains R A.lab Finset.univ).X k₁)
    (b : (vectorChains R B.lab Finset.univ).X k₂) :
    fixedVal R P.lab Finset.univ (vectorPair R P.lab Finset.univ)
        (vectorAction R P.lab Finset.univ) (k₁ + k₂)
        (((HA.regradeIso R (GA.dimE P.lab Finset.univ : ℤ)
            (vectorChains R P.lab Finset.univ) (k₁ + k₂)).hom).hom
          (((HA.tensorMap (vectorTransport (inlFinIso A B P hlab) R)
              (vectorTransport (inrFinIso A B P hlab) R) ≫
            vectorProduct R P.lab (Set.range Sum.inl)).f
              ((GA.dimE P.lab Finset.univ : ℤ) - ((k₁ + k₂ : ℕ) : ℤ))).hom
            (HA.tensorIn (vectorMinus R A.lab Finset.univ) (vectorMinus R B.lab Finset.univ)
              ((GA.dimE P.lab Finset.univ : ℤ) - ((k₁ + k₂ : ℕ) : ℤ))
              ((GA.dimE A.lab Finset.univ : ℤ) - (k₁ : ℤ))
              ((GA.dimE B.lab Finset.univ : ℤ) - (k₂ : ℤ)) hij
              (((HA.regradeIso R (GA.dimE A.lab Finset.univ : ℤ)
                  (vectorChains R A.lab Finset.univ) k₁).inv a :
                (vectorMinus R A.lab Finset.univ).X
                  ((GA.dimE A.lab Finset.univ : ℤ) - (k₁ : ℤ))) ⊗ₜ[R]
              ((HA.regradeIso R (GA.dimE B.lab Finset.univ : ℤ)
                  (vectorChains R B.lab Finset.univ) k₂).inv b :
                (vectorMinus R B.lab Finset.univ).X
                  ((GA.dimE B.lab Finset.univ : ℤ) - (k₂ : ℤ))))))) =
      HA.shiftSign R ((GA.dimE (P.lab.restrict (Set.range Sum.inl)) Finset.univ : ℤ) *
          ((GA.dimE P.lab (Finset.univ \ GA.upSet (Set.range Sum.inl) Finset.univ) : ℤ) -
            (k₂ : ℤ))) •
        TensorProduct.map ((HA.pairMap R _ _
            ⟨adjoinEquiv P.lab (Set.range Sum.inl),
              (adjoinEquiv P.lab (Set.range Sum.inl)).continuous⟩
            (ExteriorDual.prod_mapsTo (adjoinEquiv P.lab (Set.range Sum.inl)))).f (k₁ + k₂)).hom'
          LinearMap.id
          (TwistedShuffle.tensorPair
            (HA.relativeShuffle R
              ({0}ᶜ : Set (GA.E (P.lab.restrict (Set.range Sum.inl)) Finset.univ))
              ({0}ᶜ : Set (GA.E P.lab
                (Finset.univ \ GA.upSet (Set.range Sum.inl) Finset.univ))) k₁ k₂)
            (adjoinDual P.lab R (Set.range Sum.inl))
            (TensorProduct.map ((originPairIso R (obsEq (inlFinIso A B P hlab))).hom.f k₁).hom'
              (dualObsMap (inlFinIso A B P hlab) R)
              (fixedVal R A.lab Finset.univ (vectorPair R A.lab Finset.univ)
                (vectorAction R A.lab Finset.univ) k₁ a))
            (TensorProduct.map ((originPairIso R (obsEq (inrFinIso A B P hlab))).hom.f k₂).hom'
              (dualObsMap (inrFinIso A B P hlab) R)
              (fixedVal R B.lab Finset.univ (vectorPair R B.lab Finset.univ)
                (vectorAction R B.lab Finset.univ) k₂ b))) := by
  have hRHS_tm :
      ((HA.tensorMap (vectorTransport (inlFinIso A B P hlab) R)
          (vectorTransport (inrFinIso A B P hlab) R) ≫
        vectorProduct R P.lab (Set.range Sum.inl)).f
          ((GA.dimE P.lab Finset.univ : ℤ) - ((k₁ + k₂ : ℕ) : ℤ))).hom
        (HA.tensorIn (vectorMinus R A.lab Finset.univ) (vectorMinus R B.lab Finset.univ)
          ((GA.dimE P.lab Finset.univ : ℤ) - ((k₁ + k₂ : ℕ) : ℤ))
          ((GA.dimE A.lab Finset.univ : ℤ) - (k₁ : ℤ))
          ((GA.dimE B.lab Finset.univ : ℤ) - (k₂ : ℤ)) hij
          (((HA.regradeIso R (GA.dimE A.lab Finset.univ : ℤ)
              (vectorChains R A.lab Finset.univ) k₁).inv a :
            (vectorMinus R A.lab Finset.univ).X
              ((GA.dimE A.lab Finset.univ : ℤ) - (k₁ : ℤ))) ⊗ₜ[R]
          ((HA.regradeIso R (GA.dimE B.lab Finset.univ : ℤ)
              (vectorChains R B.lab Finset.univ) k₂).inv b :
            (vectorMinus R B.lab Finset.univ).X
              ((GA.dimE B.lab Finset.univ : ℤ) - (k₂ : ℤ))))) =
      ((vectorProduct R P.lab (Set.range Sum.inl)).f
          ((GA.dimE P.lab Finset.univ : ℤ) - ((k₁ + k₂ : ℕ) : ℤ))).hom
        (HA.tensorIn
          (vectorMinus R (P.lab.restrict (Set.range Sum.inl)) Finset.univ)
          (vectorMinus R P.lab (Finset.univ \ GA.upSet (Set.range Sum.inl) Finset.univ))
          ((GA.dimE P.lab Finset.univ : ℤ) - ((k₁ + k₂ : ℕ) : ℤ))
          ((GA.dimE (P.lab.restrict (Set.range Sum.inl)) Finset.univ : ℤ) - (k₁ : ℤ))
          ((GA.dimE P.lab (Finset.univ \ GA.upSet (Set.range Sum.inl) Finset.univ) : ℤ) -
            (k₂ : ℤ))
          (by have := adjoin_dimE P.lab (Set.range (Sum.inl : ι → ι ⊕ κ)); push_cast; omega)
          (((HA.regradeIso R (GA.dimE (P.lab.restrict (Set.range Sum.inl)) Finset.univ : ℤ)
              (vectorChains R (P.lab.restrict (Set.range Sum.inl)) Finset.univ) k₁).inv
            (((vectorChainsTransport (inlFinIso A B P hlab) R).f k₁).hom a) :
            (vectorMinus R (P.lab.restrict (Set.range Sum.inl)) Finset.univ).X
              ((GA.dimE (P.lab.restrict (Set.range Sum.inl)) Finset.univ : ℤ) - (k₁ : ℤ))) ⊗ₜ[R]
          ((HA.regradeIso R
              (GA.dimE P.lab (Finset.univ \ GA.upSet (Set.range Sum.inl) Finset.univ) : ℤ)
              (vectorChains R P.lab
                (Finset.univ \ GA.upSet (Set.range Sum.inl) Finset.univ)) k₂).inv
            (((vectorChainsTransport (inrFinIso A B P hlab) R).f k₂).hom b) :
            (vectorMinus R P.lab (Finset.univ \ GA.upSet (Set.range Sum.inl) Finset.univ)).X
              ((GA.dimE P.lab (Finset.univ \ GA.upSet (Set.range Sum.inl) Finset.univ) : ℤ) -
                (k₂ : ℤ))))) := by
    rw [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply]
    apply congrArg (((vectorProduct R P.lab (Set.range Sum.inl)).f
      ((GA.dimE P.lab Finset.univ : ℤ) - ((k₁ + k₂ : ℕ) : ℤ))).hom)
    change HA.tensorMapAux (vectorTransport (inlFinIso A B P hlab) R)
      (vectorTransport (inrFinIso A B P hlab) R) _ _ = _
    rw [HA.tensorMapAux_in]
    have ht1 := vectorTransport_component (inlFinIso A B P hlab) k₁ a
    have ht2 := vectorTransport_component (inrFinIso A B P hlab) k₂ b
    refine (congrArg (HA.tensorIn
        (vectorMinus R (P.lab.restrict (Set.range Sum.inl)) Finset.univ)
        (vectorMinus R P.lab (Finset.univ \ GA.upSet (Set.range Sum.inl) Finset.univ))
        ((GA.dimE P.lab Finset.univ : ℤ) - ((k₁ + k₂ : ℕ) : ℤ))
        ((GA.dimE A.lab Finset.univ : ℤ) - (k₁ : ℤ))
        ((GA.dimE B.lab Finset.univ : ℤ) - (k₂ : ℤ)) hij)
      (congrArg₂ (· ⊗ₜ[R] ·) ht1 ht2)).trans ?_
    have hd1 : (GA.dimE (P.lab.restrict (Set.range Sum.inl)) Finset.univ : ℤ) - (k₁ : ℤ) =
        (GA.dimE A.lab Finset.univ : ℤ) - (k₁ : ℤ) := by
      have h : (GA.dimE A.lab Finset.univ : ℤ) =
          (GA.dimE (P.lab.restrict (Set.range Sum.inl)) Finset.univ : ℤ) := by
        exact_mod_cast dimE_eq (inlFinIso A B P hlab)
      omega
    have hd2 : (GA.dimE P.lab (Finset.univ \ GA.upSet (Set.range Sum.inl) Finset.univ) : ℤ) -
          (k₂ : ℤ) =
        (GA.dimE B.lab Finset.univ : ℤ) - (k₂ : ℤ) := by
      have h : (GA.dimE B.lab Finset.univ : ℤ) =
          (GA.dimE P.lab (Finset.univ \ GA.upSet (Set.range Sum.inl) Finset.univ) : ℤ) := by
        exact_mod_cast dimE_eq (inrFinIso A B P hlab)
      omega
    exact tensorIn_XIsoOfEq hd1 hd2 hij _ _ _
  refine (congrArg (fun v =>
    fixedVal R P.lab Finset.univ (vectorPair R P.lab Finset.univ)
      (vectorAction R P.lab Finset.univ) (k₁ + k₂)
      (((HA.regradeIso R (GA.dimE P.lab Finset.univ : ℤ)
          (vectorChains R P.lab Finset.univ) (k₁ + k₂)).hom).hom v)) hRHS_tm).trans ?_
  refine (DeformationProduct.productMap_component R P.lab (Set.range (Sum.inl : ι → ι ⊕ κ))
    ({0}ᶜ : Set (GA.E (P.lab.restrict (Set.range Sum.inl)) Finset.univ))
    (fun γ => GA.rhoMap (P.lab.restrict (Set.range Sum.inl)) Finset.univ γ)
    (fun γ => GA.rhoMap_mapsTo (P.lab.restrict (Set.range Sum.inl)) Finset.univ γ)
    ({0}ᶜ : Set (GA.E P.lab Finset.univ))
    (fun γ => GA.rhoMap P.lab Finset.univ γ)
    (fun γ => GA.rhoMap_mapsTo P.lab Finset.univ γ)
    ⟨adjoinEquiv P.lab (Set.range Sum.inl), (adjoinEquiv P.lab (Set.range Sum.inl)).continuous⟩
    (ExteriorDual.prod_mapsTo (adjoinEquiv P.lab (Set.range Sum.inl)))
    (fun γ y v => Adjoin.vec_action (Set.range Sum.inl) P.lab y v γ)
    (GA.dimE (P.lab.restrict (Set.range Sum.inl)) Finset.univ : ℤ)
    (GA.dimE P.lab (Finset.univ \ GA.upSet (Set.range Sum.inl) Finset.univ) : ℤ)
    (GA.dimE P.lab Finset.univ : ℤ)
    (by exact_mod_cast (adjoin_dimE P.lab (Set.range (Sum.inl : ι → ι ⊕ κ))).symm)
    k₁ k₂
    (((vectorChainsTransport (inlFinIso A B P hlab) R).f k₁).hom a)
    (((vectorChainsTransport (inrFinIso A B P hlab) R).f k₂).hom b)).trans ?_
  exact congrArg (HA.shiftSign R ((GA.dimE (P.lab.restrict (Set.range Sum.inl)) Finset.univ : ℤ) *
      ((GA.dimE P.lab (Finset.univ \ GA.upSet (Set.range Sum.inl) Finset.univ) : ℤ) - (k₂ : ℤ))) • ·)
    (congrArg (TensorProduct.map ((HA.pairMap R _ _
        ⟨adjoinEquiv P.lab (Set.range Sum.inl),
          (adjoinEquiv P.lab (Set.range Sum.inl)).continuous⟩
        (ExteriorDual.prod_mapsTo (adjoinEquiv P.lab (Set.range Sum.inl)))).f (k₁ + k₂)).hom'
      LinearMap.id)
      (congrArg₂ (fun u₁ u₂ => TwistedShuffle.tensorPair
          (HA.relativeShuffle R
            ({0}ᶜ : Set (GA.E (P.lab.restrict (Set.range Sum.inl)) Finset.univ))
            ({0}ᶜ : Set (GA.E P.lab
              (Finset.univ \ GA.upSet (Set.range Sum.inl) Finset.univ))) k₁ k₂)
          (adjoinDual P.lab R (Set.range Sum.inl)) u₁ u₂)
        (fixedVal_vectorChainsTransport (inlFinIso A B P hlab) k₁ a)
        (fixedVal_vectorChainsTransport (inrFinIso A B P hlab) k₂ b)))

private theorem eqToHom_partialRel_regrade
    (P : GA.Atlas (X₁ × X₂) (ι ⊕ κ) (d + e)) (I : Finset (ι ⊕ κ))
    {K₁ K₂ : KSet (X₁ × X₂)} (hK : K₁ = K₂) (k : ℕ)
    (w : ((partialRel P R I I).obj K₁).X (d + e + (GA.dimE P.lab Finset.univ : ℤ) - (k : ℤ)))
    {Z : Type} [TopologicalSpace Z] {U : Set Z}
    (ψ : C(Z, deform P I I))
    (hψ1 : Set.MapsTo ψ U (supp P I I K₁)ᶜ)
    (hψ2 : Set.MapsTo ψ U (supp P I I K₂)ᶜ)
    (c : R) (t : (HA.singularPair R U).X k ⊗[R] Module.Dual R (GA.ObsLine P.lab Finset.univ R))
    (h : fixedVal R P.lab Finset.univ (HA.singularPair R (supp P I I K₁)ᶜ)
        (deformChainAct P R I I K₁) k
        ((HA.regradeIso R (d + e + (GA.dimE P.lab Finset.univ : ℤ))
          (twistedChains P R I I K₁) k).hom w) =
      c • TensorProduct.map ((HA.pairMap R U (supp P I I K₁)ᶜ ψ hψ1).f k).hom' LinearMap.id t) :
    fixedVal R P.lab Finset.univ (HA.singularPair R (supp P I I K₂)ᶜ)
        (deformChainAct P R I I K₂) k
        ((HA.regradeIso R (d + e + (GA.dimE P.lab Finset.univ : ℤ))
          (twistedChains P R I I K₂) k).hom
          (((eqToHom (congrArg (partialRel P R I I).obj hK)).f
            (d + e + (GA.dimE P.lab Finset.univ : ℤ) - (k : ℤ))).hom w)) =
      c • TensorProduct.map ((HA.pairMap R U (supp P I I K₂)ᶜ ψ hψ2).f k).hom' LinearMap.id t := by
  subst hK
  rw [eqToHom_rfl_f_apply]
  exact h

private theorem partialPush_partialProduct_le
    (A : GA.Atlas X₁ ι d) (B : GA.Atlas X₂ κ e) (P : GA.Atlas (X₁ × X₂) (ι ⊕ κ) (d + e))
    (hA : GA.UnitsAt A.lab R) (hB : GA.UnitsAt B.lab R) (hP : GA.UnitsAt P.lab R)
    (ext : RelativeExteriorProduct A B P hA hB hP) (hlab : P.lab = productLabels A.lab B.lab)
    (I₁ : Finset ι) (I₂ : Finset κ)
    (g : (partialRel P R (productIndex I₁ I₂) (productIndex I₁ I₂)).obj
        (productSupport (fullSupport X₁) (fullSupport X₂)) ⟶
      (partialRel P R (productIndex I₁ I₂) (productIndex I₁ I₂)).obj (fullSupport (X₁ × X₂)))
    (hg : ∀ (k : ℕ)
      (w : ((partialRel P R (productIndex I₁ I₂) (productIndex I₁ I₂)).obj
        (productSupport (fullSupport X₁) (fullSupport X₂))).X
        (d + e + (GA.dimE P.lab Finset.univ : ℤ) - (k : ℤ)))
      {Y : Type} [TopologicalSpace Y] {U : Set Y}
      (ψ : C(Y, deform P (productIndex I₁ I₂) (productIndex I₁ I₂)))
      (hψ1 : Set.MapsTo ψ U (supp P (productIndex I₁ I₂) (productIndex I₁ I₂)
        (productSupport (fullSupport X₁) (fullSupport X₂)))ᶜ)
      (hψ2 : Set.MapsTo ψ U (supp P (productIndex I₁ I₂) (productIndex I₁ I₂)
        (fullSupport (X₁ × X₂)))ᶜ)
      (c : R) (t : (HA.singularPair R U).X k ⊗[R] Module.Dual R (GA.ObsLine P.lab Finset.univ R)),
      fixedVal R P.lab Finset.univ
        (HA.singularPair R (supp P (productIndex I₁ I₂) (productIndex I₁ I₂)
          (productSupport (fullSupport X₁) (fullSupport X₂)))ᶜ)
        (deformChainAct P R (productIndex I₁ I₂) (productIndex I₁ I₂)
          (productSupport (fullSupport X₁) (fullSupport X₂))) k
        ((HA.regradeIso R (d + e + (GA.dimE P.lab Finset.univ : ℤ))
          (twistedChains P R (productIndex I₁ I₂) (productIndex I₁ I₂)
            (productSupport (fullSupport X₁) (fullSupport X₂))) k).hom w) =
        c • TensorProduct.map ((HA.pairMap R U _ ψ hψ1).f k).hom' LinearMap.id t →
      fixedVal R P.lab Finset.univ
        (HA.singularPair R (supp P (productIndex I₁ I₂) (productIndex I₁ I₂)
          (fullSupport (X₁ × X₂)))ᶜ)
        (deformChainAct P R (productIndex I₁ I₂) (productIndex I₁ I₂)
          (fullSupport (X₁ × X₂))) k
        ((HA.regradeIso R (d + e + (GA.dimE P.lab Finset.univ : ℤ))
          (twistedChains P R (productIndex I₁ I₂) (productIndex I₁ I₂)
            (fullSupport (X₁ × X₂))) k).hom
          ((g.f (d + e + (GA.dimE P.lab Finset.univ : ℤ) - (k : ℤ))).hom w)) =
        c • TensorProduct.map ((HA.pairMap R U _ ψ hψ2).f k).hom' LinearMap.id t)
    (k₁ k₂ : ℕ)
    (hij : ((GA.dimE A.lab Finset.univ : ℤ) - (k₁ : ℤ)) +
      ((GA.dimE B.lab Finset.univ : ℤ) - (k₂ : ℤ)) =
      (GA.dimE P.lab Finset.univ : ℤ) - ((k₁ + k₂ : ℕ) : ℤ))
    (u : ((partialRel A R I₁ I₁).obj (fullSupport X₁)).X
      (d + (GA.dimE A.lab Finset.univ : ℤ) - (k₁ : ℤ)))
    (v : ((partialRel B R I₂ I₂).obj (fullSupport X₂)).X
      (e + (GA.dimE B.lab Finset.univ : ℤ) - (k₂ : ℤ)))
    (x' : (twistedChains A R I₁ I₁ (fullSupport X₁)).X k₁)
    (y' : (twistedChains B R I₂ I₂ (fullSupport X₂)).X k₂)
    (hu_inv : u = (HA.regradeIso R (d + (GA.dimE A.lab Finset.univ : ℤ))
      (twistedChains A R I₁ I₁ (fullSupport X₁)) k₁).inv x')
    (hv_inv : v = (HA.regradeIso R (e + (GA.dimE B.lab Finset.univ : ℤ))
      (twistedChains B R I₂ I₂ (fullSupport X₂)) k₂).inv y') :
    ((VA.partialPush P R (productIndex I₁ I₂) (productIndex I₁ I₂)).f
        ((GA.dimE P.lab Finset.univ : ℤ) - ((k₁ + k₂ : ℕ) : ℤ))).hom
      ((g.f (d + e + ((GA.dimE P.lab Finset.univ : ℤ) - ((k₁ + k₂ : ℕ) : ℤ)))).hom
        (((ext.partialProduct I₁ I₁ I₂ I₂ (fullSupport X₁) (fullSupport X₂)).f
            (d + e + ((GA.dimE P.lab Finset.univ : ℤ) - ((k₁ + k₂ : ℕ) : ℤ)))).hom
          (HA.tensorIn ((partialRel A R I₁ I₁).obj (fullSupport X₁))
            ((partialRel B R I₂ I₂).obj (fullSupport X₂))
            (d + e + ((GA.dimE P.lab Finset.univ : ℤ) - ((k₁ + k₂ : ℕ) : ℤ)))
            (d + ((GA.dimE A.lab Finset.univ : ℤ) - (k₁ : ℤ)))
            (e + ((GA.dimE B.lab Finset.univ : ℤ) - (k₂ : ℤ)))
            (by omega)
            (HA.castX ((partialRel A R I₁ I₁).obj (fullSupport X₁)) (add_sub_assoc d _ _) u ⊗ₜ[R]
              HA.castX ((partialRel B R I₂ I₂).obj (fullSupport X₂)) (add_sub_assoc e _ _) v)))) =
    HA.shiftSign R (d * (e + ((GA.dimE B.lab Finset.univ : ℤ) - (k₂ : ℤ)))) •
      ((HA.tensorMap (vectorTransport (inlFinIso A B P hlab) R)
          (vectorTransport (inrFinIso A B P hlab) R) ≫
        vectorProduct R P.lab (Set.range Sum.inl)).f
          ((GA.dimE P.lab Finset.univ : ℤ) - ((k₁ + k₂ : ℕ) : ℤ))).hom
        (HA.tensorIn (vectorMinus R A.lab Finset.univ) (vectorMinus R B.lab Finset.univ)
          ((GA.dimE P.lab Finset.univ : ℤ) - ((k₁ + k₂ : ℕ) : ℤ))
          ((GA.dimE A.lab Finset.univ : ℤ) - (k₁ : ℤ))
          ((GA.dimE B.lab Finset.univ : ℤ) - (k₂ : ℤ)) hij
          (((VA.partialPush A R I₁ I₁).f ((GA.dimE A.lab Finset.univ : ℤ) - (k₁ : ℤ))).hom
              (HA.castX ((partialRel A R I₁ I₁).obj (fullSupport X₁)) (add_sub_assoc d _ _) u) ⊗ₜ[R]
            ((VA.partialPush B R I₂ I₂).f ((GA.dimE B.lab Finset.univ : ℤ) - (k₂ : ℤ))).hom
              (HA.castX ((partialRel B R I₂ I₂).obj (fullSupport X₂)) (add_sub_assoc e _ _) v))) := by
  obtain ⟨Φ, ψ, hψ, hdim, hΦ, hdeform, hform⟩ :=
    ext.partialProduct_formula I₁ I₁ I₂ I₂ (fullSupport X₁) (fullSupport X₂)
  have hψ' : Set.MapsTo ψ
      (HA.relativeShuffleSet (supp A I₁ I₁ (fullSupport X₁))ᶜ (supp B I₂ I₂ (fullSupport X₂))ᶜ)
      (supp P (productIndex I₁ I₂) (productIndex I₁ I₂) (fullSupport (X₁ × X₂)))ᶜ := by
    rw [← productSupport_fullSupport (Y₁ := X₁) (Y₂ := X₂)]
    exact hψ
  have hinj : Function.Injective ((HA.regradeIso R (GA.dimE P.lab Finset.univ : ℤ)
      (vectorChains R P.lab Finset.univ) (k₁ + k₂)).hom).hom :=
    Function.LeftInverse.injective
      (iso_inv_hom_apply (HA.regradeIso R (GA.dimE P.lab Finset.univ : ℤ)
        (vectorChains R P.lab Finset.univ) (k₁ + k₂)))
  apply hinj
  apply fixedVal_injective R P.lab Finset.univ (vectorPair R P.lab Finset.univ)
    (vectorAction R P.lab Finset.univ) (k₁ + k₂)
  have hpx : ((VA.partialPush A R I₁ I₁).f ((GA.dimE A.lab Finset.univ : ℤ) - (k₁ : ℤ))).hom
      (HA.castX ((partialRel A R I₁ I₁).obj (fullSupport X₁)) (add_sub_assoc d _ _) u) =
      ((HA.regradeIso R (GA.dimE A.lab Finset.univ : ℤ)
        (vectorChains R A.lab Finset.univ) k₁).inv
          (((twistedObstruction A R I₁ I₁).f k₁).hom x') :
        (vectorMinus R A.lab Finset.univ).X
          ((GA.dimE A.lab Finset.univ : ℤ) - (k₁ : ℤ))) := by
    rw [hu_inv]
    exact partialPush_component A I₁ k₁ x'
  have hpy : ((VA.partialPush B R I₂ I₂).f ((GA.dimE B.lab Finset.univ : ℤ) - (k₂ : ℤ))).hom
      (HA.castX ((partialRel B R I₂ I₂).obj (fullSupport X₂)) (add_sub_assoc e _ _) v) =
      ((HA.regradeIso R (GA.dimE B.lab Finset.univ : ℤ)
        (vectorChains R B.lab Finset.univ) k₂).inv
          (((twistedObstruction B R I₂ I₂).f k₂).hom y') :
        (vectorMinus R B.lab Finset.univ).X
          ((GA.dimE B.lab Finset.univ : ℤ) - (k₂ : ℤ))) := by
    rw [hv_inv]
    exact partialPush_component B I₂ k₂ y'
  have hL1 := congrArg (fixedVal R P.lab Finset.univ (vectorPair R P.lab Finset.univ)
      (vectorAction R P.lab Finset.univ) (k₁ + k₂))
    (partialPush_lhs_eval A B P hA hB hP ext I₁ I₂ g hdim k₁ k₂ u v)
  have hLHS_fv : fixedVal R P.lab Finset.univ (vectorPair R P.lab Finset.univ)
        (vectorAction R P.lab Finset.univ) (k₁ + k₂)
        (((twistedObstruction P R (productIndex I₁ I₂) (productIndex I₁ I₂)).f (k₁ + k₂)).hom
          ((HA.regradeIso R (d + e + (GA.dimE P.lab Finset.univ : ℤ))
              (twistedChains P R (productIndex I₁ I₂) (productIndex I₁ I₂)
                (fullSupport (X₁ × X₂))) (k₁ + k₂)).hom
            ((g.f (d + e + (GA.dimE P.lab Finset.univ : ℤ) - ((k₁ + k₂ : ℕ) : ℤ))).hom
              (((ext.partialProduct I₁ I₁ I₂ I₂ (fullSupport X₁) (fullSupport X₂)).f
                  (d + e + (GA.dimE P.lab Finset.univ : ℤ) - ((k₁ + k₂ : ℕ) : ℤ))).hom
                (HA.tensorIn ((partialRel A R I₁ I₁).obj (fullSupport X₁))
                  ((partialRel B R I₂ I₂).obj (fullSupport X₂))
                  (d + e + (GA.dimE P.lab Finset.univ : ℤ) - ((k₁ + k₂ : ℕ) : ℤ))
                  (d + (GA.dimE A.lab Finset.univ : ℤ) - (k₁ : ℤ))
                  (e + (GA.dimE B.lab Finset.univ : ℤ) - (k₂ : ℤ))
                  (by have := hdim; push_cast; omega) (u ⊗ₜ[R] v)))))) =
      HA.shiftSign R ((d + (GA.dimE A.lab Finset.univ : ℤ)) *
            (e + (GA.dimE B.lab Finset.univ : ℤ) - (k₂ : ℤ)) +
          (GA.dimE A.lab Finset.univ : ℤ) * e) •
        TensorProduct.map
            ((rawObstruction P R (productIndex I₁ I₂) (productIndex I₁ I₂)).f (k₁ + k₂)).hom'
            LinearMap.id
          (TensorProduct.map ((HA.pairMap R _ _ ψ hψ').f (k₁ + k₂)).hom' LinearMap.id
            (TwistedShuffle.tensorPair
              (HA.relativeShuffle R (supp A I₁ I₁ (fullSupport X₁))ᶜ
                (supp B I₂ I₂ (fullSupport X₂))ᶜ k₁ k₂)
              (ExteriorDual.prodDual R Φ (GA.dimE A.lab Finset.univ)
                (GA.dimE B.lab Finset.univ) (GA.dimE P.lab Finset.univ) hdim
                (finrank_obstruction _ _) (finrank_obstruction _ _))
              (fixedVal R A.lab Finset.univ _ _ k₁ x')
              (fixedVal R B.lab Finset.univ _ _ k₂ y'))) := by
    refine (fixedVal_twistedObstruction P (productIndex I₁ I₂) (k₁ + k₂) _).trans ?_
    refine (congrArg (TensorProduct.map
      ((rawObstruction P R (productIndex I₁ I₂) (productIndex I₁ I₂)).f (k₁ + k₂)).hom'
      LinearMap.id) ?_).trans (map_smul _ _ _)
    have hform0 := hform k₁ k₂ x' y'
    have hform1 := (congrArg (fun w => fixedVal R P.lab Finset.univ
        (HA.singularPair R (supp P (productIndex I₁ I₂) (productIndex I₁ I₂)
          (productSupport (fullSupport X₁) (fullSupport X₂)))ᶜ)
        (deformChainAct P R (productIndex I₁ I₂) (productIndex I₁ I₂)
          (productSupport (fullSupport X₁) (fullSupport X₂))) (k₁ + k₂)
        ((HA.regradeIso R (d + e + (GA.dimE P.lab Finset.univ : ℤ))
          (twistedChains P R (productIndex I₁ I₂) (productIndex I₁ I₂)
            (productSupport (fullSupport X₁) (fullSupport X₂))) (k₁ + k₂)).hom
          (((ext.partialProduct I₁ I₁ I₂ I₂ (fullSupport X₁) (fullSupport X₂)).f
              (d + e + (GA.dimE P.lab Finset.univ : ℤ) - ((k₁ + k₂ : ℕ) : ℤ))).hom
            (HA.tensorIn ((partialRel A R I₁ I₁).obj (fullSupport X₁))
              ((partialRel B R I₂ I₂).obj (fullSupport X₂))
              (d + e + (GA.dimE P.lab Finset.univ : ℤ) - ((k₁ + k₂ : ℕ) : ℤ))
              (d + (GA.dimE A.lab Finset.univ : ℤ) - (k₁ : ℤ))
              (e + (GA.dimE B.lab Finset.univ : ℤ) - (k₂ : ℤ))
              (by have := hdim; push_cast; omega) w))))
      (congrArg₂ (· ⊗ₜ[R] ·) hu_inv hv_inv)).trans hform0
    exact hg (k₁ + k₂) _ ψ hψ hψ' _ _ hform1
  have hR1 : fixedVal R P.lab Finset.univ (vectorPair R P.lab Finset.univ)
        (vectorAction R P.lab Finset.univ) (k₁ + k₂)
        (((HA.regradeIso R (GA.dimE P.lab Finset.univ : ℤ)
            (vectorChains R P.lab Finset.univ) (k₁ + k₂)).hom).hom
          (HA.shiftSign R (d * (e + ((GA.dimE B.lab Finset.univ : ℤ) - (k₂ : ℤ)))) •
            ((HA.tensorMap (vectorTransport (inlFinIso A B P hlab) R)
                (vectorTransport (inrFinIso A B P hlab) R) ≫
              vectorProduct R P.lab (Set.range Sum.inl)).f
                ((GA.dimE P.lab Finset.univ : ℤ) - ((k₁ + k₂ : ℕ) : ℤ))).hom
              (HA.tensorIn (vectorMinus R A.lab Finset.univ) (vectorMinus R B.lab Finset.univ)
                ((GA.dimE P.lab Finset.univ : ℤ) - ((k₁ + k₂ : ℕ) : ℤ))
                ((GA.dimE A.lab Finset.univ : ℤ) - (k₁ : ℤ))
                ((GA.dimE B.lab Finset.univ : ℤ) - (k₂ : ℤ)) hij
                (((VA.partialPush A R I₁ I₁).f
                    ((GA.dimE A.lab Finset.univ : ℤ) - (k₁ : ℤ))).hom
                  (HA.castX ((partialRel A R I₁ I₁).obj (fullSupport X₁)) (add_sub_assoc d _ _) u) ⊗ₜ[R]
                  ((VA.partialPush B R I₂ I₂).f
                    ((GA.dimE B.lab Finset.univ : ℤ) - (k₂ : ℤ))).hom
                  (HA.castX ((partialRel B R I₂ I₂).obj (fullSupport X₂)) (add_sub_assoc e _ _) v))))) =
      (HA.shiftSign R (d * (e + ((GA.dimE B.lab Finset.univ : ℤ) - (k₂ : ℤ)))) *
        HA.shiftSign R ((GA.dimE (P.lab.restrict (Set.range Sum.inl)) Finset.univ : ℤ) *
          ((GA.dimE P.lab (Finset.univ \ GA.upSet (Set.range Sum.inl) Finset.univ) : ℤ) -
            (k₂ : ℤ)))) •
        TensorProduct.map ((HA.pairMap R _ _
            ⟨adjoinEquiv P.lab (Set.range Sum.inl),
              (adjoinEquiv P.lab (Set.range Sum.inl)).continuous⟩
            (ExteriorDual.prod_mapsTo (adjoinEquiv P.lab (Set.range Sum.inl)))).f
              (k₁ + k₂)).hom'
          LinearMap.id
          (TwistedShuffle.tensorPair
            (HA.relativeShuffle R
              ({0}ᶜ : Set (GA.E (P.lab.restrict (Set.range Sum.inl)) Finset.univ))
              ({0}ᶜ : Set (GA.E P.lab
                (Finset.univ \ GA.upSet (Set.range Sum.inl) Finset.univ))) k₁ k₂)
            (adjoinDual P.lab R (Set.range Sum.inl))
            (TensorProduct.map ((originPairIso R (obsEq (inlFinIso A B P hlab))).hom.f k₁).hom'
              (dualObsMap (inlFinIso A B P hlab) R)
              (TensorProduct.map ((rawObstruction A R I₁ I₁).f k₁).hom' LinearMap.id
                (fixedVal R A.lab Finset.univ _ _ k₁ x')))
            (TensorProduct.map ((originPairIso R (obsEq (inrFinIso A B P hlab))).hom.f k₂).hom'
              (dualObsMap (inrFinIso A B P hlab) R)
              (TensorProduct.map ((rawObstruction B R I₂ I₂).f k₂).hom' LinearMap.id
                (fixedVal R B.lab Finset.univ _ _ k₂ y')))) := by
    refine (congrArg (fixedVal R P.lab Finset.univ (vectorPair R P.lab Finset.univ)
        (vectorAction R P.lab Finset.univ) (k₁ + k₂)) (map_smul _ _ _)).trans ?_
    refine (map_smul _ _ _).trans ?_
    refine (congrArg (HA.shiftSign R (d * (e + ((GA.dimE B.lab Finset.univ : ℤ) - (k₂ : ℤ)))) • ·)
      ((congrArg (fun w =>
        fixedVal R P.lab Finset.univ (vectorPair R P.lab Finset.univ)
          (vectorAction R P.lab Finset.univ) (k₁ + k₂)
          (((HA.regradeIso R (GA.dimE P.lab Finset.univ : ℤ)
              (vectorChains R P.lab Finset.univ) (k₁ + k₂)).hom).hom
            (((HA.tensorMap (vectorTransport (inlFinIso A B P hlab) R)
                (vectorTransport (inrFinIso A B P hlab) R) ≫
              vectorProduct R P.lab (Set.range Sum.inl)).f
                ((GA.dimE P.lab Finset.univ : ℤ) - ((k₁ + k₂ : ℕ) : ℤ))).hom
              (HA.tensorIn (vectorMinus R A.lab Finset.univ) (vectorMinus R B.lab Finset.univ)
                ((GA.dimE P.lab Finset.univ : ℤ) - ((k₁ + k₂ : ℕ) : ℤ))
                ((GA.dimE A.lab Finset.univ : ℤ) - (k₁ : ℤ))
                ((GA.dimE B.lab Finset.univ : ℤ) - (k₂ : ℤ)) hij w))))
        (congrArg₂ (· ⊗ₜ[R] ·) hpx hpy)).trans
      (partialPush_rhs_eval A B P hlab I₁ I₂ k₁ k₂ hij
        (((twistedObstruction A R I₁ I₁).f k₁).hom x')
        (((twistedObstruction B R I₂ I₂).f k₂).hom y')))).trans ?_
    exact smul_smul _ _ _
  refine (hL1.trans hLHS_fv).trans (Eq.trans ?_ hR1.symm)
  exact congrArg₂ (· • ·) (partialPush_sign_eq A B P hlab k₂)
    (partialPush_tensor_match A B P hlab I₁ I₂ Φ ψ hψ' hdim hΦ (fun z => (hdeform z).1)
      k₁ k₂ x' y')

private theorem partialPush_partialProduct_gen
    (A : GA.Atlas X₁ ι d) (B : GA.Atlas X₂ κ e) (P : GA.Atlas (X₁ × X₂) (ι ⊕ κ) (d + e))
    (hA : GA.UnitsAt A.lab R) (hB : GA.UnitsAt B.lab R) (hP : GA.UnitsAt P.lab R)
    (ext : RelativeExteriorProduct A B P hA hB hP) (hlab : P.lab = productLabels A.lab B.lab)
    (I₁ : Finset ι) (I₂ : Finset κ)
    (g : (partialRel P R (productIndex I₁ I₂) (productIndex I₁ I₂)).obj
        (productSupport (fullSupport X₁) (fullSupport X₂)) ⟶
      (partialRel P R (productIndex I₁ I₂) (productIndex I₁ I₂)).obj (fullSupport (X₁ × X₂)))
    (hg : ∀ (k : ℕ)
      (w : ((partialRel P R (productIndex I₁ I₂) (productIndex I₁ I₂)).obj
        (productSupport (fullSupport X₁) (fullSupport X₂))).X
        (d + e + (GA.dimE P.lab Finset.univ : ℤ) - (k : ℤ)))
      {Y : Type} [TopologicalSpace Y] {U : Set Y}
      (ψ : C(Y, deform P (productIndex I₁ I₂) (productIndex I₁ I₂)))
      (hψ1 : Set.MapsTo ψ U (supp P (productIndex I₁ I₂) (productIndex I₁ I₂)
        (productSupport (fullSupport X₁) (fullSupport X₂)))ᶜ)
      (hψ2 : Set.MapsTo ψ U (supp P (productIndex I₁ I₂) (productIndex I₁ I₂)
        (fullSupport (X₁ × X₂)))ᶜ)
      (c : R) (t : (HA.singularPair R U).X k ⊗[R] Module.Dual R (GA.ObsLine P.lab Finset.univ R)),
      fixedVal R P.lab Finset.univ
        (HA.singularPair R (supp P (productIndex I₁ I₂) (productIndex I₁ I₂)
          (productSupport (fullSupport X₁) (fullSupport X₂)))ᶜ)
        (deformChainAct P R (productIndex I₁ I₂) (productIndex I₁ I₂)
          (productSupport (fullSupport X₁) (fullSupport X₂))) k
        ((HA.regradeIso R (d + e + (GA.dimE P.lab Finset.univ : ℤ))
          (twistedChains P R (productIndex I₁ I₂) (productIndex I₁ I₂)
            (productSupport (fullSupport X₁) (fullSupport X₂))) k).hom w) =
        c • TensorProduct.map ((HA.pairMap R U _ ψ hψ1).f k).hom' LinearMap.id t →
      fixedVal R P.lab Finset.univ
        (HA.singularPair R (supp P (productIndex I₁ I₂) (productIndex I₁ I₂)
          (fullSupport (X₁ × X₂)))ᶜ)
        (deformChainAct P R (productIndex I₁ I₂) (productIndex I₁ I₂)
          (fullSupport (X₁ × X₂))) k
        ((HA.regradeIso R (d + e + (GA.dimE P.lab Finset.univ : ℤ))
          (twistedChains P R (productIndex I₁ I₂) (productIndex I₁ I₂)
            (fullSupport (X₁ × X₂))) k).hom
          ((g.f (d + e + (GA.dimE P.lab Finset.univ : ℤ) - (k : ℤ))).hom w)) =
        c • TensorProduct.map ((HA.pairMap R U _ ψ hψ2).f k).hom' LinearMap.id t)
    (n i j : ℤ) (hij : i + j = n)
    (x : ((partialRel A R I₁ I₁).obj (fullSupport X₁)).X (d + i))
    (y : ((partialRel B R I₂ I₂).obj (fullSupport X₂)).X (e + j)) :
    ((VA.partialPush P R (productIndex I₁ I₂) (productIndex I₁ I₂)).f n).hom
        ((g.f (d + e + n)).hom
          (((ext.partialProduct I₁ I₁ I₂ I₂ (fullSupport X₁) (fullSupport X₂)).f (d + e + n)).hom
            (HA.tensorIn ((partialRel A R I₁ I₁).obj (fullSupport X₁))
              ((partialRel B R I₂ I₂).obj (fullSupport X₂))
              (d + e + n) (d + i) (e + j) (by omega) (x ⊗ₜ[R] y)))) =
      HA.shiftSign R (d * (e + j)) •
        ((HA.tensorMap (vectorTransport (inlFinIso A B P hlab) R)
            (vectorTransport (inrFinIso A B P hlab) R) ≫
          vectorProduct R P.lab (Set.range Sum.inl)).f n).hom
          (HA.tensorIn (vectorMinus R A.lab Finset.univ) (vectorMinus R B.lab Finset.univ)
            n i j hij
            (((VA.partialPush A R I₁ I₁).f i).hom x ⊗ₜ[R]
              ((VA.partialPush B R I₂ I₂).f j).hom y)) := by
  by_cases hi : i ≤ (GA.dimE A.lab Finset.univ : ℤ)
  · by_cases hj : j ≤ (GA.dimE B.lab Finset.univ : ℤ)
    · obtain ⟨k₁, hik⟩ : ∃ k₁ : ℕ, i = (GA.dimE A.lab Finset.univ : ℤ) - (k₁ : ℤ) :=
        ⟨((GA.dimE A.lab Finset.univ : ℤ) - i).toNat, by omega⟩
      obtain ⟨k₂, hjk⟩ : ∃ k₂ : ℕ, j = (GA.dimE B.lab Finset.univ : ℤ) - (k₂ : ℤ) :=
        ⟨((GA.dimE B.lab Finset.univ : ℤ) - j).toNat, by omega⟩
      have hdim : GA.dimE A.lab Finset.univ + GA.dimE B.lab Finset.univ =
          GA.dimE P.lab Finset.univ := by
        obtain ⟨_, _, _, hdim, _, _, _⟩ :=
          ext.partialProduct_formula I₁ I₁ I₂ I₂ (fullSupport X₁) (fullSupport X₂)
        exact hdim
      have hnk : n = (GA.dimE P.lab Finset.univ : ℤ) - ((k₁ + k₂ : ℕ) : ℤ) := by
        have := hdim; push_cast; omega
      subst hik; subst hjk; subst hnk
      obtain ⟨u, rfl⟩ : ∃ u : ((partialRel A R I₁ I₁).obj (fullSupport X₁)).X
            (d + (GA.dimE A.lab Finset.univ : ℤ) - (k₁ : ℤ)),
          x = HA.castX ((partialRel A R I₁ I₁).obj (fullSupport X₁)) (add_sub_assoc d _ _) u :=
        ⟨HA.castX ((partialRel A R I₁ I₁).obj (fullSupport X₁)) (add_sub_assoc d _ _).symm x,
          (castX_castX' (add_sub_assoc d _ _).symm (add_sub_assoc d _ _) x).symm⟩
      obtain ⟨v, rfl⟩ : ∃ v : ((partialRel B R I₂ I₂).obj (fullSupport X₂)).X
            (e + (GA.dimE B.lab Finset.univ : ℤ) - (k₂ : ℤ)),
          y = HA.castX ((partialRel B R I₂ I₂).obj (fullSupport X₂)) (add_sub_assoc e _ _) v :=
        ⟨HA.castX ((partialRel B R I₂ I₂).obj (fullSupport X₂)) (add_sub_assoc e _ _).symm y,
          (castX_castX' (add_sub_assoc e _ _).symm (add_sub_assoc e _ _) y).symm⟩
      exact partialPush_partialProduct_le A B P hA hB hP ext hlab I₁ I₂ g hg
        k₁ k₂ hij u v
        ((HA.regradeIso R (d + (GA.dimE A.lab Finset.univ : ℤ))
          (twistedChains A R I₁ I₁ (fullSupport X₁)) k₁).hom u)
        ((HA.regradeIso R (e + (GA.dimE B.lab Finset.univ : ℤ))
          (twistedChains B R I₂ I₂ (fullSupport X₂)) k₂).hom v)
        (iso_inv_hom_apply (HA.regradeIso R (d + (GA.dimE A.lab Finset.univ : ℤ))
          (twistedChains A R I₁ I₁ (fullSupport X₁)) k₁) u).symm
        (iso_inv_hom_apply (HA.regradeIso R (e + (GA.dimE B.lab Finset.univ : ℤ))
          (twistedChains B R I₂ I₂ (fullSupport X₂)) k₂) v).symm
    · have hy0 : y = 0 := eq_zero_of_isZero
        (HA.regrade_isZero_of_lt R (e + (GA.dimE B.lab Finset.univ : ℤ)) (e + j) _ (by omega)) y
      subst hy0
      simp only [TensorProduct.tmul_zero, map_zero, smul_zero]
  · have hx0 : x = 0 := eq_zero_of_isZero
      (HA.regrade_isZero_of_lt R (d + (GA.dimE A.lab Finset.univ : ℤ)) (d + i) _ (by omega)) x
    subst hx0
    simp only [TensorProduct.zero_tmul, map_zero, smul_zero]

theorem partialPush_partialProduct
    (A : GA.Atlas X₁ ι d) (B : GA.Atlas X₂ κ e) (P : GA.Atlas (X₁ × X₂) (ι ⊕ κ) (d + e))
    (hA : GA.UnitsAt A.lab R) (hB : GA.UnitsAt B.lab R) (hP : GA.UnitsAt P.lab R)
    (ext : RelativeExteriorProduct A B P hA hB hP) (hlab : P.lab = productLabels A.lab B.lab)
    (I₁ : Finset ι) (I₂ : Finset κ) (n i j : ℤ) (hij : i + j = n)
    (x : ((partialRel A R I₁ I₁).obj (fullSupport X₁)).X (d + i))
    (y : ((partialRel B R I₂ I₂).obj (fullSupport X₂)).X (e + j)) :
    ((VA.partialPush P R (productIndex I₁ I₂) (productIndex I₁ I₂)).f n).hom
        (((eqToHom (congrArg (partialRel P R (productIndex I₁ I₂) (productIndex I₁ I₂)).obj
            productSupport_fullSupport)).f (d + e + n)).hom
          (((ext.partialProduct I₁ I₁ I₂ I₂ (fullSupport X₁) (fullSupport X₂)).f (d + e + n)).hom
            (HA.tensorIn ((partialRel A R I₁ I₁).obj (fullSupport X₁))
              ((partialRel B R I₂ I₂).obj (fullSupport X₂))
              (d + e + n) (d + i) (e + j) (by omega) (x ⊗ₜ[R] y)))) =
      HA.shiftSign R (d * (e + j)) •
        ((HA.tensorMap (vectorTransport (inlFinIso A B P hlab) R)
            (vectorTransport (inrFinIso A B P hlab) R) ≫
          vectorProduct R P.lab (Set.range Sum.inl)).f n).hom
          (HA.tensorIn (vectorMinus R A.lab Finset.univ) (vectorMinus R B.lab Finset.univ)
            n i j hij
            (((VA.partialPush A R I₁ I₁).f i).hom x ⊗ₜ[R]
              ((VA.partialPush B R I₂ I₂).f j).hom y)) :=
  partialPush_partialProduct_gen A B P hA hB hP ext hlab I₁ I₂
    (eqToHom (congrArg (partialRel P R (productIndex I₁ I₂) (productIndex I₁ I₂)).obj
      productSupport_fullSupport))
    (fun k w _ _ _ ψ hψ1 hψ2 c t h =>
      eqToHom_partialRel_regrade P (productIndex I₁ I₂) productSupport_fullSupport
        k w ψ hψ1 hψ2 c t h)
    n i j hij x y

end ExteriorPushPartial

end ImplicitAtlas.Full.FA.AugmentedCoherence.ProdSStar
end

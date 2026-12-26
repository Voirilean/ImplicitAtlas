import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Total.BaseChange.Partial.Transport
import ImplicitAtlas.Impl.Full.VA.WeightedIntervals.Order

/-! Pardon, end of Definition 4.2.7: the chain-level base change comparisons of the
obstruction complexes and of the partial virtual cochains. -/
open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct
noncomputable section
namespace ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Total.BaseChange.Partial
open ImplicitAtlas.Full ImplicitAtlas.Full.VA
open ImplicitAtlas.Full.GA.Impl.ScalarOrient (rel_d rel_push)
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 1000000

variable (R : Type) [CommRing R] (T : Type) [CommRing T] [Algebra R T]

/-! ## Families of relative chains -/

section Data
variable {ι : Type} [DecidableEq ι] (L : GA.Labels.{0,0} ι) (I : Finset ι)

/-- Chains of a pair with a group action by maps of pairs, over `R` and over `T`. -/
def relData {Y : Type} [TopologicalSpace Y] (B : Set Y) (f : GA.Gamma L I → C(Y, Y))
    (hf : ∀ g, Set.MapsTo (f g) B B)
    (one : HA.pairMap R B B (f 1) (hf 1) = 𝟙 _)
    (mul : ∀ g k, HA.pairMap R B B (f (g * k)) (hf (g * k)) =
      HA.pairMap R B B (f k) (hf k) ≫ HA.pairMap R B B (f g) (hf g)) :
    ChainData R T L I where
  C := HA.singularPair R B
  ρ g := HA.pairMap R B B (f g) (hf g)
  one := one
  mul := mul
  D := HA.singularPair T B
  σ g := HA.pairMap T B B (f g) (hf g)
  β n := relEquiv R T B n
  act n g x := by
    rw [relEquiv_one, relEquiv_one]
    exact rel_push R T B B (f g) (hf g) n x
  diff n k x := by
    rw [relEquiv_one, relEquiv_one]
    exact (rel_d R T B n k x).symm

end Data

/-! ## Squares for cones and for the obstruction projection -/

theorem cone_square {F G F₂ G₂ : HA.ComplexOf R} {F' G' F₂' G₂' : HA.ComplexOf T}
    (u : F ⟶ G) (u' : F' ⟶ G') (v : F₂ ⟶ G₂) (v' : F₂' ⟶ G₂')
    (a : DR.extendComplex T F ≅ F') (b : DR.extendComplex T G ≅ G')
    (a₂ : DR.extendComplex T F₂ ≅ F₂') (b₂ : DR.extendComplex T G₂ ≅ G₂')
    (h : DR.extendMap T u ≫ b.hom = a.hom ≫ u')
    (h₂ : DR.extendMap T v ≫ b₂.hom = a₂.hom ≫ v')
    (φ : HA.cone u ⟶ HA.cone v) (φ' : HA.cone u' ⟶ HA.cone v')
    (f : F ⟶ F₂) (g : G ⟶ G₂) (f' : F' ⟶ F₂') (g' : G' ⟶ G₂')
    (hφ : ∀ (q : ℤ) (x : F.X (q+1)) (y : G.X q),
      (φ.f q).hom ((x, y) : F.X (q+1) × G.X q) =
        (((f.f (q+1)).hom x, (g.f q).hom y) : F₂.X (q+1) × G₂.X q))
    (hφ' : ∀ (q : ℤ) (x : F'.X (q+1)) (y : G'.X q),
      (φ'.f q).hom ((x, y) : F'.X (q+1) × G'.X q) =
        (((f'.f (q+1)).hom x, (g'.f q).hom y) : F₂'.X (q+1) × G₂'.X q))
    (hf : DR.extendMap T f ≫ a₂.hom = a.hom ≫ f')
    (hg : DR.extendMap T g ≫ b₂.hom = b.hom ≫ g') :
    DR.extendMap T φ ≫ (coneScalar R T v v' a₂ b₂ h₂).hom =
      (coneScalar R T u u' a b h).hom ≫ φ' := by
  apply HomologicalComplex.hom_ext
  intro q
  apply ModuleCat.hom_ext
  refine ext_one R T _ _ (fun p => ?_)
  obtain ⟨x, y⟩ := p
  change coneX R T a₂ b₂ q ((1 : T) ⊗ₜ[R] (φ.f q).hom ((x, y) : F.X (q+1) × G.X q)) =
    (φ'.f q).hom (coneX R T a b q ((1 : T) ⊗ₜ[R] ((x, y) : F.X (q+1) × G.X q)))
  rw [hφ, coneX_one, coneX_one]
  refine Eq.trans ?_ (hφ' q _ _).symm
  exact Prod.ext (compLinear_u R T f f' a a₂ hf (q+1) x) (compLinear_u R T g g' b b₂ hg q y)

theorem offset_square (d m : ℤ) {C D : ChainComplex (ModuleCat.{0} R) ℕ}
    {C' D' : ChainComplex (ModuleCat.{0} T) ℕ}
    (θ : ∀ n, DR.extendTerm T (C.X n) ≅ C'.X n)
    (hθ : ∀ n k, DR.extendArrow T (C.d n k) ≫ (θ k).hom = (θ n).hom ≫ C'.d n k)
    (η : ∀ n, DR.extendTerm T (D.X n) ≅ D'.X n)
    (hη : ∀ n k, DR.extendArrow T (D.d n k) ≫ (η k).hom = (η n).hom ≫ D'.d n k)
    (f : C ⟶ D) (f' : C' ⟶ D')
    (hf : ∀ n, DR.extendArrow T (f.f n) ≫ (η n).hom = (θ n).hom ≫ f'.f n) (q : ℤ)
    (x : ((HA.regradeFunctor R (d+m)).obj C).X (d+q)) :
    scalarImage (regradeScalar R T m D D' η hη).hom q (((Offset.map d m f).f q).hom x) =
      ((Offset.map d m f').f q).hom
        (scalarImage (regradeScalar R T (d+m) C C' θ hθ).hom (d+q) x) := by
  unfold scalarImage
  by_cases h : q ≤ m
  · rw [regradeScalar_f, regradeScalar_f,
      regradeX_eq R T m D D' η q _ (Offset.targetEq m h),
      regradeX_eq R T (d+m) C C' θ (d+q) _ (Offset.sourceEq d m h)]
    have k1 : (Offset.map d m f).f q =
        (C.extendXIso (chainIndex (d+m)) (Offset.sourceEq d m h)).hom ≫ f.f (m-q).toNat ≫
          (D.extendXIso (chainIndex m) (Offset.targetEq m h)).inv := dif_pos h
    have k2 : (Offset.map d m f').f q =
        (C'.extendXIso (chainIndex (d+m)) (Offset.sourceEq d m h)).hom ≫ f'.f (m-q).toNat ≫
          (D'.extendXIso (chainIndex m) (Offset.targetEq m h)).inv := dif_pos h
    rw [k1, k2]
    set e₁ := C.extendXIso (chainIndex (d+m)) (Offset.sourceEq d m h) with he₁
    set e₂ := D.extendXIso (chainIndex m) (Offset.targetEq m h) with he₂
    set e₃ := C'.extendXIso (chainIndex (d+m)) (Offset.sourceEq d m h) with he₃
    set e₄ := D'.extendXIso (chainIndex m) (Offset.targetEq m h) with he₄
    change e₄.inv.hom ((η (m-q).toNat).hom.hom ((1 : T) ⊗ₜ[R]
          e₂.hom.hom (e₂.inv.hom ((f.f (m-q).toNat).hom (e₁.hom.hom x))))) =
      e₄.inv.hom ((f'.f (m-q).toNat).hom (e₃.hom.hom (e₃.inv.hom
        ((θ (m-q).toNat).hom.hom ((1 : T) ⊗ₜ[R] e₁.hom.hom x)))))
    have i1 : ∀ z, e₂.hom.hom (e₂.inv.hom z) = z :=
      fun z => ConcreteCategory.congr_hom e₂.inv_hom_id z
    have i2 : ∀ z, e₃.hom.hom (e₃.inv.hom z) = z :=
      fun z => ConcreteCategory.congr_hom e₃.inv_hom_id z
    rw [i1, i2]
    exact congrArg _ (ConcreteCategory.congr_hom (hf (m-q).toNat)
      ((1 : T) ⊗ₜ[R] e₁.hom.hom x))
  · have k1 : (Offset.map d m f).f q = 0 := dif_neg h
    have k2 : (Offset.map d m f').f q = 0 := dif_neg h
    rw [k1, k2]
    change ((regradeScalar R T m D D' η hη).hom.f q).hom ((1 : T) ⊗ₜ[R] 0) = 0
    rw [TensorProduct.tmul_zero, map_zero]

/-! ## Assembly -/

section Atlas
variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ} (A : GA.Atlas X ι d)
  (h : GA.UnitsAt A.lab R)

include h in
theorem unit (I : Finset ι) : IsUnit (Fintype.card (GA.Gamma A.lab I) : R) := by
  rw [← Nat.card_eq_fintype_card]
  exact gamma_card_unit A.lab R h I

def obsData (I : Finset ι) : ChainData R T A.lab I :=
  relData R T A.lab I ({0}ᶜ : Set (GA.E A.lab I)) (GA.rhoMap A.lab I)
    (GA.rhoMap_mapsTo A.lab I) (vectorAction_one R A.lab I) (vectorAction_mul R A.lab I)

def relD (I J : Finset ι) (K : KSet X) : ChainData R T A.lab Finset.univ :=
  relData R T A.lab Finset.univ (supp A I J K)ᶜ
    (fun g => ⟨deformAct A I J g, continuous_deformAct A I J g⟩)
    (fun g p hp k => hp ((deformAct_mem_supp_iff A I J g K p).mp k))
    (deformChainAct_one A R I J K) (deformChainAct_mul A R I J K)

def bdD (I J : Finset ι) (K : KSet X) : ChainData R T A.lab Finset.univ :=
  relData R T A.lab Finset.univ (boundarySupport A I J K)ᶜ (boundaryAct A I J)
    (fun g p hp k => hp ((deformAct_mem_supp_iff A I J g K p.val).mp k))
    (boundaryChainAct_one A R I J K) (boundaryChainAct_mul A R I J K)

def obsIsoC (I : Finset ι) :
    DR.extendComplex T (vectorMinus R A.lab I) ≅ vectorMinus T A.lab I :=
  regradeScalar R T (GA.dimE A.lab I : ℤ) (vectorChains R A.lab I) (vectorChains T A.lab I)
    (fun n => (obsData R T A I).iso (unit R A h I) n)
    (fun n k => (obsData R T A I).iso_d (unit R A h I) n k)

def relIsoC (I J : Finset ι) (K : KSet X) :
    DR.extendComplex T ((partialRel A R I J).obj K) ≅ (partialRel A T I J).obj K :=
  regradeScalar R T (d + (GA.dimE A.lab Finset.univ : ℤ)) (twistedChains A R I J K)
    (twistedChains A T I J K)
    (fun n => (relD R T A I J K).iso (unit R A h Finset.univ) n)
    (fun n k => (relD R T A I J K).iso_d (unit R A h Finset.univ) n k)

def bdIsoC (I J : Finset ι) (K : KSet X) :
    DR.extendComplex T ((boundaryK A R I J).obj K) ≅ (boundaryK A T I J).obj K :=
  regradeScalar R T (d + (GA.dimE A.lab Finset.univ : ℤ)) (boundaryChains A R I J K)
    (boundaryChains A T I J K)
    (fun n => (bdD R T A I J K).iso (unit R A h Finset.univ) n)
    (fun n k => (bdD R T A I J K).iso_d (unit R A h Finset.univ) n k)

theorem relIso_res (I J : Finset ι) (K L : KSet X) (k : L.1 ⊆ K.1) :
    DR.extendMap T ((partialRel A R I J).res K L k) ≫ (relIsoC R T A h I J L).hom =
      (relIsoC R T A h I J K).hom ≫ (partialRel A T I J).res K L k := by
  refine regradeScalar_natural R T _ _ _ (twistedRestrict A R I J K L k)
    (twistedRestrict A T I J K L k) (fun n => ?_)
  exact ChainData.iso_natural (unit R A h Finset.univ) (relD R T A I J K) (relD R T A I J L)
    (rawRestrict A R I J K L k) (rawRestrict_equivariant A R I J K L k)
    (rawRestrict A T I J K L k) (rawRestrict_equivariant A T I J K L k)
    (fun n x => by
      change relEquiv R T _ n ((1 : T) ⊗ₜ[R] _) = _
      change _ = ((rawRestrict A T I J K L k).f n).hom (relEquiv R T _ n ((1 : T) ⊗ₜ[R] x))
      rw [relEquiv_one, relEquiv_one]
      exact rel_push R T _ _ _ _ n x) n

theorem relIso_transfer (I J I' J' : Finset ι) (a : I ⊆ I') (b : I' ⊆ J') (c : J' ⊆ J)
    (K : KSet X) :
    DR.extendMap T ((relTransfer A R I J a b c).app K) ≫ (relIsoC R T A h I' J' K).hom =
      (relIsoC R T A h I J K).hom ≫ (relTransfer A T I J a b c).app K := by
  refine regradeScalar_natural R T _ _ _ (twistedTransfer A R I J a b c K)
    (twistedTransfer A T I J a b c K) (fun n => ?_)
  exact ChainData.iso_natural (unit R A h Finset.univ) (relD R T A I J K) (relD R T A I' J' K)
    (rawTransfer A R I J a b c K) (deformChain_natural A R I J a b c K)
    (rawTransfer A T I J a b c K) (deformChain_natural A T I J a b c K)
    (fun n x => by
      change relEquiv R T _ n ((1 : T) ⊗ₜ[R] _) = _
      change _ = ((rawTransfer A T I J a b c K).f n).hom (relEquiv R T _ n ((1 : T) ⊗ₜ[R] x))
      rw [relEquiv_one, relEquiv_one]
      exact rel_push R T _ _ _ _ n x) n

theorem bdIso_res (I J : Finset ι) (K L : KSet X) (k : L.1 ⊆ K.1) :
    DR.extendMap T ((boundaryK A R I J).res K L k) ≫ (bdIsoC R T A h I J L).hom =
      (bdIsoC R T A h I J K).hom ≫ (boundaryK A T I J).res K L k := by
  refine regradeScalar_natural R T _ _ _ (boundaryRestrict A R I J K L k)
    (boundaryRestrict A T I J K L k) (fun n => ?_)
  exact ChainData.iso_natural (unit R A h Finset.univ) (bdD R T A I J K) (bdD R T A I J L)
    (boundaryRawRestrict A R I J K L k) (boundaryRawRestrict_equivariant A R I J K L k)
    (boundaryRawRestrict A T I J K L k) (boundaryRawRestrict_equivariant A T I J K L k)
    (fun n x => by
      change relEquiv R T _ n ((1 : T) ⊗ₜ[R] _) = _
      change _ = ((boundaryRawRestrict A T I J K L k).f n).hom
        (relEquiv R T _ n ((1 : T) ⊗ₜ[R] x))
      rw [relEquiv_one, relEquiv_one]
      exact rel_push R T _ _ _ _ n x) n

theorem bdIso_transfer (I J I' J' : Finset ι) (a : I ⊆ I') (b : I' ⊆ J') (c : J' ⊆ J)
    (K : KSet X) :
    DR.extendMap T ((boundaryTransfer A R I J a b c).app K) ≫ (bdIsoC R T A h I' J' K).hom =
      (bdIsoC R T A h I J K).hom ≫ (boundaryTransfer A T I J a b c).app K := by
  refine regradeScalar_natural R T _ _ _ (boundaryChainTransfer A R I J a b c K)
    (boundaryChainTransfer A T I J a b c K) (fun n => ?_)
  exact ChainData.iso_natural (unit R A h Finset.univ) (bdD R T A I J K) (bdD R T A I' J' K)
    (boundaryRawTransfer A R I J a b c K) (boundaryChain_natural A R I J a b c K)
    (boundaryRawTransfer A T I J a b c K) (boundaryChain_natural A T I J a b c K)
    (fun n x => by
      change relEquiv R T _ n ((1 : T) ⊗ₜ[R] _) = _
      change _ = ((boundaryRawTransfer A T I J a b c K).f n).hom
        (relEquiv R T _ n ((1 : T) ⊗ₜ[R] x))
      rw [relEquiv_one, relEquiv_one]
      exact rel_push R T _ _ _ _ n x) n

theorem arrow_square (I J : Finset ι) (K : KSet X) :
    DR.extendMap T ((boundaryArrow A R I J).app K) ≫ (relIsoC R T A h I J K).hom =
      (bdIsoC R T A h I J K).hom ≫ (boundaryArrow A T I J).app K := by
  refine regradeScalar_natural R T _ _ _ (boundaryChainIncl A R I J K)
    (boundaryChainIncl A T I J K) (fun n => ?_)
  exact ChainData.iso_natural (unit R A h Finset.univ) (bdD R T A I J K) (relD R T A I J K)
    (rawBoundaryIncl A R I J K) (rawBoundaryIncl_equivariant A R I J K)
    (rawBoundaryIncl A T I J K) (rawBoundaryIncl_equivariant A T I J K)
    (fun n x => by
      change relEquiv R T _ n ((1 : T) ⊗ₜ[R] _) = _
      change _ = ((rawBoundaryIncl A T I J K).f n).hom (relEquiv R T _ n ((1 : T) ⊗ₜ[R] x))
      rw [relEquiv_one, relEquiv_one]
      exact rel_push R T _ _ _ _ n x) n

def absIsoC (I J : Finset ι) (K : KSet X) :
    DR.extendComplex T ((partialAbs A R I J).obj K) ≅ (partialAbs A T I J).obj K :=
  coneScalar R T ((boundaryArrow A R I J).app K) ((boundaryArrow A T I J).app K)
    (bdIsoC R T A h I J K) (relIsoC R T A h I J K) (arrow_square R T A h I J K)

theorem absIso_res (I J : Finset ι) (K L : KSet X) (k : L.1 ⊆ K.1) :
    DR.extendMap T ((partialAbs A R I J).res K L k) ≫ (absIsoC R T A h I J L).hom =
      (absIsoC R T A h I J K).hom ≫ (partialAbs A T I J).res K L k :=
  cone_square R T _ _ _ _ _ _ _ _ (arrow_square R T A h I J K) (arrow_square R T A h I J L)
    ((partialAbs A R I J).res K L k) ((partialAbs A T I J).res K L k)
    ((boundaryK A R I J).res K L k) ((partialRel A R I J).res K L k)
    ((boundaryK A T I J).res K L k) ((partialRel A T I J).res K L k)
    (fun _ _ _ => rfl) (fun _ _ _ => rfl)
    (bdIso_res R T A h I J K L k) (relIso_res R T A h I J K L k)

theorem absIso_transfer (I J I' J' : Finset ι) (a : I ⊆ I') (b : I' ⊆ J') (c : J' ⊆ J)
    (K : KSet X) :
    DR.extendMap T ((absTransfer A R I J a b c).app K) ≫ (absIsoC R T A h I' J' K).hom =
      (absIsoC R T A h I J K).hom ≫ (absTransfer A T I J a b c).app K :=
  cone_square R T _ _ _ _ _ _ _ _ (arrow_square R T A h I J K)
    (arrow_square R T A h I' J' K)
    ((absTransfer A R I J a b c).app K) ((absTransfer A T I J a b c).app K)
    ((boundaryTransfer A R I J a b c).app K) ((relTransfer A R I J a b c).app K)
    ((boundaryTransfer A T I J a b c).app K) ((relTransfer A T I J a b c).app K)
    (fun _ _ _ => rfl) (fun _ _ _ => rfl)
    (bdIso_transfer R T A h I J I' J' a b c K) (relIso_transfer R T A h I J I' J' a b c K)

theorem incl_square (I J : Finset ι) (K : KSet X) :
    DR.extendMap T ((partialIncl A R I J).app K) ≫ (absIsoC R T A h I J K).hom =
      (relIsoC R T A h I J K).hom ≫ (partialIncl A T I J).app K := by
  apply HomologicalComplex.hom_ext
  intro q
  apply ModuleCat.hom_ext
  refine ext_one R T _ _ (fun y => ?_)
  change coneX R T (bdIsoC R T A h I J K) (relIsoC R T A h I J K) q
      ((1 : T) ⊗ₜ[R] (((partialIncl A R I J).app K).f q) y) =
    (((partialIncl A T I J).app K).f q)
      (compLinear R T (relIsoC R T A h I J K) q ((1 : T) ⊗ₜ[R] y))
  rw [partialIncl_apply]
  refine Eq.trans ?_ (partialIncl_apply A T I J K q _).symm
  refine (coneX_one R T _ _ q 0 y).trans (Prod.ext ?_ rfl)
  change compLinear R T (bdIsoC R T A h I J K) (q+1) ((1 : T) ⊗ₜ[R] 0) = 0
  rw [TensorProduct.tmul_zero, map_zero]

theorem push_square (I J : Finset ι) (q : ℤ)
    (x : ((partialRel A R I J).obj (fullSupport X)).X (d + q)) :
    scalarImage (obsIsoC R T A h Finset.univ).hom q (((VA.partialPush A R I J).f q).hom x) =
      ((VA.partialPush A T I J).f q).hom
        (scalarImage (relIsoC R T A h I J (fullSupport X)).hom (d + q) x) := by
  refine offset_square R T d (GA.dimE A.lab Finset.univ : ℤ) _ _ _ _
    (twistedObstruction A R I J) (twistedObstruction A T I J) (fun n => ?_) q x
  exact ChainData.iso_natural (unit R A h Finset.univ) (relD R T A I J (fullSupport X))
    (obsData R T A Finset.univ)
    (rawObstruction A R I J) (obstruction_equivariant A R I J)
    (rawObstruction A T I J) (obstruction_equivariant A T I J)
    (fun n x => by
      change relEquiv R T _ n ((1 : T) ⊗ₜ[R] _) = _
      change _ = ((rawObstruction A T I J).f n).hom (relEquiv R T _ n ((1 : T) ⊗ₜ[R] x))
      rw [relEquiv_one, relEquiv_one]
      exact rel_push R T _ _ _ _ n x) n

def comparison : PartialVirtualComparison A R T where
  orient I := orient R T A.lab I
  obsIso := obsIsoC R T A h
  obsIso_formula I n z := by
    unfold IsTwistedCoeff
    refine (congrArg (fixedVal T A.lab I _ _ n) (regradeScalar_formula R T
      (GA.dimE A.lab I : ℤ) (vectorChains R A.lab I) (vectorChains T A.lab I)
      (fun n => (obsData R T A I).iso (unit R A h I) n)
      (fun n k => (obsData R T A I).iso_d (unit R A h I) n k) n z)).trans ?_
    refine ((obsData R T A I).iso_val (unit R A h I) n z).trans ?_
    exact ambEquiv_coeff R T A.lab I _ (relCoeff R T _ n) (relCoeff_smul R T _ n)
      (relEquiv_one R T _ n) _
  rel := relIsoC R T A h
  rel_formula I J K n z := by
    unfold IsTwistedCoeff
    refine (congrArg (fixedVal T A.lab Finset.univ _ _ n) (regradeScalar_formula R T
      (d + (GA.dimE A.lab Finset.univ : ℤ)) (twistedChains A R I J K)
      (twistedChains A T I J K)
      (fun n => (relD R T A I J K).iso (unit R A h Finset.univ) n)
      (fun n k => (relD R T A I J K).iso_d (unit R A h Finset.univ) n k) n z)).trans ?_
    refine ((relD R T A I J K).iso_val (unit R A h Finset.univ) n z).trans ?_
    exact ambEquiv_coeff R T A.lab Finset.univ _ (relCoeff R T _ n) (relCoeff_smul R T _ n)
      (relEquiv_one R T _ n) _
  bd := bdIsoC R T A h
  bd_formula I J K n z := by
    unfold IsTwistedCoeff
    refine (congrArg (fixedVal T A.lab Finset.univ _ _ n) (regradeScalar_formula R T
      (d + (GA.dimE A.lab Finset.univ : ℤ)) (boundaryChains A R I J K)
      (boundaryChains A T I J K)
      (fun n => (bdD R T A I J K).iso (unit R A h Finset.univ) n)
      (fun n k => (bdD R T A I J K).iso_d (unit R A h Finset.univ) n k) n z)).trans ?_
    refine ((bdD R T A I J K).iso_val (unit R A h Finset.univ) n z).trans ?_
    exact ambEquiv_coeff R T A.lab Finset.univ _ (relCoeff R T _ n) (relCoeff_smul R T _ n)
      (relEquiv_one R T _ n) _
  abs := absIsoC R T A h
  abs_formula I J K q x y := coneScalar_one R T _ _ _ _ _ q x y
  rel_res := relIso_res R T A h
  bd_res := bdIso_res R T A h
  abs_res := absIso_res R T A h
  rel_transfer := relIso_transfer R T A h
  abs_transfer := absIso_transfer R T A h
  bd_transfer := bdIso_transfer R T A h
  boundary_arrow := arrow_square R T A h
  partial_incl := incl_square R T A h
  partial_push := push_square R T A h

end Atlas

/-- Base change of the chain-level part of the virtual comparison. -/
theorem proved : ∀ {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] {ι : Type}
    [DecidableEq ι] [Fintype ι] {d : ℤ} (A : GA.Atlas X ι d) (R : Type) [CommRing R]
    (_h : GA.UnitsAt A.lab R) (T : Type) [CommRing T] [Algebra R T],
    Nonempty (PartialVirtualComparison A R T) :=
  fun A R _ h T _ _ => ⟨comparison R T A h⟩

end ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Total.BaseChange.Partial
end

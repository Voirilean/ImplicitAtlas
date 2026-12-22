import ImplicitAtlas.Specs.Full.VA.RelativePartial

/-! Pardon (4.2.5). The boundary is the atlas-boundary locus, not the
union of the faces of the parameter orthant. The coefficient line and
the finite group are those of the full atlas. -/
open CategoryTheory
noncomputable section
namespace ImplicitAtlas.Full.VA
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 1000000

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ} (A : GA.Atlas X ι d)
  (R : Type) [CommRing R] (I J : Finset ι)

def boundarySupport (K : KSet X) : Set ↥(boundaryPart A I J) :=
  Subtype.val ⁻¹' supp A I J K

theorem mem_boundarySupport (K : KSet X) (p : ↥(boundaryPart A I J)) :
    p ∈ boundarySupport A I J K ↔
      p.val.val.1 = 0 ∧ ∃ x ∈ K.val ∩ A.boundary,
        GA.Foot A.transitions ∅ J p.val.val.2.2 (A.base x) := by
  constructor
  · rintro ⟨he, x, hx, hf⟩
    exact ⟨he, x, ⟨hx, (A.compatible.2.2.2.2.2.2 ∅ J _ _ hf).mp p.property⟩, hf⟩
  · rintro ⟨he, x, hx, hf⟩
    exact ⟨he, x, hx.1, hf⟩

def boundaryAct (g : GA.Gamma A.lab Finset.univ) :
    C(↥(boundaryPart A I J), ↥(boundaryPart A I J)) where
  toFun p := ⟨deformAct A I J g p.val,
    (deformAct_mem_boundaryPart_iff A I J g p.val).mpr p.property⟩
  continuous_toFun := ((continuous_deformAct A I J g).comp continuous_subtype_val).subtype_mk _

def boundaryChainAct (K : KSet X) (g : GA.Gamma A.lab Finset.univ) :
    HA.singularPair R (boundarySupport A I J K)ᶜ ⟶ HA.singularPair R (boundarySupport A I J K)ᶜ :=
  HA.pairMap R _ _ (boundaryAct A I J g)
    (fun p hp h => hp ((deformAct_mem_supp_iff A I J g K p.val).mp h))

theorem boundaryChainAct_one (K : KSet X) : boundaryChainAct A R I J K 1 = 𝟙 _ := by
  refine Eq.trans ?_ (HA.pairMap_id R (boundarySupport A I J K)ᶜ (fun _ h => h))
  exact RelativePartial.pairCongr fun p => Subtype.ext (deformAct_one A I J p.val)

theorem boundaryChainAct_mul (K : KSet X) (g h : GA.Gamma A.lab Finset.univ) :
    boundaryChainAct A R I J K (g * h) = boundaryChainAct A R I J K h ≫
      boundaryChainAct A R I J K g := by
  unfold boundaryChainAct
  rw [HA.pairMap_comp]
  exact RelativePartial.pairCongr fun p => Subtype.ext (deformAct_mul A I J g h p.val)

def boundaryChains (K : KSet X) : ChainComplex (ModuleCat.{0} R) ℕ :=
  fixedChains R A.lab Finset.univ
    (HA.singularPair R (boundarySupport A I J K)ᶜ) (boundaryChainAct A R I J K)

def boundaryRawRestrict (K L : KSet X) (h : L.1 ⊆ K.1) :
    HA.singularPair R (boundarySupport A I J K)ᶜ ⟶ HA.singularPair R (boundarySupport A I J L)ᶜ :=
  HA.pairMap R _ _ (ContinuousMap.id _)
    (fun _ hp hx => hp (supp_mono A I J K L h hx))

theorem boundaryRawRestrict_equivariant (K L : KSet X) (h : L.1 ⊆ K.1)
    (g : GA.Gamma A.lab Finset.univ) :
    boundaryChainAct A R I J K g ≫ boundaryRawRestrict A R I J K L h =
      boundaryRawRestrict A R I J K L h ≫ boundaryChainAct A R I J L g := by
  unfold boundaryRawRestrict boundaryChainAct
  rw [HA.pairMap_comp, HA.pairMap_comp]
  rfl

variable {I' J' : Finset ι} (a : I ⊆ I') (b : I' ⊆ J') (c : J' ⊆ J)

def boundaryDeformMap : C(↥(boundaryPart A I J), ↥(boundaryPart A I' J')) where
  toFun p := ⟨deformMap A I J a b c p.val,
    (deformMap_mem_boundaryPart_iff A I J a b c p.val).mpr p.property⟩
  continuous_toFun := ((deformMap A I J a b c).continuous.comp continuous_subtype_val).subtype_mk _

def boundaryRawTransfer (K : KSet X) :
    HA.singularPair R (boundarySupport A I J K)ᶜ ⟶ HA.singularPair R (boundarySupport A I' J' K)ᶜ :=
  HA.pairMap R _ _ (boundaryDeformMap A I J a b c)
    (fun p hp hx => hp ((deformMap_mem_supp_iff A I J a b c K p.val).mp hx))

theorem boundaryChain_natural (K : KSet X) (g : GA.Gamma A.lab Finset.univ) :
    boundaryChainAct A R I J K g ≫ boundaryRawTransfer A R I J a b c K =
      boundaryRawTransfer A R I J a b c K ≫ boundaryChainAct A R I' J' K g := by
  unfold boundaryRawTransfer boundaryChainAct
  rw [HA.pairMap_comp, HA.pairMap_comp]
  exact RelativePartial.pairCongr fun p => Subtype.ext (deformMap_equivariant A I J a b c g p.val)

def boundaryRestrict (K L : KSet X) (h : L.1 ⊆ K.1) :
    boundaryChains A R I J K ⟶ boundaryChains A R I J L :=
  fixedMap R A.lab Finset.univ _ (boundaryChainAct A R I J K)
    _ (boundaryChainAct A R I J L) (boundaryRawRestrict A R I J K L h)
    (boundaryRawRestrict_equivariant A R I J K L h)

theorem boundaryRestrict_id (K : KSet X) :
    boundaryRestrict A R I J K K (Set.Subset.refl _) = 𝟙 _ := by
  refine Eq.trans ?_ (fixedMap_id R A.lab Finset.univ _ (boundaryChainAct A R I J K))
  apply RelativePartial.fixedCongr
  exact HA.pairMap_id R (boundarySupport A I J K)ᶜ (fun _ h => h)

theorem boundaryRestrict_comp (K L M : KSet X) (h : L.1 ⊆ K.1) (k : M.1 ⊆ L.1) :
    boundaryRestrict A R I J K L h ≫ boundaryRestrict A R I J L M k =
      boundaryRestrict A R I J K M (k.trans h) := by
  unfold boundaryRestrict
  rw [fixedMap_comp]
  apply RelativePartial.fixedCongr
  unfold boundaryRawRestrict
  rw [HA.pairMap_comp]
  rfl

/-- Before taking the cone in (4.2.5), degree q corresponds to chain degree d + dim E - q. -/
def boundaryK : HA.KComplex R X where
  obj K := (HA.regradeFunctor R (d + (GA.dimE A.lab Finset.univ : ℤ))).obj
    (boundaryChains A R I J K)
  res K L h := (HA.regradeFunctor R (d + (GA.dimE A.lab Finset.univ : ℤ))).map
    (boundaryRestrict A R I J K L h)
  res_id K := by
    dsimp only
    rw [boundaryRestrict_id, CategoryTheory.Functor.map_id]
  res_comp K L M h k := by
    dsimp only
    rw [← Functor.map_comp, boundaryRestrict_comp]

theorem boundaryK_obj (K : KSet X) :
    (boundaryK A R I J).obj K =
      ((chainIndex (d + (GA.dimE A.lab Finset.univ : ℤ))).extendFunctor (ModuleCat.{0} R)).obj
        (boundaryChains A R I J K) := rfl

def boundaryKIso (K : KSet X) (n : ℕ) :
    ((boundaryK A R I J).obj K).X (d + (GA.dimE A.lab Finset.univ : ℤ) - (n : ℤ)) ≅
      (boundaryChains A R I J K).X n :=
  HA.regradeIso R _ (boundaryChains A R I J K) n

theorem boundaryK_zero (K : KSet X) (q : ℤ) (h : d + (GA.dimE A.lab Finset.univ : ℤ) < q) :
    Limits.IsZero (((boundaryK A R I J).obj K).X q) :=
  HA.regrade_isZero_of_lt R _ q (boundaryChains A R I J K) h

def boundaryChainTransfer (K : KSet X) :
    boundaryChains A R I J K ⟶ boundaryChains A R I' J' K :=
  fixedMap R A.lab Finset.univ _ (boundaryChainAct A R I J K) _ (boundaryChainAct A R I' J' K)
    (boundaryRawTransfer A R I J a b c K) (boundaryChain_natural A R I J a b c K)

theorem boundaryChainTransfer_naturality (K L : KSet X) (h : L.1 ⊆ K.1) :
    boundaryRestrict A R I J K L h ≫ boundaryChainTransfer A R I J a b c L =
      boundaryChainTransfer A R I J a b c K ≫ boundaryRestrict A R I' J' K L h := by
  unfold boundaryChainTransfer boundaryRestrict
  rw [fixedMap_comp, fixedMap_comp]
  apply RelativePartial.fixedCongr
  unfold boundaryRawTransfer boundaryRawRestrict
  rw [HA.pairMap_comp, HA.pairMap_comp]
  rfl

theorem boundaryChainTransfer_id (h : I ⊆ J) (K : KSet X) :
    boundaryChainTransfer A R I J (Finset.Subset.refl I) h (Finset.Subset.refl J) K = 𝟙 _ := by
  refine Eq.trans ?_ (fixedMap_id R A.lab Finset.univ _ (boundaryChainAct A R I J K))
  apply RelativePartial.fixedCongr
  refine Eq.trans ?_ (HA.pairMap_id R (boundarySupport A I J K)ᶜ (fun _ hx => hx))
  apply RelativePartial.pairCongr
  intro p
  exact Subtype.ext (DFunLike.congr_fun (deformMap_id A I J h) p.val)

theorem boundaryChainTransfer_comp {I'' J'' : Finset ι}
    (a' : I' ⊆ I'') (b' : I'' ⊆ J'') (c' : J'' ⊆ J') (K : KSet X) :
    boundaryChainTransfer A R I J a b c K ≫ boundaryChainTransfer A R I' J' a' b' c' K =
      boundaryChainTransfer A R I J (a.trans a') b' (c'.trans c) K := by
  unfold boundaryChainTransfer
  rw [fixedMap_comp]
  apply RelativePartial.fixedCongr
  unfold boundaryRawTransfer
  rw [HA.pairMap_comp]
  exact RelativePartial.pairCongr fun p => Subtype.ext (deformMap_comp A I J a b c a' b' c' p.val)

/-- Boundary component of (4.2.8), before the scalar in (4.2.9–10). -/
def boundaryTransfer : HA.KArrow (boundaryK A R I J) (boundaryK A R I' J') where
  app K := (HA.regradeFunctor R (d + (GA.dimE A.lab Finset.univ : ℤ))).map
    (boundaryChainTransfer A R I J a b c K)
  naturality K L h := by
    dsimp only [boundaryK]
    rw [← Functor.map_comp, ← Functor.map_comp, boundaryChainTransfer_naturality]

theorem boundaryTransfer_id (h : I ⊆ J) :
    boundaryTransfer A R I J (Finset.Subset.refl I) h (Finset.Subset.refl J) =
      HA.KArrow.id (boundaryK A R I J) := by
  apply HA.KArrow.ext
  intro K
  dsimp only [boundaryTransfer, HA.KArrow.id]
  rw [boundaryChainTransfer_id]
  exact (HA.regradeFunctor R (d + (GA.dimE A.lab Finset.univ : ℤ))).map_id _

theorem boundaryTransfer_comp {I'' J'' : Finset ι}
    (a' : I' ⊆ I'') (b' : I'' ⊆ J'') (c' : J'' ⊆ J') :
    HA.KArrow.comp (boundaryTransfer A R I J a b c) (boundaryTransfer A R I' J' a' b' c') =
      boundaryTransfer A R I J (a.trans a') b' (c'.trans c) := by
  apply HA.KArrow.ext
  intro K
  dsimp only [HA.KArrow.comp, boundaryTransfer]
  rw [← Functor.map_comp, boundaryChainTransfer_comp]

end ImplicitAtlas.Full.VA
end



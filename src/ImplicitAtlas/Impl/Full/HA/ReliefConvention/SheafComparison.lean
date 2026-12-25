import ImplicitAtlas.Impl.Full.HA.ReliefConvention.SheafComparison.Germ
import ImplicitAtlas.Impl.Full.HA.ReliefConvention.KSheaf
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.CechPurity.NormalizedStalkComparison.Bridge.Proof
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.SheafImages.SheafEquivalence
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.Descent.Purity.Proof

/-!
# Pardon A.6.4: `H⁰F• ≅ f_! i^* j_! j^* o_M`

The sheaf `alphaToOpen H⁰F•` is mapped to `f_! i^* j_! j^* o_M` by comparing stalks (`ρ`), and
this morphism is shown to be bijective on all open sets.  Composing with the counit
`alphaToCompact (alphaToOpen H⁰F•) ≅ H⁰F•` gives the comparison.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 1000000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Topology Set Opposite
open ImplicitAtlas.Full ImplicitAtlas.Full.GA ImplicitAtlas.Full.HA ImplicitAtlas.Full.HA.SmallChains
open ImplicitAtlas.Full.HA.Impl.LocalExcision ImplicitAtlas.Full.GA.Impl.ReliefStalk
open ImplicitAtlas.Full.HA.Impl.ReliefConvention
open ImplicitAtlas.Full.HA.Impl.AroundKernel (exists_rep)

namespace ImplicitAtlas.Impl.Full.HA.ReliefConvention.SheafComp

variable (R : Type) [CommRing R]

/-! ## Germs of the presheaf inverse image -/

theorem germ_raw_eq_toRaw {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y))
    (F : OpenModule R Y) (V : Opens X) (U : Opens Y) (hVU : f '' V.1 ⊆ U.1) (x : X) (hx : x ∈ V)
    (hxU : f x ∈ U) (a : F.obj U) :
    openGerm (rawInverseOpen f F) V x hx
        (colimit.ι (openAroundDiagram F (f '' V.1)) (op ⟨U, hVU⟩) a) =
      toRaw R f F x (openGerm F U (f x) hxU a) := by
  rw [toRaw_germ]
  set Q : Opens X := V ⊓ Opens.comap f U with hQ
  have q1 : Q ≤ V := inf_le_left
  have q2 : Q ≤ Opens.comap f U := inf_le_right
  have hxQ : x ∈ Q := ⟨hx, hxU⟩
  have hQU : f '' Q.1 ⊆ U.1 := (image_mono (show Q.1 ⊆ V.1 from q1)).trans hVU
  have r1 : (rawInverseOpen f F).res V Q q1
      (colimit.ι (openAroundDiagram F (f '' V.1)) (op ⟨U, hVU⟩) a) =
      colimit.ι (openAroundDiagram F (f '' Q.1)) (op ⟨U, hQU⟩) a :=
    ConcreteCategory.congr_hom
      (aroundRes_ι F (image_mono (show Q.1 ⊆ V.1 from q1)) (op ⟨U, hVU⟩)) a
  have r2 : (rawInverseOpen f F).res (Opens.comap f U) Q q2
      (colimit.ι (openAroundDiagram F (f '' (Opens.comap f U).1))
        (op ⟨U, image_preimage_subset _ _⟩) a) =
      colimit.ι (openAroundDiagram F (f '' Q.1)) (op ⟨U, hQU⟩) a :=
    ConcreteCategory.congr_hom
      (aroundRes_ι F (image_mono (show Q.1 ⊆ (Opens.comap f U).1 from q2))
        (op ⟨U, image_preimage_subset _ _⟩)) a
  refine (openGerm_res (rawInverseOpen f F) q1 x hxQ _).symm.trans ?_
  refine Eq.trans ?_ (openGerm_res (rawInverseOpen f F) q2 x hxQ _)
  rw [r1, r2]

/-! ## Point values of sections of `H⁰F•` -/

variable (p : ℕ) {M : Type} [TopologicalSpace M] [T2Space M]
  [LocallyCompactSpace M] [ChartedSpace (EuclideanHalfSpace (p+1)) M] (X N : Set M)

set_option quotPrecheck false

local notation "HH" => reliefH0 R (p+1) X N
local notation "XP" => OnePoint ↥X
local notation "jU" => openInclusion (interiorUnionOpen (p+1) M N)
local notation "hjU" => interiorUnionOpen_isOpenEmbedding (p+1) M N
local notation "AA" =>
  extensionByZero jU hjU (inverseOpen jU (orientationM R (p+1) M))
local notation "ii" => subsetInclusion X
local notation "ff" => onePointInclusion ↥X
local notation "FF" => reliefSheaf R (p+1) X N

/-- The point `x` of `X` as a compactum of `X⁺`. -/
def Kx (x : ↥X) : KSet XP := ⟨{OnePoint.some x}, isCompact_singleton⟩

def toH0 (K : KSet XP) : (HH).obj K →ₗ[R] H0 R p N (onePointClosure X K) := LinearMap.id

def ofH0 (K : KSet XP) : H0 R p N (onePointClosure X K) →ₗ[R] (HH).obj K := LinearMap.id

theorem toH0_res (K L : KSet XP) (h : L.1 ⊆ K.1) (c : (HH).obj K) :
    toH0 R p X N L ((HH).res K L h c) =
      resS R p N (onePointClosure X K) (onePointClosure X L) (onePointClosure_mono X K L h)
        (toH0 R p X N K c) := rfl

theorem res_ofH0 (K L : KSet XP) (h : L.1 ⊆ K.1) (d : H0 R p N (onePointClosure X K)) :
    (HH).res K L h (ofH0 R p X N K d) =
      ofH0 R p X N L (resS R p N (onePointClosure X K) (onePointClosure X L)
        (onePointClosure_mono X K L h) d) := rfl

theorem sub_some (K : KSet XP) (x : ↥X) (hx : OnePoint.some x ∈ K.1) :
    ({x.1} : Set M) ⊆ onePointClosure X K := singleton_subset_iff.mpr ⟨x, hx, rfl⟩

def evx (K : KSet XP) (x : ↥X) (hx : OnePoint.some x ∈ K.1) :
    (HH).obj K →ₗ[R] H0 R p N {x.1} :=
  (resS R p N (onePointClosure X K) {x.1} (sub_some X K x hx)).comp (toH0 R p X N K)

theorem evx_res (K L : KSet XP) (h : L.1 ⊆ K.1) (x : ↥X) (hx : OnePoint.some x ∈ L.1)
    (c : (HH).obj K) :
    evx R p X N L x hx ((HH).res K L h c) = evx R p X N K x (h hx) c := by
  show resS R p N _ {x.1} _ (toH0 R p X N L ((HH).res K L h c)) =
    resS R p N _ {x.1} _ (toH0 R p X N K c)
  rw [toH0_res, resS_resS]

theorem evx_Kx_inj (x : ↥X) (c : (HH).obj (Kx X x))
    (h : evx R p X N (Kx X x) x rfl c = 0) : c = 0 := by
  have e : onePointClosure X (Kx X x) = {x.1} :=
    ImplicitAtlas.Full.XP.ReliefStalks.onePointClosure_some X x
  have b := resS_bij R p N (onePointClosure X (Kx X x)) {x.1} (sub_some X (Kx X x) x rfl) e.le
  have h' : resS R p N (onePointClosure X (Kx X x)) {x.1} (sub_some X (Kx X x) x rfl)
      (toH0 R p X N (Kx X x) c) = 0 := h
  exact b.injective (h'.trans (map_zero _).symm)

/-- The value of a section at a point of `X`. -/
def pv (Ω : Opens XP) (x : ↥X) (hx : OnePoint.some x ∈ Ω) :
    (alphaToOpen (HH)).obj Ω →ₗ[R] H0 R p N {x.1} :=
  (evx R p X N (Kx X x) x rfl).comp
    (insideπ (HH) Ω (Kx X x) (singleton_subset_iff.mpr hx)).hom

theorem pv_eq (Ω : Opens XP) (x : ↥X) (hx : OnePoint.some x ∈ Ω) (K : KSet XP) (hK : K.1 ⊆ Ω.1)
    (hxK : OnePoint.some x ∈ K.1) (s : (alphaToOpen (HH)).obj Ω) :
    pv R p X N Ω x hx s = evx R p X N K x hxK (insideπ (HH) Ω K hK s) := by
  have e : (HH).res K (Kx X x) (singleton_subset_iff.mpr hxK) (insideπ (HH) Ω K hK s) =
      insideπ (HH) Ω (Kx X x) (singleton_subset_iff.mpr hx) s :=
    ConcreteCategory.congr_hom
      (insideπ_res (HH) Ω K (Kx X x) hK (singleton_subset_iff.mpr hxK)) s
  show evx R p X N (Kx X x) x rfl (insideπ (HH) Ω (Kx X x) _ s) = _
  rw [← e, evx_res]

theorem pv_res (Ω V : Opens XP) (h : V ≤ Ω) (x : ↥X) (hx : OnePoint.some x ∈ V)
    (s : (alphaToOpen (HH)).obj Ω) :
    pv R p X N V x hx ((alphaToOpen (HH)).res Ω V h s) = pv R p X N Ω x (h hx) s := by
  have e : insideπ (HH) V (Kx X x) (singleton_subset_iff.mpr hx)
      ((alphaToOpen (HH)).res Ω V h s) =
      insideπ (HH) Ω (Kx X x) (singleton_subset_iff.mpr (h hx)) s :=
    ConcreteCategory.congr_hom (insideRes_π (HH) h (Kx X x) (singleton_subset_iff.mpr hx)) s
  show evx R p X N (Kx X x) x rfl (insideπ (HH) V (Kx X x) _ _) =
    evx R p X N (Kx X x) x rfl (insideπ (HH) Ω (Kx X x) _ s)
  rw [e]

/-! ## Sections of `H⁰F•` from a single class -/

def τcone (L : Set M) (Ω : Opens XP)
    (hΩ : ∀ K : KSet XP, K.1 ⊆ Ω.1 → onePointClosure X K ⊆ L) :
    Cone (compactInsideDiagram (HH) Ω) where
  pt := ModuleCat.of R (H0 R p N L)
  π :=
    { app := fun K => ModuleCat.ofHom ((ofH0 R p X N K.unop.1).comp
        (resS R p N L (onePointClosure X K.unop.1) (hΩ _ K.unop.2)))
      naturality := by
        intro K K' i
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro c
        have h : K'.unop.1.1 ⊆ K.unop.1.1 := leOfHom i.unop
        show ofH0 R p X N K'.unop.1 (resS R p N L _ _ c) =
          (HH).res K.unop.1 K'.unop.1 h
            (ofH0 R p X N K.unop.1 (resS R p N L _ _ c))
        rw [res_ofH0, resS_resS] }

def τ (L : Set M) (Ω : Opens XP)
    (hΩ : ∀ K : KSet XP, K.1 ⊆ Ω.1 → onePointClosure X K ⊆ L) :
    H0 R p N L →ₗ[R] (alphaToOpen (HH)).obj Ω :=
  (limit.lift _ (τcone R p X N L Ω hΩ)).hom

theorem pv_τ (L : Set M) (Ω : Opens XP)
    (hΩ : ∀ K : KSet XP, K.1 ⊆ Ω.1 → onePointClosure X K ⊆ L) (x : ↥X)
    (hx : OnePoint.some x ∈ Ω) (hxL : ({x.1} : Set M) ⊆ L) (c : H0 R p N L) :
    pv R p X N Ω x hx (τ R p X N L Ω hΩ c) = resS R p N L {x.1} hxL c := by
  have e : insideπ (HH) Ω (Kx X x) (singleton_subset_iff.mpr hx) (τ R p X N L Ω hΩ c) =
      ofH0 R p X N (Kx X x) (resS R p N L (onePointClosure X (Kx X x))
        (hΩ _ (singleton_subset_iff.mpr hx)) c) :=
    ConcreteCategory.congr_hom (limit.lift_π (τcone R p X N L Ω hΩ)
      (op ⟨Kx X x, singleton_subset_iff.mpr hx⟩)) c
  show evx R p X N (Kx X x) x rfl (insideπ (HH) Ω (Kx X x) _ _) = _
  rw [e]
  show resS R p N _ {x.1} _ (resS R p N L _ _ c) = _
  rw [resS_resS]

/-! ## The comparison morphism -/

variable (hX : IsClosed X) (hNt : IsTameBoundarySubmanifold (p+1) M N)

def tval (Ω : Opens XP) (s : (alphaToOpen (HH)).obj Ω) (x : ↥X) (hx : OnePoint.some x ∈ Ω) :
    openStalk (rawInverseOpen ii AA) x :=
  toRaw R ii AA x (ρ R p N hNt x.1 (pv R p X N Ω x hx s))

theorem tval_local (hX : IsClosed X) (Ω : Opens XP) (s : (alphaToOpen (HH)).obj Ω) (x0 : ↥X)
    (hx0 : OnePoint.some x0 ∈ Ω) :
    ∃ (V : Opens ↥X) (_ : x0 ∈ V) (b : (rawInverseOpen ii AA).obj V),
      ∀ (y : ↥X) (hy : OnePoint.some y ∈ Ω) (hyV : y ∈ V),
        tval R p X N hNt Ω s y hy = openGerm (rawInverseOpen ii AA) V y hyV b := by
  haveI : LocallyCompactSpace ↥X := hX.isClosedEmbedding_subtypeVal.locallyCompactSpace
  have hNc : IsClosed N := hNt.2.1
  obtain ⟨C, hC, hx0C, hCΩ⟩ := exists_compact_subset (Opens.comap ff Ω).2
    (show x0 ∈ (Opens.comap ff Ω).1 from hx0)
  let K : KSet XP := ⟨ff '' C, hC.image (ContinuousMap.continuous ff)⟩
  have hK : K.1 ⊆ Ω.1 := by
    rintro _ ⟨c, hc, rfl⟩
    exact hCΩ hc
  let L0 : KSet M := ⟨Subtype.val '' C, hC.image continuous_subtype_val⟩
  have i0 : L0.1 ⊆ onePointClosure X K := by
    rintro _ ⟨c, hc, rfl⟩
    exact ⟨c, ⟨c, hc, rfl⟩, rfl⟩
  obtain ⟨h0, hh0⟩ : ∃ h0, h0 = resS R p N (onePointClosure X K) L0.1 i0
      (toH0 R p X N K (insideπ (HH) Ω K hK s)) := ⟨_, rfl⟩
  obtain ⟨L, hL, i1, h', e'⟩ := cont_surj R p N hNc L0 h0
  have key : ∀ y ∈ interior C, ∀ (hy : OnePoint.some y ∈ Ω) (iy : ({y.1} : Set M) ⊆ L.1),
      pv R p X N Ω y hy s = resS R p N L.1 {y.1} iy h' := by
    intro y hy hyΩ iy
    have hyC : y ∈ C := interior_subset hy
    have j : ({y.1} : Set M) ⊆ L0.1 := singleton_subset_iff.mpr ⟨y, hyC, rfl⟩
    have e1 : resS R p N L.1 {y.1} iy h' =
        resS R p N L0.1 {y.1} j (resS R p N L.1 L0.1 i1 h') := by rw [resS_resS]
    rw [pv_eq R p X N Ω y hyΩ K hK ⟨y, hyC, rfl⟩, e1, e', hh0, resS_resS]
    rfl
  have hLy : ∀ y ∈ interior C, y.1 ∈ interior L.1 := fun y hy =>
    hL ⟨y, interior_subset hy, rfl⟩
  by_cases hI : x0.1 ∈ interiorUnion (p+1) M N
  · let W : Opens M := ⟨interior L.1, isOpen_interior⟩ ⊓ interiorUnionOpen (p+1) M N
    have hWL : W.1 ⊆ L.1 := fun z hz => interior_subset hz.1
    have hWI : W ≤ interiorUnionOpen (p+1) M N := inf_le_right
    let a := mkA R p N W hWI (sig R p N hNt.1 L.1 W hWL h')
    let V : Opens ↥X := ⟨interior C, isOpen_interior⟩ ⊓ Opens.comap ii W
    have hVW : ii '' V.1 ⊆ W.1 := image_subset_iff.mpr (fun z hz => hz.2)
    refine ⟨V, ⟨hx0C, hLy x0 hx0C, hI⟩,
      colimit.ι (openAroundDiagram AA (ii '' V.1)) (op ⟨W, hVW⟩) a, fun y hy hyV => ?_⟩
    have hyW : y.1 ∈ W := hyV.2
    have iy : ({y.1} : Set M) ⊆ L.1 := singleton_subset_iff.mpr (hWL hyW)
    rw [germ_raw_eq_toRaw R ii AA V W hVW y hyV hyW a]
    unfold tval
    rw [key y hyV.1 hy iy, ρ_rep R p N hNt L h' W hWL hWI y.1 hyW iy]
    rfl
  · haveI := H0_zero R p N hNt x0.1 hI
    have ix : ({x0.1} : Set M) ⊆ L.1 :=
      singleton_subset_iff.mpr (interior_subset (hLy x0 hx0C))
    have z0' : resS R p N L.1 {x0.1} ix h' = 0 := Subsingleton.elim _ _
    obtain ⟨L', hL', g, hg⟩ := cont_zero R p N hNc ⟨{x0.1}, isCompact_singleton⟩ L
      (singleton_subset_iff.mpr (hLy x0 hx0C)) h' z0'
    let V : Opens ↥X := ⟨interior C, isOpen_interior⟩ ⊓
      Opens.comap ii ⟨interior L'.1, isOpen_interior⟩
    refine ⟨V, ⟨hx0C, hL' rfl⟩, 0, fun y hy hyV => ?_⟩
    have iy' : ({y.1} : Set M) ⊆ L'.1 :=
      singleton_subset_iff.mpr (interior_subset (show y.1 ∈ interior L'.1 from hyV.2))
    have iy : ({y.1} : Set M) ⊆ L.1 := iy'.trans g
    unfold tval
    rw [key y hyV.1 hy iy, ← resS_resS R p N L.1 L'.1 {y.1} g iy', hg]
    simp only [map_zero]

def secF (hX : IsClosed X) (Ω : Opens XP) :
    (alphaToOpen (HH)).obj Ω →ₗ[R]
      germSections (rawInverseOpen ii AA) (Opens.comap ff Ω) where
  toFun s := ⟨fun y => tval R p X N hNt Ω s y.1 y.2, fun x => by
    obtain ⟨V, hx0, b, hb⟩ := tval_local R p X N hNt hX Ω s x.1 x.2
    exact ⟨V, hx0, b, fun y hy => hb y.1 y.2 hy⟩⟩
  map_add' s t := by
    apply Subtype.ext
    funext y
    show toRaw R ii AA y.1 (ρ R p N hNt y.1.1 (pv R p X N Ω y.1 y.2 (s + t))) =
      toRaw R ii AA y.1 (ρ R p N hNt y.1.1 (pv R p X N Ω y.1 y.2 s)) +
      toRaw R ii AA y.1 (ρ R p N hNt y.1.1 (pv R p X N Ω y.1 y.2 t))
    rw [map_add, map_add, map_add]
  map_smul' r s := by
    apply Subtype.ext
    funext y
    show toRaw R ii AA y.1 (ρ R p N hNt y.1.1 (pv R p X N Ω y.1 y.2 (r • s))) =
      r • toRaw R ii AA y.1 (ρ R p N hNt y.1.1 (pv R p X N Ω y.1 y.2 s))
    rw [map_smul, map_smul, map_smul]

theorem secF_zeroNear (hX : IsClosed X) (hcc : ∀ K : KSet XP,
      classComparison (reliefComplex R (p+1) X N) K {L | K.1 ⊆ interior L.1} 0)
    (Ω : Opens XP) (s : (alphaToOpen (HH)).obj Ω) :
    letI : LocallyCompactSpace ↥X := hX.isClosedEmbedding_subtypeVal.locallyCompactSpace
    zeroNearOutside ff (inverseOpen ii AA) Ω (secF R p X N hNt hX Ω s) := by
  haveI : LocallyCompactSpace ↥X := hX.isClosedEmbedding_subtypeVal.locallyCompactSpace
  intro y hy hout
  induction y using OnePoint.rec with
  | coe x => exact (hout ⟨x, rfl⟩).elim
  | infty =>
    obtain ⟨K2, hK2, hinf, hK2Ω⟩ := exists_compact_subset Ω.2 hy
    let K2' : KSet XP := ⟨K2, hK2⟩
    let Ki : KSet XP := ⟨{OnePoint.infty}, isCompact_singleton⟩
    haveI : Subsingleton ((HH).obj Ki) :=
      (ImplicitAtlas.Full.XP.relief_stalks_proved R (p+1) M X N hX hNt).1 0
    obtain ⟨K', hK', g, hz⟩ := (hcc Ki).2 K2' (singleton_subset_iff.mpr hinf)
      (singleton_subset_iff.mpr (interior_subset hinf)) (insideπ (HH) Ω K2' hK2Ω s)
      (Subsingleton.elim (α := (HH).obj Ki) _ _)
    let V : Opens XP := ⟨interior K'.1, isOpen_interior⟩
    have hV : V ≤ Ω := fun z hz => hK2Ω (g (interior_subset hz))
    refine ⟨V, hK' rfl, hV, ?_⟩
    apply Subtype.ext
    funext w
    have hwV : OnePoint.some w.1 ∈ V := w.2
    show tval R p X N hNt Ω s w.1 (hV hwV) = 0
    have hwK : OnePoint.some w.1 ∈ K'.1 := interior_subset (show _ ∈ interior K'.1 from hwV)
    have e : insideπ (HH) Ω K' (g.trans hK2Ω) s =
        (HH).res K2' K' g (insideπ (HH) Ω K2' hK2Ω s) :=
      (ConcreteCategory.congr_hom (insideπ_res (HH) Ω K2' K' hK2Ω g) s).symm
    have hz' : (HH).res K2' K' g (insideπ (HH) Ω K2' hK2Ω s) = 0 := hz
    have e1 : pv R p X N Ω w.1 (hV hwV) s = 0 := by
      rw [pv_eq R p X N Ω w.1 (hV hwV) K' (g.trans hK2Ω) hwK, e, hz', map_zero]
    unfold tval
    rw [e1]
    simp only [map_zero]

/-- The comparison on sections over `Ω`. -/
def φapp (hX : IsClosed X) (hcc : ∀ K : KSet XP,
      classComparison (reliefComplex R (p+1) X N) K {L | K.1 ⊆ interior L.1} 0)
    (Ω : Opens XP) : (alphaToOpen (HH)).obj Ω →ₗ[R] (FF).obj Ω :=
  letI : LocallyCompactSpace ↥X := hX.isClosedEmbedding_subtypeVal.locallyCompactSpace
  (secF R p X N hNt hX Ω).codRestrict (extensionSubmodule ff (inverseOpen ii AA) Ω)
    (fun s => secF_zeroNear R p X N hNt hX hcc Ω s)

theorem φ_nat (hcc : ∀ K : KSet XP,
      classComparison (reliefComplex R (p+1) X N) K {L | K.1 ⊆ interior L.1} 0)
    (Ω V : Opens XP) (h : V ≤ Ω) (s : (alphaToOpen (HH)).obj Ω) :
    φapp R p X N hNt hX hcc V ((alphaToOpen (HH)).res Ω V h s) =
      (FF).res Ω V h (φapp R p X N hNt hX hcc Ω s) := by
  apply Subtype.ext
  apply Subtype.ext
  funext w
  show toRaw R ii AA w.1 (ρ R p N hNt w.1.1
      (pv R p X N V w.1 w.2 ((alphaToOpen (HH)).res Ω V h s))) =
    toRaw R ii AA w.1 (ρ R p N hNt w.1.1 (pv R p X N Ω w.1 (h w.2) s))
  rw [pv_res]

theorem φ_inj (hcc : ∀ K : KSet XP,
      classComparison (reliefComplex R (p+1) X N) K {L | K.1 ⊆ interior L.1} 0)
    (hG : OpenSheafCondition (alphaToOpen (HH))) (Ω : Opens XP) :
    Function.Injective (φapp R p X N hNt hX hcc Ω) := by
  haveI : LocallyCompactSpace ↥X := hX.isClosedEmbedding_subtypeVal.locallyCompactSpace
  refine (injective_iff_map_eq_zero _).mpr fun s hs => ?_
  have hpv : ∀ (x : ↥X) (hx : OnePoint.some x ∈ Ω), pv R p X N Ω x hx s = 0 := by
    intro x hx
    have h1 : tval R p X N hNt Ω s x hx = 0 :=
      congrArg (fun t : (FF).obj Ω => t.val.val ⟨x, hx⟩) hs
    have h2 : ρ R p N hNt x.1 (pv R p X N Ω x hx s) = 0 := by
      have h3 := congrArg (pointStalk R ii AA x) h1
      unfold tval at h3
      rw [map_zero] at h3
      exact (pointStalk_toRaw R ii AA x _).symm.trans h3
    exact (ρ_bij R p N hNt x.1).injective (h2.trans (map_zero _).symm)
  have loc : ∀ z : Ω, ∃ (V : Opens XP) (_ : z.1 ∈ V) (hV : V ≤ Ω),
      (alphaToOpen (HH)).res Ω V hV s = 0 := by
    rintro ⟨z, hz⟩
    let Kz : KSet XP := ⟨{z}, isCompact_singleton⟩
    have hsz : insideπ (HH) Ω Kz (singleton_subset_iff.mpr hz) s = 0 := by
      induction z using OnePoint.rec with
      | coe x => exact evx_Kx_inj R p X N x _ (hpv x hz)
      | infty =>
        haveI : Subsingleton ((HH).obj Kz) :=
          (ImplicitAtlas.Full.XP.relief_stalks_proved R (p+1) M X N hX hNt).1 0
        exact Subsingleton.elim (α := (HH).obj Kz) _ _
    obtain ⟨K2, hK2, hzi, hK2Ω⟩ := exists_compact_subset Ω.2 hz
    let K2' : KSet XP := ⟨K2, hK2⟩
    have i2 : Kz.1 ⊆ K2'.1 := singleton_subset_iff.mpr (interior_subset hzi)
    have e0 : (HH).res K2' Kz i2 (insideπ (HH) Ω K2' hK2Ω s) = 0 := by
      have e : (HH).res K2' Kz i2 (insideπ (HH) Ω K2' hK2Ω s) =
          insideπ (HH) Ω Kz (singleton_subset_iff.mpr hz) s :=
        ConcreteCategory.congr_hom (insideπ_res (HH) Ω K2' Kz hK2Ω i2) s
      exact e.trans hsz
    obtain ⟨K', hK', g, hg⟩ := (hcc Kz).2 K2' (singleton_subset_iff.mpr hzi) i2
      (insideπ (HH) Ω K2' hK2Ω s) e0
    let V : Opens XP := ⟨interior K'.1, isOpen_interior⟩
    have hV : V ≤ Ω := fun w hw => hK2Ω (g (interior_subset hw))
    refine ⟨V, hK' rfl, hV, ?_⟩
    refine inside_elem_ext R (HH) V _ _ fun K3 hK3 => ?_
    have e1 : insideπ (HH) V K3 hK3 ((alphaToOpen (HH)).res Ω V hV s) =
        insideπ (HH) Ω K3 (hK3.trans hV) s :=
      ConcreteCategory.congr_hom (insideRes_π (HH) hV K3 hK3) s
    have i3 : K3.1 ⊆ K'.1 := hK3.trans interior_subset
    have e2 : (HH).res K' K3 i3 (insideπ (HH) Ω K' (g.trans hK2Ω) s) =
        insideπ (HH) Ω K3 (hK3.trans hV) s :=
      ConcreteCategory.congr_hom (insideπ_res (HH) Ω K' K3 (g.trans hK2Ω) i3) s
    have e3 : (HH).res K2' K' g (insideπ (HH) Ω K2' hK2Ω s) =
        insideπ (HH) Ω K' (g.trans hK2Ω) s :=
      ConcreteCategory.congr_hom (insideπ_res (HH) Ω K2' K' hK2Ω g) s
    have hg' : (HH).res K2' K' g (insideπ (HH) Ω K2' hK2Ω s) = 0 := hg
    rw [e1, ← e2, ← e3, hg', map_zero, map_zero]
  choose V hzV hV h0 using loc
  exact ImplicitAtlas.Full.XP.SheafImages.sheaf_zero (alphaToOpen (HH)) hG V Ω hV
    (fun z hz => Opens.mem_iSup.mpr ⟨⟨z, hz⟩, hzV ⟨z, hz⟩⟩) s h0

theorem φ_surj (hcc : ∀ K : KSet XP,
      classComparison (reliefComplex R (p+1) X N) K {L | K.1 ⊆ interior L.1} 0)
    (hG : OpenSheafCondition (alphaToOpen (HH))) (hF : OpenSheafCondition (FF)) (Ω : Opens XP) :
    Function.Surjective (φapp R p X N hNt hX hcc Ω) := by
  haveI : LocallyCompactSpace ↥X := hX.isClosedEmbedding_subtypeVal.locallyCompactSpace
  have hNc : IsClosed N := hNt.2.1
  intro t
  have loc : ∀ z : Ω, ∃ (V : Opens XP) (_ : z.1 ∈ V) (hV : V ≤ Ω)
      (s : (alphaToOpen (HH)).obj V), φapp R p X N hNt hX hcc V s = (FF).res Ω V hV t := by
    rintro ⟨z, hz⟩
    induction z using OnePoint.rec with
    | infty =>
      obtain ⟨V, hV1, hV2, hz0⟩ := t.2 OnePoint.infty hz OnePoint.infty_not_mem_range_coe
      refine ⟨V, hV1, hV2, 0, ?_⟩
      rw [map_zero]
      exact (Subtype.ext hz0 : (FF).res Ω V hV2 t = 0).symm
    | coe x0 =>
      have hx0 : x0 ∈ Opens.comap ff Ω := hz
      obtain ⟨V, hxV, b, hb⟩ := t.1.2 ⟨x0, hx0⟩
      obtain ⟨U, hU, a, hab⟩ := exists_rep AA (ii '' V.1) b
      have hxU : x0.1 ∈ U := hU ⟨x0, hxV, rfl⟩
      have tU : ∀ (y : ↥X) (hy : OnePoint.some y ∈ Ω) (hyV : y ∈ V) (hyU : y.1 ∈ U),
          t.1.val ⟨y, hy⟩ = toRaw R ii AA y (openGerm AA U y.1 hyU a) := by
        intro y hy hyV hyU
        have e : t.1.val ⟨y, hy⟩ = openGerm (rawInverseOpen ii AA) V y hyV b :=
          hb ⟨y, hy⟩ hyV
        rw [e, ← hab]
        exact germ_raw_eq_toRaw R ii AA V U hU y hyV hyU a
      have loc2 : ∃ (L : KSet M) (h : H0 R p N L.1) (U' : Opens M), x0.1 ∈ U' ∧ U'.1 ⊆ L.1 ∧
          ∀ y ∈ U', ∃ (hyU : y ∈ U) (iy : ({y} : Set M) ⊆ L.1),
            openGerm AA U y hyU a = ρ R p N hNt y (resS R p N L.1 {y} iy h) := by
        by_cases hI : x0.1 ∈ interiorUnion (p+1) M N
        · obtain ⟨c0, hc0⟩ := (ρ_bij R p N hNt x0.1).surjective (openGerm AA U x0.1 hxU a)
          obtain ⟨L, h, m, iL, e⟩ := lift_data R p N hNc x0.1 c0
          let W : Opens M := ⟨interior L.1, isOpen_interior⟩ ⊓ interiorUnionOpen (p+1) M N
          have hWL : W.1 ⊆ L.1 := fun z hz => interior_subset hz.1
          have hWI : W ≤ interiorUnionOpen (p+1) M N := inf_le_right
          let a' := mkA R p N W hWI (sig R p N hNt.1 L.1 W hWL h)
          have x0W : x0.1 ∈ W := ⟨iL rfl, hI⟩
          have e1 : openGerm AA U x0.1 hxU a = openGerm AA W x0.1 x0W a' := by
            rw [← hc0, ← e]
            exact ρ_rep R p N hNt L h W hWL hWI x0.1 x0W m
          let Q : Opens M := U ⊓ W
          have qU : Q ≤ U := inf_le_left
          have qW : Q ≤ W := inf_le_right
          have xQ : x0.1 ∈ Q := ⟨hxU, x0W⟩
          have e2 : openGerm AA Q x0.1 xQ ((AA).res U Q qU a - (AA).res W Q qW a') = 0 := by
            rw [map_sub, openGerm_res, openGerm_res, e1, sub_self]
          obtain ⟨U', hxU', hU'Q, hz⟩ :=
            (ImplicitAtlas.Full.HA.Impl.StalkKernel.openGerm_eq_zero_iff AA Q x0.1 xQ _).mp e2
          rw [map_sub, sub_eq_zero] at hz
          refine ⟨L, h, U', hxU', fun w hw => hWL (qW (hU'Q hw)), fun y hy => ?_⟩
          have hyU : y ∈ U := qU (hU'Q hy)
          have hyW : y ∈ W := qW (hU'Q hy)
          have iy : ({y} : Set M) ⊆ L.1 := singleton_subset_iff.mpr (hWL hyW)
          refine ⟨hyU, iy, ?_⟩
          rw [ρ_rep R p N hNt L h W hWL hWI y hyW iy]
          have f1 : openGerm AA U' y hy ((AA).res Q U' hU'Q ((AA).res U Q qU a)) =
              openGerm AA U y hyU a := by rw [openGerm_res, openGerm_res]
          have f2 : openGerm AA U' y hy ((AA).res Q U' hU'Q ((AA).res W Q qW a')) =
              openGerm AA W y hyW a' := by rw [openGerm_res, openGerm_res]
          rw [← f1, hz, f2]
        · have h0 : openGerm AA U x0.1 hxU a = 0 := stalkA_zero R p N x0.1 hI _
          obtain ⟨U'', hxU'', hU'', hz⟩ :=
            (ImplicitAtlas.Full.HA.Impl.StalkKernel.openGerm_eq_zero_iff AA U x0.1 hxU _).mp h0
          obtain ⟨C, hC, hxC, -⟩ := exists_compact_subset isOpen_univ (mem_univ x0.1)
          let L : KSet M := ⟨C, hC⟩
          let U' : Opens M := U'' ⊓ ⟨interior C, isOpen_interior⟩
          have u1 : U' ≤ U'' := inf_le_left
          have uL : U'.1 ⊆ L.1 := fun w hw => interior_subset hw.2
          refine ⟨L, 0, U', ⟨hxU'', hxC⟩, uL, fun y hy => ?_⟩
          have hyU : y ∈ U := hU'' (u1 hy)
          have iy : ({y} : Set M) ⊆ L.1 := singleton_subset_iff.mpr (uL hy)
          refine ⟨hyU, iy, ?_⟩
          have f1 : openGerm AA U'' y (u1 hy) ((AA).res U U'' hU'' a) =
              openGerm AA U y hyU a := openGerm_res (AA) hU'' y (u1 hy) a
          rw [← f1, hz]
          simp only [map_zero]
      obtain ⟨L, h, U', hxU', hU'L, hU'⟩ := loc2
      let O : Opens ↥X := V ⊓ Opens.comap ii U' ⊓ Opens.comap ff Ω
      let V' : Opens XP := ⟨ff '' O.1,
        (onePointInclusion_isOpenEmbedding ↥X).isOpenMap _ O.2⟩
      have hV'Ω : V' ≤ Ω := by
        rintro _ ⟨y, hy, rfl⟩
        exact hy.2
      have hτ : ∀ K : KSet XP, K.1 ⊆ V'.1 → onePointClosure X K ⊆ L.1 := by
        rintro K hK _ ⟨y, hy, rfl⟩
        obtain ⟨y', hy', e⟩ := hK hy
        have e' : y' = y := OnePoint.coe_injective e
        exact hU'L (show y.1 ∈ U' from e' ▸ hy'.1.2)
      refine ⟨V', ⟨x0, ⟨⟨hxV, hxU'⟩, hz⟩, rfl⟩, hV'Ω, τ R p X N L.1 V' hτ h, ?_⟩
      apply Subtype.ext
      apply Subtype.ext
      funext w
      have hwO : w.1 ∈ O := by
        obtain ⟨y', hy', e⟩ := (show OnePoint.some w.1 ∈ ff '' O.1 from w.2)
        have e' : y' = w.1 := OnePoint.coe_injective e
        exact e' ▸ hy'
      have hwV : w.1 ∈ V := hwO.1.1
      have hwU' : w.1.1 ∈ U' := hwO.1.2
      have hwΩ : OnePoint.some w.1 ∈ Ω := hwO.2
      obtain ⟨hyU, iy, e⟩ := hU' w.1.1 hwU'
      show toRaw R ii AA w.1 (ρ R p N hNt w.1.1
          (pv R p X N V' w.1 w.2 (τ R p X N L.1 V' hτ h))) = t.1.val ⟨w.1, hwΩ⟩
      rw [pv_τ R p X N L.1 V' hτ w.1 w.2 iy h, ← e, tU w.1 hwΩ hwV hyU]
  choose V hzV hV s hs using loc
  have cover : Ω ≤ ⨆ z, V z := fun z hz => Opens.mem_iSup.mpr ⟨⟨z, hz⟩, hzV ⟨z, hz⟩⟩
  have compat : ∀ a b, (alphaToOpen (HH)).res (V a) (V a ⊓ V b) inf_le_left (s a) =
      (alphaToOpen (HH)).res (V b) (V a ⊓ V b) inf_le_right (s b) := by
    intro a b
    apply φ_inj R p X N hX hNt hcc hG
    have k : ∀ (c : Ω) (W : Opens XP) (hW : W ≤ V c),
        φapp R p X N hNt hX hcc W ((alphaToOpen (HH)).res (V c) W hW (s c)) =
          (FF).res Ω W (hW.trans (hV c)) t := by
      intro c W hW
      rw [φ_nat, hs]
      exact ConcreteCategory.congr_hom ((FF).res_comp Ω (V c) W (hV c) hW) t
    rw [k a _ inf_le_left, k b _ inf_le_right]
  obtain ⟨g, hg⟩ := ImplicitAtlas.Full.XP.SheafImages.sheaf_glue (alphaToOpen (HH)) hG V Ω
    (le_antisymm (iSup_le hV) cover) hV s compat
  refine ⟨g, sub_eq_zero.mp ?_⟩
  refine ImplicitAtlas.Full.XP.SheafImages.sheaf_zero (FF) hF V Ω hV cover _ fun z => ?_
  have hg' : (alphaToOpen (HH)).res Ω (V z) (hV z) g = s z := hg z
  show (FF).res Ω (V z) (hV z) (φapp R p X N hNt hX hcc Ω g - t) = 0
  rw [map_sub, ← φ_nat, hg', hs, sub_self]

theorem comparison (hX : IsClosed X) (hNt : IsTameBoundarySubmanifold (p+1) M N) :
    ReliefSheafComparison R (p+1) X N := by
  haveI : LocallyCompactSpace ↥X := hX.isClosedEmbedding_subtypeVal.locallyCompactSpace
  obtain ⟨-, hP⟩ := ImplicitAtlas.Impl.Full.HA.ReliefConvention.reliefKSheaf R (p+1) M X N hX hNt
  have hsh := (ImplicitAtlas.Full.HA.strongVanishing_proof
    (reliefComplex R (p+1) X N) hP).2
  have h1 : shKOne (HH) := hsh.1
  have h2 : shKTwo (HH) := fun A B U D hU hD ha hb da db a b e =>
    hsh.2.1 A B U D hU hD ha hb da db a b e
  have hcc : ∀ K : KSet XP,
      classComparison (reliefComplex R (p+1) X N) K {L | K.1 ⊆ interior L.1} 0 := hsh.2.2
  have h3 : shKThree (HH) := by
    refine ImplicitAtlas.Full.XP.CechNormBridge.shKThree_of_compactContinuity (HH) fun K i => ?_
    by_cases hi : i = 0
    · subst hi
      exact (ImplicitAtlas.Full.XP.CechNormBridge.classComparison_zero_iff (HH) K).mpr (hcc K)
    · have hs : ∀ L : KSet XP,
          Subsingleton (((CompactCech.moduleKComplex (HH)).obj L).homology i) := fun L =>
        ImplicitAtlas.Full.XP.CechNormBridge.subsingleton_homology_of_ne_zero _ hi
      refine ⟨fun a => ?_, fun L hL h b _ => ⟨L, hL, Subset.rfl, ?_⟩⟩
      · obtain ⟨L, hL, hKL⟩ := exists_compact_superset K.2
        haveI := hs K
        exact ⟨⟨L, hL⟩, hKL, hKL.trans interior_subset, 0, Subsingleton.elim _ _⟩
      · haveI := hs L
        exact Subsingleton.elim _ _
  have hG : OpenSheafCondition (alphaToOpen (HH)) :=
    ImplicitAtlas.Full.XP.SheafImages.open_of_compact_sheaf (HH) h1 h2
  have hF : OpenSheafCondition (FF) :=
    openSheafCondition_extensionByZero (ff) (onePointInclusion_isOpenEmbedding ↥X)
      (openSheafCondition_inverseOpen (ii) (AA))
  let φ : (alphaToOpen (HH)).Hom (FF) :=
    { app := fun Ω => ModuleCat.ofHom (φapp R p X N hNt hX hcc Ω.unop)
      naturality := by
        intro Ω V i
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro s
        exact φ_nat R p X N hX hNt hcc Ω.unop V.unop (leOfHom i.unop) s }
  haveI : ∀ Ω, IsIso (φ.app Ω) := fun Ω =>
    (ConcreteCategory.isIso_iff_bijective _).mpr
      ⟨φ_inj R p X N hX hNt hcc hG Ω.unop, φ_surj R p X N hX hNt hcc hG hF Ω.unop⟩
  haveI : IsIso φ := NatIso.isIso_of_isIso_app φ
  haveI := ImplicitAtlas.Full.XP.SheafImages.counit_isIso (HH) h3
  let e1 : (alphaToCompact (FF)).diagram ≅ (alphaToCompact (alphaToOpen (HH))).diagram :=
    { hom := alphaToCompactMap (inv φ)
      inv := alphaToCompactMap φ
      hom_inv_id := by
        rw [← alphaToCompactMap_comp, IsIso.inv_hom_id, alphaToCompactMap_id]
      inv_hom_id := by
        rw [← alphaToCompactMap_comp, IsIso.hom_inv_id, alphaToCompactMap_id] }
  exact ⟨e1 ≪≫ asIso (alphaCounit (HH))⟩

end ImplicitAtlas.Impl.Full.HA.ReliefConvention.SheafComp

namespace ImplicitAtlas.Impl.Full.HA.ReliefConvention

/-- Pardon, Lemma A.6.4, the sheaf-theoretic part: `H⁰F• ≅ f_! i^* j_! j^* o_M`. -/
theorem reliefSheafComparison :
    ∀ (R : Type) [CommRing R] (n : ℕ) [NeZero n] (M : Type) [TopologicalSpace M]
      [T2Space M] [LocallyCompactSpace M] [ChartedSpace (EuclideanHalfSpace n) M]
      (X N : Set M), IsClosed X → IsTameBoundarySubmanifold n M N →
      ReliefSheafComparison R n X N := by
  intro R _ n _ M _ _ _ _ X N hX hNt
  obtain ⟨p, rfl⟩ : ∃ p, n = p + 1 := ⟨n - 1, by have := NeZero.ne n; omega⟩
  exact SheafComp.comparison R p X N hX hNt

end ImplicitAtlas.Impl.Full.HA.ReliefConvention

end

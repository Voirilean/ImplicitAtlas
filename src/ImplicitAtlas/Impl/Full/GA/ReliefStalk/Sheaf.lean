import ImplicitAtlas.Impl.Full.GA.ReliefStalk.Chains
import ImplicitAtlas.Impl.Full.HA.StalkKernel

/-!
# Sections of `j_* o` near a point (Pardon A.6.2–A.6.5)

`M` is a Hausdorff space, `B` a closed subset (the boundary) and `j : M ∖ B → M`.  We describe
the sections of `j_* o_{M ∖ B}` on opens which contain the image of an open simplex, and derive
the two stalk identifications from the existence of enough such opens and of local relative
cycles at the boundary points.
-/

open CategoryTheory CategoryTheory.Limits TopologicalSpace Topology Opposite
open ImplicitAtlas.Full ImplicitAtlas.Full.GA ImplicitAtlas.Full.HA ImplicitAtlas.Full.HA.SmallChains
open ImplicitAtlas.Full.HA.Impl.LocalExcision ImplicitAtlas.Full.HA.PointHomology

noncomputable section

set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 1600000

namespace ImplicitAtlas.Full.GA.Impl.ReliefStalk

variable (R : Type) [CommRing R] {M : Type} [TopologicalSpace M] [T2Space M]
variable (B : Set M) (n : ℕ)

def jInt : C({y : M // y ∉ B}, M) := ⟨Subtype.val, continuous_subtype_val⟩

def jB : C(↥B, M) := ⟨Subtype.val, continuous_subtype_val⟩

/-- `j_* o_{M ∖ B}` in degree `n`. -/
abbrev oSheaf : HA.OpenModule R M :=
  HA.directOpen (jInt B) (HA.orientationOpen R n {y : M // y ∉ B})

def preU (U : Opens M) : Opens {y : M // y ∉ B} :=
  ⟨jInt B ⁻¹' U.1, U.2.preimage (jInt B).continuous⟩

variable {R B}

theorem jInt_openEmbedding (hB : IsClosed B) : IsOpenEmbedding (jInt B) :=
  hB.isOpen_compl.isOpenEmbedding_subtypeVal

def excMap (L : KSet {y : M // y ∉ B}) :
    (singularPair R L.1ᶜ).homology n →ₗ[R] (singularPair R (jInt B '' L.1)ᶜ).homology n :=
  pm L.1ᶜ (jInt B '' L.1)ᶜ (jInt B) (fun x hx ⟨_, hy, e⟩ => hx (Subtype.val_injective e ▸ hy)) n

theorem excMap_bij (hB : IsClosed B) (L : KSet {y : M // y ∉ B}) :
    Function.Bijective (excMap (R := R) n L) := by
  refine emb_bij (jInt B) (jInt_openEmbedding hB) _ (L.2.image (jInt B).continuous).isClosed
    (Set.image_subset_range _ _) _ ?_ _ n
  rw [Set.preimage_compl, Set.preimage_image_eq _ (f := jInt B) Subtype.val_injective]

theorem excMap_rs (L L' : KSet {y : M // y ∉ B}) (h : L'.1 ⊆ L.1)
    (x : (singularPair R L.1ᶜ).homology n) :
    excMap n L' (rs L.1ᶜ L'.1ᶜ (Set.compl_subset_compl.mpr h) n x) =
      rs _ _ (Set.compl_subset_compl.mpr (Set.image_mono h)) n (excMap n L x) := by
  unfold excMap rs
  rw [pm_comp, pm_comp]
  exact pm_congr _ _ _ _ (ContinuousMap.ext fun _ => rfl) _ _

/-- The value of a section of `j_* o` on a compact subset of `U ∖ B`, as a class of `M`. -/
def val (U : Opens M) (L : KSet {y : M // y ∉ B}) (h : L.1 ⊆ (preU B U).1) :
    (oSheaf R B n).obj U →ₗ[R] (singularPair R (jInt B '' L.1)ᶜ).homology n :=
  (excMap n L).comp (insideπ (orientationK R n {y : M // y ∉ B}) (preU B U) L h).hom

theorem val_rs (U : Opens M) (L L' : KSet {y : M // y ∉ B}) (h : L.1 ⊆ (preU B U).1)
    (i : L'.1 ⊆ L.1) (s : (oSheaf R B n).obj U) :
    val n U L' (i.trans h) s =
      rs _ _ (Set.compl_subset_compl.mpr (Set.image_mono i)) n (val n U L h s) := by
  have e := ConcreteCategory.congr_hom
    (insideπ_res (orientationK R n {y : M // y ∉ B}) (preU B U) L L' h i) s
  change excMap n L' ((insideπ _ (preU B U) L' (i.trans h)).hom s) = _
  rw [show (insideπ (orientationK R n {y : M // y ∉ B}) (preU B U) L' (i.trans h)).hom s =
      rs L.1ᶜ L'.1ᶜ (Set.compl_subset_compl.mpr i) n
        ((insideπ (orientationK R n {y : M // y ∉ B}) (preU B U) L h).hom s) from e.symm,
    excMap_rs n L L' i]
  rfl

theorem val_res {U V : Opens M} (h : V ≤ U) (L : KSet {y : M // y ∉ B})
    (k : L.1 ⊆ (preU B V).1) (s : (oSheaf R B n).obj U) :
    val n V L k ((oSheaf R B n).res U V h s) =
      val n U L (k.trans fun _ hx => h hx) s := by
  have hle : preU B V ≤ preU B U := fun _ hx => h hx
  have e := ConcreteCategory.congr_hom
    (insideRes_π (orientationK R n {y : M // y ∉ B}) hle L k) s
  exact congrArg (excMap n L) e

theorem sec_ext (hB : IsClosed B) (U : Opens M) (s t : (oSheaf R B n).obj U)
    (h : ∀ (L : KSet {y : M // y ∉ B}) (k : L.1 ⊆ (preU B U).1), val n U L k s = val n U L k t) :
    s = t := by
  let G := orientationK R n {y : M // y ∉ B}
  let f : ModuleCat.of R R ⟶ insideSections G (preU B U) :=
    ModuleCat.ofHom (LinearMap.toSpanSingleton R (insideSections G (preU B U)) s)
  let g : ModuleCat.of R R ⟶ insideSections G (preU B U) :=
    ModuleCat.ofHom (LinearMap.toSpanSingleton R (insideSections G (preU B U)) t)
  have e : f = g := by
    refine inside_ext fun K k => ?_
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro r
    change (insideπ G (preU B U) K k).hom (r • s) = (insideπ G (preU B U) K k).hom (r • t)
    rw [map_smul, map_smul]
    congr 1
    exact (excMap_bij n hB K).injective (h K k)
  have e1 : (1 : R) • (show insideSections G (preU B U) from s) =
      (1 : R) • (show insideSections G (preU B U) from t) :=
    ConcreteCategory.congr_hom e (1 : R)
  rwa [one_smul, one_smul] at e1

/-- A section is the same as a compatible family of classes. -/
theorem exists_sec (hB : IsClosed B) (U : Opens M)
    (t : ∀ (L : KSet {y : M // y ∉ B}), L.1 ⊆ (preU B U).1 →
      (singularPair R (jInt B '' L.1)ᶜ).homology n)
    (ht : ∀ (L L' : KSet {y : M // y ∉ B}) (h : L.1 ⊆ (preU B U).1) (i : L'.1 ⊆ L.1),
      t L' (i.trans h) = rs _ _ (Set.compl_subset_compl.mpr (Set.image_mono i)) n (t L h)) :
    ∃ s : (oSheaf R B n).obj U, ∀ L h, val n U L h s = t L h := by
  let G := orientationK R n {y : M // y ∉ B}
  let E : ∀ L : KSet {y : M // y ∉ B}, (singularPair R L.1ᶜ).homology n ≃ₗ[R]
      (singularPair R (jInt B '' L.1)ᶜ).homology n :=
    fun L => LinearEquiv.ofBijective (excMap n L) (excMap_bij n hB L)
  let u : ∀ (L : KSet {y : M // y ∉ B}) (_ : L.1 ⊆ (preU B U).1), G.obj L :=
    fun L h => (E L).symm (t L h)
  have hu : ∀ (L L' : KSet {y : M // y ∉ B}) (h : L.1 ⊆ (preU B U).1) (i : L'.1 ⊆ L.1),
      (G.res L L' i).hom (u L h) = u L' (i.trans h) := by
    intro L L' h i
    apply (E L').injective
    change excMap n L' (rs L.1ᶜ L'.1ᶜ (Set.compl_subset_compl.mpr i) n (u L h)) =
      E L' ((E L').symm (t L' (i.trans h)))
    rw [excMap_rs n L L' i, LinearEquiv.apply_symm_apply, ht L L' h i]
    congr 1
    exact (E L).apply_symm_apply (t L h)
  let c : Cone (compactInsideDiagram G (preU B U)) :=
    { pt := ModuleCat.of R R
      π :=
        { app := fun j => ModuleCat.ofHom
            (LinearMap.toSpanSingleton R (G.obj j.unop.1) (u j.unop.1 j.unop.2))
          naturality := by
            intro j k i
            apply ModuleCat.hom_ext
            apply LinearMap.ext
            intro r
            have hle : k.unop.1.1 ⊆ j.unop.1.1 := leOfHom i.unop
            change r • u k.unop.1 k.unop.2 =
              (G.res j.unop.1 k.unop.1 hle).hom (r • u j.unop.1 j.unop.2)
            rw [map_smul, hu _ _ _ hle] } }
  let s : insideSections G (preU B U) := (limit.lift _ c).hom (1 : R)
  refine ⟨s, fun L h => ?_⟩
  have e : (insideπ G (preU B U) L h).hom s = u L h := by
    have := ConcreteCategory.congr_hom (limit.lift_π c (op ⟨L, h⟩)) (1 : R)
    change (insideπ G (preU B U) L h).hom s = (1 : R) • u L h at this
    rwa [one_smul] at this
  change excMap n L ((insideπ G (preU B U) L h).hom s) = t L h
  rw [e]
  exact (E L).apply_symm_apply (t L h)

/-! ## Values at points -/

def pt (y : {y : M // y ∉ B}) : KSet {y : M // y ∉ B} := ⟨{y}, isCompact_singleton⟩

theorem pt_sub (U : Opens M) (y : {y : M // y ∉ B}) (hy : y.1 ∈ U) : (pt y).1 ⊆ (preU B U).1 :=
  Set.singleton_subset_iff.mpr hy

theorem image_pt (y : {y : M // y ∉ B}) : jInt B '' (pt y).1 = {y.1} := Set.image_singleton

def ev (U : Opens M) (y : {y : M // y ∉ B}) (hy : y.1 ∈ U) :
    (oSheaf R B n).obj U →ₗ[R] (singularPair R ({y.1}ᶜ : Set M)).homology n :=
  (rs _ _ (Set.compl_subset_compl.mpr (image_pt y).ge) n).comp (val n U (pt y) (pt_sub U y hy))

theorem ev_val (U : Opens M) (y : {y : M // y ∉ B}) (hy : y.1 ∈ U)
    (L : KSet {y : M // y ∉ B}) (h : L.1 ⊆ (preU B U).1) (hyL : y ∈ L.1)
    (s : (oSheaf R B n).obj U) :
    ev n U y hy s = rs _ _ (Set.compl_subset_compl.mpr
      (Set.singleton_subset_iff.mpr (Set.mem_image_of_mem (jInt B) hyL))) n (val n U L h s) := by
  have i : (pt y).1 ⊆ L.1 := Set.singleton_subset_iff.mpr hyL
  have e := val_rs n U L (pt y) h i s
  change rs _ _ _ n (val n U (pt y) (i.trans h) s) = _
  rw [e]
  unfold rs
  rw [pm_comp]
  exact pm_congr _ _ _ _ (ContinuousMap.ext fun _ => rfl) _ _

theorem ev_res {U V : Opens M} (h : V ≤ U) (y : {y : M // y ∉ B}) (hy : y.1 ∈ V)
    (s : (oSheaf R B n).obj U) :
    ev n V y hy ((oSheaf R B n).res U V h s) = ev n U y (h hy) s := by
  unfold ev
  rw [LinearMap.comp_apply, LinearMap.comp_apply, val_res]

/-- Opens on which every section is determined freely by its value at any interior point. -/
def Good (W : Opens M) : Prop :=
  ∀ (y : {y : M // y ∉ B}) (hy : y.1 ∈ W), Function.Bijective (ev (R := R) n W y hy)

/-! ## Opens with an open simplex inside -/

section SimplexChart

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {V : Set E} (ψ : C(↥V, M))

/-- Relative homology of `E` and of `M` along the chart `ψ : V → M`. -/
theorem exists_theta (hV : IsOpen V) (hψ : IsOpenEmbedding ψ) (Z : Set E) (hZ : IsCompact Z)
    (hZV : Z ⊆ V) (K : Set M) (hK : IsCompact K) (hKψ : K ⊆ Set.range ψ)
    (hZK : ψ ⁻¹' K = Subtype.val ⁻¹' Z) :
    ∃ θ : (singularPair R Zᶜ).homology n ≃ₗ[R] (singularPair R Kᶜ).homology n,
      ∀ (x : (singularPair R (Subtype.val ⁻¹' Zᶜ : Set ↥V)).homology n)
        (h1 : Set.MapsTo (⟨Subtype.val, continuous_subtype_val⟩ : C(↥V, E))
          (Subtype.val ⁻¹' Zᶜ) Zᶜ)
        (h2 : Set.MapsTo ψ (Subtype.val ⁻¹' Zᶜ) Kᶜ),
        θ (pm _ _ ⟨Subtype.val, continuous_subtype_val⟩ h1 n x) = pm _ _ ψ h2 n x := by
  have h1 : Set.MapsTo (⟨Subtype.val, continuous_subtype_val⟩ : C(↥V, E))
      (Subtype.val ⁻¹' Zᶜ) Zᶜ := fun _ h => h
  have h2 : Set.MapsTo ψ (Subtype.val ⁻¹' Zᶜ) Kᶜ := by
    intro v hv hK'
    exact hv (show v ∈ Subtype.val ⁻¹' Z by rw [← hZK]; exact hK')
  have b1 := emb_bij (R := R) (⟨Subtype.val, continuous_subtype_val⟩ : C(↥V, E))
    hV.isOpenEmbedding_subtypeVal Z hZ.isClosed
    (fun z hz => ⟨⟨z, hZV hz⟩, rfl⟩) (Subtype.val ⁻¹' Zᶜ) rfl h1 n
  have b2 := emb_bij (R := R) ψ hψ K hK.isClosed hKψ (Subtype.val ⁻¹' Zᶜ)
    (by rw [Set.preimage_compl, Set.preimage_compl, hZK]) h2 n
  refine ⟨(LinearEquiv.ofBijective _ b1).symm.trans (LinearEquiv.ofBijective _ b2),
    fun x _ _ => ?_⟩
  rw [LinearEquiv.trans_apply]
  have e : (LinearEquiv.ofBijective _ b1).symm
      (pm (Subtype.val ⁻¹' Zᶜ) Zᶜ (⟨Subtype.val, continuous_subtype_val⟩ : C(↥V, E)) h1 n x) =
      x := (LinearEquiv.ofBijective _ b1).symm_apply_apply x
  rw [e]
  rfl

theorem theta_rs (hV : IsOpen V) (hψ : IsOpenEmbedding ψ) {Z Z' : Set E} {K K' : Set M}
    (hZ' : IsCompact Z') (hZ'V : Z' ⊆ V) (i : Z' ⊆ Z) (j : K' ⊆ K)
    (hZK : ψ ⁻¹' K = Subtype.val ⁻¹' Z) (hZK' : ψ ⁻¹' K' = Subtype.val ⁻¹' Z')
    (hZ : IsCompact Z) (hZV : Z ⊆ V)
    (θ : (singularPair R Zᶜ).homology n ≃ₗ[R] (singularPair R Kᶜ).homology n)
    (θ' : (singularPair R Z'ᶜ).homology n ≃ₗ[R] (singularPair R K'ᶜ).homology n)
    (hθ : ∀ (x : (singularPair R (Subtype.val ⁻¹' Zᶜ : Set ↥V)).homology n)
        (h1 : Set.MapsTo (⟨Subtype.val, continuous_subtype_val⟩ : C(↥V, E))
          (Subtype.val ⁻¹' Zᶜ) Zᶜ)
        (h2 : Set.MapsTo ψ (Subtype.val ⁻¹' Zᶜ) Kᶜ),
        θ (pm _ _ ⟨Subtype.val, continuous_subtype_val⟩ h1 n x) = pm _ _ ψ h2 n x)
    (hθ' : ∀ (x : (singularPair R (Subtype.val ⁻¹' Z'ᶜ : Set ↥V)).homology n)
        (h1 : Set.MapsTo (⟨Subtype.val, continuous_subtype_val⟩ : C(↥V, E))
          (Subtype.val ⁻¹' Z'ᶜ) Z'ᶜ)
        (h2 : Set.MapsTo ψ (Subtype.val ⁻¹' Z'ᶜ) K'ᶜ),
        θ' (pm _ _ ⟨Subtype.val, continuous_subtype_val⟩ h1 n x) = pm _ _ ψ h2 n x)
    (x : (singularPair R Zᶜ).homology n) :
    θ' (rs _ _ (Set.compl_subset_compl.mpr i) n x) =
      rs _ _ (Set.compl_subset_compl.mpr j) n (θ x) := by
  have h1 : Set.MapsTo (⟨Subtype.val, continuous_subtype_val⟩ : C(↥V, E))
      (Subtype.val ⁻¹' Zᶜ) Zᶜ := fun _ h => h
  have h1' : Set.MapsTo (⟨Subtype.val, continuous_subtype_val⟩ : C(↥V, E))
      (Subtype.val ⁻¹' Z'ᶜ) Z'ᶜ := fun _ h => h
  have h2 : Set.MapsTo ψ (Subtype.val ⁻¹' Zᶜ) Kᶜ := by
    intro v hv hK'
    exact hv (show v ∈ Subtype.val ⁻¹' Z by rw [← hZK]; exact hK')
  have h2' : Set.MapsTo ψ (Subtype.val ⁻¹' Z'ᶜ) K'ᶜ := by
    intro v hv hK'
    exact hv (show v ∈ Subtype.val ⁻¹' Z' by rw [← hZK']; exact hK')
  have b1 := emb_bij (R := R) (⟨Subtype.val, continuous_subtype_val⟩ : C(↥V, E))
    hV.isOpenEmbedding_subtypeVal Z hZ.isClosed
    (fun z hz => ⟨⟨z, hZV hz⟩, rfl⟩) (Subtype.val ⁻¹' Zᶜ) rfl h1 n
  obtain ⟨y, rfl⟩ := b1.surjective x
  have hsub : (Subtype.val ⁻¹' Zᶜ : Set ↥V) ⊆ Subtype.val ⁻¹' Z'ᶜ :=
    Set.preimage_mono (Set.compl_subset_compl.mpr i)
  have e : rs _ _ (Set.compl_subset_compl.mpr i) n (pm _ _ _ h1 n y) =
      pm _ _ (⟨Subtype.val, continuous_subtype_val⟩ : C(↥V, E)) h1' n (rs _ _ hsub n y) := by
    unfold rs
    rw [pm_comp, pm_comp]
    exact pm_congr _ _ _ _ (ContinuousMap.ext fun _ => rfl) _ _
  rw [e, hθ' _ h1' h2', hθ y h1 h2]
  unfold rs
  rw [pm_comp, pm_comp]
  exact pm_congr _ _ _ _ (ContinuousMap.ext fun _ => rfl) _ _

end SimplexChart

section Good

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- The open part of the simplex of `p` cut out by the lower bounds `d`. -/
def openPart (p : AffineBasis (Fin (n+1)) ℝ E) (d : Fin (n+1) → ℝ) : Set E :=
  {x | ∀ i, d i < p.coord i x}

theorem openPart_open (p : AffineBasis (Fin (n+1)) ℝ E) (d : Fin (n+1) → ℝ) :
    IsOpen (openPart n p d) := by
  have e : openPart n p d = ⋂ i, {x | d i < p.coord i x} := by
    ext x
    simp [openPart]
  rw [e]
  exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (coord_cont p i)

theorem good_of_simplex (hB : IsClosed B) (p : AffineBasis (Fin (n+1)) ℝ E)
    (d : Fin (n+1) → ℝ) (hd : ∀ i, 0 ≤ d i) (ψ : C(↥(openPart n p d), M))
    (hψ : IsOpenEmbedding ψ) (hψB : ∀ v, ψ v ∉ B) (W : Opens M)
    (hW : ∀ y, y ∉ B → (y ∈ W ↔ y ∈ Set.range ψ)) : Good (R := R) (B := B) n W := by
  have _ := hB
  intro y hy
  let V := openPart n p d
  have hV : IsOpen V := openPart_open n p d
  obtain ⟨v, hv⟩ := (hW y.1 y.2).mp hy
  let σ : singularChain R E n := single R (affE p) 1
  have hσ : ∀ Z : Set E, Z ⊆ V → Rel R Zᶜ n σ := by
    intro Z hZ
    refine simplex_rel p R _ fun x ⟨i, hi⟩ hx => ?_
    exact absurd ((hd i).trans_lt (hZ hx i)) (by rw [hi]; exact lt_irrefl _)
  have hcoord : ∀ x ∈ V, ∀ i, 0 < p.coord i x := fun x hx i => (hd i).trans_lt (hx i)
  have pre : ∀ L : KSet {y : M // y ∉ B}, L.1 ⊆ (preU B W).1 →
      jInt B '' L.1 ⊆ Set.range ψ := by
    rintro L hL _ ⟨a, ha, rfl⟩
    exact (hW a.1 a.2).mp (hL ha)
  let Z : KSet {y : M // y ∉ B} → Set E := fun L => Subtype.val '' (ψ ⁻¹' (jInt B '' L.1))
  have hZV : ∀ L, Z L ⊆ V := fun L => Subtype.coe_image_subset _ _
  have hZc : ∀ L : KSet {y : M // y ∉ B}, L.1 ⊆ (preU B W).1 → IsCompact (Z L) := by
    intro L hL
    refine IsCompact.image ?_ continuous_subtype_val
    exact hψ.isEmbedding.isInducing.isCompact_preimage' (L.2.image (jInt B).continuous) (pre L hL)
  have hZK : ∀ L : KSet {y : M // y ∉ B}, ψ ⁻¹' (jInt B '' L.1) = Subtype.val ⁻¹' Z L :=
    fun L => (Set.preimage_image_eq _ Subtype.val_injective).symm
  have θex : ∀ (L : KSet {y : M // y ∉ B}) (hL : L.1 ⊆ (preU B W).1), _ :=
    fun L hL => exists_theta (R := R) n ψ hV hψ (Z L) (hZc L hL) (hZV L) (jInt B '' L.1)
      (L.2.image (jInt B).continuous) (pre L hL) (hZK L)
  choose θ hθ using θex
  have hvK : ψ ⁻¹' {y.1} = Subtype.val ⁻¹' ({v.1} : Set E) := by
    ext w
    constructor
    · intro hw
      have : w = v := hψ.injective ((Set.mem_singleton_iff.mp hw).trans hv.symm)
      exact this ▸ rfl
    · intro hw
      have : w = v := Subtype.ext hw
      rw [this]
      exact hv
  have hvV : ({v.1} : Set E) ⊆ V := Set.singleton_subset_iff.mpr v.2
  have hyψ : ({y.1} : Set M) ⊆ Set.range ψ := Set.singleton_subset_iff.mpr ⟨v, hv⟩
  obtain ⟨θv, hθv⟩ := exists_theta (R := R) n ψ hV hψ {v.1} isCompact_singleton hvV {y.1}
    isCompact_singleton hyψ hvK
  have free := (simplex_gen_point p R v.1 (hcoord v.1 v.2)).2
  -- the value at `y` of a section, through the chart
  have evθ : ∀ (s : (oSheaf R B n).obj W) (L : KSet {y : M // y ∉ B})
      (hL : L.1 ⊆ (preU B W).1) (hyL : y ∈ L.1) (hvZ : v.1 ∈ Z L)
      (x : (singularPair R (Z L)ᶜ).homology n), val n W L hL s = θ L hL x →
      ev n W y hy s = θv (rs _ _ (Set.compl_subset_compl.mpr
        (Set.singleton_subset_iff.mpr hvZ)) n x) := by
    intro s L hL hyL hvZ x hx
    rw [ev_val n W y hy L hL hyL, hx]
    exact (theta_rs n ψ hV hψ isCompact_singleton hvV (Set.singleton_subset_iff.mpr hvZ)
      (Set.singleton_subset_iff.mpr (Set.mem_image_of_mem (jInt B) hyL)) (hZK L) hvK
      (hZc L hL) (hZV L) (θ L hL) θv (hθ L hL) hθv x).symm
  have hvZ : ∀ L : KSet {y : M // y ∉ B}, y ∈ L.1 → v.1 ∈ Z L := by
    intro L hyL
    exact ⟨v, show ψ v ∈ jInt B '' L.1 from hv ▸ Set.mem_image_of_mem (jInt B) hyL, rfl⟩
  constructor
  · -- injectivity
    refine (injective_iff_map_eq_zero (ev (R := R) n W y hy)).mpr fun s hs => ?_
    refine sec_ext n hB W s 0 fun L hL => ?_
    rw [map_zero]
    let S : Set E := insert v.1 (Z L)
    have hS : IsCompact S := (hZc L hL).insert v.1
    have hSne : S.Nonempty := Set.insert_nonempty _ _
    have hSV : S ⊆ V := Set.insert_subset v.2 (hZV L)
    have hmin : ∀ i, ∃ a ∈ S, IsMinOn (p.coord i) S a := fun i =>
      hS.exists_isMinOn hSne (coord_cont p i).continuousOn
    choose a haS ha using hmin
    let c : Fin (n+1) → ℝ := fun i => p.coord i (a i)
    have hcd : ∀ i, d i < c i := fun i => hSV (haS i) i
    have hc0 : ∀ i, 0 < c i := fun i => (hd i).trans_lt (hcd i)
    have hc1 : ∑ i, c i ≤ 1 := by
      rw [← p.sum_coord_apply_eq_one v.1]
      exact Finset.sum_le_sum fun i _ => ha i (Set.mem_insert _ _)
    let T : Set E := {x | ∀ i, c i ≤ p.coord i x}
    have hT : IsCompact T := shrunk_compact p c fun i => (hc0 i).le
    have hTV : T ⊆ V := fun x hx i => (hcd i).trans_le (hx i)
    have hST : S ⊆ T := fun x hx i => ha i hx
    let P : Set ↥V := Subtype.val ⁻¹' T
    have hP : IsCompact P := by
      refine IsInducing.subtypeVal.isCompact_preimage' hT ?_
      rw [Subtype.range_coe]
      exact hTV
    let L₁ : KSet {y : M // y ∉ B} :=
      ⟨(fun w : ↥V => (⟨ψ w, hψB w⟩ : {y : M // y ∉ B})) '' P,
        hP.image (ψ.continuous.subtype_mk _)⟩
    have himg : jInt B '' L₁.1 = ψ '' P := by
      show jInt B '' ((fun w : ↥V => (⟨ψ w, hψB w⟩ : {y : M // y ∉ B})) '' P) = ψ '' P
      rw [Set.image_image]
      rfl
    have hL₁ : L₁.1 ⊆ (preU B W).1 := by
      rintro _ ⟨w, _, rfl⟩
      exact (hW (ψ w) (hψB w)).mpr ⟨w, rfl⟩
    have hZL₁ : Z L₁ = T := by
      show Subtype.val '' (ψ ⁻¹' (jInt B '' L₁.1)) = T
      rw [himg, Set.preimage_image_eq _ hψ.injective, Subtype.image_preimage_coe,
        Set.inter_eq_right.mpr hTV]
    have hyL₁ : y ∈ L₁.1 := ⟨v, hST (Set.mem_insert _ _), Subtype.ext hv⟩
    have hLL : L.1 ⊆ L₁.1 := by
      intro w hw
      obtain ⟨u, hu⟩ := pre L hL (Set.mem_image_of_mem (jInt B) hw)
      have huS : u.1 ∈ S := Set.mem_insert_of_mem _
        ⟨u, show ψ u ∈ jInt B '' L.1 from hu ▸ Set.mem_image_of_mem (jInt B) hw, rfl⟩
      exact ⟨u, hST huS, Subtype.ext hu⟩
    obtain ⟨x, hx⟩ := (θ L₁ hL₁).surjective (val n W L₁ hL₁ s)
    have gen := simplex_gen p R c hc0 hc1 (Z L₁)ᶜ (by rw [hZL₁])
    obtain ⟨r, hr⟩ := gen.2.surjective x
    have hr' : r • cl R (Z L₁)ᶜ n σ = x := hr
    have e0 := evθ s L₁ hL₁ hyL₁ (hvZ L₁ hyL₁) x hx.symm
    rw [hs, ← hr', map_smul, rs_cl _ gen.1, map_smul] at e0
    have hr0 : r = 0 := by
      have h1 : r • cl R ({v.1}ᶜ : Set E) n σ = 0 :=
        θv.injective (by rw [map_smul, ← e0, map_zero])
      exact free.injective (h1.trans (zero_smul R _).symm)
    have hL₁0 : val n W L₁ hL₁ s = 0 := by
      rw [← hx, ← hr', hr0, zero_smul, map_zero]
    rw [val_rs n W L₁ L hL₁ hLL, hL₁0, map_zero]
  · -- surjectivity
    intro h
    obtain ⟨r, hr⟩ := free.surjective (θv.symm h)
    have hr' : r • cl R ({v.1}ᶜ : Set E) n σ = θv.symm h := hr
    obtain ⟨s, hs⟩ := exists_sec n hB W
      (fun L hL => θ L hL (r • cl R (Z L)ᶜ n σ)) (by
        intro L L' hL i
        have iZ : Z L' ⊆ Z L := Set.image_mono (Set.preimage_mono (Set.image_mono i))
        have := theta_rs (R := R) n ψ hV hψ (hZc L' (i.trans hL)) (hZV L') iZ
          (Set.image_mono i) (hZK L) (hZK L') (hZc L hL) (hZV L) (θ L hL) (θ L' (i.trans hL))
          (hθ L hL) (hθ L' (i.trans hL)) (r • cl R (Z L)ᶜ n σ)
        rw [map_smul, rs_cl _ (hσ _ (hZV L))] at this
        exact this)
    refine ⟨s, ?_⟩
    have hyL : y ∈ (pt y).1 := rfl
    have e := evθ s (pt y) (pt_sub W y hy) hyL (hvZ _ hyL) _ (hs _ _)
    rw [map_smul, rs_cl _ (hσ _ (hZV _)), hr', LinearEquiv.apply_symm_apply] at e
    exact e

end Good

/-! ## Germs -/

variable {n}

theorem germ_surj (F : HA.OpenModule R M) (x : M) (v : HA.openStalk F x) :
    ∃ (U : Opens M) (hx : x ∈ U) (a : F.obj U), HA.openGerm F U x hx a = v := by
  let S : Submodule R (HA.openStalk F x) :=
    { carrier := {v | ∃ (U : Opens M) (hx : x ∈ U) (a : F.obj U), HA.openGerm F U x hx a = v}
      zero_mem' := ⟨⊤, trivial, 0, map_zero _⟩
      add_mem' := by
        rintro _ _ ⟨U, hU, a, rfl⟩ ⟨V, hV, b, rfl⟩
        refine ⟨U ⊓ V, ⟨hU, hV⟩,
          F.res U _ inf_le_left a + F.res V _ inf_le_right b, ?_⟩
        rw [map_add, HA.openGerm_res, HA.openGerm_res]
      smul_mem' := by
        rintro r _ ⟨U, hU, a, rfl⟩
        exact ⟨U, hU, r • a, map_smul _ _ _⟩ }
  have h : (ModuleCat.ofHom S.mkQ : HA.openStalk F x ⟶ ModuleCat.of R (HA.openStalk F x ⧸ S)) =
      0 := by
    apply colimit.hom_ext
    intro j
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    change S.mkQ (HA.openGerm F j.unop.1 x (Set.singleton_subset_iff.mp j.unop.2) a) = 0
    exact (Submodule.Quotient.mk_eq_zero S).mpr ⟨_, _, a, rfl⟩
  have h' : S.mkQ v = 0 := ConcreteCategory.congr_hom h v
  exact (Submodule.Quotient.mk_eq_zero S).mp h'

/-! ## Stalks at interior points -/

variable (n)

def evCocone (y : {y : M // y ∉ B}) :
    Cocone (openAroundDiagram (oSheaf R B n) {y.1}) where
  pt := (singularPair R ({y.1}ᶜ : Set M)).homology n
  ι :=
    { app := fun j => ModuleCat.ofHom (ev n j.unop.1 y (Set.singleton_subset_iff.mp j.unop.2))
      naturality := by
        intro j k i
        have h : k.unop.1 ≤ j.unop.1 := leOfHom i.unop
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro s
        exact ev_res n h y (Set.singleton_subset_iff.mp k.unop.2) s }

def evStalk (y : {y : M // y ∉ B}) :
    HA.openStalk (oSheaf R B n) y.1 →ₗ[R] (singularPair R ({y.1}ᶜ : Set M)).homology n :=
  (colimit.desc _ (evCocone (R := R) n y)).hom

theorem evStalk_germ (y : {y : M // y ∉ B}) (U : Opens M) (hy : y.1 ∈ U)
    (s : (oSheaf R B n).obj U) :
    evStalk n y (HA.openGerm (oSheaf R B n) U y.1 hy s) = ev n U y hy s :=
  ConcreteCategory.congr_hom
    (colimit.ι_desc (evCocone (R := R) n y) (op ⟨U, Set.singleton_subset_iff.mpr hy⟩)) s

theorem evStalk_bij (y : {y : M // y ∉ B})
    (hgood : ∀ N : Opens M, y.1 ∈ N → ∃ W : Opens M, W ≤ N ∧ y.1 ∈ W ∧ Good (R := R) (B := B) n W) :
    Function.Bijective (evStalk (R := R) n y) := by
  constructor
  · refine (injective_iff_map_eq_zero (evStalk (R := R) n y)).mpr fun v hv => ?_
    obtain ⟨U, hU, a, rfl⟩ := germ_surj (oSheaf R B n) y.1 v
    obtain ⟨W, hWU, hyW, hW⟩ := hgood U hU
    rw [evStalk_germ] at hv
    have h0 : (oSheaf R B n).res U W hWU a = 0 := by
      refine (hW y hyW).injective ?_
      rw [ev_res, map_zero]
      exact hv
    rw [← HA.openGerm_res (oSheaf R B n) hWU y.1 hyW a, h0, map_zero]
  · intro h
    obtain ⟨W, _, hyW, hW⟩ := hgood ⊤ trivial
    obtain ⟨s, hs⟩ := (hW y hyW).surjective h
    exact ⟨HA.openGerm (oSheaf R B n) W y.1 hyW s, (evStalk_germ n y W hyW s).trans hs⟩

/-! ## Relative cycles -/

/-- The boundary of an absolute chain of degree `n`. -/
def dd (b : singularChain R M n) : singularChain R M (n-1) :=
  (((singularFunctor R).obj (TopCat.of M)).d n (n-1)).hom b

theorem rel_iff_dd (A : Set M) (b : singularChain R M n) :
    Rel R A n b ↔ dd n b ∈ supp R A (n-1) := by
  unfold Rel
  rw [next_eq n, ← pr_eq_zero]
  have e : (singularPair R A).d n (n-1) (pr R A n b) = pr R A (n-1) (dd n b) :=
    ConcreteCategory.congr_hom ((singularPairProj R A).comm n (n-1)) b
  rw [e]

/-- `(a, b)` is a relative cycle of the cone of `(B, B ∖ N) → (M, M ∖ N)` (A.6.7). -/
def Data (N : Set M) (a : singularChain R ↥B (n-1)) (b : singularChain R M n) : Prop :=
  Rel R (Subtype.val ⁻¹' Nᶜ : Set ↥B) (n-1) a ∧
    dd n b + push R (n-1) (jB B) a ∈ supp R Nᶜ (n-1)

variable {n}

theorem data_mono {N N' : Set M} (h : N' ⊆ N) {a : singularChain R ↥B (n-1)}
    {b : singularChain R M n} (d : Data n N a b) : Data n N' a b :=
  ⟨rel_mono (Set.preimage_mono (Set.compl_subset_compl.mpr h)) d.1,
    supp_mono (Set.compl_subset_compl.mpr h) _ d.2⟩

theorem data_smul {N : Set M} {a : singularChain R ↥B (n-1)} {b : singularChain R M n} (r : R)
    (d : Data n N a b) : Data n N (r • a) (r • b) := by
  refine ⟨rel_smul r d.1, ?_⟩
  have e : dd n (r • b) + push R (n-1) (jB B) (r • a) =
      r • (dd n b + push R (n-1) (jB B) a) := by
    unfold dd
    rw [map_smul, map_smul, smul_add]
  rw [e]
  exact Submodule.smul_mem _ _ d.2

theorem push_jB_supp (A : Set M) (h : B ⊆ A) (k : ℕ) (a : singularChain R ↥B k) :
    push R k (jB B) a ∈ supp R A k := by
  have : push R k (jB B) a ∈ supp R B k := push_mem_supp R B k a
  exact supp_mono h k this

/-- On the interior the chain `b` alone is a relative cycle. -/
theorem data_dd {N A : Set M} {a : singularChain R ↥B (n-1)} {b : singularChain R M n}
    (d : Data n N a b) (hN : Nᶜ ⊆ A) (hBA : B ⊆ A) : Rel R A n b := by
  rw [rel_iff_dd]
  have e : dd n b = (dd n b + push R (n-1) (jB B) a) - push R (n-1) (jB B) a :=
    (add_sub_cancel_right _ _).symm
  rw [e]
  exact Submodule.sub_mem _ (supp_mono hN _ d.2) (push_jB_supp A hBA _ a)

theorem data_relI {N : Set M} {a : singularChain R ↥B (n-1)} {b : singularChain R M n}
    (d : Data n N a b) (y : M) (hyN : y ∈ N) (hyB : y ∉ B) : Rel R ({y}ᶜ : Set M) n b :=
  data_dd d (Set.compl_subset_compl.mpr (Set.singleton_subset_iff.mpr hyN))
    (fun _ hw h => hyB (Set.mem_singleton_iff.mp h ▸ hw))

theorem data_relB {N : Set M} {a : singularChain R ↥B (n-1)} {b : singularChain R M n}
    (d : Data n N a b) (w : ↥B) (hw : w.1 ∈ N) : Rel R ({w}ᶜ : Set ↥B) (n-1) a := by
  refine rel_mono (fun x hx => ?_) d.1
  intro h
  have hx' : x.1 ∉ N := hx
  exact hx' (by rw [Set.mem_singleton_iff.mp h]; exact hw)

/-- The section of `j_* o` defined by a relative cycle on an open set. -/
theorem exists_data_sec (hB : IsClosed B) (N : Opens M) {a : singularChain R ↥B (n-1)}
    {b : singularChain R M n} (d : Data n (N : Set M) a b) :
    ∃ s : (oSheaf R B n).obj N, ∀ (y : {y : M // y ∉ B}) (hy : y.1 ∈ N),
      ev n N y hy s = cl R ({y.1}ᶜ : Set M) n b := by
  have rel : ∀ L : KSet {y : M // y ∉ B}, L.1 ⊆ (preU B N).1 →
      Rel R (jInt B '' L.1)ᶜ n b := by
    intro L hL
    refine data_dd d (Set.compl_subset_compl.mpr ?_) ?_
    · rintro _ ⟨x, hx, rfl⟩
      exact hL hx
    · rintro w hw ⟨x, _, rfl⟩
      exact x.2 hw
  obtain ⟨s, hs⟩ := exists_sec n hB N (fun L _ => cl R (jInt B '' L.1)ᶜ n b)
    (fun L L' h i => (rs_cl _ (rel L h)).symm)
  refine ⟨s, fun y hy => ?_⟩
  change rs _ _ _ n (val n N (pt y) (pt_sub N y hy) s) = _
  rw [hs]
  exact rs_cl _ (rel (pt y) (pt_sub N y hy))

/-! ## Boundary points -/

/-- Local data at a boundary point `z`: a compact neighbourhood `K`, an open `W ⊆ K` on which
sections are free, and a relative cycle which generates all values on `W` and in terms of which
every relative cycle on `K` can be written. -/
structure Datum (R : Type) [CommRing R] (B : Set M) (n : ℕ) (N₀ : Opens M) (z : ↥B) where
  K : Set M
  W : Opens M
  Ng : Opens M
  a : singularChain R ↥B (n-1)
  b : singularChain R M n
  hK : IsCompact K
  hzW : z.1 ∈ W
  hWK : (W : Set M) ⊆ K
  hKN : K ⊆ (N₀ : Set M)
  hKNg : K ⊆ (Ng : Set M)
  data : Data n (Ng : Set M) a b
  hne : ∃ y : M, y ∈ W ∧ y ∉ B
  good : Good (R := R) (B := B) n W
  genI : ∀ y : M, y ∈ W → y ∉ B →
    Function.Bijective (fun r : R => r • cl R ({y}ᶜ : Set M) n b)
  genB : ∀ w : ↥B, w.1 ∈ W → Function.Bijective (fun r : R => r • cl R ({w}ᶜ : Set ↥B) (n-1) a)
  main : ∀ (N : Set M) (a' : singularChain R ↥B (n-1)) (b' : singularChain R M n),
    Data n N a' b' → K ⊆ N → ∃ r : R,
      (∀ y : M, y ∈ K → y ∉ B → cl R ({y}ᶜ : Set M) n b' = r • cl R ({y}ᶜ : Set M) n b) ∧
      (∀ w : ↥B, w.1 ∈ K →
        cl R ({w}ᶜ : Set ↥B) (n-1) a' = r • cl R ({w}ᶜ : Set ↥B) (n-1) a)

/-- The stalk at a boundary point is the local homology of the boundary, compatibly with all
relative cycles. -/
theorem exists_bdStalk (hB : IsClosed B) (z : ↥B)
    (hD : ∀ N₀ : Opens M, z.1 ∈ N₀ → Nonempty (Datum R B n N₀ z)) :
    ∃ Φ : HA.openStalk (oSheaf R B n) z.1 ≃ₗ[R] (singularPair R ({z}ᶜ : Set ↥B)).homology (n-1),
      ∀ (N : Opens M) (hz : z.1 ∈ N) (a' : singularChain R ↥B (n-1)) (b' : singularChain R M n),
        Data n (N : Set M) a' b' → ∀ s : (oSheaf R B n).obj N,
        (∀ (y : {y : M // y ∉ B}) (hy : y.1 ∈ N), ev n N y hy s = cl R ({y.1}ᶜ : Set M) n b') →
        Φ (HA.openGerm (oSheaf R B n) N z.1 hz s) = cl R ({z}ᶜ : Set ↥B) (n-1) a' := by
  obtain ⟨D⟩ := hD ⊤ trivial
  obtain ⟨sg, hsg⟩ := exists_data_sec hB D.Ng D.data
  have hWNg : D.W ≤ D.Ng := fun x hx => D.hKNg (D.hWK hx)
  let s₀ := (oSheaf R B n).res D.Ng D.W hWNg sg
  have hs₀ : ∀ (y : {y : M // y ∉ B}) (hy : y.1 ∈ D.W),
      ev n D.W y hy s₀ = cl R ({y.1}ᶜ : Set M) n D.b := fun y hy => by
    rw [ev_res]
    exact hsg y (hWNg hy)
  let g := HA.openGerm (oSheaf R B n) D.W z.1 D.hzW s₀
  -- comparison of an arbitrary smaller datum with `D`
  have cmp : ∀ (N₀ : Opens M) (D' : Datum R B n N₀ z) (h : D'.W ≤ D.W), D'.K ⊆ (D.W : Set M) →
      ∃ (u : R) (s' : (oSheaf R B n).obj D'.W),
        IsUnit u ∧
        (∀ (y : {y : M // y ∉ B}) (hy : y.1 ∈ D'.W),
          ev n D'.W y hy s' = cl R ({y.1}ᶜ : Set M) n D'.b) ∧
        (oSheaf R B n).res D.W D'.W h s₀ = u • s' ∧
        cl R ({z}ᶜ : Set ↥B) (n-1) D.a = u • cl R ({z}ᶜ : Set ↥B) (n-1) D'.a ∧
        g = u • HA.openGerm (oSheaf R B n) D'.W z.1 D'.hzW s' := by
    intro N₀ D' h hK
    obtain ⟨sg', hsg'⟩ := exists_data_sec hB D'.Ng D'.data
    have h' : D'.W ≤ D'.Ng := fun x hx => D'.hKNg (D'.hWK hx)
    let s' := (oSheaf R B n).res D'.Ng D'.W h' sg'
    have hs' : ∀ (y : {y : M // y ∉ B}) (hy : y.1 ∈ D'.W),
        ev n D'.W y hy s' = cl R ({y.1}ᶜ : Set M) n D'.b := fun y hy => by
      rw [ev_res]
      exact hsg' y (h' hy)
    obtain ⟨u, hI, hBd⟩ := D'.main D.Ng D.a D.b D.data
      (fun x hx => D.hKNg (D.hWK (hK hx)))
    obtain ⟨y, hyW, hyB⟩ := D'.hne
    have hsec : (oSheaf R B n).res D.W D'.W h s₀ = u • s' := by
      refine (D'.good ⟨y, hyB⟩ hyW).injective ?_
      rw [ev_res, map_smul, hs', hs₀]
      exact hI y (D'.hWK hyW) hyB
    have hbd := hBd z (D'.hWK D'.hzW)
    have hu : IsUnit u := by
      obtain ⟨t, ht⟩ := (D.genB z D.hzW).surjective (cl R ({z}ᶜ : Set ↥B) (n-1) D'.a)
      have ht' : t • cl R ({z}ᶜ : Set ↥B) (n-1) D.a = cl R ({z}ᶜ : Set ↥B) (n-1) D'.a := ht
      have h1 : (t * u) • cl R ({z}ᶜ : Set ↥B) (n-1) D'.a =
          (1 : R) • cl R ({z}ᶜ : Set ↥B) (n-1) D'.a := by
        rw [mul_smul, ← hbd, ht', one_smul]
      have h2 : t * u = 1 := (D'.genB z D'.hzW).injective h1
      exact isUnit_of_mul_eq_one u t (by rwa [mul_comm])
    refine ⟨u, s', hu, hs', hsec, hbd, ?_⟩
    show HA.openGerm (oSheaf R B n) D.W z.1 D.hzW s₀ = _
    rw [← HA.openGerm_res (oSheaf R B n) h z.1 D'.hzW s₀, hsec, map_smul]
  -- every section near `z` with the values of a relative cycle
  have small : ∀ N : Opens M, z.1 ∈ N → ∃ (N₀ : Opens M) (D' : Datum R B n N₀ z),
      N₀ = N ⊓ D.W ∧ D'.W ≤ N ∧ D'.W ≤ D.W ∧ D'.K ⊆ (D.W : Set M) ∧ D'.K ⊆ (N : Set M) := by
    intro N hz
    obtain ⟨D'⟩ := hD (N ⊓ D.W) ⟨hz, D.hzW⟩
    exact ⟨_, D', rfl, fun x hx => (D'.hKN (D'.hWK hx)).1, fun x hx => (D'.hKN (D'.hWK hx)).2,
      fun x hx => (D'.hKN hx).2, fun x hx => (D'.hKN hx).1⟩
  have bij : Function.Bijective (fun r : R => r • g) := by
    constructor
    · intro r r' e
      have e0 : (r - r') • g = 0 := by
        rw [sub_smul]
        exact sub_eq_zero.mpr e
      have e1 : HA.openGerm (oSheaf R B n) D.W z.1 D.hzW ((r - r') • s₀) = 0 := by
        rw [map_smul]
        exact e0
      obtain ⟨W', hzW', hW', h0⟩ := (HA.Impl.StalkKernel.openGerm_eq_zero_iff
        (oSheaf R B n) D.W z.1 D.hzW _).mp e1
      obtain ⟨N₀, D', _, hDW', hDW, hK, _⟩ := small W' hzW'
      obtain ⟨u, s', hu, hs', hsec, _, _⟩ := cmp N₀ D' hDW hK
      have h1 : ((r - r') * u) • s' = 0 := by
        rw [mul_smul, ← hsec, ← map_smul]
        have h2 := congrArg ((oSheaf R B n).res W' D'.W hDW') h0
        rw [map_zero] at h2
        have h3 := ConcreteCategory.congr_hom
          ((oSheaf R B n).res_comp D.W W' D'.W hW' hDW') ((r - r') • s₀)
        exact (h3.symm.trans h2)
      obtain ⟨y, hyW, hyB⟩ := D'.hne
      have h4 := congrArg (ev n D'.W ⟨y, hyB⟩ hyW) h1
      rw [map_smul, map_zero, hs'] at h4
      have h5 : (r - r') * u = 0 :=
        (D'.genI y hyW hyB).injective (h4.trans (zero_smul R _).symm)
      exact sub_eq_zero.mp (hu.mul_left_eq_zero.mp h5)
    · intro v
      obtain ⟨V, hz, a, rfl⟩ := germ_surj (oSheaf R B n) z.1 v
      obtain ⟨N₀, D', _, hDV, hDW, hK, _⟩ := small V hz
      obtain ⟨u, s', hu, hs', _, _, hg⟩ := cmp N₀ D' hDW hK
      obtain ⟨y, hyW, hyB⟩ := D'.hne
      obtain ⟨t, ht⟩ := (D'.genI y hyW hyB).surjective
        (ev n D'.W ⟨y, hyB⟩ hyW ((oSheaf R B n).res V D'.W hDV a))
      have hsec : (oSheaf R B n).res V D'.W hDV a = t • s' := by
        refine (D'.good ⟨y, hyB⟩ hyW).injective ?_
        rw [map_smul, hs']
        exact ht.symm
      obtain ⟨w, hw⟩ := hu.exists_left_inv
      refine ⟨t * w, ?_⟩
      show (t * w) • g = HA.openGerm (oSheaf R B n) V z.1 hz a
      rw [← HA.openGerm_res (oSheaf R B n) hDV z.1 D'.hzW a, hsec, map_smul, hg, smul_smul,
        mul_assoc, hw, mul_one]
  let E1 : R ≃ₗ[R] HA.openStalk (oSheaf R B n) z.1 :=
    LinearEquiv.ofBijective (LinearMap.toSpanSingleton R (HA.openStalk (oSheaf R B n) z.1) g) bij
  let E2 : R ≃ₗ[R] (singularPair R ({z}ᶜ : Set ↥B)).homology (n-1) :=
    LinearEquiv.ofBijective (LinearMap.toSpanSingleton R
      ((singularPair R ({z}ᶜ : Set ↥B)).homology (n-1))
      (cl R ({z}ᶜ : Set ↥B) (n-1) D.a)) (D.genB z D.hzW)
  refine ⟨E1.symm.trans E2, fun N hz a' b' d s hs => ?_⟩
  obtain ⟨N₀, D', _, hDN, hDW, hK, hKN⟩ := small N hz
  obtain ⟨u, s', hu, hs', _, hbd, hg⟩ := cmp N₀ D' hDW hK
  obtain ⟨t, hI, hBd⟩ := D'.main (N : Set M) a' b' d hKN
  obtain ⟨y, hyW, hyB⟩ := D'.hne
  have hsec : (oSheaf R B n).res N D'.W hDN s = t • s' := by
    refine (D'.good ⟨y, hyB⟩ hyW).injective ?_
    rw [ev_res, map_smul, hs', hs]
    exact hI y (D'.hWK hyW) hyB
  obtain ⟨w, hw⟩ := hu.exists_left_inv
  have hger : HA.openGerm (oSheaf R B n) N z.1 hz s = (t * w) • g := by
    rw [← HA.openGerm_res (oSheaf R B n) hDN z.1 D'.hzW s, hsec, map_smul, hg, smul_smul,
      mul_assoc, hw, mul_one]
  have hE1 : E1.symm (HA.openGerm (oSheaf R B n) N z.1 hz s) = t * w := by
    rw [LinearEquiv.symm_apply_eq]
    exact hger
  rw [LinearEquiv.trans_apply, hE1]
  show (t * w) • cl R ({z}ᶜ : Set ↥B) (n-1) D.a = _
  rw [hbd, smul_smul, mul_assoc, hw, mul_one]
  exact (hBd z (D'.hWK D'.hzW)).symm

end ImplicitAtlas.Full.GA.Impl.ReliefStalk
end

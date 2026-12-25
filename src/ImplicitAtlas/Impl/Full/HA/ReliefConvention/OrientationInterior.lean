import ImplicitAtlas.Impl.Full.HA.ReliefConvention.OrientationInterior.Vanishing
import ImplicitAtlas.Impl.Full.GA.ReliefStalk.Model
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.SheafImages.SheafEquivalence
import ImplicitAtlas.Impl.Full.HA.OpenEmbeddingSections.Main
import ImplicitAtlas.Specs.Full.HA.RelativeDuality
import ImplicitAtlas.Specs.Full.HA.LocalCoefficientOperations

/-!
# The orientation sheaf of the interior is locally free of rank one (Pardon A.6.2)

Source: Pardon, arXiv:1309.2370v6, Appendix A.6 under Convention A.0.1; Hatcher, *Algebraic
Topology*, Lemmas 3.26 and 3.27.

* `orientation_sheaf`: `K ↦ H_n(X, X ∖ K)` is a compact sheaf on an `n`-manifold `X` without
  boundary (Mayer–Vietoris together with `H_{n+1}(X, X ∖ K) = 0`), so its open extension is a
  sheaf.
* `exists_good`: every point has arbitrarily small neighbourhoods on which a section is determined,
  freely, by its value at any point.
* `locally_free`: hence the sheaf is locally isomorphic to the constant sheaf of rank one.
-/

open CategoryTheory CategoryTheory.Limits TopologicalSpace Topology Opposite Set Metric
open ImplicitAtlas.Full ImplicitAtlas.Full.GA ImplicitAtlas.Full.HA
open ImplicitAtlas.Full.HA.SmallChains
open ImplicitAtlas.Full.HA.Impl.LocalExcision
open ImplicitAtlas.Full.GA.Impl.ReliefStalk
open ImplicitAtlas.Full.XP.SheafImages

namespace ImplicitAtlas.Full.HA.Impl.ReliefConvention

noncomputable section

set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 1000000

/-- Every point of `X` is the centre of a chart `ℝⁿ → X`. -/
def EucCharts (n : ℕ) (X : Type) [TopologicalSpace X] : Prop :=
  ∀ x : X, ∃ ψ : C(EuclideanSpace ℝ (Fin n), X), IsOpenEmbedding ψ ∧ ψ 0 = x

variable {R : Type} [CommRing R] {n : ℕ} [NeZero n] {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X]

/-! ### The sheaf property -/

theorem orientation_shKOne : shKOne (orientationK R n X) := by
  show Subsingleton ((singularPair R ((∅ : Set X)ᶜ)).homology n)
  rw [compl_empty]
  exact subsingleton_univ n

theorem orientation_shKTwo (hX : EucCharts n X) : shKTwo (orientationK R n X) := by
  intro A B U D hU hD ha hb da db a b hab
  obtain ⟨m, rfl⟩ : ∃ m, n = m+1 := ⟨n-1, by have := NeZero.ne n; omega⟩
  have eU : U.1ᶜ = A.1ᶜ ∩ B.1ᶜ := by rw [hU, compl_union]
  have eD : D.1ᶜ = A.1ᶜ ∪ B.1ᶜ := by rw [hD, compl_inter]
  have hP : IsOpen A.1ᶜ := A.2.isClosed.isOpen_compl
  have hQ : IsOpen B.1ᶜ := B.2.isClosed.isOpen_compl
  change (singularPair R A.1ᶜ).homology (m+1) at a
  change (singularPair R B.1ᶜ).homology (m+1) at b
  have hab' : rs A.1ᶜ D.1ᶜ (compl_subset_compl.mpr da) (m+1) a =
      rs B.1ᶜ D.1ᶜ (compl_subset_compl.mpr db) (m+1) b := hab
  show ∃! z : (singularPair R U.1ᶜ).homology (m+1),
    rs U.1ᶜ A.1ᶜ (compl_subset_compl.mpr ha) (m+1) z = a ∧
    rs U.1ᶜ B.1ᶜ (compl_subset_compl.mpr hb) (m+1) z = b
  have h2 : rs A.1ᶜ (A.1ᶜ ∪ B.1ᶜ) subset_union_left (m+1) a =
      rs B.1ᶜ (A.1ᶜ ∪ B.1ᶜ) subset_union_right (m+1) b := by
    have := congrArg (rs D.1ᶜ (A.1ᶜ ∪ B.1ᶜ) eD.subset (m+1)) hab'
    rwa [rs_rs, rs_rs] at this
  obtain ⟨z0, h3, h4⟩ := mv_glue A.1ᶜ B.1ᶜ hP hQ m a b h2
  refine ⟨rs (A.1ᶜ ∩ B.1ᶜ) U.1ᶜ eU.symm.subset (m+1) z0, ⟨?_, ?_⟩, ?_⟩
  · rw [rs_rs]
    exact h3
  · rw [rs_rs]
    exact h4
  · rintro z ⟨h5, h6⟩
    have hv : Subsingleton ((singularPair R (A.1ᶜ ∪ B.1ᶜ)).homology (m+2)) := by
      rw [← compl_inter]
      exact van_manifold hX (A.1 ∩ B.1) (A.2.inter_right B.2.isClosed) (m+1) le_rfl
    have hd : rs U.1ᶜ (A.1ᶜ ∩ B.1ᶜ) eU.subset (m+1) z - z0 = 0 := by
      refine mv_zero A.1ᶜ B.1ᶜ hP hQ m hv _ ?_ ?_
      · rw [map_sub, rs_rs, h3, sub_eq_zero]
        exact h5
      · rw [map_sub, rs_rs, h4, sub_eq_zero]
        exact h6
    rw [sub_eq_zero] at hd
    rw [← hd, rs_rs, rs_self]

theorem orientation_sheaf (hX : EucCharts n X) : OpenSheafCondition (orientationOpen R n X) :=
  open_of_compact_sheaf (orientationK R n X) orientation_shKOne (orientation_shKTwo hX)

/-! ### Values at points -/

variable (R n) in
def evP (U : Opens X) (x : X) (hx : x ∈ U) :
    (orientationOpen R n X).obj U →ₗ[R] (singularPair R ({x}ᶜ : Set X)).homology n :=
  (insideπ (orientationK R n X) U ⟨{x}, isCompact_singleton⟩ (singleton_subset_iff.mpr hx)).hom

omit [NeZero n] [T2Space X] [LocallyCompactSpace X] in
theorem evP_res {U V : Opens X} (h : V ≤ U) (x : X) (hx : x ∈ V)
    (s : (orientationOpen R n X).obj U) :
    evP R n V x hx ((orientationOpen R n X).res U V h s) = evP R n U x (h hx) s :=
  ConcreteCategory.congr_hom
    (insideRes_π (orientationK R n X) h ⟨{x}, isCompact_singleton⟩
      (singleton_subset_iff.mpr hx)) s

/-- Opens on which a section is determined freely by its value at any point. -/
def GoodAt (R : Type) [CommRing R] (n : ℕ) {X : Type} [TopologicalSpace X] (W : Opens X) : Prop :=
  ∀ (x : X) (hx : x ∈ W), Function.Bijective (evP R n W x hx)

omit [LocallyCompactSpace X] in
theorem exists_good (hX : EucCharts n X) (x : X) (N : Opens X) (hxN : x ∈ N) :
    ∃ W : Opens X, W ≤ N ∧ x ∈ W ∧ GoodAt R n W := by
  obtain ⟨ψ, hψ, h0⟩ := hX x
  let e : PartialHomeomorph X (EuclideanSpace ℝ (Fin n)) := (hψ.toPartialHomeomorph ψ).symm
  have hx : x ∈ e.source := by
    show x ∈ (hψ.toPartialHomeomorph ψ).target
    rw [IsOpenEmbedding.toPartialHomeomorph_target]
    exact ⟨0, h0⟩
  obtain ⟨W, K, hxW, hWK, hKN, _, _, hgood⟩ := interior_nbhd (R := R) (B := (∅ : Set X))
    isClosed_empty n e x hx (Set.not_mem_empty x) N hxN
  refine ⟨W, fun z hz => hKN (hWK hz), hxW, fun y hy => ?_⟩
  let y' : {y : X // y ∉ (∅ : Set X)} := ⟨y, Set.not_mem_empty y⟩
  have hg := hgood y' hy
  have hrange : ∀ K' : Set X, K' ⊆ range (jInt (∅ : Set X)) := fun K' z _ =>
    ⟨⟨z, Set.not_mem_empty z⟩, rfl⟩
  have hpre : ∀ K' : Set X, IsCompact K' → IsCompact (jInt (∅ : Set X) ⁻¹' K') := fun K' hK' =>
    (jInt_openEmbedding isClosed_empty).isEmbedding.isInducing.isCompact_preimage' hK' (hrange K')
  have himg : ∀ K' : Set X, jInt (∅ : Set X) '' (jInt (∅ : Set X) ⁻¹' K') = K' := fun K' =>
    image_preimage_eq_of_subset (hrange K')
  let G := orientationK R n X
  have hres : ∀ (K K' : KSet X) (hK : K.1 ⊆ W.1) (i : K' ≤ K)
      (s : (orientationOpen R n X).obj W),
      rs K.1ᶜ K'.1ᶜ (compl_subset_compl.mpr i) n ((insideπ G W K hK).hom s) =
        (insideπ G W K' (Subset.trans i hK)).hom s := fun K K' hK i s =>
    ConcreteCategory.congr_hom (insideπ_res G W K K' hK i) s
  have fwd : ∀ s : (orientationOpen R n X).obj W,
      ∃ σ : (oSheaf R (∅ : Set X) n).obj W, ∀ L h, val n W L h σ =
        (insideπ G W ⟨jInt (∅ : Set X) '' L.1, L.2.image (jInt (∅ : Set X)).continuous⟩
          (image_subset_iff.mpr h)).hom s := by
    intro s
    refine exists_sec n isClosed_empty W (fun L h =>
      (insideπ G W ⟨jInt (∅ : Set X) '' L.1, L.2.image (jInt (∅ : Set X)).continuous⟩
        (image_subset_iff.mpr h)).hom s) (fun L L' h i => ?_)
    exact (hres ⟨jInt (∅ : Set X) '' L.1, L.2.image (jInt (∅ : Set X)).continuous⟩
      ⟨jInt (∅ : Set X) '' L'.1, L'.2.image (jInt (∅ : Set X)).continuous⟩
      (image_subset_iff.mpr h) (image_mono i) s).symm
  have hev : ∀ (s : (orientationOpen R n X).obj W) (σ : (oSheaf R (∅ : Set X) n).obj W),
      (∀ L h, val n W L h σ =
        (insideπ G W ⟨jInt (∅ : Set X) '' L.1, L.2.image (jInt (∅ : Set X)).continuous⟩
          (image_subset_iff.mpr h)).hom s) →
      ev n W y' hy σ = evP R n W y hy s := by
    intro s σ hσ
    have i : ({y} : Set X) ⊆ jInt (∅ : Set X) '' (pt y').1 := by
      rw [image_pt]
    change rs _ _ _ n (val n W (pt y') (pt_sub W y' hy) σ) = _
    rw [hσ]
    exact hres ⟨jInt (∅ : Set X) '' (pt y').1, (pt y').2.image (jInt (∅ : Set X)).continuous⟩
      ⟨{y}, isCompact_singleton⟩ (image_subset_iff.mpr (pt_sub W y' hy)) i s
  constructor
  · refine (injective_iff_map_eq_zero (evP R n W y hy)).mpr fun s hs => ?_
    obtain ⟨σ, hσ⟩ := fwd s
    have hσ0 : σ = 0 := by
      refine hg.injective ?_
      rw [hev s σ hσ, hs, map_zero]
    refine inside_elem_ext G W s 0 fun K' hK' => ?_
    let L : KSet {y : X // y ∉ (∅ : Set X)} := ⟨jInt (∅ : Set X) ⁻¹' K'.1, hpre K'.1 K'.2⟩
    have hL : L.1 ⊆ (preU (∅ : Set X) W).1 := fun z hz => hK' hz
    have h1 := hσ L hL
    rw [hσ0, map_zero] at h1
    have i : K'.1 ⊆ jInt (∅ : Set X) '' L.1 := by
      rw [himg]
    have h2 := hres ⟨jInt (∅ : Set X) '' L.1, L.2.image (jInt (∅ : Set X)).continuous⟩ K'
      (image_subset_iff.mpr hL) i s
    rw [← h1, map_zero] at h2
    rw [map_zero]
    exact h2.symm
  · intro h
    obtain ⟨σ, hσ⟩ := hg.surjective h
    have hL : ∀ K : CompactInside W,
        (⟨jInt (∅ : Set X) ⁻¹' K.1.1, hpre K.1.1 K.1.2⟩ :
          KSet {y : X // y ∉ (∅ : Set X)}).1 ⊆ (preU (∅ : Set X) W).1 := fun K z hz => K.2 hz
    let g : ∀ K : CompactInside W, G.obj K.1 := fun K =>
      rs _ K.1.1ᶜ (compl_subset_compl.mpr (himg K.1.1).ge) n
        (val n W ⟨jInt (∅ : Set X) ⁻¹' K.1.1, hpre K.1.1 K.1.2⟩ (hL K) σ)
    have hg' : ∀ (K L : CompactInside W) (i : L.1 ≤ K.1),
        (G.res K.1 L.1 i).hom (g K) = g L := by
      intro K L i
      have hsub : jInt (∅ : Set X) ⁻¹' L.1.1 ⊆ jInt (∅ : Set X) ⁻¹' K.1.1 := preimage_mono i
      change rs K.1.1ᶜ L.1.1ᶜ (compl_subset_compl.mpr i) n (g K) = g L
      simp only [g]
      rw [val_rs n W ⟨jInt (∅ : Set X) ⁻¹' K.1.1, hpre K.1.1 K.1.2⟩
        ⟨jInt (∅ : Set X) ⁻¹' L.1.1, hpre L.1.1 L.1.2⟩ (hL K) hsub, rs_rs, rs_rs]
    obtain ⟨s, hs⟩ := inside_mk G W g hg'
    refine ⟨s, ?_⟩
    have e := hs ⟨{y}, isCompact_singleton⟩ (singleton_subset_iff.mpr hy)
    change (insideπ G W ⟨{y}, isCompact_singleton⟩ (singleton_subset_iff.mpr hy)).hom s = h
    rw [e, ← hσ]
    have i : (pt y').1 ⊆ jInt (∅ : Set X) ⁻¹' ({y} : Set X) := fun z hz => by
      rw [mem_singleton_iff.mp hz]
      rfl
    have hLy := hL ⟨⟨{y}, isCompact_singleton⟩, singleton_subset_iff.mpr hy⟩
    change rs _ _ _ n (val n W ⟨jInt (∅ : Set X) ⁻¹' {y}, hpre _ isCompact_singleton⟩ hLy σ) =
      rs _ _ _ n (val n W (pt y') (pt_sub W y' hy) σ)
    rw [val_rs n W ⟨jInt (∅ : Set X) ⁻¹' {y}, hpre _ isCompact_singleton⟩ (pt y') hLy i,
      rs_rs]

/-! ### Frames -/

theorem section_zero (hX : EucCharts n X) (V : Opens X) (τ : (orientationOpen R n X).obj V)
    (h : ∀ (y : X) (hy : y ∈ V), evP R n V y hy τ = 0) : τ = 0 := by
  choose C hCV hyC hC using fun y : V => exists_good (R := R) hX y.1 V y.2
  refine sheaf_zero (orientationOpen R n X) (orientation_sheaf hX) C V hCV
    (fun y hy => Opens.mem_iSup.mpr ⟨⟨y, hy⟩, hyC ⟨y, hy⟩⟩) τ (fun y => ?_)
  refine (hC y y.1 (hyC y)).injective ?_
  rw [map_zero]
  exact (evP_res (hCV y) y.1 (hyC y) τ).trans (h y.1 (hCV y (hyC y)))

omit [LocallyCompactSpace X] in
theorem point_line (hX : EucCharts n X) (x : X) :
    Nonempty ((singularPair R ({x}ᶜ : Set X)).homology n ≃ₗ[R] R) := by
  obtain ⟨ψ, hψ, h0⟩ := hX x
  have hpre : ψ ⁻¹' {x} = {0} := by
    ext v
    simp only [mem_preimage, mem_singleton_iff]
    constructor
    · intro h
      exact hψ.injective (h.trans h0.symm)
    · intro h
      rw [h, h0]
  have hmaps : MapsTo ψ ({0}ᶜ) ({x}ᶜ) := fun v hv h => hv (by
    rw [← hpre]
    exact h)
  have hb := emb_bij (R := R) ψ hψ {x} isClosed_singleton
    (singleton_subset_iff.mpr ⟨0, h0⟩) {0}ᶜ (by rw [preimage_compl, hpre]) hmaps n
  obtain ⟨iso⟩ := ((ImplicitAtlas.Full.XP.local_models_proved R n).1
    (0 : EuclideanSpace ℝ (Fin n))).1
  exact ⟨(LinearEquiv.ofBijective _ hb).symm.trans iso.toLinearEquiv⟩

omit [LocallyCompactSpace X] in
/-- A good open carries a section whose value at each of its points is a generator. -/
theorem exists_frame (hX : EucCharts n X) (W : Opens X) (hW : GoodAt R n W) (x0 : X)
    (hx0 : x0 ∈ W) : ∃ σ : (orientationOpen R n X).obj W, ∀ (x : X) (hx : x ∈ W),
      Function.Bijective (fun r : R => r • evP R n W x hx σ) := by
  obtain ⟨e⟩ := point_line (R := R) hX x0
  let E1 : (orientationOpen R n X).obj W ≃ₗ[R] R :=
    (LinearEquiv.ofBijective (evP R n W x0 hx0) (hW x0 hx0)).trans e
  refine ⟨E1.symm 1, fun x hx => ?_⟩
  have h : (fun r : R => r • evP R n W x hx (E1.symm 1)) =
      (fun r : R => evP R n W x hx (E1.symm r)) := by
    funext r
    rw [← map_smul, ← map_smul, smul_eq_mul, mul_one]
  rw [h]
  exact (hW x hx).comp E1.symm.bijective

omit [LocallyCompactSpace X] in
/-- The coefficient of a section with respect to a frame is locally constant. -/
theorem frame_coeff (hX : EucCharts n X) (U : Opens X) (σ : (orientationOpen R n X).obj U)
    (hσ : ∀ (x : X) (hx : x ∈ U), Function.Bijective (fun r : R => r • evP R n U x hx σ))
    (V : Opens X) (hVU : V ≤ U) (τ : (orientationOpen R n X).obj V) (y : X) (hy : y ∈ V) :
    ∃ W : Opens X, ∃ hWV : W ≤ V, y ∈ W ∧ ∃ r : R, ∀ (z : X) (hz : z ∈ W),
      evP R n V z (hWV hz) τ = r • evP R n U z (hVU (hWV hz)) σ := by
  obtain ⟨W, hWV, hyW, hW⟩ := exists_good (R := R) hX y V hy
  obtain ⟨r, hr⟩ := (hσ y (hVU hy)).surjective (evP R n V y hy τ)
  refine ⟨W, hWV, hyW, r, fun z hz => ?_⟩
  have key : (orientationOpen R n X).res V W hWV τ =
      r • (orientationOpen R n X).res U W (hWV.trans hVU) σ := by
    refine (hW y hyW).injective ?_
    rw [map_smul]
    exact (evP_res hWV y hyW τ).trans (hr.symm.trans
      (congrArg (r • ·) (evP_res (hWV.trans hVU) y hyW σ).symm))
  have := congrArg (evP R n W z hz) key
  rw [map_smul] at this
  exact (evP_res hWV z hz τ).symm.trans (this.trans
    (congrArg (r • ·) (evP_res (hWV.trans hVU) z hz σ)))

/-- Every locally constant coefficient is realized by a section. -/
theorem frame_glue (hX : EucCharts n X) (U : Opens X) (σ : (orientationOpen R n X).obj U)
    (V : Opens X) (hVU : V ≤ U) (c : V → R)
    (hc : ∀ y : V, ∃ W : Opens X, y.1 ∈ W ∧ ∀ z : V, z.1 ∈ W → c z = c y) :
    ∃ τ : (orientationOpen R n X).obj V, ∀ z : V,
      evP R n V z.1 z.2 τ = c z • evP R n U z.1 (hVU z.2) σ := by
  choose W hyW hW using hc
  let C : V → Opens X := fun y => W y ⊓ V
  have hCV : ∀ y, C y ≤ V := fun y => inf_le_right
  have hCU : ∀ y, C y ≤ U := fun y => (hCV y).trans hVU
  let s : ∀ y, (orientationOpen R n X).obj (C y) := fun y =>
    c y • (orientationOpen R n X).res U (C y) (hCU y) σ
  have hval : ∀ (y : V) (A : Opens X) (hA : A ≤ C y) (z : X) (hz : z ∈ A),
      evP R n A z hz ((orientationOpen R n X).res (C y) A hA (s y)) =
        c y • evP R n U z (hCU y (hA hz)) σ := by
    intro y A hA z hz
    rw [evP_res hA z hz]
    change evP R n (C y) z (hA hz) (c y • (orientationOpen R n X).res U (C y) (hCU y) σ) = _
    rw [map_smul, evP_res (hCU y) z (hA hz)]
  have hcompat : ∀ a b, (orientationOpen R n X).res (C a) (C a ⊓ C b) inf_le_left (s a) =
      (orientationOpen R n X).res (C b) (C a ⊓ C b) inf_le_right (s b) := by
    intro a b
    rw [← sub_eq_zero]
    refine section_zero hX _ _ fun z hz => ?_
    have hzV : z ∈ V := hz.1.2
    have ha : c ⟨z, hzV⟩ = c a := hW a ⟨z, hzV⟩ hz.1.1
    have hb : c ⟨z, hzV⟩ = c b := hW b ⟨z, hzV⟩ hz.2.1
    rw [map_sub, hval a _ inf_le_left z hz, hval b _ inf_le_right z hz, ← ha, ← hb, sub_self]
  obtain ⟨τ, hτ⟩ := sheaf_glue (orientationOpen R n X) (orientation_sheaf hX) C V
    (le_antisymm (iSup_le hCV) (fun y hy => Opens.mem_iSup.mpr ⟨⟨y, hy⟩, hyW ⟨y, hy⟩, hy⟩))
    hCV s hcompat
  refine ⟨τ, fun z => ?_⟩
  have hz : z.1 ∈ C z := ⟨hyW z, z.2⟩
  have h1 := evP_res (R := R) (n := n) (hCV z) z.1 hz τ
  change evP R n (C z) z.1 hz ((orientationOpen R n X).res V (C z) (hCV z) τ) =
    evP R n V z.1 z.2 τ at h1
  rw [← h1, show (orientationOpen R n X).res V (C z) (hCV z) τ = s z from hτ z]
  change evP R n (C z) z.1 hz (c z • (orientationOpen R n X).res U (C z) (hCU z) σ) = _
  rw [map_smul, evP_res (hCU z) z.1 hz]

/-! ### The constant sheaf -/

section Constant

variable (M : ModuleCat.{0} R) {Y : Type} [TopologicalSpace Y] [T2Space Y]

def constEvalCocone (y : Y) :
    Cocone (openAroundDiagram (constantPresheaf (X := Y) M) {y}) where
  pt := M
  ι :=
    { app := fun _ => 𝟙 M
      naturality := fun _ _ _ => by
        show 𝟙 M ≫ 𝟙 M = 𝟙 M
        exact Category.id_comp _ }

/-- Evaluation of a germ of the constant presheaf. -/
def constEval (y : Y) : openStalk (constantPresheaf (X := Y) M) y →ₗ[R] M :=
  (colimit.desc _ (constEvalCocone M y)).hom

omit [T2Space Y] in
theorem constEval_openGerm (y : Y) (V : Opens Y) (hy : y ∈ V) (r : M) :
    constEval M y (openGerm (constantPresheaf (X := Y) M) V y hy r) = r :=
  ConcreteCategory.congr_hom
    (colimit.ι_desc (constEvalCocone M y) (op ⟨V, Set.singleton_subset_iff.mpr hy⟩)) r

omit [T2Space Y] in
theorem openGerm_const (y : Y) (V : Opens Y) (hy : y ∈ V) (r : M) :
    openGerm (constantPresheaf (X := Y) M) ⊤ y trivial r =
      openGerm (constantPresheaf (X := Y) M) V y hy r :=
  (openGerm_res (constantPresheaf (X := Y) M) (show V ≤ ⊤ from le_top) y hy r).symm

theorem constEval_injective (y : Y) : Function.Injective (constEval M y) := by
  have h : ∀ g : openStalk (constantPresheaf (X := Y) M) y,
      openGerm (constantPresheaf (X := Y) M) ⊤ y trivial (constEval M y g) = g := by
    intro g
    obtain ⟨V, hy, r, rfl⟩ := germ_surj (constantPresheaf (X := Y) M) y g
    rw [constEval_openGerm]
    exact openGerm_const M y V hy r
  intro a b hab
  rw [← h a, ← h b, hab]

end Constant

def openImg {Y : Type} [TopologicalSpace Y] (U : Opens Y) (W : Opens U) : Opens Y :=
  ⟨Subtype.val '' W.1, U.2.isOpenMap_subtype_val W.1 W.2⟩

theorem openImg_le {Y : Type} [TopologicalSpace Y] (U : Opens Y) (W : Opens U) : openImg U W ≤ U :=
  Subtype.coe_image_subset U.1 W.1

theorem openImg_mono {Y : Type} [TopologicalSpace Y] (U : Opens Y) {W W' : Opens U} (h : W' ≤ W) :
    openImg U W' ≤ openImg U W :=
  Set.image_mono h

/-! ### Local freeness -/

/-- The orientation sheaf of a manifold without boundary is locally free of rank one. -/
theorem locally_free (hX : EucCharts n X) : LocallyFiniteFree (orientationOpen R n X) := by
  refine ⟨orientation_sheaf hX, fun x0 => ?_⟩
  obtain ⟨U, _, hx0U, hU⟩ := exists_good (R := R) hX x0 ⊤ trivial
  obtain ⟨σ, hσ⟩ := exists_frame hX U hU x0 hx0U
  refine ⟨U, hx0U, 1, ?_⟩
  let M : ModuleCat.{0} R := ModuleCat.of R (Fin 1 → R)
  have hj : IsOpenEmbedding (openInclusion U) := U.2.isOpenEmbedding_subtypeVal
  have hsheaf : OpenSheafCondition (orientationOpen R n X) := orientation_sheaf hX
  have huniq : ∀ (V : Opens X) (τ τ' : (orientationOpen R n X).obj V),
      (∀ z : V, evP R n V z.1 z.2 τ = evP R n V z.1 z.2 τ') → τ = τ' := by
    intro V τ τ' h
    rw [← sub_eq_zero]
    refine section_zero hX _ _ fun y hy => ?_
    rw [map_sub, h ⟨y, hy⟩, sub_self]
  let toU (W : Opens U) (x : openImg U W) : W :=
    ⟨⟨x.1, openImg_le U W x.2⟩, by
      rcases x.2 with ⟨y, hyW, hyx⟩
      have heq : y = ⟨x.1, openImg_le U W x.2⟩ := Subtype.ext hyx
      exact heq ▸ hyW⟩
  let ev0 : M →ₗ[R] R := LinearMap.proj (R := R) (φ := fun _ : Fin 1 => R) 0
  let cf (W : Opens U) (s : (constantOpen (X := U) M).obj W) (y : openImg U W) : R :=
    ev0 (constEval M (toU W y).1 (s.val (toU W y)))
  have hcf : ∀ (W : Opens U) (s : (constantOpen (X := U) M).obj W) (y : openImg U W),
      ∃ W' : Opens X, y.1 ∈ W' ∧ ∀ z : openImg U W, z.1 ∈ W' → cf W s z = cf W s y := by
    intro W s y
    obtain ⟨V, hyV, a, ha⟩ := s.property (toU W y)
    refine ⟨openImg U V, ⟨(toU W y).1, hyV, rfl⟩, fun z hz => ?_⟩
    have hzV : (toU W z).1 ∈ V := by
      obtain ⟨w, hw, hwz⟩ := hz
      have : (toU W z).1 = w := Subtype.ext hwz.symm
      rw [this]
      exact hw
    change ev0 (constEval M (toU W z).1 (s.val (toU W z))) =
      ev0 (constEval M (toU W y).1 (s.val (toU W y)))
    rw [ha (toU W z) hzV, ha (toU W y) hyV, constEval_openGerm, constEval_openGerm]
  have hex : ∀ (W : Opens U) (s : (constantOpen (X := U) M).obj W),
      ∃ τ : (orientationOpen R n X).obj (openImg U W), ∀ z : openImg U W,
        evP R n (openImg U W) z.1 z.2 τ = cf W s z • evP R n U z.1 (openImg_le U W z.2) σ :=
    fun W s => frame_glue hX U σ (openImg U W) (openImg_le U W) (cf W s) (hcf W s)
  choose Φfun hΦ using hex
  let Φ (W : Opens U) : (constantOpen (X := U) M).obj W →ₗ[R]
      (orientationOpen R n X).obj (openImg U W) :=
    { toFun := Φfun W
      map_add' := fun s t => by
        refine huniq _ _ _ fun z => ?_
        rw [map_add, hΦ, hΦ, hΦ, ← add_smul]
        congr 1
        change ev0 (constEval M (toU W z).1 (s.val (toU W z) + t.val (toU W z))) = _
        rw [map_add, map_add]
      map_smul' := fun r s => by
        refine huniq _ _ _ fun z => ?_
        rw [RingHom.id_apply, map_smul, hΦ, hΦ, smul_smul]
        congr 1
        change ev0 (constEval M (toU W z).1 (r • s.val (toU W z))) = _
        rw [map_smul, map_smul, smul_eq_mul] }
  have hΦ_bij : ∀ W : Opens U, Function.Bijective (Φ W) := by
    intro W
    constructor
    · intro s t hst
      apply Subtype.ext
      funext y
      have hyimg : y.1.1 ∈ openImg U W := ⟨y.1, y.2, rfl⟩
      have heq := congrArg (evP R n (openImg U W) y.1.1 hyimg) hst
      change evP R n (openImg U W) y.1.1 hyimg (Φfun W s) =
        evP R n (openImg U W) y.1.1 hyimg (Φfun W t) at heq
      rw [hΦ W s ⟨y.1.1, hyimg⟩, hΦ W t ⟨y.1.1, hyimg⟩] at heq
      have hcoeff := (hσ y.1.1 (openImg_le U W hyimg)).injective heq
      have htoU : toU W ⟨y.1.1, hyimg⟩ = y := Subtype.ext (Subtype.ext rfl)
      change ev0 (constEval M (toU W ⟨y.1.1, hyimg⟩).1 (s.val (toU W ⟨y.1.1, hyimg⟩))) =
        ev0 (constEval M (toU W ⟨y.1.1, hyimg⟩).1 (t.val (toU W ⟨y.1.1, hyimg⟩))) at hcoeff
      rw [htoU] at hcoeff
      apply constEval_injective M y.1
      funext i
      rw [Subsingleton.elim i (0 : Fin 1)]
      exact hcoeff
    · intro τ
      have hcoeff : ∀ y : openImg U W, ∃ r : R,
          r • evP R n U y.1 (openImg_le U W y.2) σ = evP R n (openImg U W) y.1 y.2 τ :=
        fun y => (hσ y.1 (openImg_le U W y.2)).surjective _
      choose c hc using hcoeff
      let img : W → openImg U W := fun y => ⟨y.1.1, ⟨y.1, y.2, rfl⟩⟩
      let sfun : GermFamily (constantPresheaf (X := U) M) W := fun y =>
        openGerm (constantPresheaf (X := U) M) ⊤ y.1 trivial (fun _ : Fin 1 => c (img y))
      have hsfun : LocallyRepresented (constantPresheaf (X := U) M) W sfun := by
        intro y
        obtain ⟨W', hW'V, hyW', r, hr⟩ := frame_coeff hX U σ hσ (openImg U W) (openImg_le U W) τ
          y.1.1 (img y).2
        let VU : Opens U := ⟨(openInclusion U) ⁻¹' W'.1, W'.2.preimage (openInclusion U).continuous⟩
        refine ⟨VU, hyW', (fun _ : Fin 1 => r), fun y' hy'V => ?_⟩
        have hcr : c (img y') = r := by
          refine (hσ y'.1.1 (openImg_le U W (img y').2)).injective ?_
          exact (hc (img y')).trans (hr y'.1.1 hy'V)
        change openGerm (constantPresheaf (X := U) M) ⊤ y'.1 trivial
          (fun _ : Fin 1 => c (img y')) = _
        rw [hcr]
        exact openGerm_const M y'.1 VU hy'V _
      refine ⟨⟨sfun, hsfun⟩, huniq _ _ _ fun z => ?_⟩
      change evP R n (openImg U W) z.1 z.2 (Φfun W ⟨sfun, hsfun⟩) = _
      rw [hΦ, ← hc z]
      congr 1
      change ev0 (constEval M (toU W z).1 (openGerm (constantPresheaf (X := U) M) ⊤ (toU W z).1
        trivial (fun _ : Fin 1 => c (img (toU W z))))) = c z
      rw [constEval_openGerm]
      rfl
  let Ψ (W : Opens U) :
      (constantOpen (X := U) M).obj W ⟶ (restrictOpen (orientationOpen R n X) U).obj W :=
    ModuleCat.ofHom (Φ W) ≫
      restrictOpenSection (orientationOpen R n X) U W (openImg U W) subset_rfl
  have hΨ_bij : ∀ W : Opens U, Function.Bijective ⇑(Ψ W) := fun W =>
    (ImplicitAtlas.Full.HA.Impl.OpenEmbeddingSections.inverseOpenSection_bijective hj hsheaf
      W).comp (hΦ_bij W)
  let compIso (W : (Opens U)ᵒᵖ) : (constantOpen (X := U) M).obj W.unop ≅
      (restrictOpen (orientationOpen R n X) U).obj W.unop :=
    (LinearEquiv.ofBijective (Ψ W.unop).hom (hΨ_bij W.unop)).toModuleIso
  have hnat : ∀ {W W' : (Opens U)ᵒᵖ} (f : W ⟶ W'),
      (constantOpen (X := U) M).diagram.map f ≫ (compIso W').hom =
        (compIso W).hom ≫ (restrictOpen (orientationOpen R n X) U).diagram.map f := by
    intro W W' f
    have hle : W'.unop ≤ W.unop := leOfHom f.unop
    change (constantOpen (X := U) M).res W.unop W'.unop hle ≫ Ψ W'.unop =
      Ψ W.unop ≫ (restrictOpen (orientationOpen R n X) U).res W.unop W'.unop hle
    have hΦ_nat :
        (constantOpen (X := U) M).res W.unop W'.unop hle ≫ ModuleCat.ofHom (Φ W'.unop) =
        ModuleCat.ofHom (Φ W.unop) ≫ (orientationOpen R n X).res (openImg U W.unop)
          (openImg U W'.unop) (openImg_mono U hle) := by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro s
      refine huniq _ _ _ fun z => ?_
      refine Eq.trans ?_ (evP_res (openImg_mono U hle) z.1 z.2 (Φfun W.unop s)).symm
      change evP R n _ z.1 z.2 (Φfun W'.unop ((constantOpen (X := U) M).res W.unop W'.unop hle s)) =
        evP R n _ z.1 (openImg_mono U hle z.2) (Φfun W.unop s)
      rw [hΦ, hΦ W.unop s ⟨z.1, openImg_mono U hle z.2⟩]
      rfl
    change (constantOpen (X := U) M).res W.unop W'.unop hle ≫ ModuleCat.ofHom (Φ W'.unop) ≫
        restrictOpenSection (orientationOpen R n X) U W'.unop (openImg U W'.unop) subset_rfl =
      (ModuleCat.ofHom (Φ W.unop) ≫
        restrictOpenSection (orientationOpen R n X) U W.unop (openImg U W.unop) subset_rfl) ≫
        (restrictOpen (orientationOpen R n X) U).res W.unop W'.unop hle
    rw [← Category.assoc, hΦ_nat, Category.assoc,
      restrictOpenSection_representative (orientationOpen R n X) U W'.unop (openImg_mono U hle)
        subset_rfl,
      Category.assoc,
      restrictOpenSection_res (orientationOpen R n X) U hle (openImg U W.unop) subset_rfl]
  exact ⟨(NatIso.ofComponents compIso (fun f => hnat f)).symm⟩

/-! ### The interior of a manifold with boundary -/

theorem interior_charts (n : ℕ) [NeZero n] (M : Type) [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace n) M] : EucCharts n ↥(interiorPoints n M) := by
  intro x
  obtain ⟨e, he, hx, hpos⟩ := x.2
  obtain ⟨O, hO, hOe⟩ := isOpen_induced_iff.mp e.open_target
  let V : Set (EuclideanSpace ℝ (Fin n)) := O ∩ {v | 0 < v 0}
  have hV : IsOpen V :=
    hO.inter (isOpen_lt continuous_const (EuclideanSpace.proj (0 : Fin n)).continuous)
  have hv0 : (e x.1).1 ∈ V := by
    refine ⟨?_, hpos⟩
    have : e x.1 ∈ e.target := e.map_source hx
    rw [← hOe] at this
    exact this
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hV _ hv0
  let φ := PartialHomeomorph.univBall (e x.1).1 r
  have hφsource : φ.source = Set.univ := PartialHomeomorph.univBall_source _ _
  have hφV : ∀ w, φ w ∈ V := fun w => by
    refine hball ?_
    rw [← PartialHomeomorph.univBall_target (e x.1).1 hr]
    exact φ.map_source (by rw [hφsource]; trivial)
  let h : EuclideanSpace ℝ (Fin n) → EuclideanHalfSpace n := fun w => ⟨φ w, (hφV w).2.le⟩
  have htgt : ∀ w, h w ∈ e.target := fun w => by
    rw [← hOe]
    exact (hφV w).1
  have hφ : IsOpenEmbedding (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :=
    φ.to_isOpenEmbedding hφsource
  have hh : IsOpenEmbedding h := by
    refine IsOpenEmbedding.of_continuous_injective_isOpenMap (hφ.continuous.subtype_mk _)
      (fun a b hab => hφ.injective (congrArg Subtype.val hab)) (fun s hs => ?_)
    have : h '' s = Subtype.val ⁻¹' (φ '' s) := by
      ext y
      constructor
      · rintro ⟨w, hw, rfl⟩
        exact ⟨w, hw, rfl⟩
      · rintro ⟨w, hw, hwy⟩
        exact ⟨w, hw, Subtype.ext hwy⟩
    rw [this]
    exact (hφ.isOpenMap s hs).preimage continuous_subtype_val
  have hψ0 : IsOpenEmbedding (fun w => e.symm (h w)) := openEmbedding_symm e h hh htgt
  have hmem : ∀ w, e.symm (h w) ∈ interiorPoints n M := fun w =>
    ⟨e, he, e.map_target (htgt w), by
      rw [e.right_inv (htgt w)]
      exact (hφV w).2⟩
  let ψ : C(EuclideanSpace ℝ (Fin n), ↥(interiorPoints n M)) :=
    ⟨fun w => ⟨e.symm (h w), hmem w⟩, hψ0.continuous.subtype_mk _⟩
  refine ⟨ψ, IsOpenEmbedding.of_continuous_injective_isOpenMap ψ.continuous
    (fun a b hab => hψ0.injective (congrArg Subtype.val hab)) (fun s hs => ?_), ?_⟩
  · have : ψ '' s = Subtype.val ⁻¹' ((fun w => e.symm (h w)) '' s) := by
      ext y
      constructor
      · rintro ⟨w, hw, rfl⟩
        exact ⟨w, hw, rfl⟩
      · rintro ⟨w, hw, hwy⟩
        exact ⟨w, hw, Subtype.ext hwy⟩
    rw [this]
    exact (hψ0.isOpenMap s hs).preimage continuous_subtype_val
  · apply Subtype.ext
    show e.symm (h 0) = x.1
    have h0 : h 0 = e x.1 := Subtype.ext (PartialHomeomorph.univBall_apply_zero _ _)
    rw [h0]
    exact e.left_inv hx

end

end ImplicitAtlas.Full.HA.Impl.ReliefConvention

namespace ImplicitAtlas.Impl.Full.HA.ReliefConvention

open ImplicitAtlas.Full.HA

/-- **Pardon, Definition A.6.2** (under Convention A.0.1): the orientation sheaf of the interior of
a manifold with boundary is locally free of finite rank. -/
theorem orientationInteriorLocallyFree :
    ∀ (R : Type) [CommRing R] (n : ℕ) [NeZero n] (M : Type) [TopologicalSpace M]
      [T2Space M] [LocallyCompactSpace M] [ChartedSpace (EuclideanHalfSpace n) M],
      OrientationInteriorLocallyFree (R := R) (n := n) (M := M) := by
  intro R _ n _ M _ _ _ _
  haveI : LocallyCompactSpace ↥(interiorPoints n M) :=
    (isOpen_interiorPoints n M).locallyCompactSpace
  exact ImplicitAtlas.Full.HA.Impl.ReliefConvention.locally_free (R := R) (n := n)
    (ImplicitAtlas.Full.HA.Impl.ReliefConvention.interior_charts n M)

end ImplicitAtlas.Impl.Full.HA.ReliefConvention

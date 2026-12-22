import ImplicitAtlas.Impl.Full.GA.BoundaryExact.OpenSections
import ImplicitAtlas.Impl.Full.HA.AroundKernel.Main

/-! Pardon, Definition 4.1.3, (A.1.6) and (4.4.2). Relative sections over compact sets.

For the map `φ : j_! j^* o_X → o_X` of `VO02DOP` (any `φ` with `RelativeOpenSections`), the
compact-set diagram of the relative sheaf has image exactly the relative sections over `K`:
sections over `K` are represented by the neighbourhood colimit, and a section over a compact
`K` that is locally represented and vanishes on `K ∩ ∂X` extends to a section over an open
neighbourhood of `K` vanishing near the boundary (compact Hausdorff shrinking and gluing). -/

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open ImplicitAtlas.Full.HA

noncomputable section
namespace ImplicitAtlas.Full.GA.Impl.BoundaryExact

variable {X R : Type} [TopologicalSpace X] [CommRing R]

theorem compactSections_res_res (F : OpenModule R X) {U V W : Opens X} (h : V ≤ U) (k : W ≤ V)
    (a : F.obj U) : F.res V W k (F.res U V h a) = F.res U W (k.trans h) a :=
  ConcreteCategory.congr_hom (F.res_comp U V W h k) a

/-- Points where the germs of two local sections agree form an open set. -/
theorem isOpen_germEq_set (F : OpenModule R X) {U V : Opens X} (a : F.obj U) (b : F.obj V) :
    IsOpen {y : X | ∃ (hU : y ∈ U) (hV : y ∈ V),
      openGerm F U y hU a = openGerm F V y hV b} := by
  rw [isOpen_iff_forall_mem_open]
  rintro y ⟨hyU, hyV, hy⟩
  have hyW : y ∈ U ⊓ V := ⟨hyU, hyV⟩
  have h0 : openGerm F (U ⊓ V) y hyW
      (F.res U (U ⊓ V) inf_le_left a - F.res V (U ⊓ V) inf_le_right b) = 0 := by
    rw [map_sub, openGerm_res, openGerm_res, hy, sub_self]
  obtain ⟨W, hyW', hW, hz⟩ :=
    (HA.Impl.StalkKernel.openGerm_eq_zero_iff F (U ⊓ V) y hyW _).mp h0
  refine ⟨W.1, ?_, W.isOpen, hyW'⟩
  intro z hz'
  have hzU : z ∈ U := (hW hz').1
  have hzV : z ∈ V := (hW hz').2
  refine ⟨hzU, hzV, ?_⟩
  have hzz : F.res (U ⊓ V) W hW (F.res U (U ⊓ V) inf_le_left a) =
      F.res (U ⊓ V) W hW (F.res V (U ⊓ V) inf_le_right b) := by
    rw [map_sub] at hz
    exact sub_eq_zero.mp hz
  have e1 : openGerm F W z hz' (F.res (U ⊓ V) W hW (F.res U (U ⊓ V) inf_le_left a)) =
      openGerm F U z hzU a := by
    rw [openGerm_res, openGerm_res]
  have e2 : openGerm F W z hz' (F.res (U ⊓ V) W hW (F.res V (U ⊓ V) inf_le_right b)) =
      openGerm F V z hzV b := by
    rw [openGerm_res, openGerm_res]
  rw [← e1, ← e2, hzz]

/-- Points where a local section has zero germ form an open set. -/
theorem isOpen_germZero_set (F : OpenModule R X) (U : Opens X) (t : F.obj U) :
    IsOpen {y : X | ∃ hy : y ∈ U, openGerm F U y hy t = 0} := by
  rw [isOpen_iff_forall_mem_open]
  rintro y ⟨hy, h0⟩
  obtain ⟨W, hyW, hW, hz⟩ := (HA.Impl.StalkKernel.openGerm_eq_zero_iff F U y hy t).mp h0
  refine ⟨W.1, ?_, W.isOpen, hyW⟩
  intro z hz'
  refine ⟨hW hz', ?_⟩
  rw [← openGerm_res F hW z hz' t, hz]
  exact map_zero _

/-- A locally represented family of germs over a compact set `K` of a sheaf on a compact
Hausdorff space is the family of germs of a section over an open neighbourhood of `K`. -/
theorem exists_extension_of_compact [CompactSpace X] [T2Space X]
    (F : OpenModule R X) (hF : OpenSheafCondition F) (K : Set X) (hK : IsCompact K)
    (s : ∀ x : ↥K, openStalk F x.val)
    (hs : ∀ x : ↥K, ∃ (V : Opens X) (_ : x.val ∈ V) (a : F.obj V),
      ∀ (y : ↥K) (hy : y.val ∈ V), s y = openGerm F V y.val hy a) :
    ∃ (U : Opens X) (hU : K ⊆ U.1) (t : F.obj U),
      ∀ x : ↥K, openGerm F U x.val (hU x.property) t = s x := by
  choose V hxV a ha using hs
  obtain ⟨T, hT⟩ := hK.elim_finite_subcover (fun x : ↥K => (V x).1) (fun x => (V x).isOpen)
    (fun y hy => Set.mem_iUnion.mpr ⟨⟨y, hy⟩, hxV ⟨y, hy⟩⟩)
  have hcov : K ⊆ ⋃ i : ↥T, (V i.1).1 := by
    intro y hy
    obtain ⟨i, hi, hy'⟩ := Set.mem_iUnion₂.mp (hT hy)
    exact Set.mem_iUnion.mpr ⟨⟨i, hi⟩, hy'⟩
  obtain ⟨v, hKv, hvo, hvcl⟩ := exists_subset_iUnion_closure_subset hK.isClosed
    (u := fun i : ↥T => (V i.1).1) (fun i => (V i.1).isOpen) (fun x _ => Set.toFinite _) hcov
  have hNo : ∀ i j : ↥T, IsOpen {y : X | ∃ (h1 : y ∈ V i.1) (h2 : y ∈ V j.1),
      openGerm F (V i.1) y h1 (a i.1) = openGerm F (V j.1) y h2 (a j.1)} :=
    fun i j => isOpen_germEq_set F (a i.1) (a j.1)
  let Z : ↥T → ↥T → Set X := fun i j => (closure (v i) ∩ closure (v j)) \
    {y : X | ∃ (h1 : y ∈ V i.1) (h2 : y ∈ V j.1),
      openGerm F (V i.1) y h1 (a i.1) = openGerm F (V j.1) y h2 (a j.1)}
  have hZc : ∀ i j, IsClosed (Z i j) := fun i j =>
    (isClosed_closure.inter isClosed_closure).sdiff (hNo i j)
  let Uset : Set X := (⋃ i, v i) \ ⋃ i, ⋃ j, Z i j
  have hUo : IsOpen Uset :=
    (isOpen_iUnion hvo).sdiff
      (isClosed_iUnion_of_finite fun i => isClosed_iUnion_of_finite fun j => hZc i j)
  have hKU : K ⊆ Uset := by
    intro x hx
    refine ⟨Set.mem_iUnion.mpr (Set.mem_iUnion.mp (hKv hx)), ?_⟩
    intro hmem
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hmem
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hi
    obtain ⟨⟨hxi, hxj⟩, hnN⟩ := hj
    apply hnN
    have h1 : x ∈ V i.1 := hvcl i hxi
    have h2 : x ∈ V j.1 := hvcl j hxj
    exact ⟨h1, h2, (ha i.1 ⟨x, hx⟩ h1).symm.trans (ha j.1 ⟨x, hx⟩ h2)⟩
  let W : ↥T → Opens X := fun i => ⟨v i ∩ Uset, (hvo i).inter hUo⟩
  have hWV : ∀ i, W i ≤ V i.1 := fun i y hy => hvcl i (subset_closure hy.1)
  let s' : ∀ i : ↥T, F.obj (W i) := fun i => F.res (V i.1) (W i) (hWV i) (a i.1)
  have compat : ∀ i j, F.res (W i) (W i ⊓ W j) inf_le_left (s' i) =
      F.res (W j) (W i ⊓ W j) inf_le_right (s' j) := by
    intro i j
    show F.res (W i) (W i ⊓ W j) inf_le_left (F.res (V i.1) (W i) (hWV i) (a i.1)) =
      F.res (W j) (W i ⊓ W j) inf_le_right (F.res (V j.1) (W j) (hWV j) (a j.1))
    rw [compactSections_res_res, compactSections_res_res]
    apply (HA.Impl.GermFamily.germFamilyMap_bijective hF (W i ⊓ W j)).1
    apply Subtype.ext
    funext y
    show openGerm F (W i ⊓ W j) y.val y.property
        (F.res (V i.1) (W i ⊓ W j) _ (a i.1)) =
      openGerm F (W i ⊓ W j) y.val y.property (F.res (V j.1) (W i ⊓ W j) _ (a j.1))
    rw [openGerm_res, openGerm_res]
    obtain ⟨⟨hyvi, hyU⟩, ⟨hyvj, _⟩⟩ := y.property
    by_contra hne
    apply hyU.2
    refine Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨j, ?_⟩⟩
    refine ⟨⟨subset_closure hyvi, subset_closure hyvj⟩, ?_⟩
    rintro ⟨h1, h2, heq⟩
    exact hne heq
  obtain ⟨t, ht, -⟩ := hF (↥T) W s' compat
  have hKW : K ⊆ (⨆ i, W i).1 := by
    intro x hx
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hKv hx)
    exact Opens.mem_iSup.mpr ⟨i, ⟨hi, hKU hx⟩⟩
  refine ⟨⨆ i, W i, hKW, t, ?_⟩
  intro x
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hKv x.property)
  have hxW : x.val ∈ W i := ⟨hi, hKU x.property⟩
  have e1 := openGerm_res F (le_iSup W i) x.val hxW t
  rw [← e1, ht i]
  show openGerm F (W i) x.val hxW (F.res (V i.1) (W i) (hWV i) (a i.1)) = s x
  rw [openGerm_res]
  exact (ha i.1 x (hWV i hxW)).symm

/-- Shrinking the neighbourhood so that the section has zero germ at every point of the closed
set `B` which it still contains. -/
theorem exists_trim_boundary (F : OpenModule R X) (B K : Set X) (hB : IsClosed B)
    (U : Opens X) (hKU : K ⊆ U.1) (t : F.obj U)
    (hz : ∀ x : ↥K, x.val ∈ B → openGerm F U x.val (hKU x.property) t = 0) :
    ∃ (U' : Opens X) (hU' : U' ≤ U), K ⊆ U'.1 ∧
      ∀ y : ↥U'.1, y.val ∈ B → openGerm F U' y.val y.property (F.res U U' hU' t) = 0 := by
  let G : Opens X := ⟨Bᶜ ∪ {y : X | ∃ hy : y ∈ U, openGerm F U y hy t = 0},
    hB.isOpen_compl.union (isOpen_germZero_set F U t)⟩
  refine ⟨U ⊓ G, inf_le_left, ?_, ?_⟩
  · intro x hx
    refine ⟨hKU hx, ?_⟩
    by_cases hxB : x ∈ B
    · exact Or.inr ⟨hKU hx, hz ⟨x, hx⟩ hxB⟩
    · exact Or.inl hxB
  · intro y hyB
    have hy := y.property
    obtain ⟨hyU, hyG⟩ := hy
    rcases hyG with hyG | ⟨hyU', h0⟩
    · exact absurd hyB hyG
    · rw [openGerm_res]
      exact h0

theorem compactGerms_ι {ι : Type} [DecidableEq ι] [CompactSpace X] [T2Space X] {d : ℤ}
    (A : Atlas X ι d) (O : OrientationSystem X R)
    (φ : (relativeOpen A O).Hom O.openModule) (K : KSet X) (U : Opens X) (hU : K.1 ⊆ U.1)
    (b : (relativeOpen A O).obj U) (x : ↥K.1) :
    relativeCompactGerms A O φ K
      (colimit.ι (openAroundDiagram (relativeOpen A O) K.1) (op ⟨U, hU⟩) b) x =
      openGerm O.openModule U x.val (hU x.property) (φ.app (op U) b) := by
  unfold relativeCompactGerms
  have e1 : aroundStalkMap φ K.1
      (colimit.ι (openAroundDiagram (relativeOpen A O) K.1) (op ⟨U, hU⟩) b) =
      colimit.ι (openAroundDiagram O.openModule K.1) (op ⟨U, hU⟩) (φ.app (op U) b) :=
    ConcreteCategory.congr_hom (aroundStalkMap_ι φ K.1 (op ⟨U, hU⟩)) b
  rw [e1]
  exact ConcreteCategory.congr_hom
    (aroundRes_ι O.openModule (Set.singleton_subset_iff.mpr x.property)
      (op ⟨U, hU⟩)) (φ.app (op U) b)

/-- Relative sections over compact sets, from relative sections over open sets. -/
theorem relativeCompactSections_of_open {ι : Type} [DecidableEq ι] [CompactSpace X] [T2Space X]
    {d : ℤ} (A : Atlas X ι d) (O : OrientationSystem X R)
    (φ : (relativeOpen A O).Hom O.openModule) (hopen : RelativeOpenSections A O φ) :
    RelativeCompactSections A O φ := by
  refine ⟨?_, ?_⟩
  · intro K a
    obtain ⟨U, hU, b, rfl⟩ := HA.Impl.AroundKernel.exists_rep (relativeOpen A O) K.1 a
    have h1 := hopen.1 U b
    refine ⟨?_, ?_⟩
    · intro x
      obtain ⟨V, hxV, c, hc⟩ := h1.1 ⟨x.val, hU x.property⟩
      refine ⟨V, hxV, c, fun y hy => ?_⟩
      rw [compactGerms_ι A O φ K U hU b y]
      exact hc ⟨y.val, hU y.property⟩ hy
    · intro x hx
      rw [compactGerms_ι A O φ K U hU b x]
      exact h1.2 ⟨x.val, hU x.property⟩ hx
  · intro K s hs
    obtain ⟨U, hKU, t, ht⟩ := exists_extension_of_compact O.openModule O.sheaf K.1 K.2
      (fun x => s x) hs.1
    have hz : ∀ x : ↥K.1, x.val ∈ A.boundary →
        openGerm O.openModule U x.val (hKU x.property) t = 0 := fun x hx => by
      rw [ht x]
      exact hs.2 x hx
    obtain ⟨U', hU', hKU', hvan⟩ := exists_trim_boundary O.openModule A.boundary K.1
      A.boundary_closed U hKU t hz
    let t' : O.openModule.obj U' := O.openModule.res U U' hU' t
    have hrel : IsRelativeSection O A.boundary U'.1
        (fun x : ↥U'.1 => openGerm O.openModule U' x.val x.property t') := by
      refine ⟨isSection_germFamilyMap O U' t', ?_⟩
      intro x hx
      exact hvan x hx
    obtain ⟨b, hb⟩ := hopen.2 U' _ hrel
    refine ⟨colimit.ι (openAroundDiagram (relativeOpen A O) K.1) (op ⟨U', hKU'⟩) b, ?_⟩
    intro x
    rw [compactGerms_ι A O φ K U' hKU' b x, hb ⟨x.val, hKU' x.property⟩]
    show openGerm O.openModule U' x.val _ (O.openModule.res U U' hU' t) = s x
    rw [openGerm_res]
    exact ht x

/-- The first arrow of (4.4.2) identifies the relative sections on opens and on compact sets,
and is bijective on stalks away from the boundary. -/
theorem compactSections {ι : Type} [DecidableEq ι] [CompactSpace X] [T2Space X] {d : ℤ}
    (A : Atlas X ι d) (O : OrientationSystem X R) :
    ∃ φ : (relativeOpen A O).Hom O.openModule,
      RelativeOpenSections A O φ ∧
      (∀ x : X, x ∉ A.boundary → Function.Bijective ⇑(aroundStalkMap φ {x})) ∧
      RelativeCompactSections A O φ := by
  obtain ⟨φ, hopen, hstalk⟩ := openSections A O
  exact ⟨φ, hopen, hstalk, relativeCompactSections_of_open A O φ hopen⟩

end ImplicitAtlas.Full.GA.Impl.BoundaryExact
end

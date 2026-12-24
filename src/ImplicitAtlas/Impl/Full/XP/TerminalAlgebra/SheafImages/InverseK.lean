import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.Descent.Filtered
import ImplicitAtlas.Impl.Full.HA.SheafOperations.Basic
import ImplicitAtlas.Specs.Full.HA.OpenCechSupports

/-!
# Inverse images of homotopy K-sheaves along injective maps (Pardon, Definition A.3.6)

For an injective continuous map `f : X → Y` the inverse image `(inverseK f hi G).obj K = G.obj (imageK f K)`
is the pullback of Definition A.3.6, where `imageK f K` (from `Specs/Full/HA/OpenCechSupports.lean`)
is the image of the compact set `K`.
Pardon checks the three properties as follows: ``(hShK1) is clear, and (hShK2) follows since `f` is
injective. For (hShK3), use Remark A.1.5, the injectivity of `f`, and Lemma A.2.13.''

* `(hShK1)` and `(hShK2)` are `emptyDescent_inverseK` and `mvDescent_inverseK`
  (`ImplicitAtlas.Impl.Full.HA.SheafOperations.Basic`).
* `(hShK3)`, i.e. `compactContinuity`, is `inverse_continuity_proof` below: the images under `f` of the
  compact neighbourhoods of `K` form a nonempty family of compact subsets of `Y` which is filtered
  under intersection and whose intersection is `imageK f K` (`image_neighborhood_family`: Remark A.1.5
  together with injectivity, which transfers inclusions between images back to inclusions between
  compact sets, `imageK_subset_iff`). Lemma A.2.13 is `DescentStatement.filteredIntersection`, proved in
  `Descent.Filtered` as `filtered_intersection_proof`.

-/

noncomputable section
open CategoryTheory Set
open scoped Topology
namespace ImplicitAtlas.Full.HA
set_option maxHeartbeats 1000000

variable {R X Y : Type} [CommRing R] [TopologicalSpace X] [TopologicalSpace Y]

/-- The inverse image `(inverseK f hi G)` of Definition A.3.6 evaluates on `K` to `G` on the image
`imageK f K = ⟨f '' K.1, K.2.image f.continuous⟩` of the compact set `K`. -/
theorem imageK_obj (f : C(X, Y)) (hi : Function.Injective f) (G : KComplex R Y) (K : KSet X) :
    (inverseK f hi G).obj K = G.obj (imageK f K) := rfl

theorem resH_imageK (f : C(X, Y)) (hi : Function.Injective f) (G : KComplex R Y) (i : ℤ)
    (K L : KSet X) (h : L.1 ⊆ K.1) :
    resH (inverseK f hi G) i K L h = resH G i (imageK f K) (imageK f L) (Set.image_mono h) := rfl

/-- Injectivity of `f` transfers inclusions between images of compact sets back to inclusions
between the compact sets themselves. -/
theorem imageK_subset_iff (f : C(X, Y)) (hi : Function.Injective f) (K L : KSet X) :
    (imageK f K).1 ⊆ (imageK f L).1 ↔ K.1 ⊆ L.1 := by
  constructor
  · intro h x hx
    obtain ⟨y, hy, he⟩ := h ⟨x, hx, rfl⟩
    exact hi he ▸ hy
  · exact fun h => Set.image_mono h

variable [T2Space X] [LocallyCompactSpace X] [T2Space Y] [LocallyCompactSpace Y]

omit [T2Space Y] [LocallyCompactSpace Y] in
/-- The images under an injective `f` of the compact neighbourhoods of `K` form a nonempty family
`T` of compact subsets of `Y` which is filtered under intersection, and its intersection is the image
of `K` (Remark A.1.5 and injectivity of `f`). -/
theorem image_neighborhood_family (f : C(X, Y)) (hi : Function.Injective f) (K : KSet X) :
    let T : Set (KSet Y) := {N | ∃ L : KSet X, K.1 ⊆ interior L.1 ∧ N = imageK f L}
    T.Nonempty ∧
    (∀ A ∈ T, ∀ B ∈ T, ∃ C ∈ T, C.1 ⊆ A.1 ∩ B.1) ∧
    (imageK f K).1 = ⋂ N ∈ T, N.1 := by
  let T := {N | ∃ L : KSet X, K.1 ⊆ interior L.1 ∧ N = imageK f L}
  have ⟨L, hLc, hL, _⟩ := exists_compact_between K.property isOpen_univ (subset_univ K.1)
  let L₀ : KSet X := ⟨L, hLc⟩
  have h₀ : imageK f L₀ ∈ T := ⟨L₀, hL, rfl⟩
  refine ⟨⟨imageK f L₀, h₀⟩, ?_, ?_⟩
  · rintro A ⟨A', hA, rfl⟩ B ⟨B', hB, rfl⟩
    let C : KSet X := ⟨A'.1 ∩ B'.1, A'.property.inter_right B'.property.isClosed⟩
    have hC : K.1 ⊆ interior C.1 := by
      change K.1 ⊆ interior (A'.1 ∩ B'.1)
      rw [interior_inter]
      exact subset_inter hA hB
    refine ⟨imageK f C, ⟨C, hC, rfl⟩, ?_⟩
    exact subset_inter (Set.image_mono inter_subset_left) (Set.image_mono inter_subset_right)
  · apply subset_antisymm
    · intro y hy
      apply mem_iInter₂.mpr
      rintro N ⟨L', hL', rfl⟩
      exact Set.image_mono (hL'.trans interior_subset) hy
    · intro y hy
      obtain ⟨x, hx, hyx⟩ := mem_iInter₂.mp hy (imageK f L₀) h₀
      refine ⟨x, ?_, hyx⟩
      by_contra hxK
      have hopen : IsOpen ({x} : Set X)ᶜ := isClosed_singleton.isOpen_compl
      have hsub : K.1 ⊆ ({x} : Set X)ᶜ := by
        intro z hz
        exact fun he => hxK ((Set.mem_singleton_iff.mp he) ▸ hz)
      obtain ⟨M, hMc, hM, hMx⟩ := exists_compact_between K.property hopen hsub
      let M' : KSet X := ⟨M, hMc⟩
      obtain ⟨z, hz, hzx⟩ := mem_iInter₂.mp hy (imageK f M') ⟨M', hM, rfl⟩
      have e : z = x := hi (hzx.trans hyx.symm)
      exact hMx hz (Set.mem_singleton_iff.mpr e)

/-- Condition `(hShK3)` for inverse images along injective maps: apply Lemma A.2.13
(`DescentStatement.filteredIntersection`) to the filtered family of images of compact neighbourhoods. -/
theorem inverse_continuity_proof (f : C(X, Y)) (hi : Function.Injective f) (G : KComplex R Y)
    (hc : compactContinuity G) : compactContinuity (inverseK f hi G) := by
  intro K i
  let T : Set (KSet Y) := {N | ∃ L : KSet X, K.1 ⊆ interior L.1 ∧ N = imageK f L}
  obtain ⟨hne, hd, he⟩ := image_neighborhood_family f hi K
  have H := filtered_intersection_proof G hc T hne hd (imageK f K) he i
  constructor
  · intro a
    obtain ⟨N, ⟨L, hL, rfl⟩, hKL, b, hb⟩ := H.1 a
    exact ⟨L, hL, (imageK_subset_iff f hi K L).mp hKL, b, hb⟩
  · intro L hL hKL b hb
    obtain ⟨Q, ⟨M, hM, rfl⟩, hML, hzero⟩ :=
      H.2 (imageK f L) ⟨L, hL, rfl⟩ ((imageK_subset_iff f hi K L).mpr hKL) b hb
    exact ⟨M, hM, (imageK_subset_iff f hi M L).mp hML, hzero⟩

/-- Pardon, Definition A.3.6: the inverse image of a homotopy K-sheaf along an injective continuous
map is again a homotopy K-sheaf. -/
theorem inverse_hom_compact {R X Y : Type} [CommRing R] [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space X] [LocallyCompactSpace X] [T2Space Y] [LocallyCompactSpace Y]
    (f : C(X, Y)) (hi : Function.Injective f) (G : KComplex R Y) : InverseKStatement f hi G :=
  fun h => ⟨emptyDescent_inverseK f hi h.1, mvDescent_inverseK f hi h.2.1,
    inverse_continuity_proof f hi G h.2.2⟩

end ImplicitAtlas.Full.HA

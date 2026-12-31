import ImplicitAtlas.Specs.Full.HF.TrajDMUniqueSplit
import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajDMUnique.Inj.ThreeMarkMap
import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajDMUnique.Inj.SphereInj

/-!
# Existence and Uniqueness of the Canonical 3-Mark Stabilization Map

Proves `TrajDMUniqueSplit.ThreeMarkMapExistsUnique` by showing that `tripleMap M t` satisfies
`TrajDMUniqueSplit.IsThreeMarkMap M t` and is the unique map doing so (using
`riemannSphere_hol_inj_fix_three` on the median component).
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Filter
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.DM ImplicitAtlas.Full.AN
open ImplicitAtlas.Full.HF.TrajDMUniqueSplit

namespace ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajDMUnique.Inj

/-- Evaluation of `threeMarkMap` for a `TrajDMUniqueSplit.MarkTriple n`. -/
def tripleMap {n : ℕ} (M : MarkedCurve 0 n) (t : MarkTriple n) : M.curve.C → AN.RiemannSphere :=
  threeMarkMap M t.2.1 t.2.2.1 t.2.2.2

/-- The median component of a `MarkTriple n`. -/
def tripleMedian {n : ℕ} (M : MarkedCurve 0 n) (t : MarkTriple n) :
    ConnectedComponents M.curve.N :=
  markMedian M t.1.1 t.1.2.1 t.1.2.2

/-- The normalized sphere chart on the median component of `t`. -/
def tripleChart {n : ℕ} (M : MarkedCurve 0 n) (t : MarkTriple n) :
    (⟨compSet M.curve (tripleMedian M t), (isClopen_compSet M.curve _).2⟩ :
      TopologicalSpace.Opens M.curve.N) ≃ₘ^ω⟮𝓘(ℂ, ℂ), 𝓘(ℂ, ℂ)⟯ AN.RiemannSphere :=
  medianChart M t.2.1 t.2.2.1 t.2.2.2

/-- Evaluation of `tripleMap` on a mark via `tripleChart` and `specialPointOn`. -/
lemma tripleMap_mark_eq {n : ℕ} (M : MarkedCurve 0 n) (t : MarkTriple n) (m : Fin n) :
    tripleMap M t (M.mark m) =
      tripleChart M t
        ⟨specialPointOn (by simpa using M.genus_eq) (tripleMedian M t)
          (smoothLift (M.mark_not_mem_nodes m)),
          specialPointOn_mk (by simpa using M.genus_eq) _ _⟩ := by
  unfold tripleMap
  have h := threeMarkMap_comp_ν M t.2.1 t.2.2.1 t.2.2.2 (smoothLift (M.mark_not_mem_nodes m))
  rw [smoothLift_ν] at h
  exact h

/-- `tripleMap M t` satisfies the canonical predicate `IsThreeMarkMap M t`. -/
theorem tripleMap_isThreeMarkMap {n : ℕ} (M : MarkedCurve 0 n) (t : MarkTriple n) :
    IsThreeMarkMap M t (tripleMap M t) := by
  have hgen : M.curve.arithmeticGenus = 0 := by simpa using M.genus_eq
  have hcomp : tripleMap M t ∘ M.curve.ν = threeMarkLift M t.2.1 t.2.2.1 t.2.2.2 :=
    funext (threeMarkMap_comp_ν M t.2.1 t.2.2.1 t.2.2.2)
  have hconst_K : ∀ K' : ConnectedComponents M.curve.N, K' ≠ tripleMedian M t →
      ∀ x y : M.curve.N, ConnectedComponents.mk x = K' → ConnectedComponents.mk y = K' →
        tripleMap M t (M.curve.ν x) = tripleMap M t (M.curve.ν y) := by
    intro K' hK' x y hx hy
    have hx' : ConnectedComponents.mk x ≠ tripleMedian M t := hx ▸ hK'
    have hy' : ConnectedComponents.mk y ≠ tripleMedian M t := hy ▸ hK'
    unfold tripleMap
    rw [threeMarkMap_comp_ν, threeMarkMap_comp_ν,
      threeMarkLift_of_ne M t.2.1 t.2.2.1 t.2.2.2 hx',
      threeMarkLift_of_ne M t.2.1 t.2.2.1 t.2.2.2 hy']
    congr 1; apply Subtype.ext
    have hmem : ConnectedComponents.mk y ∈ side hgen (dir_mem_branchPoints hgen (Ne.symm hx')) := by
      rw [hy, ← hx]
      exact mem_side_dir hgen (Ne.symm hx')
    exact dir_unique hgen (Ne.symm hy') (dir_mem_branchPoints hgen (Ne.symm hx'))
      (dir_mk hgen (Ne.symm hx')) hmem
  refine ⟨threeMarkMap_continuous M t.2.1 t.2.2.1 t.2.2.2,
    by rw [hcomp]; exact threeMarkLift_holomorphic M t.2.1 t.2.2.1 t.2.2.2,
    threeMarkMap_mark_i M t.2.1 t.2.2.1 t.2.2.2,
    threeMarkMap_mark_j M t.2.1 t.2.2.1 t.2.2.2,
    threeMarkMap_mark_k M t.2.1 t.2.2.1 t.2.2.2,
    tripleMedian M t, ⟨?_, hconst_K⟩, ?_⟩
  · intro x hx y hy hxy
    have hx' : ConnectedComponents.mk x = tripleMedian M t := hx
    have hy' : ConnectedComponents.mk y = tripleMedian M t := hy
    change tripleMap M t (M.curve.ν x) = tripleMap M t (M.curve.ν y) at hxy
    unfold tripleMap at hxy
    rw [threeMarkMap_comp_ν, threeMarkMap_comp_ν,
      threeMarkLift_of_mem M t.2.1 t.2.2.1 t.2.2.2 hx',
      threeMarkLift_of_mem M t.2.1 t.2.2.1 t.2.2.2 hy'] at hxy
    exact congrArg Subtype.val ((medianChart M t.2.1 t.2.2.1 t.2.2.2).toEquiv.injective hxy)
  · intro K₁ ⟨hinj₁, _⟩
    by_contra hne
    obtain ⟨e⟩ := genus0_component_uniformization hgen K₁
    let x₀ := (e.symm (OnePoint.some 0)).1
    let x₁ := (e.symm (OnePoint.some 1)).1
    have hx₀ : ConnectedComponents.mk x₀ = K₁ := (e.symm (OnePoint.some 0)).2
    have hx₁ : ConnectedComponents.mk x₁ = K₁ := (e.symm (OnePoint.some 1)).2
    have heq : x₀ = x₁ := hinj₁ hx₀ hx₁ (hconst_K K₁ hne x₀ x₁ hx₀ hx₁)
    have h01 : (OnePoint.some (0 : ℂ) : AN.RiemannSphere) = OnePoint.some 1 :=
      e.symm.toEquiv.injective (Subtype.ext heq)
    exact zero_ne_one (OnePoint.coe_injective h01)

/-- Any map satisfying `IsThreeMarkMap M t` must equal `tripleMap M t`. -/
theorem eq_tripleMap_of_isThreeMarkMap {n : ℕ} (M : MarkedCurve 0 n) (t : MarkTriple n)
    {f : M.curve.C → AN.RiemannSphere} (hf : IsThreeMarkMap M t f) :
    f = tripleMap M t := by
  have hgen : M.curve.arithmeticGenus = 0 := by simpa using M.genus_eq
  rcases hf with ⟨_hcont, hhol, h0, h1, hinf, K, ⟨hinj, hconst⟩, _huniq⟩
  -- Step 1: On every half-tree `side hgen ha` attached to `a ∈ K`, `f ∘ ν` is constant with value `f (ν a)`.
  have hside_const : ∀ {a : M.curve.N} (ha : a ∈ M.curve.branchPoints),
      ConnectedComponents.mk a = K → ∀ x : M.curve.N,
        ConnectedComponents.mk x ∈ side hgen ha → f (M.curve.ν x) = f (M.curve.ν a) := by
    intro a ha haK
    let S : Set (ConnectedComponents M.curve.N) :=
      {K' | K' ∈ side hgen ha ∧ ∀ y : M.curve.N, ConnectedComponents.mk y = K' →
        f (M.curve.ν y) = f (M.curve.ν a)}
    have hpa_S : ConnectedComponents.mk (M.curve.partner a) ∈ S := by
      refine ⟨(side_spec hgen ha).2.1, fun y hy => ?_⟩
      have hne : ConnectedComponents.mk (M.curve.partner a) ≠ K := fun h =>
        (side_spec hgen ha).1 (haK.trans h.symm ▸ (side_spec hgen ha).2.1)
      exact (hconst _ hne y (M.curve.partner a) hy rfl).trans (congrArg f (M.curve.ν_partner a))
    have hsub : side hgen ha ⊆ S := by
      by_contra hnot
      rw [Set.not_subset] at hnot
      obtain ⟨K₀, hK₀_in, hK₀_not⟩ := hnot
      let D : Set (ConnectedComponents M.curve.N) := side hgen ha \ S
      have hDne : D.Nonempty := ⟨K₀, hK₀_in, hK₀_not⟩
      have hDcne : Dᶜ.Nonempty := ⟨ConnectedComponents.mk (M.curve.partner a), fun h => h.2 hpa_S⟩
      obtain ⟨u, hu_br, huD, hpuD⟩ := exists_node_crossing_cut M.curve D hDne hDcne
      have hpu_in : ConnectedComponents.mk (M.curve.partner u) ∈ side hgen ha := by
        by_contra hpu_not
        have hu_eq : u = M.curve.partner a := (side_spec hgen ha).2.2 u hu_br huD.1 hpu_not
        exact huD.2 (hu_eq ▸ hpa_S)
      have hpu_S : ConnectedComponents.mk (M.curve.partner u) ∈ S := by
        by_contra hpu_notS
        exact hpuD ⟨hpu_in, hpu_notS⟩
      have hu_S : ConnectedComponents.mk u ∈ S := by
        refine ⟨huD.1, fun y hy => ?_⟩
        have hne : ConnectedComponents.mk u ≠ K := fun h =>
          (side_spec hgen ha).1 (haK.trans h.symm ▸ huD.1)
        calc f (M.curve.ν y) = f (M.curve.ν u) := hconst _ hne y u hy rfl
          _ = f (M.curve.ν (M.curve.partner u)) := congrArg f (M.curve.ν_partner u).symm
          _ = f (M.curve.ν a) := hpu_S.2 (M.curve.partner u) rfl
      exact huD.2 hu_S
    intro x hx
    exact (hsub hx).2 x rfl
  -- Step 2: For every `z : M.curve.N`, `f (ν z) = f (ν (specialPointOn hgen K z))`.
  have hsp_eq : ∀ z : M.curve.N,
      f (M.curve.ν z) = f (M.curve.ν (specialPointOn hgen K z)) := by
    intro z
    by_cases hz : ConnectedComponents.mk z = K
    · rw [specialPointOn_of_eq hgen hz]
    · rw [specialPointOn_of_ne hgen hz]
      exact hside_const (dir_mem_branchPoints hgen (Ne.symm hz))
        (dir_mk hgen (Ne.symm hz)) z (mem_side_dir hgen (Ne.symm hz))
  -- Step 3: `K = tripleMedian M t` by `medianComp_unique`.
  have hK_eq : K = tripleMedian M t := by
    refine medianComp_unique hgen
      (ConnectedComponents.mk (smoothLift (M.mark_not_mem_nodes t.1.1)))
      (ConnectedComponents.mk (smoothLift (M.mark_not_mem_nodes t.1.2.1)))
      (ConnectedComponents.mk (smoothLift (M.mark_not_mem_nodes t.1.2.2)))
      K fun a ha haK h2 => ?_
    have hval : ∀ m : Fin n,
        ConnectedComponents.mk (smoothLift (M.mark_not_mem_nodes m)) ∈ side hgen ha →
        f (M.mark m) = f (M.curve.ν a) := fun m hm => by
      rw [← smoothLift_ν (M.mark_not_mem_nodes m)]
      exact hside_const ha haK _ hm
    rcases h2 with ⟨ha1, ha2⟩ | ⟨ha1, ha2⟩ | ⟨ha1, ha2⟩
    · have := (hval _ ha1).trans (hval _ ha2).symm
      rw [h0, h1] at this
      exact zero_ne_one (OnePoint.coe_injective this)
    · have := (hval _ ha1).trans (hval _ ha2).symm
      rw [h1, hinf] at this
      exact OnePoint.coe_ne_infty 1 this
    · have := (hval _ ha1).trans (hval _ ha2).symm
      rw [h0, hinf] at this
      exact OnePoint.coe_ne_infty 0 this
  -- Step 4: On `K = tripleMedian M t`, `g := f ∘ ν ∘ (tripleChart M t).symm` is an injective
  -- holomorphic self-map of `RiemannSphere` fixing `0, 1, ∞`, hence `g = id`.
  let g : AN.RiemannSphere → AN.RiemannSphere :=
    fun w => f (M.curve.ν ((tripleChart M t).symm w).1)
  have hg_hol : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω g :=
    hhol.comp (contMDiff_subtype_val.comp (tripleChart M t).symm.contMDiff)
  have hg_inj : Function.Injective g := by
    intro w₁ w₂ hgw
    have h1 : ConnectedComponents.mk ((tripleChart M t).symm w₁).1 = K :=
      ((tripleChart M t).symm w₁).2.trans hK_eq.symm
    have h2 : ConnectedComponents.mk ((tripleChart M t).symm w₂).1 = K :=
      ((tripleChart M t).symm w₂).2.trans hK_eq.symm
    exact (tripleChart M t).symm.toEquiv.injective (Subtype.ext (hinj h1 h2 hgw))
  have hg_mark : ∀ (m : Fin n) (w : AN.RiemannSphere),
      tripleChart M t ⟨specialPointOn hgen (tripleMedian M t)
        (smoothLift (M.mark_not_mem_nodes m)), specialPointOn_mk hgen _ _⟩ = w →
      g w = f (M.mark m) := by
    intro m w hw
    have hsym : (tripleChart M t).symm w =
        ⟨specialPointOn hgen (tripleMedian M t) (smoothLift (M.mark_not_mem_nodes m)),
          specialPointOn_mk hgen _ _⟩ := by
      rw [← hw, (tripleChart M t).symm_apply_apply]
    change f (M.curve.ν ((tripleChart M t).symm w).1) = f (M.mark m)
    rw [hsym, ← hK_eq, ← hsp_eq, smoothLift_ν]
  have hspec := medianChart_spec M t.2.1 t.2.2.1 t.2.2.2
  have hg0 : g (OnePoint.some 0) = OnePoint.some 0 := (hg_mark t.1.1 _ hspec.1).trans h0
  have hg1 : g (OnePoint.some 1) = OnePoint.some 1 := (hg_mark t.1.2.1 _ hspec.2.1).trans h1
  have hginf : g OnePoint.infty = OnePoint.infty := (hg_mark t.1.2.2 _ hspec.2.2).trans hinf
  have hgid : ∀ w, g w = w := riemannSphere_hol_inj_fix_three g hg_hol hg_inj hg0 hg1 hginf
  funext c
  obtain ⟨z, rfl⟩ := M.curve.ν_surjective c
  have hz_eq : tripleMap M t (M.curve.ν z) =
      tripleChart M t ⟨specialPointOn hgen (tripleMedian M t) z, specialPointOn_mk hgen _ _⟩ :=
    threeMarkMap_comp_ν M t.2.1 t.2.2.1 t.2.2.2 z
  rw [hz_eq, ← hgid (tripleChart M t ⟨specialPointOn hgen (tripleMedian M t) z, _⟩)]
  change f (M.curve.ν z) = f (M.curve.ν ((tripleChart M t).symm
    (tripleChart M t ⟨specialPointOn hgen (tripleMedian M t) z, _⟩)).1)
  rw [(tripleChart M t).symm_apply_apply, ← hK_eq]
  exact hsp_eq z

/-- Existence and uniqueness of the canonical 3-mark stabilization map. -/
theorem threeMarkMapExistsUnique : ThreeMarkMapExistsUnique :=
  fun _ _ M t => ⟨tripleMap M.val t, tripleMap_isThreeMarkMap M.val t,
    fun _ hf => eq_tripleMap_of_isThreeMarkMap M.val t hf⟩

/-- The canonical choice from `threeMarkMapExistsUnique` agrees with `tripleMap`. -/
lemma canonicalThreeMarkMap_eq {n : ℕ} (hn : 3 ≤ n) (M : DM.StableMarked 0 n) (t : MarkTriple n) :
    canonicalThreeMarkMap threeMarkMapExistsUnique hn M t = tripleMap M.val t :=
  (canonicalThreeMarkMap_eq_of_is threeMarkMapExistsUnique hn M t
    (tripleMap_isThreeMarkMap M.val t)).symm

/-- Isomorphism invariance of `tripleMap`, deduced directly from `IsThreeMarkMap.comp_iso`. -/
theorem tripleMap_iso_invariant {n : ℕ} {M₁ M₂ : MarkedCurve 0 n}
    (e : MarkedCurve.Iso M₁ M₂) (t : MarkTriple n) (z : M₁.curve.C) :
    tripleMap M₂ t (e.hom z) = tripleMap M₁ t z :=
  congrFun (eq_tripleMap_of_isThreeMarkMap M₁ t ((tripleMap_isThreeMarkMap M₂ t).comp_iso e)) z

end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajDMUnique.Inj

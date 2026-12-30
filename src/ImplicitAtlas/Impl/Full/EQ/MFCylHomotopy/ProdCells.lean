import ImplicitAtlas.Specs.Full.EQ.ManifoldFaces
import ImplicitAtlas.Impl.Full.EQ.MFChainOps.ProductOr
import ImplicitAtlas.Impl.Full.EQ.MFWellPosed.Proof
import ImplicitAtlas.Impl.Full.EQ.MFOtherFacet.Basic

/-!
# Products of PL manifolds with cells (`PLCellsData.prod`)

Proves that for any two members `M = Y.obj i` and `N = Y'.obj j` of MF-sets `Y` and `Y'`,
the product `M.prod N` satisfies `PLCellsData.IsPLCells`.
-/

noncomputable section

open Set Filter Topology Classical

namespace ImplicitAtlas.Full.EQ.MFCylHomotopy

open ImplicitAtlas.Full.EQ
open ImplicitAtlas.Full.EQ.MFChainOps
open ImplicitAtlas.Full.EQ.MFWellPosed.Product
open ImplicitAtlas.Full.EQ.MFWellPosed.Face
open ImplicitAtlas.Full.EQ.MFSquare.OtherFacetProof

/-! ### Coordinate concatenation as a homeomorphism and PL map -/
/-- Splitting `Euc (a + b)` back into `Euc a × Euc b`. -/
def splitEuc (a b : ℕ) : Euc (a + b) → Euc a × Euc b :=
  fun w => (fun i => w (Fin.castAdd b i), fun j => w (Fin.natAdd a j))

/-- `appendL a b` as a homeomorphism `Euc a × Euc b ≃ₜ Euc (a + b)`. -/
def appendHomeo (a b : ℕ) : (Euc a × Euc b) ≃ₜ Euc (a + b) where
  toFun := appendL a b
  invFun := splitEuc a b
  left_inv p := Prod.ext (funext fun i => Fin.append_left _ _ i)
    (funext fun j => Fin.append_right _ _ j)
  right_inv w := funext fun k => by
    induction k using Fin.addCases with
    | left i => simp [appendL, splitEuc, Fin.append_left]
    | right j => simp [appendL, splitEuc, Fin.append_right]
  continuous_toFun := continuous_pi fun k => by
    induction k using Fin.addCases with
    | left i =>
      simpa [appendL, Fin.append_left] using (continuous_apply i).comp continuous_fst
    | right j =>
      simpa [appendL, Fin.append_right] using (continuous_apply j).comp continuous_snd
  continuous_invFun := Continuous.prod_mk
    (continuous_pi fun i => continuous_apply (Fin.castAdd b i))
    (continuous_pi fun j => continuous_apply (Fin.natAdd a j))

@[simp] theorem appendHomeo_apply {a b : ℕ} (p : Euc a × Euc b) :
    appendHomeo a b p = Fin.append p.1 p.2 := rfl

theorem append_mem_cube_iff {k d : ℕ} (u : Euc k) (v : Euc d) :
    Fin.append u v ∈ cube (k + d) ↔ u ∈ cube k ∧ v ∈ cube d := by
  constructor
  · intro h
    refine ⟨⟨fun i => ?_, fun i => ?_⟩, ⟨fun j => ?_, fun j => ?_⟩⟩
    · simpa [Fin.append_left] using h.1 (Fin.castAdd d i)
    · simpa [Fin.append_left] using h.2 (Fin.castAdd d i)
    · simpa [Fin.append_right] using h.1 (Fin.natAdd k j)
    · simpa [Fin.append_right] using h.2 (Fin.natAdd k j)
  · rintro ⟨hu, hv⟩
    refine ⟨fun idx => ?_, fun idx => ?_⟩
    · induction idx using Fin.addCases with
      | left i => simpa [Fin.append_left] using hu.1 i
      | right j => simpa [Fin.append_right] using hv.1 j
    · induction idx using Fin.addCases with
      | left i => simpa [Fin.append_left] using hu.2 i
      | right j => simpa [Fin.append_right] using hv.2 j

theorem append_mem_openCube_iff {k d : ℕ} (u : Euc k) (v : Euc d) :
    Fin.append u v ∈ openCube (k + d) ↔ u ∈ openCube k ∧ v ∈ openCube d := by
  constructor
  · intro h
    refine ⟨fun i _ => ?_, fun j _ => ?_⟩
    · simpa [Fin.append_left] using h (Fin.castAdd d i) (mem_univ _)
    · simpa [Fin.append_right] using h (Fin.natAdd k j) (mem_univ _)
  · rintro ⟨hu, hv⟩ idx _
    induction idx using Fin.addCases with
    | left i => simpa [Fin.append_left] using hu i (mem_univ _)
    | right j => simpa [Fin.append_right] using hv j (mem_univ _)

/-- The product of two compact polyhedra under `appendL` is a compact polyhedron. -/
theorem isCompactPolyhedron_append {a b : ℕ} {A : Set (Euc a)} {B : Set (Euc b)}
    (hA : IsCompactPolyhedron A) (hB : IsCompactPolyhedron B) :
    IsCompactPolyhedron (appendL a b '' (A ×ˢ B)) := by
  obtain ⟨T₁, hT₁⟩ := hA
  obtain ⟨T₂, hT₂⟩ := hB
  have hhull : ∀ (σ : Finset (Euc a)) (τ : Finset (Euc b)),
      convexHull ℝ (((σ ×ˢ τ).image (appendL a b) : Finset (Euc (a + b))) : Set (Euc (a + b))) =
        appendL a b '' (convexHull ℝ (σ : Set (Euc a)) ×ˢ convexHull ℝ (τ : Set (Euc b))) := by
    intro σ τ
    rw [Finset.coe_image, Finset.coe_product, ← LinearMap.image_convexHull, convexHull_prod]
  refine ⟨(T₁ ×ˢ T₂).image fun q => (q.1 ×ˢ q.2).image (appendL a b), ?_⟩
  ext y
  simp only [mem_image, mem_prod, mem_iUnion, Finset.mem_image, Finset.mem_product, exists_prop]
  constructor
  · rintro ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩
    rw [hT₁] at hu; rw [hT₂] at hv
    simp only [mem_iUnion] at hu hv
    obtain ⟨σ, hσ, hu'⟩ := hu
    obtain ⟨τ, hτ, hv'⟩ := hv
    refine ⟨(σ ×ˢ τ).image (appendL a b), ⟨(σ, τ), ⟨hσ, hτ⟩, rfl⟩, ?_⟩
    rw [hhull]
    exact ⟨(u, v), ⟨hu', hv'⟩, rfl⟩
  · rintro ⟨ρ, ⟨⟨σ, τ⟩, ⟨hσ, hτ⟩, rfl⟩, hy⟩
    rw [hhull] at hy
    obtain ⟨⟨u, v⟩, ⟨hu', hv'⟩, rfl⟩ := hy
    refine ⟨(u, v), ⟨?_, ?_⟩, rfl⟩
    · rw [hT₁]; exact mem_biUnion hσ hu'
    · rw [hT₂]; exact mem_biUnion hτ hv'

/-- Product of two `PLEquiv`s from subsets into cubes. -/
def prodBallPLEquiv {a b k d : ℕ} {B₁ : Set (Euc a)} {B₂ : Set (Euc b)}
    (E₁ : PLEquiv (Subtype.val : B₁ → Euc a) (Subtype.val : cube k → Euc k))
    (E₂ : PLEquiv (Subtype.val : B₂ → Euc b) (Subtype.val : cube d → Euc d)) :
    PLEquiv (Subtype.val : (appendL a b '' (B₁ ×ˢ B₂)) → Euc (a + b))
      (Subtype.val : cube (k + d) → Euc (k + d)) := by
  let eDom : (B₁ × B₂) ≃ (appendL a b '' (B₁ ×ˢ B₂)) :=
    { toFun := fun p => ⟨Fin.append p.1.1 p.2.1, ⟨(p.1.1, p.2.1), ⟨p.1.2, p.2.2⟩, rfl⟩⟩
      invFun := fun y =>
        let p := (appendHomeo a b).symm y.1
        have hp : p ∈ B₁ ×ˢ B₂ := by
          obtain ⟨q, hq, hqy⟩ := y.2
          have : p = q := by
            change (appendHomeo a b).symm y.1 = q
            rw [← hqy]; exact (appendHomeo a b).symm_apply_apply q
          rwa [this]
        (⟨p.1, hp.1⟩, ⟨p.2, hp.2⟩)
      left_inv := fun p => by
        apply Prod.ext <;> apply Subtype.ext
        · exact funext fun i => Fin.append_left _ _ i
        · exact funext fun j => Fin.append_right _ _ j
      right_inv := fun y => by
        apply Subtype.ext
        exact (appendHomeo a b).apply_symm_apply y.1 }
  let eCube : (cube k × cube d) ≃ cube (k + d) :=
    { toFun := fun p => ⟨Fin.append p.1.1 p.2.1, (append_mem_cube_iff _ _).2 ⟨p.1.2, p.2.2⟩⟩
      invFun := fun w =>
        have hw : (splitEuc k d w.1).1 ∈ cube k ∧ (splitEuc k d w.1).2 ∈ cube d := by
          rw [← append_mem_cube_iff]
          have : Fin.append (splitEuc k d w.1).1 (splitEuc k d w.1).2 = w.1 :=
            (appendHomeo k d).apply_symm_apply w.1
          rw [this]
          exact w.2
        (⟨(splitEuc k d w.1).1, hw.1⟩, ⟨(splitEuc k d w.1).2, hw.2⟩)
      left_inv := fun p => by
        apply Prod.ext <;> apply Subtype.ext
        · exact funext fun i => Fin.append_left _ _ i
        · exact funext fun j => Fin.append_right _ _ j
      right_inv := fun w => by
        apply Subtype.ext
        exact (appendHomeo k d).apply_symm_apply w.1 }
  let Eprod := IsPLMap.prod E₁.pl E₂.pl
  let Eprod_symm := IsPLMap.prod E₁.pl_symm E₂.pl_symm
  refine
    { toEquiv := eDom.symm.trans ((Equiv.prodCongr E₁.toEquiv E₂.toEquiv).trans eCube)
      pl := ?_
      pl_symm := ?_ }
  · obtain ⟨T, hcov, hT⟩ := Eprod
    refine ⟨T, ?_, fun σ hσ => ?_⟩
    · rintro _ ⟨y, rfl⟩
      have hy : y.1 = Fin.append (eDom.symm y).1.1 (eDom.symm y).2.1 :=
        (congrArg Subtype.val (eDom.apply_symm_apply y)).symm
      rw [hy]
      exact hcov ⟨eDom.symm y, rfl⟩
    · obtain ⟨L, hL⟩ := hT σ hσ
      refine ⟨L, fun y hy => ?_⟩
      have hyeq : y.1 = Fin.append (eDom.symm y).1.1 (eDom.symm y).2.1 :=
        (congrArg Subtype.val (eDom.apply_symm_apply y)).symm
      have h1 := hL (eDom.symm y) (by dsimp only; rwa [← hyeq])
      dsimp only at h1 ⊢
      rwa [← hyeq] at h1
  · obtain ⟨T, hcov, hT⟩ := Eprod_symm
    refine ⟨T, ?_, fun σ hσ => ?_⟩
    · rintro _ ⟨w, rfl⟩
      have hw : w.1 = Fin.append (eCube.symm w).1.1 (eCube.symm w).2.1 :=
        (congrArg Subtype.val (eCube.apply_symm_apply w)).symm
      rw [hw]
      exact hcov ⟨eCube.symm w, rfl⟩
    · obtain ⟨L, hL⟩ := hT σ hσ
      refine ⟨L, fun w hw => ?_⟩
      have hweq : w.1 = Fin.append (eCube.symm w).1.1 (eCube.symm w).2.1 :=
        (congrArg Subtype.val (eCube.apply_symm_apply w)).symm
      have h1 := hL (eCube.symm w) (by dsimp only; rwa [← hweq])
      dsimp only at h1 ⊢
      rwa [← hweq] at h1

theorem prodBallPLEquiv_apply {a b k d : ℕ} {B₁ : Set (Euc a)} {B₂ : Set (Euc b)}
    (E₁ : PLEquiv (Subtype.val : B₁ → Euc a) (Subtype.val : cube k → Euc k))
    (E₂ : PLEquiv (Subtype.val : B₂ → Euc b) (Subtype.val : cube d → Euc d))
    (x₁ : B₁) (x₂ : B₂) (hmem : Fin.append x₁.1 x₂.1 ∈ appendL a b '' (B₁ ×ˢ B₂)) :
    ((prodBallPLEquiv E₁ E₂).toEquiv ⟨Fin.append x₁.1 x₂.1, hmem⟩).1 =
      Fin.append (E₁.toEquiv x₁).1 (E₂.toEquiv x₂).1 := by
  dsimp only [prodBallPLEquiv, Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map]
  have h1 : (splitEuc a b (Fin.append x₁.1 x₂.1)).1 = x₁.1 :=
    funext fun i => Fin.append_left _ _ i
  have h2 : (splitEuc a b (Fin.append x₁.1 x₂.1)).2 = x₂.1 :=
    funext fun j => Fin.append_right _ _ j
  have hs1 : (⟨(splitEuc a b (Fin.append x₁.1 x₂.1)).1, h1.symm ▸ x₁.2⟩ : B₁) = x₁ :=
    Subtype.ext h1
  have hs2 : (⟨(splitEuc a b (Fin.append x₁.1 x₂.1)).2, h2.symm ▸ x₂.2⟩ : B₂) = x₂ :=
    Subtype.ext h2
  exact congrArg₂ Fin.append
    (congrArg (fun z => (E₁.toEquiv z).1) hs1)
    (congrArg (fun z => (E₂.toEquiv z).1) hs2)

theorem isPLBall_append {a b k d : ℕ} {B₁ : Set (Euc a)} {B₂ : Set (Euc b)}
    (h₁ : IsPLBall k B₁) (h₂ : IsPLBall d B₂) :
    IsPLBall (k + d) (appendL a b '' (B₁ ×ˢ B₂)) := by
  obtain ⟨hp₁, ⟨E₁⟩⟩ := h₁
  obtain ⟨hp₂, ⟨E₂⟩⟩ := h₂
  exact ⟨isCompactPolyhedron_append hp₁ hp₂, ⟨prodBallPLEquiv E₁ E₂⟩⟩

theorem append_mem_nhdsWithin {a b : ℕ} {A B₁ : Set (Euc a)} {B B₂ : Set (Euc b)}
    {u : Euc a} {v : Euc b} (h₁ : B₁ ∈ 𝓝[A] u) (h₂ : B₂ ∈ 𝓝[B] v) :
    appendL a b '' (B₁ ×ˢ B₂) ∈ 𝓝[appendL a b '' (A ×ˢ B)] (Fin.append u v) := by
  obtain ⟨Ω₁, hΩ₁, huΩ₁, hsub₁⟩ := mem_nhdsWithin.1 h₁
  obtain ⟨Ω₂, hΩ₂, hvΩ₂, hsub₂⟩ := mem_nhdsWithin.1 h₂
  refine mem_nhdsWithin.2 ⟨(appendHomeo a b).symm ⁻¹' (Ω₁ ×ˢ Ω₂),
    (hΩ₁.prod hΩ₂).preimage (appendHomeo a b).symm.continuous, ?_, ?_⟩
  · change (appendHomeo a b).symm (appendHomeo a b (u, v)) ∈ Ω₁ ×ˢ Ω₂
    rw [(appendHomeo a b).symm_apply_apply]
    exact ⟨huΩ₁, hvΩ₂⟩
  · rintro w ⟨hwΩ, ⟨⟨u', v'⟩, ⟨hu', hv'⟩, rfl⟩⟩
    have hmem : (u', v') ∈ Ω₁ ×ˢ Ω₂ := by
      have hsymm : (appendHomeo a b).symm (appendL a b (u', v')) = (u', v') :=
        (appendHomeo a b).symm_apply_apply (u', v')
      have hw' : (appendHomeo a b).symm (appendL a b (u', v')) ∈ Ω₁ ×ˢ Ω₂ := hwΩ
      rwa [hsymm] at hw'
    exact ⟨(u', v'), ⟨hsub₁ ⟨hmem.1, hu'⟩, hsub₂ ⟨hmem.2, hv'⟩⟩, rfl⟩

/-- The product of two compact PL manifolds with boundary under `appendL` is a compact PL manifold
with boundary. -/
theorem isPLManifold_append {a b k d : ℕ} {A : Set (Euc a)} {B : Set (Euc b)}
    (hA : IsPLManifold k A) (hB : IsPLManifold d B) :
    IsPLManifold (k + d) (appendL a b '' (A ×ˢ B)) := by
  refine ⟨isCompactPolyhedron_append hA.1 hB.1, ?_⟩
  rintro _ ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩
  obtain ⟨B₁, hB₁A, hB₁n, hB₁b⟩ := hA.2 u hu
  obtain ⟨B₂, hB₂B, hB₂n, hB₂b⟩ := hB.2 v hv
  refine ⟨appendL a b '' (B₁ ×ˢ B₂),
    image_mono (prod_mono hB₁A hB₂B),
    append_mem_nhdsWithin hB₁n hB₂n,
    isPLBall_append hB₁b hB₂b⟩

/-- `PLEquiv` between `M'.carrier` and `M.emb '' M.closedFace s` from `IsFaceIdentification`. -/
def facePLEquiv {M M' : PLCellsData} (hM : Function.Injective M.emb)
    {s : M.S} {incl : M'.space → M.space} {σ : M'.S → M.S}
    (hf : IsFaceIdentification M M' s incl σ) :
    PLEquiv M'.emb (Subtype.val : (M.emb '' M.closedFace s) → Euc M.amb) := by
  have hinj := hf.1
  have hrange := hf.2.1
  let f : M'.space → (M.emb '' M.closedFace s) :=
    fun x => ⟨M.emb (incl x), ⟨incl x, hrange ▸ mem_range_self x, rfl⟩⟩
  have hf_bij : Function.Bijective f := by
    refine ⟨fun x₁ x₂ h => hinj (hM (congrArg Subtype.val h)), fun y => ?_⟩
    obtain ⟨z, hz, hzy⟩ := y.2
    rw [← hrange] at hz
    obtain ⟨x, rfl⟩ := hz
    exact ⟨x, Subtype.ext hzy⟩
  let e : M'.space ≃ (M.emb '' M.closedFace s) := Equiv.ofBijective f hf_bij
  refine { toEquiv := e, pl := hf.2.2.2.2.2.1, pl_symm := ?_ }
  obtain ⟨g, hg_inv, hpl_bwd⟩ := hf.2.2.2.2.2.2
  obtain ⟨T, hcov, hT⟩ := hpl_bwd
  refine ⟨T, ?_, fun τ hτ => ?_⟩
  · rintro _ ⟨y, rfl⟩
    obtain ⟨z, hz, hzy⟩ := y.2
    exact hcov ⟨⟨z, hz⟩, hzy⟩
  · obtain ⟨L, hL⟩ := hT τ hτ
    refine ⟨L, fun y hy => ?_⟩
    have hyeq : y.1 = M.emb (incl (e.symm y)) :=
      (congrArg Subtype.val (e.apply_symm_apply y)).symm
    have hmem : incl (e.symm y) ∈ M.closedFace s :=
      hrange.subset (mem_range_self _)
    have h1 := hL ⟨incl (e.symm y), hmem⟩ (by dsimp only; rwa [← hyeq])
    dsimp only at h1 ⊢
    rw [hg_inv, ← hyeq] at h1
    exact h1

/-- Dummy `PLCellsData` whose carrier is an arbitrary subset `P ⊆ Euc N`. -/
def subsetPLCellsData {N : ℕ} (P : Set (Euc N)) : PLCellsData where
  amb := N
  space := P
  emb := Subtype.val
  S := PUnit
  order := inferInstance
  strat := fun _ => PUnit.unit
  dim := fun _ => 0
  top := PUnit.unit

theorem subsetPLCellsData_carrier {N : ℕ} (P : Set (Euc N)) :
    (subsetPLCellsData P).carrier = P := Subtype.range_val

/-- The product of two members of MF-sets is a PL manifold with cells (`IsPLCells`). -/
theorem isPLCells_prod_mf {I J : Type} (Y : MFSet I) (Y' : MFSet J) (i : I) (j : J) :
    ((Y.toFaceIndex.obj i).prod (Y'.toFaceIndex.obj j)).IsPLCells := by
  set M := Y.toFaceIndex.obj i
  set N := Y'.toFaceIndex.obj j
  have hM : M.IsPLCells := Y.valid.1 i
  have hN : N.IsPLCells := Y'.valid.1 j
  haveI : Finite M.S := hM.2.1
  haveI : Finite N.S := hN.2.1
  refine ⟨prod_emb_injective hM.1 hN.1, inferInstance, ?_, ?_, ?_⟩
  · intro p
    have hset : {x : (M.prod N).space | p ≤ (M.prod N).strat x} =
        {x : M.space | p.1 ≤ M.strat x} ×ˢ {y : N.space | p.2 ≤ N.strat y} := by
      ext ⟨x, y⟩; rfl
    rw [hset]
    change @IsOpen (M.space × N.space) (M.prod N).topology _
    rw [prod_topology_eq]
    exact (hM.2.2.1 p.1).prod (hN.2.2.1 p.2)
  · intro p
    exact ⟨hM.2.2.2.1 p.1, hN.2.2.2.1 p.2⟩
  · rintro ⟨s, t⟩
    set A := M.emb '' M.closedFace s
    set B := N.emb '' N.closedFace t
    have hP : (M.prod N).emb '' (M.prod N).closedFace (s, t) = appendL M.amb N.amb '' (A ×ˢ B) := by
      ext y
      simp only [mem_image, mem_prod, PLCellsData.closedFace, mem_setOf_eq, Prod.mk_le_mk]
      constructor
      · rintro ⟨⟨x₁, x₂⟩, ⟨hx₁, hx₂⟩, rfl⟩
        exact ⟨(M.emb x₁, N.emb x₂), ⟨⟨x₁, hx₁, rfl⟩, ⟨x₂, hx₂, rfl⟩⟩, rfl⟩
      · rintro ⟨⟨u, v⟩, ⟨⟨x₁, hx₁, rfl⟩, ⟨x₂, hx₂, rfl⟩⟩, rfl⟩
        exact ⟨(x₁, x₂), ⟨hx₁, hx₂⟩, rfl⟩
    rw [hP]
    obtain ⟨hA_conn, -, hA_man, hA_int⟩ := hM.2.2.2.2 s
    obtain ⟨hB_conn, -, hB_man, hB_int⟩ := hN.2.2.2.2 t
    refine ⟨?_, ?_, isPLManifold_append hA_man hB_man, ?_⟩
    · exact (hA_conn.prod hB_conn).image _ (appendHomeo M.amb N.amb).continuous.continuousOn
    · -- Nonempty orientation via `ProductOrientationWellPosed` on the child cells + `transport`
      set Mc := Y.toFaceIndex.obj (Y.toFaceIndex.child i s)
      set Nc := Y'.toFaceIndex.obj (Y'.toFaceIndex.child j t)
      have hMc : Mc.IsPLCells := Y.valid.1 (Y.toFaceIndex.child i s)
      have hNc : Nc.IsPLCells := Y'.valid.1 (Y'.toFaceIndex.child j t)
      have hMc_top : Mc.emb '' Mc.closedFace Mc.top = Mc.carrier := by
        have : Mc.closedFace Mc.top = univ := eq_univ_of_forall fun x => hMc.2.2.2.1 _
        rw [this, image_univ]; rfl
      have hNc_top : Nc.emb '' Nc.closedFace Nc.top = Nc.carrier := by
        have : Nc.closedFace Nc.top = univ := eq_univ_of_forall fun x => hNc.2.2.2.1 _
        rw [this, image_univ]; rfl
      obtain ⟨o₁⟩ := hMc_top ▸ (hMc.2.2.2.2 Mc.top).2.1
      obtain ⟨o₂⟩ := hNc_top ▸ (hNc.2.2.2.2 Nc.top).2.1
      obtain ⟨o, -, -⟩ := MFWellPosed.proved.2 Mc Nc hMc hNc o₁ o₂
      let E₁ := facePLEquiv hM.1 (Y.valid.2 i s)
      let E₂ := facePLEquiv hN.1 (Y'.valid.2 j t)
      let eAB : (A × B) ≃ (appendL M.amb N.amb '' (A ×ˢ B)) :=
        { toFun := fun p => ⟨Fin.append p.1.1 p.2.1, ⟨(p.1.1, p.2.1), ⟨p.1.2, p.2.2⟩, rfl⟩⟩
          invFun := fun y =>
            let p := (appendHomeo M.amb N.amb).symm y.1
            have hp : p ∈ A ×ˢ B := by
              obtain ⟨q, hq, hqy⟩ := y.2
              have : p = q := by
                change (appendHomeo M.amb N.amb).symm y.1 = q
                rw [← hqy]; exact (appendHomeo M.amb N.amb).symm_apply_apply q
              rwa [this]
            (⟨p.1, hp.1⟩, ⟨p.2, hp.2⟩)
          left_inv := fun p => by
            apply Prod.ext <;> apply Subtype.ext
            · exact funext fun idx => Fin.append_left _ _ idx
            · exact funext fun idx => Fin.append_right _ _ idx
          right_inv := fun y => by
            apply Subtype.ext; exact (appendHomeo M.amb N.amb).apply_symm_apply y.1 }
      let Eprod : PLEquiv (Mc.prod Nc).emb
          (subsetPLCellsData (appendL M.amb N.amb '' (A ×ˢ B))).emb :=
        { toEquiv := (Equiv.prodCongr E₁.toEquiv E₂.toEquiv).trans eAB
          pl := IsPLMap.prod E₁.pl E₂.pl
          pl_symm := by
            obtain ⟨T, hcov, hT⟩ := IsPLMap.prod E₁.pl_symm E₂.pl_symm
            refine ⟨T, ?_, fun τ hτ => ?_⟩
            · rintro _ ⟨y, rfl⟩
              have hy : y.1 = Fin.append (eAB.symm y).1.1 (eAB.symm y).2.1 :=
                (congrArg Subtype.val (eAB.apply_symm_apply y)).symm
              change y.1 ∈ _
              rw [hy]; exact hcov ⟨eAB.symm y, rfl⟩
            · obtain ⟨L, hL⟩ := hT τ hτ
              refine ⟨L, fun y hy' => ?_⟩
              have hy : y.1 = Fin.append (eAB.symm y).1.1 (eAB.symm y).2.1 :=
                (congrArg Subtype.val (eAB.apply_symm_apply y)).symm
              have h1 := hL (eAB.symm y) (by dsimp only; rwa [← hy])
              dsimp only at h1 ⊢
              change Fin.append (Mc.emb (E₁.toEquiv.symm (eAB.symm y).1))
                (Nc.emb (E₂.toEquiv.symm (eAB.symm y).2)) = L y.1
              rwa [← hy] at h1 }
      have ho' : Orientation (subsetPLCellsData (appendL M.amb N.amb '' (A ×ˢ B))).carrier :=
        transport Eprod (prod_emb_injective hMc.1 hNc.1) Subtype.val_injective o
      rw [subsetPLCellsData_carrier] at ho'
      exact ⟨ho'⟩
    · intro x
      constructor
      · rintro ⟨hx_cf, hx_int⟩
        have hx₁ : x.1 ∈ M.closedFace s := hx_cf.1
        have hx₂ : x.2 ∈ N.closedFace t := hx_cf.2
        obtain ⟨B₁, hB₁A, hB₁n, hB₁b⟩ := hA_man.2 (M.emb x.1) (mem_image_of_mem _ hx₁)
        obtain ⟨B₂, hB₂B, hB₂n, hB₂b⟩ := hB_man.2 (N.emb x.2) (mem_image_of_mem _ hx₂)
        obtain ⟨hp₁, ⟨E₁⟩⟩ := hB₁b
        obtain ⟨hp₂, ⟨E₂⟩⟩ := hB₂b
        have hx₁B : M.emb x.1 ∈ B₁ := mem_of_mem_nhdsWithin (mem_image_of_mem _ hx₁) hB₁n
        have hx₂B : N.emb x.2 ∈ B₂ := mem_of_mem_nhdsWithin (mem_image_of_mem _ hx₂) hB₂n
        have hdom_nhd : appendL M.amb N.amb '' (B₁ ×ˢ B₂) ∈
            𝓝[appendL M.amb N.amb '' (A ×ˢ B)] ((M.prod N).emb x) :=
          append_mem_nhdsWithin hB₁n hB₂n
        let c : BallChart (appendL M.amb N.amb '' (A ×ˢ B)) :=
          { k := M.dim s + N.dim t
            dom := appendL M.amb N.amb '' (B₁ ×ˢ B₂)
            dom_subset := image_mono (prod_mono hB₁A hB₂B)
            dom_ball := isPLBall_append ⟨hp₁, ⟨E₁⟩⟩ ⟨hp₂, ⟨E₂⟩⟩
            exists_nhd := ⟨(M.prod N).emb x,
              ⟨(M.emb x.1, N.emb x.2), ⟨mem_image_of_mem _ hx₁, mem_image_of_mem _ hx₂⟩, rfl⟩,
              hdom_nhd⟩
            toCube := prodBallPLEquiv E₁ E₂ }
        have hopen := chart_open_of_interior hx_int c rfl hdom_nhd
        have hmem : (M.prod N).emb x ∈ c.dom :=
          ⟨(M.emb x.1, N.emb x.2), ⟨hx₁B, hx₂B⟩, rfl⟩
        have hcc : cc c rfl ((M.prod N).emb x) =
            Fin.append (E₁.toEquiv ⟨M.emb x.1, hx₁B⟩).1 (E₂.toEquiv ⟨N.emb x.2, hx₂B⟩).1 := by
          have h1 : cc c rfl ((M.prod N).emb x) = (c.toCube.toEquiv ⟨(M.prod N).emb x, hmem⟩).1 :=
            cmap_of_mem c hmem
          rw [h1]
          exact prodBallPLEquiv_apply E₁ E₂ ⟨M.emb x.1, hx₁B⟩ ⟨N.emb x.2, hx₂B⟩ hmem
        rw [hcc, append_mem_openCube_iff] at hopen
        have hint₁ : IsPLInteriorPoint (M.dim s) A (M.emb x.1) :=
          ⟨B₁, hB₁A, hB₁n, ⟨hp₁, ⟨E₁⟩⟩, hx₁B, E₁, fun i => hopen.1 i (mem_univ _)⟩
        have hint₂ : IsPLInteriorPoint (N.dim t) B (N.emb x.2) :=
          ⟨B₂, hB₂B, hB₂n, ⟨hp₂, ⟨E₂⟩⟩, hx₂B, E₂, fun j => hopen.2 j (mem_univ _)⟩
        exact Prod.ext ((hA_int x.1).1 ⟨hx₁, hint₁⟩) ((hB_int x.2).1 ⟨hx₂, hint₂⟩)
      · intro hstrat
        have h₁ : M.strat x.1 = s := congrArg Prod.fst hstrat
        have h₂ : N.strat x.2 = t := congrArg Prod.snd hstrat
        obtain ⟨hx₁, B₁, hB₁A, hB₁n, hB₁b, hx₁B, E₁, hE₁⟩ := (hA_int x.1).2 h₁
        obtain ⟨hx₂, B₂, hB₂B, hB₂n, hB₂b, hx₂B, E₂, hE₂⟩ := (hB_int x.2).2 h₂
        refine ⟨⟨hx₁, hx₂⟩, appendL M.amb N.amb '' (B₁ ×ˢ B₂),
          image_mono (prod_mono hB₁A hB₂B),
          append_mem_nhdsWithin hB₁n hB₂n,
          isPLBall_append hB₁b hB₂b,
          ⟨(M.emb x.1, N.emb x.2), ⟨hx₁B, hx₂B⟩, rfl⟩,
          prodBallPLEquiv E₁ E₂, fun idx => ?_⟩
        have hmem : (M.prod N).emb x ∈ appendL M.amb N.amb '' (B₁ ×ˢ B₂) :=
          ⟨(M.emb x.1, N.emb x.2), ⟨hx₁B, hx₂B⟩, rfl⟩
        have happ := prodBallPLEquiv_apply E₁ E₂ ⟨M.emb x.1, hx₁B⟩ ⟨N.emb x.2, hx₂B⟩ hmem
        have hopen : Fin.append (E₁.toEquiv ⟨M.emb x.1, hx₁B⟩).1 (E₂.toEquiv ⟨N.emb x.2, hx₂B⟩).1 ∈
            openCube (M.dim s + N.dim t) :=
          (append_mem_openCube_iff _ _).2 ⟨fun i _ => hE₁ i, fun j _ => hE₂ j⟩
        rw [happ]
        exact hopen idx (mem_univ _)

end ImplicitAtlas.Full.EQ.MFCylHomotopy

end

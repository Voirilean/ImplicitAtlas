import ImplicitAtlas.Specs.Full.HA.OpenCechSupports
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.SheafImages.OrdinaryCochainPullback
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.SheafImages.SupportedCochainPullback

/-!
# Pardon A.4.6: the pullbacks on ordinary and compactly supported Čech cohomology

The cochain maps `pullbackCochain` and `compactPullbackCochain` preserve cocycles and
coboundaries and commute with refinements (and, for compact supports, with enlargement of the
support). Hence the ambient maps of the direct limits send cocycles to cocycles and relations
to relations.
-/

open CategoryTheory TopologicalSpace Opposite
open scoped Topology DirectSum

noncomputable section
namespace ImplicitAtlas.Full.XP.SheafImages
open ImplicitAtlas.Full.HA

section Ordinary

variable {R X Y : Type} [CommRing R] [TopologicalSpace X] [TopologicalSpace Y]
variable (f : C(X, Y)) (F : OpenModule R X)

theorem pullbackCochain_cocycle (V : OpenCechCover Y) (p : ℕ)
    {z : CechCochains (directOpen f F) V p} (hz : z ∈ cechCocycles (directOpen f F) V p) :
    pullbackCochain f F V p z ∈ cechCocycles F (V.comap f) p := by
  refine ⟨pullbackCochain_alt f F V p z hz.1, LinearMap.mem_ker.2 ?_⟩
  rw [pullbackCochain_d, LinearMap.mem_ker.1 hz.2, map_zero]

theorem pullbackCochain_coboundary (V : OpenCechCover Y) :
    ∀ (p : ℕ) (z : CechCochains (directOpen f F) V p),
      z ∈ cechCoboundaries (directOpen f F) V p →
        pullbackCochain f F V p z ∈ cechCoboundaries F (V.comap f) p
  | 0, z, hz => by
    rw [(Submodule.mem_bot R).1 hz, map_zero]
    exact zero_mem _
  | p + 1, z, hz => by
    obtain ⟨a, ha, rfl⟩ := hz
    exact ⟨pullbackCochain f F V p a, pullbackCochain_alt f F V p a ha,
      pullbackCochain_d f F V p a⟩

open Classical in
theorem pullbackAmbient_lof (p : ℕ) (V : OpenCechCover Y)
    (z : CechCochains (directOpen f F) V p) :
    pullbackAmbient f F p (DirectSum.lof R (OpenCechCover Y)
        (fun V => CechCochains (directOpen f F) V p) V z) =
      DirectSum.lof R (OpenCechCover X) (fun V => CechCochains F V p) (V.comap f)
        (pullbackCochain f F V p z) := by
  unfold pullbackAmbient
  erw [DirectSum.toModule_lof]
  rfl

end Ordinary

theorem cech_pullback {R X Y : Type} [CommRing R] [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space X] [LocallyCompactSpace X] [T2Space Y] [LocallyCompactSpace Y]
    (f : C(X, Y)) (F : OpenModule R X) : PullbackStatement f F := by
  classical
  intro _ p
  have hZ : cechZ Set.univ (directOpen f F) p ≤
      (cechZ Set.univ F p).comap (pullbackAmbient f F p) := by
    refine iSup₂_le fun V _ => Submodule.map_le_iff_le_comap.2 fun z hz => ?_
    simp only [SetLike.mem_coe, Submodule.mem_comap]
    erw [pullbackAmbient_lof]
    exact Submodule.mem_iSup_of_mem (V.comap f) (Submodule.mem_iSup_of_mem (Set.mem_univ _)
      (Submodule.mem_map_of_mem (pullbackCochain_cocycle f F V p hz)))
  have hB : cechRel Set.univ (directOpen f F) p ≤
      (cechRel Set.univ F p).comap (pullbackAmbient f F p) := by
    refine sup_le (iSup₂_le fun V _ => Submodule.map_le_iff_le_comap.2 fun z hz => ?_)
      (Submodule.span_le.2 ?_)
    · simp only [SetLike.mem_coe, Submodule.mem_comap]
      erw [pullbackAmbient_lof]
      exact Submodule.mem_sup_left (Submodule.mem_iSup_of_mem (V.comap f)
        (Submodule.mem_iSup_of_mem (Set.mem_univ _)
          (Submodule.mem_map_of_mem (pullbackCochain_coboundary f F V p z hz))))
    · rintro _ ⟨V, W, _, _, g, z, hz, rfl⟩
      simp only [SetLike.mem_coe, Submodule.mem_comap]
      erw [map_sub, pullbackAmbient_lof, pullbackAmbient_lof, pullbackCochain_refine]
      exact Submodule.mem_sup_right (Submodule.subset_span
        ⟨V.comap f, W.comap f, Set.mem_univ _, Set.mem_univ _, pullbackCoverRefinement f g,
          pullbackCochain f F V p z, pullbackCochain_cocycle f F V p hz, rfl⟩)
  exact ⟨fun z hz => hZ hz, fun b hb => hB hb⟩

section Compact

variable {R X Y : Type} [CommRing R] [TopologicalSpace X] [TopologicalSpace Y]
variable [T2Space X] [T2Space Y]
variable (f : C(X, Y)) (hf : ∀ L : KSet Y, IsCompact (f ⁻¹' L.1)) (F : OpenModule R X)

theorem compactPullbackCochain_cocycle (K : KSet Y) (V : OpenCechCover Y) (p : ℕ)
    {z : CechCochains (supportedModule (directOpen f F) K) V p}
    (hz : z ∈ cechCocycles (supportedModule (directOpen f F) K) V p) :
    compactPullbackCochain f hf F K V p z ∈
      cechCocycles (supportedModule F (preK f hf K)) (V.comap f) p := by
  refine ⟨compactPullbackCochain_alt f hf F K V p z hz.1, LinearMap.mem_ker.2 ?_⟩
  rw [compactPullbackCochain_d, LinearMap.mem_ker.1 hz.2, map_zero]

theorem compactPullbackCochain_coboundary (K : KSet Y) (V : OpenCechCover Y) :
    ∀ (p : ℕ) (z : CechCochains (supportedModule (directOpen f F) K) V p),
      z ∈ cechCoboundaries (supportedModule (directOpen f F) K) V p →
        compactPullbackCochain f hf F K V p z ∈
          cechCoboundaries (supportedModule F (preK f hf K)) (V.comap f) p
  | 0, z, hz => by
    rw [(Submodule.mem_bot R).1 hz, map_zero]
    exact zero_mem _
  | p + 1, z, hz => by
    obtain ⟨a, ha, rfl⟩ := hz
    exact ⟨compactPullbackCochain f hf F K V p a, compactPullbackCochain_alt f hf F K V p a ha,
      compactPullbackCochain_d f hf F K V p a⟩

open Classical in
theorem compactPullbackAmbient_lof (p : ℕ) (K : KSet Y) (V : OpenCechCover Y)
    (z : CechCochains (supportedModule (directOpen f F) K) V p) :
    compactPullbackAmbient f hf F p (DirectSum.lof R (KSet Y × OpenCechCover Y)
        (fun KV => CechCochains (supportedModule (directOpen f F) KV.1) KV.2 p) (K, V) z) =
      DirectSum.lof R (KSet X × OpenCechCover X)
        (fun KV => CechCochains (supportedModule F KV.1) KV.2 p) (preK f hf K, V.comap f)
        (compactPullbackCochain f hf F K V p z) := by
  unfold compactPullbackAmbient
  erw [DirectSum.toModule_lof]
  rfl

end Compact

theorem cech_compact_pullback {R X Y : Type} [CommRing R] [TopologicalSpace X]
    [TopologicalSpace Y] [T2Space X] [LocallyCompactSpace X] [T2Space Y] [LocallyCompactSpace Y]
    (f : C(X, Y)) (hf : ∀ L : KSet Y, IsCompact (f ⁻¹' L.1)) (F : OpenModule R X) :
    CompactPullbackStatement (f := f) (hf := hf) (F := F) := by
  classical
  intro _ p
  have hZ : compactCechZ (directOpen f F) p ≤
      (compactCechZ F p).comap (compactPullbackAmbient f hf F p) := by
    refine iSup_le fun KV => Submodule.map_le_iff_le_comap.2 fun z hz => ?_
    simp only [SetLike.mem_coe, Submodule.mem_comap]
    erw [compactPullbackAmbient_lof]
    exact Submodule.mem_iSup_of_mem (preK f hf KV.1, KV.2.comap f)
      (Submodule.mem_map_of_mem (compactPullbackCochain_cocycle f hf F KV.1 KV.2 p hz))
  have hB : compactCechRel (directOpen f F) p ≤
      (compactCechRel F p).comap (compactPullbackAmbient f hf F p) := by
    refine sup_le (iSup_le fun KV => Submodule.map_le_iff_le_comap.2 fun z hz => ?_)
      (Submodule.span_le.2 ?_)
    · simp only [SetLike.mem_coe, Submodule.mem_comap]
      erw [compactPullbackAmbient_lof]
      exact Submodule.mem_sup_left (Submodule.mem_iSup_of_mem (preK f hf KV.1, KV.2.comap f)
        (Submodule.mem_map_of_mem
          (compactPullbackCochain_coboundary f hf F KV.1 KV.2 p z hz)))
    · rintro _ (⟨K, V, W, g, z, hz, rfl⟩ | ⟨K, L, h, V, z, hz, rfl⟩)
      · simp only [SetLike.mem_coe, Submodule.mem_comap]
        erw [map_sub, compactPullbackAmbient_lof, compactPullbackAmbient_lof,
          compactPullbackCochain_refine]
        exact Submodule.mem_sup_right (Submodule.subset_span (Or.inl
          ⟨preK f hf K, V.comap f, W.comap f, pullbackCoverRefinement f g,
            compactPullbackCochain f hf F K V p z,
            compactPullbackCochain_cocycle f hf F K V p hz, rfl⟩))
      · simp only [SetLike.mem_coe, Submodule.mem_comap]
        erw [map_sub, compactPullbackAmbient_lof, compactPullbackAmbient_lof,
          compactPullbackCochain_support]
        exact Submodule.mem_sup_right (Submodule.subset_span (Or.inr
          ⟨preK f hf K, preK f hf L, Set.preimage_mono h, V.comap f,
            compactPullbackCochain f hf F K V p z,
            compactPullbackCochain_cocycle f hf F K V p hz, rfl⟩))
  exact ⟨fun z hz => hZ hz, fun b hb => hB hb⟩

end ImplicitAtlas.Full.XP.SheafImages

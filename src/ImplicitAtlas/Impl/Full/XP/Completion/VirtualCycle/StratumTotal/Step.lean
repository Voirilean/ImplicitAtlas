import ImplicitAtlas.Impl.Full.GA.ReliefStalk.Model
import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.StratumTotal.Points

/-! Crossing from a boundary stratum into the interior: if `∂z = ε z₁` near a boundary point
and `z₁` generates the local homology of the boundary there, then `z` generates the local
homology at some nearby interior point. -/

open CategoryTheory TopologicalSpace Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.GA ImplicitAtlas.Full.HA ImplicitAtlas.Full.HA.SmallChains
open ImplicitAtlas.Full.HA.Impl.LocalExcision ImplicitAtlas.Full.HA.PointHomology
open ImplicitAtlas.Full.GA.Impl.ReliefStalk
noncomputable section
namespace ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.StratumTotal
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 1000000

variable {R : Type} [CommRing R]

theorem gen_unit_smul {M : Type} [AddCommGroup M] [Module R M] {a : M} {ε : R} (hε : IsUnit ε)
    (ha : Gen (R := R) a) : Gen (R := R) (ε • a) := by
  obtain ⟨u, rfl⟩ := hε
  intro b
  obtain ⟨r, hr⟩ := ha b
  refine ⟨r * (u⁻¹ : Rˣ), ?_⟩
  rw [smul_smul, mul_assoc, Units.inv_mul, mul_one, hr]

theorem isUnit_of_gen_smul {M : Type} [AddCommGroup M] [Module R M] {a : M}
    (ha : Function.Bijective (fun r : R => r • a)) {r : R} (hg : Gen (R := R) (r • a)) :
    IsUnit r := by
  obtain ⟨s, hs⟩ := hg a
  have h : (fun t : R => t • a) (s * r) = (fun t : R => t • a) 1 := by
    change (s * r) • a = (1 : R) • a
    rw [mul_smul, hs, one_smul]
  exact isUnit_of_mul_eq_one r s (by rw [mul_comm]; exact ha.1 h)

theorem gen_of_bijective_smul {M : Type} [AddCommGroup M] [Module R M] {a : M}
    (ha : Function.Bijective (fun r : R => r • a)) : Gen (R := R) a := ha.2

theorem dd_push_step {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X,Y)) (n : ℕ)
    (c : singularChain R X n) :
    (((singularFunctor R).obj (TopCat.of Y)).d n (n-1)).hom (push R n f c) =
      push R (n-1) f ((((singularFunctor R).obj (TopCat.of X)).d n (n-1)).hom c) :=
  ConcreteCategory.congr_hom
    (((singularFunctor R).map (X := TopCat.of X) (Y := TopCat.of Y) f).comm n (n-1)) c

/-- Local homology classes transfer along a map which is an open embedding near the point. -/
theorem excision_gen {M1 B : Type} [TopologicalSpace M1] [T2Space M1] [TopologicalSpace B]
    [T2Space B] (f : C(M1, B)) (hf : Function.Injective f) (U : Set M1) (hU : IsOpen U)
    (hg : IsOpenEmbedding (fun u : U => f u.1)) (w : M1) (hw : w ∈ U) (m : ℕ)
    (z : singularChain R M1 m) (hz : Rel R ({w}ᶜ : Set M1) m z)
    (hgen : Gen (R := R) (cl R ({w}ᶜ : Set M1) m z)) :
    Rel R ({f w}ᶜ : Set B) m (push R m f z) ∧
      Gen (R := R) (cl R ({f w}ᶜ : Set B) m (push R m f z)) := by
  haveI : T1Space M1 := T2Space.t1Space
  haveI : T1Space B := T2Space.t1Space
  let j : C(U, M1) := ⟨Subtype.val, continuous_subtype_val⟩
  let g : C(U, B) := f.comp j
  have hj : IsOpenEmbedding j := hU.isOpenEmbedding_subtypeVal
  have hfm : Set.MapsTo f ({w}ᶜ : Set M1) ({f w}ᶜ : Set B) := fun p hp h =>
    hp (hf (Set.mem_singleton_iff.mp h))
  have hjm : Set.MapsTo j (j ⁻¹' ({w}ᶜ : Set M1)) ({w}ᶜ : Set M1) := fun p hp => hp
  have hgm : Set.MapsTo g (j ⁻¹' ({w}ᶜ : Set M1)) ({f w}ᶜ : Set B) := fun p hp => hfm hp
  have b1 := emb_bij (R := R) j hj {w} isClosed_singleton
    (Set.singleton_subset_iff.mpr ⟨⟨w, hw⟩, rfl⟩) (j ⁻¹' ({w}ᶜ : Set M1)) rfl hjm m
  have hA : j ⁻¹' ({w}ᶜ : Set M1) = g ⁻¹' ({f w}ᶜ : Set B) := by
    ext p
    exact ⟨fun h => hgm h, fun h e => h (congrArg f (Set.mem_singleton_iff.mp e))⟩
  have b2 := emb_bij (R := R) g hg {f w} isClosed_singleton
    (Set.singleton_subset_iff.mpr ⟨⟨w, hw⟩, rfl⟩) (j ⁻¹' ({w}ᶜ : Set M1)) hA hgm m
  obtain ⟨c, hc⟩ := b1.2 (cl R ({w}ᶜ : Set M1) m z)
  have gc : Gen (R := R) c := gen_of_map _ b1.1 (hc ▸ hgen)
  have h := pm_cl (R := R) f hfm hz
  refine ⟨h.1, ?_⟩
  have e : pm ({w}ᶜ : Set M1) ({f w}ᶜ : Set B) f hfm m
      (pm (j ⁻¹' ({w}ᶜ : Set M1)) ({w}ᶜ : Set M1) j hjm m c) =
      pm (R := R) (j ⁻¹' ({w}ᶜ : Set M1)) ({f w}ᶜ : Set B) g hgm m c := by
    rw [pm_comp]
  rw [← h.2, ← hc, e]
  exact gen_map _ b2.2 gc

/-- One step from a boundary stratum into the interior. -/
theorem boundary_step {M : Type} [TopologicalSpace M] [T2Space M] (B : Set M) (hB : IsClosed B)
    (m : ℕ) (χ : PartialHomeomorph M (Half m))
    (hχ : ∀ p ∈ χ.source, p ∈ B ↔ (χ p).1.1 = 0)
    {M1 : Type} [TopologicalSpace M1] [T2Space M1] (f : C(M1, ↥B)) (hf : Function.Injective f)
    (U : Set M1) (hU : IsOpen U) (hg : IsOpenEmbedding (fun u : U => f u.1))
    (w : M1) (hwU : w ∈ U) (hwχ : (f w).1 ∈ χ.source) (N : Opens M) (hwN : (f w).1 ∈ N)
    (z1 : singularChain R M1 m) (z : singularChain R M (m+1)) (ε : R) (hε : IsUnit ε)
    (h1 : (((singularFunctor R).obj (TopCat.of M1)).d m (m-1)).hom z1 ∈
      supp R {p : M1 | (f p).1 ∉ N} (m-1))
    (h2 : (((singularFunctor R).obj (TopCat.of M)).d (m+1) m).hom z +
      push R m ((jB B).comp f) (ε • z1) ∈ supp R ((N : Set M))ᶜ m)
    (hz1 : Rel R ({w}ᶜ : Set M1) m z1) (hgen : Gen (R := R) (cl R ({w}ᶜ : Set M1) m z1)) :
    ∃ y ∈ N, y ∉ B ∧ Rel R ({y}ᶜ : Set M) (m+1) z ∧
      Gen (R := R) (cl R ({y}ᶜ : Set M) (m+1) z) := by
  obtain ⟨D⟩ := exists_datum R hB m χ hχ (f w) hwχ N hwN
  let a' : singularChain R ↥B (m+1-1) := push R m f (ε • z1)
  have data : Data (R := R) (m+1) (N : Set M) a' z := by
    refine ⟨(rel_iff_dd (R := R) (m+1-1) _ _).2 ?_, ?_⟩
    · change (((singularFunctor R).obj (TopCat.of ↥B)).d m (m-1)).hom (push R m f (ε • z1)) ∈ _
      rw [dd_push_step, map_smul, map_smul]
      refine Submodule.smul_mem _ _ (push_supp f ?_ h1)
      intro p hp
      exact hp
    · change (((singularFunctor R).obj (TopCat.of M)).d (m+1) m).hom z +
        push R m (jB B) (push R m f (ε • z1)) ∈ supp R ((N : Set M))ᶜ m
      rw [← push_comp]
      exact h2
  obtain ⟨r, hI, hBd⟩ := D.main N a' z data D.hKN
  have hwK : (f w).1 ∈ D.K := D.hWK D.hzW
  have e1 := hBd (f w) hwK
  obtain ⟨hrel, hg'⟩ := excision_gen f hf U hU hg w hwU m z1 hz1 hgen
  have e2 : cl R ({f w}ᶜ : Set ↥B) m (push R m f (ε • z1)) =
      ε • cl R ({f w}ᶜ : Set ↥B) m (push R m f z1) := by
    rw [map_smul, cl_smul ε hrel]
  have gr : Gen (R := R) (r • cl R ({f w}ᶜ : Set ↥B) (m+1-1) D.a) := by
    have g' : Gen (R := R) (ε • cl R ({f w}ᶜ : Set ↥B) m (push R m f z1)) := gen_unit_smul hε hg'
    rw [← e2] at g'
    change Gen (R := R) (cl R ({f w}ᶜ : Set ↥B) (m+1-1) a') at g'
    rwa [e1] at g'
  have hr : IsUnit r := isUnit_of_gen_smul (D.genB (f w) D.hzW) gr
  obtain ⟨y, hyW, hyB⟩ := D.hne
  have hyK : y ∈ D.K := D.hWK hyW
  refine ⟨y, D.hKN hyK, hyB, data_relI data y (D.hKN hyK) hyB, ?_⟩
  rw [hI y hyK hyB]
  exact gen_unit_smul hr (gen_of_bijective_smul (D.genI y hyW hyB))

end ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.StratumTotal
end

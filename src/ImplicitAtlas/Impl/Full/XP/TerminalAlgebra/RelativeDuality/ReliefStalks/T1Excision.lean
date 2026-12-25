import ImplicitAtlas.Specs.Full.HA.RelativeDuality
import ImplicitAtlas.Impl.Full.HA.SmallChains.Main
import ImplicitAtlas.Impl.Full.HA.LocalExcision.Basic

/-!
# Excision for point local homology in T1 spaces

The excision proof of `LocalExcision/Basic` only uses that singletons are closed
(`T1Space`), not Hausdorffness.  We need this form for charted spaces that are not
assumed Hausdorff.
-/

open CategoryTheory CategoryTheory.Limits
open ImplicitAtlas.Full.HA ImplicitAtlas.Full.HA.SmallChains
open ImplicitAtlas.Full.HA.Impl.LocalExcision

noncomputable section
set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 1600000

namespace ImplicitAtlas.Full.XP.ReliefStalks

variable {R : Type} [CommRing R]

/-- Excision for point local homology in T1 spaces. -/
def PointExcisionT1 (R : Type) [CommRing R] : Prop :=
  ∀ (Z : Type) [TopologicalSpace Z] [T1Space Z] (U : Set Z), IsOpen U →
    ∀ (z : Z) (hz : z ∈ U) (n : ℕ), Function.Bijective (pointInclusion R U z hz n)

/-- **Excision for point local homology** (Pardon A.6.2). -/
theorem pointExcisionT1 (R : Type) [CommRing R] : PointExcisionT1 R := by
  intro Z _ _ U hU z hz n
  let z' : U := ⟨z, hz⟩
  let A : Set Z := {z}ᶜ
  let A' : Set U := {z'}ᶜ
  have hf : Set.MapsTo (incl U) A' A := fun _ h he => h (Subtype.ext he)
  change Function.Bijective (HomologicalComplex.homologyMap (pairMap R A' A (incl U) hf) n)
  have hA : (Subtype.val ⁻¹' A : Set U) = A' := by
    ext x
    exact ⟨fun h he => h (congrArg Subtype.val he), fun h he => h (Subtype.ext he)⟩
  -- the open cover
  let 𝒰 : Bool → Set Z := fun k => bif k then U else A
  have hopen : ∀ k, IsOpen (𝒰 k) := by
    intro k
    cases k
    · exact isOpen_compl_singleton
    · exact hU
  have hcov : ∀ x : Z, ∃ k, x ∈ 𝒰 k := by
    intro x
    by_cases h : x = z
    · exact ⟨true, h ▸ hz⟩
    · exact ⟨false, h⟩
  let Small (m : ℕ) : Submodule R (singularChain R Z m) :=
    Submodule.span R {y : singularChain R Z m | ∃ σ : C(stdSimplex m, Z),
      (∃ k, Set.range σ ⊆ 𝒰 k) ∧ y = Finsupp.single σ (1 : R)}
  have hsmall (m : ℕ) (k : Bool) : supp R (𝒰 k) m ≤ Small m :=
    supp_le_of_single R _ fun σ hσ => Submodule.subset_span ⟨σ, ⟨k, hσ⟩, rfl⟩
  have hU' (m : ℕ) (e : singularChain R U m) : push R m (incl U) e ∈ Small m :=
    hsmall m true (push_mem_supp R U m e)
  have hdecomp (m : ℕ) (s : singularChain R Z m) (hs : s ∈ Small m) :
      ∃ e : singularChain R U m, ∃ t ∈ supp R A m, s = push R m (incl U) e + t := by
    have hle : Small m ≤ LinearMap.range (push R m (incl U)) ⊔ supp R A m := by
      refine Submodule.span_le.mpr ?_
      rintro y ⟨σ, ⟨k, hk⟩, rfl⟩
      cases k
      · exact Submodule.mem_sup_right (single_mem_supp R hk 1)
      · exact Submodule.mem_sup_left (supp_le_range R U m (single_mem_supp R hk 1))
    obtain ⟨y, ⟨e, rfl⟩, t, ht, h⟩ := Submodule.mem_sup.mp (hle hs)
    exact ⟨e, t, ht, h.symm⟩
  -- the map on relative chains
  have hφ (m : ℕ) (e : singularChain R U m) :
      (pairMap R A' A (incl U) hf).f m ((singularPairProj R A').f m e) =
        (singularPairProj R A).f m (push R m (incl U) e) :=
    congrArg (fun g : (singularFunctor R).obj (TopCat.of ↥U) ⟶ singularPair R A => g.f m e)
      (pairMap_proj R A' A (incl U) hf)
  apply homology_bijective
  · intro y hy
    obtain ⟨c, rfl⟩ := proj_surjective R A n y
    cases n with
    | zero =>
      have hc : c ∈ Small 0 := by
        refine chain_induction R 0 (P := fun c => c ∈ Small 0) (zero_mem _)
          (fun x y hx hy => add_mem hx hy) (fun σ r => ?_) c
        rw [single_eq_smul]
        refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
        obtain ⟨k, hk⟩ := hcov (σ (Classical.choice (show Nonempty (Pt 0) from
          ⟨⟨fun _ => 1, by
            change (∑ _j : Fin 1, (1 : NNReal)) = 1
            simp⟩⟩)))
        refine ⟨σ, ⟨k, ?_⟩, rfl⟩
        rintro x ⟨t, rfl⟩
        rw [point_zero t]
        exact hk
      obtain ⟨e, t, ht, rfl⟩ := hdecomp 0 c hc
      refine ⟨(singularPairProj R A').f 0 e, ?_, 0, ?_⟩
      · have h0 : (singularPair R A').d 0 ((ComplexShape.down ℕ).next 0) = 0 :=
          (singularPair R A').shape _ _ (by simp)
        rw [h0]
        rfl
      · rw [map_zero, hφ, map_add, (proj_eq_zero R A 0 t).mpr ht, add_zero, sub_self]
    | succ m =>
      have hnext : (ComplexShape.down ℕ).next (m+1) = m := ChainComplex.next_nat_succ m
      rw [hnext] at hy ⊢
      rw [proj_d, proj_eq_zero] at hy
      obtain ⟨s, hs, b, hc⟩ := smallSimplices_boundary R Z Bool 𝒰 hopen hcov m c
        (hsmall m false hy)
      change c = s + bd R (m+1) b at hc
      obtain ⟨e, t, ht, hs'⟩ := hdecomp (m+1) s hs
      refine ⟨(singularPairProj R A').f (m+1) e, ?_, (singularPairProj R A).f (m+2) b, ?_⟩
      · rw [proj_d, proj_eq_zero, ← hA]
        apply supp_reflect
        rw [← push_bd]
        have e1 : push R (m+1) (incl U) e = c - bd R (m+1) b - t := by
          rw [hc, hs']; abel
        rw [e1, map_sub, map_sub, bd_bd, sub_zero]
        exact sub_mem hy (bd_mem_supp R ht)
      · rw [proj_d, hφ, ← map_sub]
        have e1 : c - push R (m+1) (incl U) e = bd R (m+1) b + t := by
          rw [hc, hs']; abel
        rw [e1, map_add, (proj_eq_zero R A (m+1) t).mpr ht, add_zero]
  · intro x _ hw
    obtain ⟨e, rfl⟩ := proj_surjective R A' n x
    obtain ⟨w, hw⟩ := hw
    obtain ⟨b, rfl⟩ := proj_surjective R A (n+1) w
    rw [proj_d, hφ, ← sub_eq_zero, ← map_sub, proj_eq_zero] at hw
    have hb : bd R n b ∈ Small n := by
      have e1 : bd R n b = push R n (incl U) e + (bd R n b - push R n (incl U) e) := by abel
      rw [e1]
      exact add_mem (hU' n e) (hsmall n false hw)
    obtain ⟨s, hs, b', hb'⟩ := smallSimplices_boundary R Z Bool 𝒰 hopen hcov n b hb
    change b = s + bd R (n+1) b' at hb'
    obtain ⟨f, r, hr, hs'⟩ := hdecomp (n+1) s hs
    refine ⟨(singularPairProj R A').f (n+1) f, ?_⟩
    rw [proj_d, ← sub_eq_zero, ← map_sub, proj_eq_zero, ← hA]
    apply supp_reflect
    have e1 : bd R n b = push R n (incl U) (bd R n f) + bd R n r := by
      rw [hb', map_add, bd_bd, add_zero, hs', map_add, push_bd]
    have e2 : push R n (incl U) (bd R n f - e) =
        (bd R n b - push R n (incl U) e) - bd R n r := by
      rw [map_sub, e1]; abel
    rw [e2]
    exact sub_mem hw (bd_mem_supp R hr)



/-! ## Charted spaces over a T1 model are T1 -/

instance t1SpaceEuclideanHalfSpace (n : ℕ) [NeZero n] : T1Space (EuclideanHalfSpace n) :=
  Subtype.t1Space

lemma t1Space_of_chartedSpace (n : ℕ) [NeZero n] (M : Type*) [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace n) M] : T1Space M where
  t1 y := by
    rw [← isOpen_compl_iff]
    rw [isOpen_iff_forall_mem_open]
    intro x hx
    have hxy : x ≠ y := fun h => hx (h ▸ rfl)
    let e := chartAt (EuclideanHalfSpace n) x
    have hxsrc : x ∈ e.source := mem_chart_source _ x
    by_cases hy : y ∈ e.source
    · refine ⟨e.source ∩ e ⁻¹' (e.target \ {e y}), ?_, ?_, ⟨hxsrc, ?_⟩⟩
      · intro z hz
        intro hzy
        have hzy' : z = y := Set.mem_singleton_iff.mp hzy
        exact hz.2.2 (by simp [hzy'])
      · apply e.continuousOn.isOpen_inter_preimage e.open_source
        exact e.open_target.inter isOpen_compl_singleton
      · exact ⟨e.map_source hxsrc, fun h => hxy (e.injOn hxsrc hy h)⟩
    · refine ⟨e.source, ?_, e.open_source, hxsrc⟩
      intro z hz hzy
      exact hy (hzy ▸ hz)

/-! ## Transport of local homology along a chart in T1 spaces -/

def pointTransportT1 {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [T1Space X] [T1Space Y] (h : PointExcisionT1 R)
    (e : PartialHomeomorph X Y) (x : X) (hx : x ∈ e.source) (n : ℕ) :
    pointH R x n ≃ₗ[R] pointH R (e x) n :=
  ((LinearEquiv.ofBijective _ (h X e.source e.open_source x hx n)).symm.trans
    (pointHomeomorph R e.toHomeomorphSourceTarget ⟨x,hx⟩ n)).trans
    (LinearEquiv.ofBijective _ (h Y e.target e.open_target (e x) (e.map_source hx) n))

/-- An isomorphism of `ModuleCat` from a linear equivalence of local homology modules. -/
def isoOfPointLinearEquiv {X : Type} [TopologicalSpace X] (x : X) (k : ℕ)
    {M N : ModuleCat.{0} R} (e : pointH R x k ≃ₗ[R] ↥N) :
    pointH R x k ≅ N :=
  ⟨ModuleCat.ofHom (e : pointH R x k →ₗ[R] ↥N), ModuleCat.ofHom (e.symm : ↥N →ₗ[R] pointH R x k),
    by apply ModuleCat.hom_ext; apply LinearMap.ext; intro z; exact e.symm_apply_apply z,
    by apply ModuleCat.hom_ext; apply LinearMap.ext; intro z; exact e.apply_symm_apply z⟩

lemma subsingleton_of_linearEquiv {M N : Type*} [AddCommGroup M] [AddCommGroup N]
    [Module R M] [Module R N] (e : M ≃ₗ[R] N) [Subsingleton M] : Subsingleton N :=
  ⟨fun a b => e.symm.injective (Subsingleton.elim _ _)⟩

end ImplicitAtlas.Full.XP.ReliefStalks
end

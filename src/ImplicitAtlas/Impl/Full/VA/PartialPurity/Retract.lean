import ImplicitAtlas.Impl.Full.VA.BoundaryPartial.Boundary
import ImplicitAtlas.Impl.Full.VA.BoundaryPartial.Cone

/-!
# Retracts of compact-support presheaves

Purity is inherited by retracts. A twisted fixed complex, for a finite group of
invertible order acting on chains with a free rank one coefficient line, is a
retract of the untwisted chains (the retraction averages over the group).
-/

open CategoryTheory TopologicalSpace
open scoped TensorProduct
noncomputable section

namespace ImplicitAtlas.Full.VA.PartialPurity

open ImplicitAtlas.Full

section Retracts

variable {R X : Type} [CommRing R] [TopologicalSpace X]

/-- `F` is a retract of `G` as presheaves of complexes on compacta. -/
structure KRetract (F G : HA.KComplex R X) where
  i : HA.KArrow F G
  r : HA.KArrow G F
  ri : ∀ K, i.app K ≫ r.app K = 𝟙 (F.obj K)

namespace KRetract

variable {F G : HA.KComplex R X} (h : KRetract F G)

include h

theorem ri_apply (K : KSet X) (n : ℤ) (x : (F.obj K).X n) :
    (h.r.app K).f n ((h.i.app K).f n x) = x := by
  have := congrArg (fun φ : F.obj K ⟶ F.obj K => (φ.f n).hom x) (h.ri K)
  exact this

theorem i_d (K : KSet X) (m n : ℤ) (x : (F.obj K).X m) :
    (G.obj K).d m n ((h.i.app K).f m x) = (h.i.app K).f n ((F.obj K).d m n x) := by
  have := congrArg (fun φ : (F.obj K).X m ⟶ (G.obj K).X n => φ.hom x) ((h.i.app K).comm m n)
  exact this

theorem r_d (K : KSet X) (m n : ℤ) (x : (G.obj K).X m) :
    (F.obj K).d m n ((h.r.app K).f m x) = (h.r.app K).f n ((G.obj K).d m n x) := by
  have := congrArg (fun φ : (G.obj K).X m ⟶ (F.obj K).X n => φ.hom x) ((h.r.app K).comm m n)
  exact this

theorem i_res (K L : KSet X) (s : L.1 ⊆ K.1) (n : ℤ) (x : (F.obj K).X n) :
    (G.res K L s).f n ((h.i.app K).f n x) = (h.i.app L).f n ((F.res K L s).f n x) := by
  have := congrArg (fun φ : F.obj K ⟶ G.obj L => (φ.f n).hom x) (h.i.naturality K L s)
  exact this.symm

theorem r_res (K L : KSet X) (s : L.1 ⊆ K.1) (n : ℤ) (x : (G.obj K).X n) :
    (F.res K L s).f n ((h.r.app K).f n x) = (h.r.app L).f n ((G.res K L s).f n x) := by
  have := congrArg (fun φ : G.obj K ⟶ F.obj L => (φ.f n).hom x) (h.r.naturality K L s)
  exact this.symm

theorem acyclic (K : KSet X) (hG : HA.Acyclic (G.obj K)) : HA.Acyclic (F.obj K) := by
  intro q z hz
  obtain ⟨y, hy⟩ := hG q ((h.i.app K).f q z) (by rw [h.i_d, hz, map_zero])
  refine ⟨(h.r.app K).f (q - 1) y, ?_⟩
  rw [h.r_d, hy, h.ri_apply]

theorem mv (hG : HA.mvDescent G) : HA.mvDescent F := by
  intro A B U I hU hI ha hb ia ib n z a b t hz hza hzb ht
  obtain ⟨y, u, v, w, h1, h2, h3, h4⟩ := hG A B U I hU hI ha hb ia ib n
    ((h.i.app U).f n z) ((h.i.app A).f (n - 1) a) ((h.i.app B).f (n - 1) b)
    ((h.i.app I).f (n - 2) t) (by rw [h.i_d, hz, map_zero])
    (by rw [h.i_res, hza, h.i_d]) (by rw [h.i_res, hzb, h.i_d])
    (by rw [h.i_res, h.i_res, h.i_d, ← map_sub, ← map_add, ht, map_zero])
  refine ⟨(h.r.app U).f (n - 1) y, (h.r.app A).f (n - 2) u, (h.r.app B).f (n - 2) v,
    (h.r.app I).f (n - 3) w, ?_, ?_, ?_, ?_⟩
  · rw [h.r_d, h1, h.ri_apply]
  · rw [h.r_res, h.r_d, ← map_sub, h2, h.ri_apply]
  · rw [h.r_res, h.r_d, ← map_sub, h3, h.ri_apply]
  · rw [h.r_res, h.r_res, h.r_d, ← map_sub, ← map_add, h4, h.ri_apply]

theorem ri_homology (K : KSet X) (i : ℤ) (x : (F.obj K).homology i) :
    HomologicalComplex.homologyMap (h.r.app K) i
      (HomologicalComplex.homologyMap (h.i.app K) i x) = x := by
  have e : HomologicalComplex.homologyMap (h.i.app K) i ≫
      HomologicalComplex.homologyMap (h.r.app K) i = 𝟙 _ := by
    rw [← HomologicalComplex.homologyMap_comp, h.ri, HomologicalComplex.homologyMap_id]
  have := congrArg (fun φ : (F.obj K).homology i ⟶ (F.obj K).homology i => φ.hom x) e
  exact this

theorem i_resH (K L : KSet X) (s : L.1 ⊆ K.1) (i : ℤ) (x : (F.obj K).homology i) :
    HA.resH G i K L s (HomologicalComplex.homologyMap (h.i.app K) i x) =
      HomologicalComplex.homologyMap (h.i.app L) i (HA.resH F i K L s x) := by
  have e : HomologicalComplex.homologyMap (h.i.app K) i ≫ HA.resH G i K L s =
      HA.resH F i K L s ≫ HomologicalComplex.homologyMap (h.i.app L) i := by
    unfold HA.resH
    rw [← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_comp,
      h.i.naturality]
  have := congrArg (fun φ : (F.obj K).homology i ⟶ (G.obj L).homology i => φ.hom x) e
  exact this

theorem r_resH (K L : KSet X) (s : L.1 ⊆ K.1) (i : ℤ) (x : (G.obj K).homology i) :
    HA.resH F i K L s (HomologicalComplex.homologyMap (h.r.app K) i x) =
      HomologicalComplex.homologyMap (h.r.app L) i (HA.resH G i K L s x) := by
  have e : HomologicalComplex.homologyMap (h.r.app K) i ≫ HA.resH F i K L s =
      HA.resH G i K L s ≫ HomologicalComplex.homologyMap (h.r.app L) i := by
    unfold HA.resH
    rw [← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_comp,
      h.r.naturality]
  have := congrArg (fun φ : (G.obj K).homology i ⟶ (F.obj L).homology i => φ.hom x) e
  exact this

theorem compact (hG : HA.compactContinuity G) : HA.compactContinuity F := by
  intro K i
  constructor
  · intro a
    obtain ⟨L, hL, hKL, b, hb⟩ := (hG K i).1 (HomologicalComplex.homologyMap (h.i.app K) i a)
    refine ⟨L, hL, hKL, HomologicalComplex.homologyMap (h.r.app L) i b, ?_⟩
    rw [h.r_resH, hb, h.ri_homology]
  · intro L hL hKL b hb
    obtain ⟨M, hM, hML, hb'⟩ := (hG K i).2 L hL hKL
      (HomologicalComplex.homologyMap (h.i.app L) i b) (by rw [h.i_resH, hb, map_zero])
    refine ⟨M, hM, hML, ?_⟩
    rw [h.i_resH] at hb'
    have := congrArg (HomologicalComplex.homologyMap (h.r.app M) i) hb'
    rwa [h.ri_homology, map_zero] at this

theorem subsingleton (K : KSet X) (i : ℤ) (hG : Subsingleton ((G.obj K).homology i)) :
    Subsingleton ((F.obj K).homology i) :=
  ⟨fun x y => by
    rw [← h.ri_homology K i x, ← h.ri_homology K i y,
      Subsingleton.elim (HomologicalComplex.homologyMap (h.i.app K) i x)
        (HomologicalComplex.homologyMap (h.i.app K) i y)]⟩

theorem pureK (hG : HA.pureK G) : HA.pureK F := by
  obtain ⟨⟨h1, h2, h3⟩, h4, h5⟩ := hG
  refine ⟨⟨h.acyclic _ h1, h.mv h2, h.compact h3⟩, fun x i hi => ?_, fun x => ?_⟩
  · exact h.subsingleton _ i (h4 x i hi)
  · obtain ⟨U, N, hU, hx, hUN⟩ := h5 x
    exact ⟨U, N, hU, hx, fun K hK i hi => h.subsingleton K i (hUN K hK i hi)⟩

/-- Composition of retracts. -/
def trans {H : HA.KComplex R X} (h' : KRetract G H) : KRetract F H where
  i := HA.KArrow.comp h.i h'.i
  r := HA.KArrow.comp h'.r h.r
  ri K := by
    show (h.i.app K ≫ h'.i.app K) ≫ (h'.r.app K ≫ h.r.app K) = 𝟙 _
    rw [Category.assoc, ← Category.assoc (h'.i.app K), h'.ri, Category.id_comp, h.ri]

end KRetract

/-- Retracts of the two ends of a commutative square give a retract of the cones. -/
def KRetract.cone {F G H L : HA.KComplex R X} (u : HA.KArrow F G) (v : HA.KArrow H L)
    (h1 : KRetract F H) (h2 : KRetract G L)
    (hi : ∀ K, h1.i.app K ≫ v.app K = u.app K ≫ h2.i.app K)
    (hr : ∀ K, h1.r.app K ≫ u.app K = v.app K ≫ h2.r.app K) :
    KRetract (HA.kCone u) (HA.kCone v) where
  i := BoundaryPartial.square u v h1.i h2.i hi
  r := BoundaryPartial.square v u h1.r h2.r hr
  ri K := by
    apply HomologicalComplex.hom_ext
    intro n
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    rintro ⟨x, y⟩
    exact Prod.ext (h1.ri_apply K (n + 1) x) (h2.ri_apply K n y)

end Retracts

section Average

variable (R : Type) [CommRing R]

/-- `M ⊗ Λ* ≅ M` for a line `Λ*` with a chosen trivialization. -/
def untwist {Λ : Type} [AddCommGroup Λ] [Module R Λ] (θ : Λ ≃ₗ[R] R)
    (M : Type) [AddCommGroup M] [Module R M] : M ⊗[R] Λ ≃ₗ[R] M :=
  (TensorProduct.congr (LinearEquiv.refl R M) θ).trans (TensorProduct.rid R M)

theorem untwist_map {Λ : Type} [AddCommGroup Λ] [Module R Λ] (θ : Λ ≃ₗ[R] R)
    {M N : Type} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] (g : M →ₗ[R] N)
    (z : M ⊗[R] Λ) :
    untwist R θ N (TensorProduct.map g LinearMap.id z) = g (untwist R θ M z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul x y => simp [untwist]
  | add x y hx hy => simp only [map_add, hx, hy]

theorem untwist_symm_map {Λ : Type} [AddCommGroup Λ] [Module R Λ] (θ : Λ ≃ₗ[R] R)
    {M N : Type} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] (g : M →ₗ[R] N)
    (y : M) :
    TensorProduct.map g LinearMap.id ((untwist R θ M).symm y) = (untwist R θ N).symm (g y) := by
  apply (untwist R θ N).injective
  rw [untwist_map, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]

variable {ι : Type} [DecidableEq ι] (L : GA.Labels.{0,0} ι) (I : Finset ι)
variable (C : ChainComplex (ModuleCat.{0} R) ℕ) (ρ : GA.Gamma L I → (C ⟶ C))

/-- The untwisting inclusion of fixed chains into all chains. -/
def fixedIncl (θ : Module.Dual R (GA.ObsLine L I R) ≃ₗ[R] R) :
    VA.fixedChains R L I C ρ ⟶ C where
  f n :=
    letI : AddCommGroup ↥(VA.fixedPart R L I C ρ n) := Module.addCommMonoidToAddCommGroup R
    ModuleCat.ofHom ((untwist R θ (C.X n)).toLinearMap ∘ₗ VA.fixedVal R L I C ρ n)
  comm' n m _ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    change (C.d n m).hom (untwist R θ (C.X n) (VA.fixedVal R L I C ρ n z)) =
      untwist R θ (C.X m) (VA.fixedVal R L I C ρ m
        (((VA.fixedChains R L I C ρ).d n m).hom z))
    rw [VA.fixedD, untwist_map]


/-- The average of the diagonal action. -/
def avg (θ : Module.Dual R (GA.ObsLine L I R) ≃ₗ[R] R)
    (hu : IsUnit (Fintype.card (GA.Gamma L I) : R)) (n : ℕ) : C.X n →ₗ[R] C.X n ⊗[R] Module.Dual R (GA.ObsLine L I R) :=
  (↑hu.unit⁻¹ : R) • ∑ g : GA.Gamma L I,
    VA.diagonal R L I C ρ n g ∘ₗ (untwist R θ (C.X n)).symm.toLinearMap

theorem avg_apply (θ : Module.Dual R (GA.ObsLine L I R) ≃ₗ[R] R)
    (hu : IsUnit (Fintype.card (GA.Gamma L I) : R)) (n : ℕ) (y : C.X n) :
    avg R L I C ρ θ hu n y = (↑hu.unit⁻¹ : R) • ∑ g : GA.Gamma L I,
      VA.diagonal R L I C ρ n g ((untwist R θ (C.X n)).symm y) := by
  simp [avg, LinearMap.sum_apply]

theorem avg_mem (θ : Module.Dual R (GA.ObsLine L I R) ≃ₗ[R] R)
    (hm : ∀ g h, ρ (g * h) = ρ h ≫ ρ g)
    (hu : IsUnit (Fintype.card (GA.Gamma L I) : R)) (n : ℕ) (y : C.X n) :
    avg R L I C ρ θ hu n y ∈ VA.fixedPart R L I C ρ n := by
  intro h
  change VA.diagonal R L I C ρ n h (avg R L I C ρ θ hu n y) = avg R L I C ρ θ hu n y
  rw [avg_apply, map_smul, map_sum]
  congr 1
  refine Fintype.sum_equiv (Equiv.mulLeft h) _ _ (fun g => ?_)
  rw [Equiv.coe_mulLeft, VA.diagonal_mul R L I C ρ hm]
  rfl

/-- Averaging, as a retraction onto the fixed chains. -/
def fixedAvg (θ : Module.Dual R (GA.ObsLine L I R) ≃ₗ[R] R)
    (hm : ∀ g h, ρ (g * h) = ρ h ≫ ρ g)
    (hu : IsUnit (Fintype.card (GA.Gamma L I) : R)) : C ⟶ VA.fixedChains R L I C ρ where
  f n :=
    letI : AddCommGroup ↥(VA.fixedPart R L I C ρ n) := Module.addCommMonoidToAddCommGroup R
    ModuleCat.ofHom (LinearMap.codRestrict (VA.fixedPart R L I C ρ n)
      (avg R L I C ρ θ hu n) (avg_mem R L I C ρ θ hm hu n))
  comm' n m _ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro y
    apply VA.fixedVal_injective R L I C ρ m
    change VA.fixedVal R L I C ρ m (((VA.fixedChains R L I C ρ).d n m).hom
        ⟨avg R L I C ρ θ hu n y, avg_mem R L I C ρ θ hm hu n y⟩) =
      avg R L I C ρ θ hu m ((C.d n m).hom y)
    rw [VA.fixedD]
    change TensorProduct.map (C.d n m).hom LinearMap.id (avg R L I C ρ θ hu n y) = _
    rw [avg_apply, avg_apply, map_smul, map_sum]
    congr 1
    refine Finset.sum_congr rfl (fun g _ => ?_)
    rw [← untwist_symm_map R θ (C.d n m).hom]
    have hc : (C.d n m).hom ∘ₗ ((ρ g).f n).hom = ((ρ g).f m).hom ∘ₗ (C.d n m).hom := by
      rw [← ModuleCat.hom_comp, ← ModuleCat.hom_comp, (ρ g).comm n m]
    unfold VA.diagonal
    rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← TensorProduct.map_comp,
      ← TensorProduct.map_comp, hc, LinearMap.id_comp, LinearMap.comp_id]

theorem fixedIncl_avg (θ : Module.Dual R (GA.ObsLine L I R) ≃ₗ[R] R)
    (hm : ∀ g h, ρ (g * h) = ρ h ≫ ρ g)
    (hu : IsUnit (Fintype.card (GA.Gamma L I) : R)) : fixedIncl R L I C ρ θ ≫ fixedAvg R L I C ρ θ hm hu = 𝟙 _ := by
  apply HomologicalComplex.Hom.ext
  funext n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  apply VA.fixedVal_injective R L I C ρ n
  change avg R L I C ρ θ hu n (untwist R θ (C.X n) (VA.fixedVal R L I C ρ n z)) =
    VA.fixedVal R L I C ρ n z
  rw [avg_apply, LinearEquiv.symm_apply_apply]
  rw [Finset.sum_congr rfl (fun g _ => VA.fixedVal_invariant R L I C ρ n z g),
    Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul R, smul_smul,
    IsUnit.val_inv_mul, one_smul]

variable (D : ChainComplex (ModuleCat.{0} R) ℕ) (σ : GA.Gamma L I → (D ⟶ D))
variable (f : C ⟶ D)

theorem fixedIncl_naturality (θ : Module.Dual R (GA.ObsLine L I R) ≃ₗ[R] R)
    (hf : ∀ g, ρ g ≫ f = f ≫ σ g) :
    VA.fixedMap R L I C ρ D σ f hf ≫ fixedIncl R L I D σ θ = fixedIncl R L I C ρ θ ≫ f := by
  apply HomologicalComplex.Hom.ext
  funext n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  change untwist R θ (D.X n) (VA.fixedVal R L I D σ n
      (((VA.fixedMap R L I C ρ D σ f hf).f n).hom z)) =
    (f.f n).hom (untwist R θ (C.X n) (VA.fixedVal R L I C ρ n z))
  rw [VA.fixedMap_val, untwist_map]

theorem fixedAvg_naturality (θ : Module.Dual R (GA.ObsLine L I R) ≃ₗ[R] R)
    (hm : ∀ g h, ρ (g * h) = ρ h ≫ ρ g)
    (hu : IsUnit (Fintype.card (GA.Gamma L I) : R))
    (hf : ∀ g, ρ g ≫ f = f ≫ σ g) (hn : ∀ g h, σ (g * h) = σ h ≫ σ g) :
    fixedAvg R L I C ρ θ hm hu ≫ VA.fixedMap R L I C ρ D σ f hf =
      f ≫ fixedAvg R L I D σ θ hn hu := by
  apply HomologicalComplex.Hom.ext
  funext n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro y
  apply VA.fixedVal_injective R L I D σ n
  change TensorProduct.map (f.f n).hom LinearMap.id (avg R L I C ρ θ hu n y) =
    avg R L I D σ θ hu n ((f.f n).hom y)
  rw [avg_apply, avg_apply, map_smul, map_sum]
  congr 1
  refine Finset.sum_congr rfl (fun g _ => ?_)
  rw [← untwist_symm_map R θ (f.f n).hom]
  have hc : (f.f n).hom ∘ₗ ((ρ g).f n).hom = ((σ g).f n).hom ∘ₗ (f.f n).hom := by
    rw [← ModuleCat.hom_comp, ← ModuleCat.hom_comp, ← HomologicalComplex.comp_f,
      ← HomologicalComplex.comp_f, hf g]
  unfold VA.diagonal
  rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← TensorProduct.map_comp,
    ← TensorProduct.map_comp, hc, LinearMap.id_comp, LinearMap.comp_id]

end Average

end ImplicitAtlas.Full.VA.PartialPurity

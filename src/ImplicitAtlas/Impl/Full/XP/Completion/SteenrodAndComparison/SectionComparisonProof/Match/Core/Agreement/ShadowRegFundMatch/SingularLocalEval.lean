import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Match.Core.Agreement.ShadowRegFundMatch.LocalSimplexEval
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.NeighborhoodShadow.Comparison.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Frame.Basic
import ImplicitAtlas.Impl.Full.HA.LocalCross.Basic
import ImplicitAtlas.Impl.Full.HA.CrossAssoc.RawBoundary

/-! # Singular local degree and `localCocycle` evaluation under `Shadow.Matches` -/

open CategoryTheory
open scoped Classical NNReal
open ImplicitAtlas.Full ImplicitAtlas.Full.SA ImplicitAtlas.Full.HA ImplicitAtlas.Full.HA.SmallChains
open ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Sign.RegularCase
open ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Match.Core.Agreement.HomotopyPushParts
open ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.NeighborhoodShadow.SmallChains
noncomputable section
namespace ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Match.Core.Agreement.ShadowRegFundMatch
section SingularLocalEval
variable {X : Type} [TopologicalSpace X]

/-- `evalCoord` coincides with `Shadow.projection` on Steenrod cycles. -/
theorem evalCoord_eq_projection (P : Pieces X) (d : ℕ)
    (y : (derivedLimit (nerveSystem ℚ X)).cycles (-(d : ℤ))) :
    evalCoord P d (((derivedLimit (nerveSystem ℚ X)).iCycles (-(d : ℤ))).hom y) =
      Shadow.projection P d y := by
  unfold evalCoord Shadow.projection
  change nerveCoordinates ℚ P d _ = nerveCoordinates ℚ P d _
  refine congrArg (nerveCoordinates ℚ P d) (eq_of_heq ?_)
  have hgen : ∀ (i j : ℤ) (hij : i = j) (v : (nerveComplex ℚ P).X i),
      HEq (((nerveComplex ℚ P).XIsoOfEq hij).hom.hom v) v := fun i j hij v => by subst hij; simp
  refine (hgen _ _ _ _).trans ?_; symm; exact cast_heq _ _

private theorem Sop_pow_natural {Y : Type} [TopologicalSpace Y] (q N : ℕ) (g : C(X, Y))
    (z : singularChain ℚ X q) :
    (Sop ℚ Y q ^ N) (push ℚ q g z) = push ℚ q g ((Sop ℚ X q ^ N) z) := by
  induction N with
  | zero => simp only [pow_zero, LinearMap.one_apply]
  | succ N ih => rw [pow_succ', pow_succ', LinearMap.mul_apply, LinearMap.mul_apply, ih, Sop_natural]

private theorem push_mem_Sm {Y : Type} [TopologicalSpace Y] {κ : Type}
    (U : κ → Set Y) (q : ℕ) (g : C(X, Y)) (z : singularChain ℚ X q)
    (hz : z ∈ Sm ℚ (fun k => g ⁻¹' U k) q) : push ℚ q g z ∈ Sm ℚ U q := by
  have hle : Sm ℚ (fun k => g ⁻¹' U k) q ≤ (Sm ℚ U q).comap (push ℚ q g) := by
    refine Submodule.span_le.mpr ?_; rintro _ ⟨σ, ⟨k, hk⟩, rfl⟩
    change push ℚ q g (single ℚ σ 1) ∈ Sm ℚ U q; rw [push_single]
    exact Submodule.subset_span ⟨g.comp σ, ⟨k, fun _ ⟨t, ht⟩ => ht ▸ hk (Set.mem_range_self t)⟩, rfl⟩
  exact hle hz

private theorem Tsum_mem_Sm {κ : Type} (U : κ → Set X) (N q : ℕ) (z : singularChain ℚ X q)
    (hz : z ∈ Sm ℚ U q) : Tsum ℚ N q z ∈ Sm ℚ U (q + 1) :=
  Submodule.sum_mem _ fun i _ => Top_mem_Sm ℚ U q _ (Sop_pow_mem_Sm ℚ U q z hz i)

/-- The unit barycentric simplex generates `HA.pointH ℚ 0 d`. -/
theorem barySimp_generates_pointH (d : ℕ) :
    ∃ z : (HA.singularPair ℚ ({0}ᶜ : Set (VFC.Rn d))).cycles d,
      ((HA.singularPair ℚ ({0}ᶜ : Set (VFC.Rn d))).iCycles d).hom z =
        ((HA.singularPairProj ℚ ({0}ᶜ : Set (VFC.Rn d))).f d).hom'
          (single ℚ (SectionComparisonProof.Frame.barySimp d) 1) ∧
      Function.Bijective (fun a : ℚ =>
        a • ((HA.singularPair ℚ ({0}ᶜ : Set (VFC.Rn d))).homologyπ d).hom z) := by
  let v : Fin (d + 1) → VFC.Rn d := fun j =>
    (WithLp.equiv 2 (Fin d → ℝ)).symm fun i => (if j = i.succ then (1 : ℝ) else 0) - 1 / ((d : ℝ) + 1)
  have hsum : ∀ (a : Fin (d + 1) → ℝ) (i : Fin d),
      (∑ j, a j • v j) i = a i.succ - (∑ j, a j) * (1 / ((d : ℝ) + 1)) := fun a i => by
    have h1 : (∑ j, a j • v j) i = ∑ j, a j * v j i :=
      Finset.sum_apply i Finset.univ (fun j => (a j • v j : Fin d → ℝ))
    rw [h1]
    simp only [v, WithLp.equiv_symm_pi_apply, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_mul]
  have hv : AffineIndependent ℝ v := by
    rw [affineIndependent_iff_of_fintype]; intro w hw h
    rw [Finset.univ.weightedVSub_eq_linear_combination hw] at h
    have hj : ∀ i : Fin d, w i.succ = 0 := fun i => by
      have h' := congrArg (fun y : VFC.Rn d => y i) h
      simp only [hsum, hw, zero_mul, sub_zero] at h'; exact h'
    have h0 : w 0 = 0 := by rw [Fin.sum_univ_succ] at hw; simpa [hj] using hw
    exact fun i => Fin.cases h0 hj i
  have hbary : ∀ u : VFC.DeltaQ d, SectionComparisonProof.Frame.barySimp d u =
      ∑ i : Fin (d + 1), ((u.val i : NNReal) : ℝ) • v i := fun u => by
    have hu : ∑ j : Fin (d + 1), ((u.val j : NNReal) : ℝ) = 1 := by exact_mod_cast u.property
    ext i; rw [hsum, hu, one_mul]
    change (1 : ℝ) * (((u.val i.succ : NNReal) : ℝ) - 1 / ((d : ℝ) + 1)) = _
    rw [one_mul]
  have hzero : SectionComparisonProof.Frame.barySimp d (HA.GenericShuffle.barycentre d) = 0 := by
    rw [hbary]; ext i; rw [hsum]
    change (((((d + 1 : ℕ) : NNReal)⁻¹ : NNReal)) : ℝ) -
      (∑ _j : Fin (d + 1), (((((d + 1 : ℕ) : NNReal)⁻¹ : NNReal)) : ℝ)) * (1 / ((d : ℝ) + 1)) = 0
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have : ((d : ℝ) + 1) ≠ 0 := by positivity
    push_cast; field_simp
  exact HA.affineSimplex_generates ℚ (VFC.Rn d) d finrank_euclideanSpace_fin v hv
    (SectionComparisonProof.Frame.barySimp d) hbary (HA.GenericShuffle.barycentre d)
    (HA.GenericShuffle.barycentre_ne_zero d) hzero

/-- Every singular `d`-cycle decomposes at `f 0` as `μ • baryF f` modulo boundaries and chains in `{f 0}ᶜ`. -/
theorem exists_local_degree_at_zero [T2Space X] {d : ℕ}
    (f : C(VFC.Rn d, X)) (hf : Topology.IsOpenEmbedding f) (z_cyc : (VFC.CQ X).cycles d) :
    ∃ (μ : ℚ) (b : (VFC.CQ X).X (d + 1)) (u : (VFC.CQ ↥({f 0}ᶜ : Set X)).X d),
      ((VFC.CQ X).iCycles d).hom z_cyc =
        VFC.simplexChain (baryF f) μ + ((VFC.CQ X).d (d + 1) d).hom b +
          VFC.onChains d (⟨Subtype.val, continuous_subtype_val⟩ : C(↥({f 0}ᶜ : Set X), X)) u := by
  obtain ⟨z₀, hz₀_i, hz₀_bij⟩ := barySimp_generates_pointH d
  have hm : Set.MapsTo f ({0}ᶜ : Set (VFC.Rn d)) ({f 0}ᶜ : Set X) :=
    HA.Impl.LocalCross.mapsTo_punctured f hf.injective 0 (f 0) rfl
  have hbij := (HA.Impl.LocalCross.pointMap_bijective ℚ f hf 0 (f 0) rfl d hm).comp hz₀_bij
  let proj := HA.singularPairProj ℚ ({f 0}ᶜ : Set X)
  let c_rel := HomologicalComplex.cyclesMap proj d z_cyc
  obtain ⟨μ, hμ⟩ := hbij.2 ((HA.singularPair ℚ ({f 0}ᶜ : Set X)).homologyπ d c_rel)
  let pmap := HA.pairMap ℚ ({0}ᶜ : Set (VFC.Rn d)) ({f 0}ᶜ : Set X) f hm
  let target_cyc := μ • HomologicalComplex.cyclesMap pmap d z₀
  have hhom_eq : (HA.singularPair ℚ ({f 0}ᶜ : Set X)).homologyπ d (c_rel - target_cyc) = 0 := by
    rw [map_sub, map_smul]
    have hnat : ((HA.singularPair ℚ ({f 0}ᶜ : Set X)).homologyπ d).hom ((HomologicalComplex.cyclesMap pmap d).hom z₀) =
        (HomologicalComplex.homologyMap pmap d).hom (((HA.singularPair ℚ ({0}ᶜ : Set (VFC.Rn d))).homologyπ d).hom z₀) :=
      (ConcreteCategory.congr_hom (HomologicalComplex.homologyπ_naturality pmap d) z₀).symm
    rw [hnat, ← map_smul]; exact sub_eq_zero.mpr hμ.symm
  have hex : (ShortComplex.mk ((HA.singularPair ℚ ({f 0}ᶜ : Set X)).toCycles (d + 1) d)
      ((HA.singularPair ℚ ({f 0}ᶜ : Set X)).homologyπ d)
      ((HA.singularPair ℚ ({f 0}ᶜ : Set X)).toCycles_comp_homologyπ (d + 1) d)).Exact :=
    ShortComplex.exact_of_g_is_cokernel _
      ((HA.singularPair ℚ ({f 0}ᶜ : Set X)).homologyIsCokernel (d + 1) d (ChainComplex.prev ℕ d))
  obtain ⟨b_rel, hb_rel⟩ := (ShortComplex.moduleCat_exact_iff _).1 hex (c_rel - target_cyc) hhom_eq
  have hepi : Epi (proj.f (d + 1)) := by unfold proj HA.singularPairProj; infer_instance
  obtain ⟨b, hb⟩ := (ModuleCat.epi_iff_surjective (proj.f (d + 1))).1 hepi b_rel
  have hbd_rel : ((HA.singularPair ℚ ({f 0}ᶜ : Set X)).d (d + 1) d).hom' b_rel = (proj.f d).hom' (bd ℚ d b) := by
    rw [← hb]; exact HA.Impl.CrossAssoc.RawBoundary.singularPairProj_bd ℚ ({f 0}ᶜ : Set X) d b
  have hi_target : ((HA.singularPair ℚ ({f 0}ᶜ : Set X)).iCycles d).hom target_cyc =
      (proj.f d).hom' (μ • single ℚ (baryF f) 1) := by
    have hci : ((HA.singularPair ℚ ({f 0}ᶜ : Set X)).iCycles d).hom ((HomologicalComplex.cyclesMap pmap d).hom z₀) =
        (pmap.f d).hom (((HA.singularPair ℚ ({0}ᶜ : Set (VFC.Rn d))).iCycles d).hom z₀) :=
      ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i pmap d) z₀
    unfold target_cyc; rw [map_smul, hci, hz₀_i, map_smul]
    have hcomm := congrArg (fun φ => (φ.f d).hom' (single ℚ (SectionComparisonProof.Frame.barySimp d) 1))
      (HA.pairMap_proj ℚ ({0}ᶜ) ({f 0}ᶜ) f hm)
    exact congrArg (μ • ·) (hcomm.trans (congrArg (proj.f d).hom' (push_single ℚ d f (SectionComparisonProof.Frame.barySimp d) 1)))
  have hi_c : ((HA.singularPair ℚ ({f 0}ᶜ : Set X)).iCycles d).hom c_rel =
      (proj.f d).hom' (((VFC.CQ X).iCycles d).hom z_cyc) :=
    ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i proj d) z_cyc
  let z_val : singularChain ℚ X d := ((VFC.CQ X).iCycles d).hom z_cyc
  have hker : (proj.f d).hom' ((z_val - μ • single ℚ (baryF f) 1) - bd ℚ d b) = 0 := by
    have hti : ((HA.singularPair ℚ ({f 0}ᶜ : Set X)).iCycles d).hom (((HA.singularPair ℚ ({f 0}ᶜ : Set X)).toCycles (d + 1) d).hom b_rel) =
        ((HA.singularPair ℚ ({f 0}ᶜ : Set X)).d (d + 1) d).hom b_rel :=
      ConcreteCategory.congr_hom ((HA.singularPair ℚ ({f 0}ᶜ : Set X)).toCycles_i (d + 1) d) b_rel
    rw [map_sub, map_sub, ← hi_c, ← hi_target, ← map_sub, ← hb_rel]
    change ((HA.singularPair ℚ ({f 0}ᶜ : Set X)).iCycles d).hom (((HA.singularPair ℚ ({f 0}ᶜ : Set X)).toCycles (d + 1) d).hom b_rel) - _ = 0
    rw [hti]; change ((HA.singularPair ℚ ({f 0}ᶜ : Set X)).d (d + 1) d).hom' b_rel - _ = 0; rw [hbd_rel, sub_self]
  obtain ⟨u, hu⟩ := (projected_eq ℚ ({f 0}ᶜ : Set X) d _).1 hker
  refine ⟨μ, b, u, ?_⟩
  have hsc : VFC.simplexChain (baryF f) μ = μ • single ℚ (baryF f) 1 := by
    change Finsupp.single (baryF f) μ = μ • Finsupp.single (baryF f) 1; rw [Finsupp.smul_single, smul_eq_mul, mul_one]
  rw [hsc]; change z_val = μ • single ℚ (baryF f) 1 + bd ℚ d b + push ℚ d _ u; rw [hu]; abel

/-- Evaluation of `localCocycle f hf` on a matched Steenrod cycle equals the singular local degree `μ`. -/
theorem localCocycle_eval_of_decomp [CompactSpace X] [T2Space X] {d : ℕ}
    (f : C(VFC.Rn d, X)) (hf : Topology.IsOpenEmbedding f)
    (z_cyc : (VFC.CQ X).cycles d) (μ : ℚ) (b : (VFC.CQ X).X (d + 1))
    (u : (VFC.CQ ↥({f 0}ᶜ : Set X)).X d)
    (hdec : ((VFC.CQ X).iCycles d).hom z_cyc =
      VFC.simplexChain (baryF f) μ + ((VFC.CQ X).d (d + 1) d).hom b +
        VFC.onChains d (⟨Subtype.val, continuous_subtype_val⟩ : C(↥({f 0}ᶜ : Set X), X)) u)
    (y_st : (derivedLimit (nerveSystem ℚ X)).cycles (-(d : ℤ)))
    (hM : Shadow.Matches d (((derivedLimit (nerveSystem ℚ X)).homologyπ (-(d : ℤ))).hom y_st)
      (((VFC.CQ X).homologyπ d).hom z_cyc)) :
    localCocycle f hf (evalCoord (stairPart f hf) d
      (((derivedLimit (nerveSystem ℚ X)).iCycles (-(d : ℤ))).hom y_st)) = μ := by
  let P := stairPart f hf
  rw [evalCoord_eq_projection P d y_st]
  obtain ⟨a, ha_hom, ha_small⟩ := (hM P).1
  obtain ⟨e, he⟩ := (hM P).2 a ha_hom ha_small y_st rfl
  have hproj_eq : localCocycle f hf (Shadow.projection P d y_st) =
      localCocycle f hf (nu P d ((singularChainComplex ℚ X).iCycles d a)) := by
    have h0 := congrArg (localCocycle f hf) he
    rw [map_sub] at h0
    have hbd0 : localCocycle f hf (nerveBoundary ℚ P d e) = 0 :=
      LinearMap.congr_fun (localCocycle_closed f hf) e
    rw [hbd0] at h0; exact sub_eq_zero.mp h0
  rw [hproj_eq]
  have ex : (ShortComplex.mk ((singularChainComplex ℚ X).toCycles (d + 1) d)
      ((singularChainComplex ℚ X).homologyπ d)
      ((singularChainComplex ℚ X).toCycles_comp_homologyπ (d + 1) d)).Exact :=
    ShortComplex.exact_of_g_is_cokernel _
      ((singularChainComplex ℚ X).homologyIsCokernel (d + 1) d (ChainComplex.prev ℕ d))
  let z_cyc' : (singularChainComplex ℚ X).cycles d := z_cyc
  let b' : singularChain ℚ X (d + 1) := b
  obtain ⟨b₀, hb₀⟩ := (ShortComplex.moduleCat_exact_iff _).1 ex (a - z_cyc')
    (show (singularChainComplex ℚ X).homologyπ d (a - z_cyc') = 0 by rw [map_sub]; exact sub_eq_zero.mpr ha_hom)
  let b₀' : singularChain ℚ X (d + 1) := b₀
  let xa : singularChain ℚ X d := ((singularChainComplex ℚ X).iCycles d).hom a
  let xz : singularChain ℚ X d := ((singularChainComplex ℚ X).iCycles d).hom z_cyc'
  have ha_dec : xa = μ • single ℚ (baryF f) 1 + bd ℚ d (b₀' + b') +
        push ℚ d (⟨Subtype.val, continuous_subtype_val⟩ : C(↥({f 0}ᶜ : Set X), X)) u := by
    have h1 : bd ℚ d b₀' = xa - xz := by
      change ((singularChainComplex ℚ X).d (d + 1) d).hom b₀ = ((singularChainComplex ℚ X).iCycles d).hom a - ((singularChainComplex ℚ X).iCycles d).hom z_cyc'
      rw [← map_sub, ← hb₀]; exact (ConcreteCategory.congr_hom ((singularChainComplex ℚ X).toCycles_i (d + 1) d) b₀).symm
    have hsc : VFC.simplexChain (baryF f) μ = μ • single ℚ (baryF f) 1 := by
      change Finsupp.single (baryF f) μ = μ • Finsupp.single (baryF f) 1; rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    have hz : xz = μ • single ℚ (baryF f) 1 + bd ℚ d b' +
        push ℚ d (⟨Subtype.val, continuous_subtype_val⟩ : C(↥({f 0}ᶜ : Set X), X)) u := by rw [← hsc]; exact hdec
    rw [map_add, h1, hz]; abel
  let incl : C(↥({f 0}ᶜ : Set X), X) := ⟨Subtype.val, continuous_subtype_val⟩
  let Uc : Fin (d + 1) → Set ↥({f 0}ᶜ : Set X) := fun j => incl ⁻¹' (closure (innerPart f hf j).val)ᶜ
  have hUc_open : ∀ j, IsOpen (Uc j) := fun j => isClosed_closure.isOpen_compl.preimage incl.continuous
  have hUc_cov : ∀ z : ↥({f 0}ᶜ : Set X), ∃ j, z ∈ Uc j := fun z => by
    by_contra! h
    have hmem : z.1 ∈ {x | ∀ j : Fin (d + 1), x ∈ closure (innerPart f hf j).val} := fun j => by simpa [Uc, incl] using h j
    rw [innerPart_inter_eq f hf] at hmem; exact z.2 hmem
  obtain ⟨N₁, hN₁⟩ := exists_pow_small ℚ (Wset P) (isOpen_Wset P) (fun x => ⟨x, mem_Wset P x⟩) (d + 1) (b₀' + b')
  obtain ⟨N₂, hN₂⟩ := exists_pow_small ℚ Uc hUc_open hUc_cov d u
  let N := max N₁ N₂
  have hb_sm : (Sop ℚ X (d + 1) ^ N) (b₀' + b') ∈ Sm ℚ (Vset P) (d + 1) := Sm_mono P _ (hN₁ N (le_max_left N₁ N₂))
  have hu_sm : push ℚ d incl ((Sop ℚ ↥({f 0}ᶜ : Set X) d ^ N) u) ∈ Sm ℚ (fun j => (closure (innerPart f hf j).val)ᶜ) d :=
    push_mem_Sm _ d incl _ (hN₂ N (le_max_right N₁ N₂))
  have hkill_bd : ∀ w ∈ Sm ℚ (Vset P) (d + 1), localCocycle f hf (nu P d (bd ℚ d w)) = 0 := fun w hw => by
    rw [nu_bd P d w hw]; exact LinearMap.congr_fun (localCocycle_closed f hf) _
  have hSop_eq : localCocycle f hf (nu P d ((Sop ℚ X d ^ N) xa)) =
      μ * localCocycle f hf (nu P d ((Sop ℚ X d ^ N) (single ℚ (baryF f) 1))) := by
    have hS1 : (Sop ℚ X d ^ N) xa = μ • (Sop ℚ X d ^ N) (single ℚ (baryF f) 1) + bd ℚ d ((Sop ℚ X (d + 1) ^ N) (b₀' + b')) +
        push ℚ d incl ((Sop ℚ ↥({f 0}ᶜ : Set X) d ^ N) u) := by
      rw [ha_dec, map_add, map_add, map_smul, ← bd_Sop_pow, ← Sop_pow_natural]
    rw [hS1, map_add (nu P d), map_add (nu P d), map_smul (nu P d),
      map_add (localCocycle f hf), map_add (localCocycle f hf), map_smul (localCocycle f hf),
      hkill_bd _ hb_sm, localCocycle_nu_compl f hf _ hu_sm, add_zero, add_zero, smul_eq_mul]
  have ha_inv : localCocycle f hf (nu P d ((Sop ℚ X d ^ N) xa)) = localCocycle f hf (nu P d xa) := by
    cases d with
    | zero => rw [Sop_pow_zero]
    | succ k =>
      have hcy : bd ℚ k (((singularChainComplex ℚ X).iCycles (k + 1)).hom a) = 0 :=
        ConcreteCategory.congr_hom ((singularChainComplex ℚ X).iCycles_d (k + 1) k) a
      have ht := Tsum_telescope ℚ N k (((singularChainComplex ℚ X).iCycles (k + 1)).hom a)
      rw [hcy, show Tsum ℚ N k (0 : singularChain ℚ X k) = 0 by simp [Tsum], add_zero] at ht
      have heq := eq_add_of_sub_eq ht.symm
      rw [heq, map_add, map_add,
        hkill_bd _ (Tsum_mem_Sm (Vset P) N (k + 1) _ ((small_iff P (k + 1) a).1 ha_small)), zero_add]
  have hbary_inv : localCocycle f hf (nu P d ((Sop ℚ X d ^ N) (single ℚ (baryF f) 1))) = 1 := by
    have hbase : localCocycle f hf (nu P d (single ℚ (baryF f) 1)) = 1 := by
      rw [nu_single]; exact localCocycle_simplexImage_bary f hf
    cases d with
    | zero => rw [Sop_pow_zero, hbase]
    | succ k =>
      have ht := Tsum_telescope ℚ N k (single ℚ (baryF f) 1)
      have heq := eq_add_of_sub_eq ht.symm
      rw [heq, map_add, map_add, map_add, map_add,
        hkill_bd _ (Tsum_mem_Sm (Vset P) N (k + 1) _ (baryF_mem_Sm_Vset f hf)),
        localCocycle_nu_compl f hf _ (Tsum_mem_Sm _ N k _ (bd_baryF_mem_Sm_compl f hf)),
        zero_add, zero_add, hbase]
  rw [← ha_inv, hSop_eq, hbary_inv, mul_one]

end SingularLocalEval

end ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Match.Core.Agreement.ShadowRegFundMatch

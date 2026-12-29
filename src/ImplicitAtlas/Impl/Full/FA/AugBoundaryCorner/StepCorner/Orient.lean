import ImplicitAtlas.Specs.Full.FA.AugCornerStepCornerParts
import ImplicitAtlas.Impl.Full.GA.ReliefStalk.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence.Glue.SheafCross.Chain

/-!
# Orientation descent for `XT3_FLOER_AUG_BDRY_CORNER_VALUE_STEP_CORNER`

1. `cornerSplitRel_relief_neg_abstract` and `prodCornerRel_relief_neg`: given a
   `ProdCornerRel` splitting of `HA.pointCross ... (c1 ⊗ₜ v)` against `α0` and relief-cycle
   data `(a0, b0)` on `closedAtlas SA hv t` and `a1` on `BoundaryRegular (closedAtlas SA hv s) I`
   matching `GermBoundary` (`faceIncl_* [b0] = [a1]` at interior points near `y0`), deduces
   `α0 = -(HA.pointCross ... (c0 ⊗ₜ v))`.
2. `proved`: constructs the canonical reference map `mu0`, transports `GermBoundary` from
   `c.ω.pinned.boundary_value`, builds the integral relief cycles and pushes them to `c.R`,
   and applies `prodCornerRel_relief_neg`.
-/

open CategoryTheory CategoryTheory.Limits TopologicalSpace Topology Opposite
open scoped TensorProduct Classical

set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 800000
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

noncomputable section

namespace ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.StepCorner.Orient

open ImplicitAtlas.Full ImplicitAtlas.Full.GA ImplicitAtlas.Full.HA
open ImplicitAtlas.Full.HA.SmallChains ImplicitAtlas.Full.VA ImplicitAtlas.Full.VA.StratumTotal
open ImplicitAtlas.Full.FA.AugmentedCoherence.CornerStepCornerParts
open ImplicitAtlas.Full.HA.Impl.LocalExcision
open ImplicitAtlas.Full.GA.Impl.ReliefStalk hiding Rel
open ImplicitAtlas.Full.GA.Impl.ReliefStalk renaming Rel → RelC
open ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence.Glue.SheafCross

section ProdReliefSign

private lemma abel_four {M : Type} [AddCommGroup M] (z1 a1 p w : M) :
    (z1 - a1 - w) - (z1 - p) = p - a1 - w := by
  abel

private lemma cornerSplitRel_cast_n1_prod (R : Type) [CommRing R]
    {Y M0 A : Type} [TopologicalSpace Y] [TopologicalSpace M0] [TopologicalSpace A]
    (y1 : Y) (y0 : M0) (a0 : A)
    (f0 : C(M0, Y)) (hf0 : Set.MapsTo f0 ({y0}ᶜ : Set M0) ({y1}ᶜ : Set Y))
    (i0 : C(A, M0)) (hi0 : Set.MapsTo i0 ({a0}ᶜ : Set A) ({y0}ᶜ : Set M0))
    (G : Set Y) {n1 n1' n0 : ℕ} (hn1 : n1 = n1')
    (c1 : (HA.singularPair R ({y1}ᶜ : Set Y)).homology n1)
    (c0 : (HA.singularPair R ({a0}ᶜ : Set A)).homology n0) :
    CornerSplitRel R y1 y0 a0 f0 hf0 i0 hi0 G n1' n0
      ((eqToHom (congrArg (fun k => (HA.singularPair R ({y1}ᶜ : Set Y)).homology k) hn1)).hom c1) c0 →
    CornerSplitRel R y1 y0 a0 f0 hf0 i0 hi0 G n1 n0 c1 c0 := by
  subst hn1
  simp

private lemma prodHalfChart_aux {X E_comp : Type} [TopologicalSpace X]
    [NormedAddCommGroup E_comp] [NormedSpace ℝ E_comp] [FiniteDimensional ℝ E_comp]
    (mt q : ℕ) (hfq : Module.finrank ℝ E_comp = q)
    (χ0 : PartialHomeomorph X (Half mt)) :
    ∃ χ : PartialHomeomorph (X × E_comp) (Half (mt + q)),
      (∀ z : X × E_comp, z ∈ χ.source ↔ z.1 ∈ χ0.source) ∧
      (∀ z : X × E_comp, (χ z).1.1 = (χ0 z.1).1.1) := by
  let eE : E_comp ≃L[ℝ] (Fin q → ℝ) :=
    (ContinuousLinearEquiv.ofFinrankEq (by rw [hfq, Module.finrank_fin_fun]))
  let eH : Half mt × (Fin q → ℝ) ≃ₜ Half (mt + q) :=
    { toFun := fun ⟨⟨t, u⟩, v⟩ => ⟨t, Fin.append u v⟩
      invFun := fun ⟨t, w⟩ => ⟨⟨t, fun i => w (Fin.castAdd q i)⟩, fun j => w (Fin.natAdd mt j)⟩
      left_inv := fun ⟨⟨t, u⟩, v⟩ => by
        ext i
        · rfl
        · exact Fin.append_left u v i
        · exact Fin.append_right u v i
      right_inv := fun ⟨t, w⟩ => by
        ext i
        · rfl
        · refine Fin.addCases (fun a => ?_) (fun b => ?_) i
          · simp [Fin.append_left]
          · simp [Fin.append_right]
      continuous_toFun := by
        refine Continuous.prod_mk (continuous_fst.comp continuous_fst) ?_
        refine continuous_pi fun i => ?_
        refine Fin.addCases (fun a => ?_) (fun b => ?_) i
        · simpa [Fin.append_left] using (continuous_apply a).comp (continuous_snd.comp continuous_fst)
        · simpa [Fin.append_right] using (continuous_apply b).comp continuous_snd
      continuous_invFun := by
        refine Continuous.prod_mk
          (Continuous.prod_mk continuous_fst
            (continuous_pi fun i => (continuous_apply (Fin.castAdd q i)).comp continuous_snd))
          (continuous_pi fun j => (continuous_apply (Fin.natAdd mt j)).comp continuous_snd) }
  let χ : PartialHomeomorph (X × E_comp) (Half (mt + q)) :=
    (χ0.prod eE.toHomeomorph.toPartialHomeomorph).transHomeomorph eH
  refine ⟨χ, ?_, ?_⟩
  · intro z
    simp [χ, PartialHomeomorph.prod_source, Set.mem_prod]
  · intro z
    rfl

/-- Purely topological version of `prodCornerRel_relief_neg` without any atlas unfolding. -/
private theorem cornerSplitRel_relief_neg_abstract
    (R : Type) [CommRing R] (hl : HA.RelativeShuffleLeibniz R)
    {M₀ Y₀ E_comp : Type} [TopologicalSpace M₀] [T2Space M₀]
    [TopologicalSpace Y₀] [T2Space Y₀]
    [NormedAddCommGroup E_comp] [NormedSpace ℝ E_comp] [FiniteDimensional ℝ E_comp]
    (B₀ : Set M₀) (hB₀_closed : IsClosed B₀)
    (G₀ : Set Y₀) (hG₀_closed : IsClosed G₀)
    (f₀ : C(M₀, Y₀)) (hf₀_ind : Topology.IsInducing f₀) (hf₀_inj : Function.Injective f₀)
    (hf₀_open_img : f₀ '' (B₀ᶜ : Set M₀) = G₀ᶜ)
    (y₀ : ↥B₀) (mt q : ℕ) (hfq : Module.finrank ℝ E_comp = q)
    (χ₀ : PartialHomeomorph M₀ (Half mt)) (hy₀χ₀ : y₀.val ∈ χ₀.source)
    (hχ₀ : ∀ w ∈ χ₀.source, w ∈ B₀ ↔ (χ₀ w).1.1 = 0)
    (U₀ : Opens M₀) (hy₀U₀ : y₀.val ∈ U₀)
    (a₀ : singularChain R ↥B₀ mt) (b₀ : singularChain R M₀ (mt + 1))
    (hdata₀ : Data (R := R) (B := B₀) (mt + 1) (U₀ : Set M₀) a₀ b₀)
    (a₁ : singularChain R Y₀ (mt + 1))
    (ha₁_y₁ : RelC R ({f₀ y₀.val}ᶜ : Set Y₀) (mt + 1) a₁)
    (hgerm : ∀ y' ∈ (U₀ : Set M₀), y' ∉ B₀ →
      RelC R ({f₀ y'}ᶜ : Set Y₀) (mt + 1) a₁ ∧
      ∀ (hm : Set.MapsTo f₀ ({y'}ᶜ : Set M₀) ({f₀ y'}ᶜ : Set Y₀)),
        pm (R := R) ({y'}ᶜ : Set M₀) ({f₀ y'}ᶜ : Set Y₀) f₀ hm (mt + 1)
          (cl R ({y'}ᶜ : Set M₀) (mt + 1) b₀) =
        cl R ({f₀ y'}ᶜ : Set Y₀) (mt + 1) a₁)
    (v_ch : singularChain R E_comp q)
    (hv_rel : RelC R ({(0 : E_comp)}ᶜ : Set E_comp) q v_ch)
    (α₀ : (HA.singularPair R ({(y₀, (0 : E_comp))}ᶜ : Set (↥B₀ × E_comp))).homology (mt + q))
    (hrel : CornerSplitRel R
      (f₀ y₀.val, (0 : E_comp)) (y₀.val, (0 : E_comp)) (y₀, (0 : E_comp))
      ⟨fun z : M₀ × E_comp => (f₀ z.1, z.2), f₀.continuous.prodMap continuous_id⟩
      (fun _ hz h => by
        obtain ⟨h1, h2⟩ := Prod.ext_iff.mp (Set.mem_singleton_iff.mp h)
        exact hz (Prod.ext (hf₀_inj h1) h2))
      ⟨fun z : ↥B₀ × E_comp => (z.1.val, z.2), continuous_subtype_val.prodMap continuous_id⟩
      (fun _ hz h => by
        obtain ⟨h1, h2⟩ := Prod.ext_iff.mp (Set.mem_singleton_iff.mp h)
        exact hz (Prod.ext (Subtype.ext h1) h2))
      (G₀ ×ˢ (Set.univ : Set E_comp)) (mt + q + 1) (mt + q)
      (cl R ({(f₀ y₀.val, (0 : E_comp))}ᶜ : Set (Y₀ × E_comp)) (mt + q + 1)
        (sh R (mt + 1) q (mt + q + 1) (by omega) a₁ v_ch))
      α₀) :
    α₀ = -(cl R ({(y₀, (0 : E_comp))}ᶜ : Set (↥B₀ × E_comp)) (mt + q)
      (sh R mt q (mt + q) rfl a₀ v_ch)) := by
  let m : ℕ := mt + q
  let M := M₀ × E_comp
  let A := ↥B₀ × E_comp
  let Y := Y₀ × E_comp
  let B : Set M := B₀ ×ˢ (Set.univ : Set E_comp)
  let G_p : Set Y := G₀ ×ˢ (Set.univ : Set E_comp)
  let f0_p : C(M, Y) := ⟨fun z => (f₀ z.1, z.2), f₀.continuous.prodMap continuous_id⟩
  let i0_p : C(A, M) := ⟨fun z => (z.1.val, z.2), continuous_subtype_val.prodMap continuous_id⟩
  let y1_p : Y := (f₀ y₀.val, (0 : E_comp))
  let y0_p : M := (y₀.val, (0 : E_comp))
  let a0_p : A := (y₀, (0 : E_comp))
  have hf0p_inj : Function.Injective f0_p := fun x y h =>
    Prod.ext (hf₀_inj (Prod.ext_iff.mp h).1) (Prod.ext_iff.mp h).2
  have hi0p_inj : Function.Injective i0_p := fun x y h =>
    Prod.ext (Subtype.ext (Prod.ext_iff.mp h).1) (Prod.ext_iff.mp h).2
  have hf0p_m : Set.MapsTo f0_p ({y0_p}ᶜ : Set M) ({y1_p}ᶜ : Set Y) :=
    fun _ hz h => hz (hf0p_inj (Set.mem_singleton_iff.mp h))
  have hi0p_m : Set.MapsTo i0_p ({a0_p}ᶜ : Set A) ({y0_p}ᶜ : Set M) :=
    fun _ hz h => hz (hi0p_inj (Set.mem_singleton_iff.mp h))
  have hf₀_not_G : ∀ y' : M₀, y' ∉ B₀ → f₀ y' ∉ G₀ := by
    intro y' hy'
    have hmem : f₀ y' ∈ f₀ '' (B₀ᶜ : Set M₀) := ⟨y', hy', rfl⟩
    rw [hf₀_open_img] at hmem
    exact hmem
  -- Compact support of `∂v_ch` away from `0`
  obtain ⟨Kv, hKv, hKvc, hv_Kv⟩ := compact_rel hv_rel
  let B_E : Opens E_comp := ⟨Kvᶜ, hKvc.isClosed.isOpen_compl⟩
  have h0BE : (0 : E_comp) ∈ B_E := fun h0 => hKv h0 rfl
  have hv_BE : RelC R (B_E : Set E_comp)ᶜ q v_ch :=
    rel_mono (A := Kv) (B := (B_E : Set E_comp)ᶜ) (fun _ he hmem => hmem he) hv_Kv
  let a0_p_ch : singularChain R A m := sh R mt q m rfl a₀ v_ch
  let b0_p_ch : singularChain R M (m + 1) := sh R (mt + 1) q (m + 1) (by omega) b₀ v_ch
  let a1_p_ch : singularChain R Y (m + 1) := sh R (mt + 1) q (m + 1) (by omega) a₁ v_ch
  have ha0_y0 : RelC R ({y₀}ᶜ : Set ↥B₀) mt a₀ := data_relB hdata₀ y₀ hy₀U₀
  have hpc0 := pointCross_cl (R := R) hl y₀ (0 : E_comp) mt q a₀ v_ch ha0_y0 hv_rel
  have ha1_rel : RelC R ({y1_p}ᶜ : Set Y) (m + 1) a1_p_ch := by
    have hpc1 := pointCross_cl (R := R) hl (f₀ y₀.val) (0 : E_comp) (mt + 1) q a₁ v_ch ha₁_y₁ hv_rel
    have aux : ∀ (n : ℕ) (hn : mt + 1 + q = n),
        RelC R ({y1_p}ᶜ : Set Y) n (sh R (mt + 1) q n hn a₁ v_ch) := by
      intro n hn; subst hn; exact hpc1.1
    exact aux (m + 1) (by omega)
  -- Homeomorphism `eB : A ≃ₜ ↥B`
  let eB : A ≃ₜ ↥B :=
    { toFun := fun p => ⟨(p.1.val, p.2), ⟨p.1.property, trivial⟩⟩
      invFun := fun u => (⟨u.1.1, u.2.1⟩, u.1.2)
      left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
      right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl
      continuous_toFun :=
        ((continuous_subtype_val.comp continuous_fst).prod_mk continuous_snd).subtype_mk _
      continuous_invFun :=
        ((continuous_fst.comp continuous_subtype_val).subtype_mk _).prod_mk
          (continuous_snd.comp continuous_subtype_val) }
  have hB_closed : IsClosed B := hB₀_closed.prod isClosed_univ
  have heB_comp : (jB B).comp (eB : C(A, ↥B)) = i0_p := by ext ⟨⟨_, _⟩, _⟩ <;> rfl
  -- Build `Data` for `(eB_* a0_p_ch, b0_p_ch)` on `U₀ ×ˢ B_E`
  let U_p : Opens M := ⟨(U₀ : Set M₀) ×ˢ (B_E : Set E_comp), U₀.2.prod B_E.2⟩
  have hy0Up : y0_p ∈ U_p := ⟨hy₀U₀, h0BE⟩
  have hUp_compl : (U_p : Set M)ᶜ = relativeShuffleSet (U₀ : Set M₀)ᶜ (B_E : Set E_comp)ᶜ := by
    ext ⟨x, e⟩
    constructor
    · intro h
      by_cases hx : x ∈ (U₀ : Set M₀)
      · exact Or.inr ⟨trivial, fun he => h ⟨hx, he⟩⟩
      · exact Or.inl ⟨hx, trivial⟩
    · rintro (⟨hx, _⟩ | ⟨_, he⟩) ⟨hx', he'⟩
      · exact hx hx'
      · exact he he'
  have hdata0_p : Data (R := R) (B := B) (m + 1) (U_p : Set M)
      (push R m (eB : C(A, ↥B)) a0_p_ch) b0_p_ch := by
    constructor
    · have hrel_sh : RelC R (relativeShuffleSet (jB B₀ ⁻¹' (U₀ : Set M₀)ᶜ) (B_E : Set E_comp)ᶜ)
          m a0_p_ch :=
        rel_sh R hl (jB B₀ ⁻¹' (U₀ : Set M₀)ᶜ) (B_E : Set E_comp)ᶜ mt q m rfl a₀ v_ch hdata₀.1 hv_BE
      have hm_eB : Set.MapsTo (eB : C(A, ↥B))
          (relativeShuffleSet (jB B₀ ⁻¹' (U₀ : Set M₀)ᶜ) (B_E : Set E_comp)ᶜ)
          (jB B ⁻¹' (U_p : Set M)ᶜ) := by
        intro ⟨y, e⟩ hmem
        rcases hmem with hy | he
        · exact fun h => hy.1 h.1
        · exact fun h => he.2 h.2
      exact (pm_cl (R := R) (eB : C(A, ↥B)) hm_eB hrel_sh).1
    · change bd R m b0_p_ch + push R m (jB B) (push R m (eB : C(A, ↥B)) a0_p_ch) ∈
        supp R (U_p : Set M)ᶜ m
      rw [hUp_compl]
      have h1 : bd R m b0_p_ch - sh R mt q m rfl (bd R mt b₀) v_ch ∈
          supp R (relativeShuffleSet (U₀ : Set M₀)ᶜ (B_E : Set E_comp)ᶜ) m :=
        sh_bd_left R hl (U₀ : Set M₀)ᶜ (B_E : Set E_comp)ᶜ mt q m rfl (by omega) b₀ v_ch hv_BE
      have h2 : sh R mt q m rfl (bd R mt b₀ + push R mt (jB B₀) a₀) v_ch ∈
          supp R (relativeShuffleSet (U₀ : Set M₀)ᶜ (B_E : Set E_comp)ᶜ) m :=
        sh_supp_left R (U₀ : Set M₀)ᶜ (B_E : Set E_comp)ᶜ mt q m rfl _ v_ch hdata₀.2
      have hpush : push R m (jB B) (push R m (eB : C(A, ↥B)) a0_p_ch) =
          sh R mt q m rfl (push R mt (jB B₀) a₀) v_ch := by
        rw [← push_comp, heB_comp]
        have hid : i0_p = (jB B₀).prodMap (ContinuousMap.id E_comp) := by
          ext ⟨_, _⟩ <;> rfl
        rw [hid, push_sh, push_id]
      have hsum : bd R m b0_p_ch + push R m (jB B) (push R m (eB : C(A, ↥B)) a0_p_ch) =
          (bd R m b0_p_ch - sh R mt q m rfl (bd R mt b₀) v_ch) +
          sh R mt q m rfl (bd R mt b₀ + push R mt (jB B₀) a₀) v_ch := by
        rw [hpush, map_add, LinearMap.add_apply]
        abel
      rw [hsum]
      exact Submodule.add_mem _ h1 h2
  -- Unpack `hrel` and lift chains
  obtain ⟨z1, a, b, z0, hz1, hz0, hsum, hda⟩ := hrel
  obtain ⟨a_abs, ha_abs⟩ := pr_surj (R := R) ({y0_p}ᶜ : Set M) (m + 1) a
  obtain ⟨b_abs, hb_abs⟩ := pr_surj (R := R) (Subtype.val ⁻¹' ({y1_p}ᶜ : Set Y) : Set ↥G_p) (m + 1) b
  obtain ⟨z0_abs, hz0_abs⟩ := pr_surj (R := R) ({a0_p}ᶜ : Set A) m
    (((HA.singularPair R ({a0_p}ᶜ : Set A)).iCycles m).hom z0)
  obtain ⟨z1_abs, hz1_abs⟩ := pr_surj (R := R) ({y1_p}ᶜ : Set Y) (m + 1)
    (((HA.singularPair R ({y1_p}ᶜ : Set Y)).iCycles (m + 1)).hom z1)
  have hz0_rel : RelC R ({a0_p}ᶜ : Set A) m z0_abs := by
    unfold RelC
    rw [hz0_abs]
    exact ConcreteCategory.congr_hom ((HA.singularPair R ({a0_p}ᶜ : Set A)).iCycles_d m _) z0
  have hz1_rel : RelC R ({y1_p}ᶜ : Set Y) (m + 1) z1_abs := by
    unfold RelC
    rw [hz1_abs]
    exact ConcreteCategory.congr_hom ((HA.singularPair R ({y1_p}ᶜ : Set Y)).iCycles_d (m + 1) _) z1
  have hz0_cl : cl R ({a0_p}ᶜ : Set A) m z0_abs = α₀ := by
    rw [cl_of hz0_rel, chainClass_eq _ _ _ hz0_rel z0 hz0_abs.symm]
    exact hz0
  have hz1_cl : cl R ({y1_p}ᶜ : Set Y) (m + 1) z1_abs = cl R ({y1_p}ᶜ : Set Y) (m + 1) a1_p_ch := by
    rw [cl_of hz1_rel, chainClass_eq _ _ _ hz1_rel z1 hz1_abs.symm]
    exact hz1
  have hsum_supp : z1_abs - push R (m + 1) f0_p a_abs -
      push R (m + 1) ⟨Subtype.val, continuous_subtype_val⟩ b_abs ∈ supp R ({y1_p}ᶜ : Set Y) (m + 1) := by
    rw [← pr_eq_zero, map_sub, map_sub, sub_eq_zero, sub_eq_iff_eq_add, hz1_abs]
    have e1 := pairMap_pr ({y0_p}ᶜ : Set M) ({y1_p}ᶜ : Set Y) f0_p hf0p_m (m + 1) a_abs
    have e2 := pairMap_pr (Subtype.val ⁻¹' ({y1_p}ᶜ : Set Y) : Set ↥G_p) ({y1_p}ᶜ : Set Y)
      ⟨Subtype.val, continuous_subtype_val⟩ (fun _ h => h) (m + 1) b_abs
    rw [ha_abs] at e1
    rw [hb_abs] at e2
    rw [← e1, ← e2]
    exact hsum.trans (add_comm _ _)
  have hdiff_rel : RelC R ({y1_p}ᶜ : Set Y) (m + 1) (z1_abs - a1_p_ch) := rel_sub hz1_rel ha1_rel
  have hdiff_cl : cl R ({y1_p}ᶜ : Set Y) (m + 1) (z1_abs - a1_p_ch) = 0 := by
    rw [cl_sub hz1_rel ha1_rel, hz1_cl, sub_self]
  obtain ⟨w_abs, hw_supp⟩ := (cl_eq_zero_iff hdiff_rel).mp hdiff_cl
  have hda_supp : bd R m a_abs - push R m i0_p z0_abs ∈ supp R ({y0_p}ᶜ : Set M) m := by
    have h1 : (HA.singularPair R ({y0_p}ᶜ : Set M)).d (m + 1) m
        (pr R ({y0_p}ᶜ : Set M) (m + 1) a_abs) =
        pr R ({y0_p}ᶜ : Set M) m (bd R m a_abs) :=
      ConcreteCategory.congr_hom ((HA.singularPairProj R ({y0_p}ᶜ : Set M)).comm (m + 1) m) a_abs
    have h2 := pairMap_pr ({a0_p}ᶜ : Set A) ({y0_p}ᶜ : Set M) i0_p hi0p_m m z0_abs
    rw [← pr_eq_zero, map_sub, sub_eq_zero, ← h1, ha_abs, hda, ← hz0_abs]
    exact h2
  obtain ⟨C1, hC1, hC1c, hsumC1⟩ := compact_supp hsum_supp
  obtain ⟨C2, hC2, hC2c, hwC2⟩ := compact_supp hw_supp
  obtain ⟨C3, hC3, hC3c, hdaC3⟩ := compact_supp hda_supp
  obtain ⟨C4, hC4, hC4c, hz0C4⟩ := compact_rel hz0_rel
  let Nset : Set M := (U_p : Set M) ∩ f0_p ⁻¹' (C1 ∪ C2)ᶜ ∩ C3ᶜ ∩ (i0_p '' C4)ᶜ
  have hNopen : IsOpen Nset := by
    refine ((U_p.2.inter ?_).inter hC3c.isClosed.isOpen_compl).inter
      (hC4c.image i0_p.continuous).isClosed.isOpen_compl
    exact (hC1c.union hC2c).isClosed.isOpen_compl.preimage f0_p.continuous
  let N : Opens M := ⟨Nset, hNopen⟩
  have hy0N : y0_p ∈ N := by
    refine ⟨⟨⟨hy0Up, ?_⟩, ?_⟩, ?_⟩
    · intro hmem
      rcases hmem with h1 | h2
      · exact hC1 h1 rfl
      · exact hC2 h2 rfl
    · exact fun h3 => hC3 h3 rfl
    · rintro ⟨w, hw, heq⟩
      exact hC4 hw (Set.mem_singleton_iff.mpr (hi0p_inj heq))
  -- Data for `(eB_* (-z0_abs), a_abs)` on `N`
  have hdata_a : Data (R := R) (B := B) (m + 1) (N : Set M)
      (push R m (eB : C(A, ↥B)) (-z0_abs)) a_abs := by
    constructor
    · have hneg : RelC R C4 m (-z0_abs) := by simpa using rel_smul (-1 : R) hz0C4
      have hm_eB : Set.MapsTo (eB : C(A, ↥B)) C4 (jB B ⁻¹' (N : Set M)ᶜ) := by
        intro w hw hmem
        exact hmem.2 ⟨w, hw, rfl⟩
      exact (pm_cl (R := R) (eB : C(A, ↥B)) hm_eB hneg).1
    · change bd R m a_abs + push R m (jB B) (push R m (eB : C(A, ↥B)) (-z0_abs)) ∈
        supp R (N : Set M)ᶜ m
      rw [← push_comp, heB_comp, map_neg, ← sub_eq_add_neg]
      exact supp_mono (A := C3) (B := (N : Set M)ᶜ) (fun x hx hmem => hmem.1.2 hx) m hdaC3
  have hf0p_bij : ∀ (x : M) (hx : x ∉ B)
      (hm : Set.MapsTo f0_p ({x}ᶜ : Set M) ({f0_p x}ᶜ : Set Y)),
      Function.Bijective (pm (R := R) ({x}ᶜ : Set M) ({f0_p x}ᶜ : Set Y) f0_p hm (m + 1)) := by
    intro x hx hm
    let V : Set M := Bᶜ
    let inclV : C(↥V, M) := ⟨Subtype.val, continuous_subtype_val⟩
    let fV : C(↥V, Y) := f0_p.comp inclV
    have hV_open : IsOpen V := hB_closed.isOpen_compl
    have hfV_emb : IsOpenEmbedding fV := by
      have h_emb : Topology.IsEmbedding fV :=
        ((Topology.IsEmbedding.mk hf₀_ind hf₀_inj).prodMap Topology.IsEmbedding.id).comp
          Topology.IsEmbedding.subtypeVal
      refine Topology.IsOpenEmbedding.mk h_emb ?_
      have hr : Set.range fV = G₀ᶜ ×ˢ (Set.univ : Set E_comp) := by
        ext ⟨z, e⟩
        simp only [Set.mem_range, fV, inclV, f0_p, ContinuousMap.comp_apply,
          ContinuousMap.coe_mk, Subtype.exists, Set.mem_prod, Set.mem_univ, and_true]
        constructor
        · rintro ⟨⟨w, ew⟩, hwB, hEq⟩
          have hz : f₀ w = z := congrArg Prod.fst hEq
          rw [← hz]
          exact ⟨hf₀_not_G w (fun h => hwB ⟨h, trivial⟩), trivial⟩
        · intro hz
          have hz' : z ∈ f₀ '' (B₀ᶜ : Set M₀) := by rw [hf₀_open_img]; exact hz.1
          obtain ⟨w, hw, rfl⟩ := hz'
          exact ⟨(w, e), fun h => hw h.1, rfl⟩
      rw [hr]
      exact hG₀_closed.isOpen_compl.prod isOpen_univ
    let A' : Set ↥V := Subtype.val ⁻¹' ({x}ᶜ : Set M)
    have h1 : Set.MapsTo inclV A' ({x}ᶜ : Set M) := fun _ h => h
    have h2 : Set.MapsTo fV A' ({f0_p x}ᶜ : Set Y) := fun u hu => hm hu
    have b1 := emb_bij (R := R) inclV hV_open.isOpenEmbedding_subtypeVal {x} isClosed_singleton
      (Set.singleton_subset_iff.mpr ⟨⟨x, hx⟩, rfl⟩) A' rfl h1 (m + 1)
    have b2 := emb_bij (R := R) fV hfV_emb {f0_p x} isClosed_singleton
      (Set.singleton_subset_iff.mpr ⟨⟨x, hx⟩, rfl⟩) A' (by
        ext u
        simp only [A', Set.mem_preimage, Set.mem_compl_iff, Set.mem_singleton_iff, fV, inclV,
          ContinuousMap.comp_apply, ContinuousMap.coe_mk]
        exact ⟨fun h e => h (hf0p_inj e), fun h e => h (congrArg f0_p e)⟩) h2 (m + 1)
    have hcomp : (pm (R := R) ({x}ᶜ : Set M) ({f0_p x}ᶜ : Set Y) f0_p hm (m + 1) : _ → _) ∘
        pm A' ({x}ᶜ : Set M) inclV h1 (m + 1) =
        pm A' ({f0_p x}ᶜ : Set Y) fV h2 (m + 1) := by
      funext u
      exact pm_comp (R := R) inclV h1 f0_p hm (m + 1) u
    rw [← Function.Bijective.of_comp_iff _ b1, hcomp]
    exact b2
  -- Use `prodHalfChart_aux` + `exists_datum` to compare `(eB_* a0_p_ch, b0_p_ch)` and `(eB_* (-z0_abs), a_abs)`
  obtain ⟨χ, hχ_src, hχ_fst⟩ := prodHalfChart_aux mt q hfq χ₀
  have hy0χ : y0_p ∈ χ.source := (hχ_src y0_p).mpr hy₀χ₀
  have hχ : ∀ z ∈ χ.source, z ∈ B ↔ (χ z).1.1 = 0 := fun z hz => by
    rw [hχ_src] at hz
    rw [hχ_fst]
    exact ⟨fun hzB => (hχ₀ z.1 hz).mp hzB.1, fun h0 => ⟨(hχ₀ z.1 hz).mpr h0, trivial⟩⟩
  obtain ⟨D⟩ := exists_datum R hB_closed m χ hχ ⟨y0_p, ⟨y₀.property, trivial⟩⟩ hy0χ N hy0N
  have hdata0_N : Data (R := R) (B := B) (m + 1) (N : Set M)
      (push R m (eB : C(A, ↥B)) a0_p_ch) b0_p_ch :=
    data_mono (fun x hx => hx.1.1.1) hdata0_p
  obtain ⟨r0, hI0, hBd0⟩ := D.main (N : Set M) (push R m (eB : C(A, ↥B)) a0_p_ch) b0_p_ch
    hdata0_N D.hKN
  obtain ⟨ra, hIa, hBda⟩ := D.main (N : Set M) (push R m (eB : C(A, ↥B)) (-z0_abs)) a_abs
    hdata_a D.hKN
  obtain ⟨x, hxW, hxB⟩ := D.hne
  have hxK : x ∈ D.K := D.hWK hxW
  have hxN : x ∈ (N : Set M) := D.hKN hxK
  have hx1_notB : x.1 ∉ B₀ := fun h => hxB ⟨h, trivial⟩
  -- At `x = (x.1, x.2) ∈ N \ B`, show `cl {x}ᶜ a_abs = cl {x}ᶜ b0_p_ch`
  have hcl_eq_x : cl R ({x}ᶜ : Set M) (m + 1) a_abs = cl R ({x}ᶜ : Set M) (m + 1) b0_p_ch := by
    have hm : Set.MapsTo f0_p ({x}ᶜ : Set M) ({f0_p x}ᶜ : Set Y) :=
      fun _ hz h => hz (hf0p_inj (Set.mem_singleton_iff.mp h))
    apply (hf0p_bij x hxB hm).injective
    obtain ⟨ha1_x1, hgm_x1⟩ := hgerm x.1 hxN.1.1.1.1 hx1_notB
    have hv_x2 : RelC R ({x.2}ᶜ : Set E_comp) q v_ch :=
      rel_mono (A := (B_E : Set E_comp)ᶜ) (B := {x.2}ᶜ)
        (fun e he h => he (Set.mem_singleton_iff.mp h ▸ hxN.1.1.1.2)) hv_BE
    have hb0_x1 : RelC R ({x.1}ᶜ : Set M₀) (mt + 1) b₀ :=
      data_relI hdata₀ x.1 hxN.1.1.1.1 hx1_notB
    have hpc_b0 := pointCross_cl (R := R) hl x.1 x.2 (mt + 1) q b₀ v_ch hb0_x1 hv_x2
    have hpc_a1 := pointCross_cl (R := R) hl (f₀ x.1) x.2 (mt + 1) q a₁ v_ch ha1_x1 hv_x2
    have hnat : pm (R := R) ({x}ᶜ : Set M) ({f0_p x}ᶜ : Set Y) f0_p hm (m + 1)
        (cl R ({x}ᶜ : Set M) (m + 1) b0_p_ch) =
        cl R ({f0_p x}ᶜ : Set Y) (m + 1) a1_p_ch := by
      have aux_nat : ∀ (n : ℕ) (hn : mt + 1 + q = n)
          (hm' : Set.MapsTo f₀ ({x.1}ᶜ : Set M₀) ({f₀ x.1}ᶜ : Set Y₀)),
          pm (R := R) ({x}ᶜ : Set M) ({f0_p x}ᶜ : Set Y) f0_p hm n
            (cl R ({x}ᶜ : Set M) n (sh R (mt + 1) q n hn b₀ v_ch)) =
          cl R ({f0_p x}ᶜ : Set Y) n (sh R (mt + 1) q n hn a₁ v_ch) := by
        intro n hn hm'
        subst hn
        change pm (R := R) ({(x.1, x.2)}ᶜ : Set M) ({(f₀ x.1, x.2)}ᶜ : Set Y) f0_p hm (mt + 1 + q)
            (cl R ({(x.1, x.2)}ᶜ : Set M) (mt + 1 + q) (sh R (mt + 1) q (mt + 1 + q) rfl b₀ v_ch)) =
          cl R ({(f₀ x.1, x.2)}ᶜ : Set Y) (mt + 1 + q) (sh R (mt + 1) q (mt + 1 + q) rfl a₁ v_ch)
        rw [← hpc_b0.2, ← hpc_a1.2, ← hgm_x1 hm']
        have hcn := HA.Impl.LocalCross.pointCross_natural R hl x.1 x.2 (f₀ x.1) x.2
          f₀ (ContinuousMap.id E_comp) hm' (fun _ h => h) hm (mt + 1) q
          (cl R ({x.1}ᶜ : Set M₀) (mt + 1) b₀) (cl R ({x.2}ᶜ : Set E_comp) q v_ch)
        have hid_v : pm (R := R) ({x.2}ᶜ : Set E_comp) ({x.2}ᶜ : Set E_comp)
            (ContinuousMap.id E_comp) (fun _ h => h) q (cl R ({x.2}ᶜ : Set E_comp) q v_ch) =
            cl R ({x.2}ᶜ : Set E_comp) q v_ch := by
          rw [(pm_cl (R := R) (ContinuousMap.id E_comp) (fun _ h => h) hv_x2).2, push_id]
        have hf0p_eq : f0_p = f₀.prodMap (ContinuousMap.id E_comp) := by ext ⟨_, _⟩ <;> rfl
        have hpm_eq : pm (R := R) ({(x.1, x.2)}ᶜ : Set M) ({(f₀ x.1, x.2)}ᶜ : Set Y) f0_p hm
              (mt + 1 + q) =
            pm (R := R) ({(x.1, x.2)}ᶜ : Set M) ({(f₀ x.1, x.2)}ᶜ : Set Y)
              (f₀.prodMap (ContinuousMap.id E_comp)) (hf0p_eq ▸ hm) (mt + 1 + q) := by
          have aux : ∀ (g1 g2 : C(M, Y)) (hg : g1 = g2)
              (hm1 : Set.MapsTo g1 ({(x.1, x.2)}ᶜ : Set M) ({(f₀ x.1, x.2)}ᶜ : Set Y)),
              pm (R := R) ({(x.1, x.2)}ᶜ : Set M) ({(f₀ x.1, x.2)}ᶜ : Set Y) g1 hm1 (mt + 1 + q) =
              pm (R := R) ({(x.1, x.2)}ᶜ : Set M) ({(f₀ x.1, x.2)}ᶜ : Set Y) g2 (hg ▸ hm1) (mt + 1 + q) := by
            intro g1 g2 hg hm1; subst hg; rfl
          exact aux f0_p (f₀.prodMap (ContinuousMap.id E_comp)) hf0p_eq hm
        rw [hpm_eq]
        have hcn' : pm (R := R) ({(x.1, x.2)}ᶜ : Set M) ({(f₀ x.1, x.2)}ᶜ : Set Y)
              (f₀.prodMap (ContinuousMap.id E_comp)) (hf0p_eq ▸ hm) (mt + 1 + q)
              (HA.pointCross R hl x.1 x.2 (mt + 1) q
                (cl R ({x.1}ᶜ : Set M₀) (mt + 1) b₀ ⊗ₜ[R] cl R ({x.2}ᶜ : Set E_comp) q v_ch)) =
            HA.pointCross R hl (f₀ x.1) x.2 (mt + 1) q
              (pm (R := R) ({x.1}ᶜ : Set M₀) ({f₀ x.1}ᶜ : Set Y₀) f₀ hm' (mt + 1)
                (cl R ({x.1}ᶜ : Set M₀) (mt + 1) b₀) ⊗ₜ[R]
              pm (R := R) ({x.2}ᶜ : Set E_comp) ({x.2}ᶜ : Set E_comp)
                (ContinuousMap.id E_comp) (fun _ h => h) q (cl R ({x.2}ᶜ : Set E_comp) q v_ch)) :=
          hcn
        rw [hid_v] at hcn'
        exact hcn'
      exact aux_nat (m + 1) (by omega) (fun _ hz h => hz (hf₀_inj (Set.mem_singleton_iff.mp h)))
    rw [hnat]
    have ha_rel : RelC R ({x}ᶜ : Set M) (m + 1) a_abs := data_relI hdata_a x hxN hxB
    have ha1_p_x : RelC R ({f0_p x}ᶜ : Set Y) (m + 1) a1_p_ch := by
      have aux_rel : ∀ (n : ℕ) (hn : mt + 1 + q = n),
          RelC R ({f0_p x}ᶜ : Set Y) n (sh R (mt + 1) q n hn a₁ v_ch) := by
        intro n hn; subst hn; exact hpc_a1.1
      exact aux_rel (m + 1) (by omega)
    rw [(pm_cl (R := R) f0_p hm ha_rel).2]
    have hC1_sub : C1 ⊆ ({f0_p x}ᶜ : Set Y) := fun z hz h =>
      hxN.1.1.2 (Or.inl (Set.mem_singleton_iff.mp h ▸ hz))
    have hC2_sub : C2 ⊆ ({f0_p x}ᶜ : Set Y) := fun z hz h =>
      hxN.1.1.2 (Or.inr (Set.mem_singleton_iff.mp h ▸ hz))
    have hG_sub : G_p ⊆ ({f0_p x}ᶜ : Set Y) := fun z hz h =>
      hf₀_not_G x.1 hx1_notB (by
        have h1 : z.1 = f₀ x.1 := congrArg Prod.fst (Set.mem_singleton_iff.mp h)
        exact h1 ▸ hz.1)
    have hpush_rel : RelC R ({f0_p x}ᶜ : Set Y) (m + 1) (push R (m + 1) f0_p a_abs) :=
      (pm_cl (R := R) f0_p hm ha_rel).1
    have hb_supp' : push R (m + 1) ⟨Subtype.val, continuous_subtype_val⟩ b_abs ∈
        supp R ({f0_p x}ᶜ : Set Y) (m + 1) :=
      supp_mono hG_sub (m + 1) (push_mem_supp R G_p (m + 1) b_abs)
    have hsum' : z1_abs - push R (m + 1) f0_p a_abs ∈ supp R ({f0_p x}ᶜ : Set Y) (m + 1) := by
      have h1 := supp_mono hC1_sub (m + 1) hsumC1
      have h2 := Submodule.add_mem _ h1 hb_supp'
      simpa [sub_add_cancel] using h2
    have hw' : (z1_abs - a1_p_ch) - bd R (m + 1) w_abs ∈ supp R ({f0_p x}ᶜ : Set Y) (m + 1) :=
      supp_mono hC2_sub (m + 1) hwC2
    have hdiff_supp : (push R (m + 1) f0_p a_abs - a1_p_ch) - bd R (m + 1) w_abs ∈
        supp R ({f0_p x}ᶜ : Set Y) (m + 1) := by
      have h := Submodule.sub_mem _ hw' hsum'
      rwa [abel_four] at h
    have hzero : cl R ({f0_p x}ᶜ : Set Y) (m + 1) (push R (m + 1) f0_p a_abs - a1_p_ch) = 0 :=
      (cl_eq_zero_iff (rel_sub hpush_rel ha1_p_x)).mpr ⟨w_abs, hdiff_supp⟩
    rw [cl_sub hpush_rel ha1_p_x, sub_eq_zero] at hzero
    exact hzero
  -- Compare coefficients `r0 = ra` via `D.genI`
  have hr_eq : r0 = ra := by
    have h1 := hI0 x hxK hxB
    have h2 := hIa x hxK hxB
    rw [hcl_eq_x, h1] at h2
    exact (D.genI x hxW hxB).1 h2
  -- Deduce equality of boundary classes on `B`, then pull back along `eB.symm`
  have hbd_eq : cl R ({⟨y0_p, ⟨y₀.property, trivial⟩⟩}ᶜ : Set ↥B) m
      (push R m (eB : C(A, ↥B)) a0_p_ch) =
      cl R ({⟨y0_p, ⟨y₀.property, trivial⟩⟩}ᶜ : Set ↥B) m
      (push R m (eB : C(A, ↥B)) (-z0_abs)) := by
    change cl R ({⟨y0_p, ⟨y₀.property, trivial⟩⟩}ᶜ : Set ↥B) (m + 1 - 1) _ =
      cl R ({⟨y0_p, ⟨y₀.property, trivial⟩⟩}ᶜ : Set ↥B) (m + 1 - 1) _
    rw [hBd0 ⟨y0_p, ⟨y₀.property, trivial⟩⟩ (D.hWK D.hzW),
      hBda ⟨y0_p, ⟨y₀.property, trivial⟩⟩ (D.hWK D.hzW), hr_eq]
  have heB_symm_m : Set.MapsTo (eB.symm : C(↥B, A))
      ({⟨y0_p, ⟨y₀.property, trivial⟩⟩}ᶜ : Set ↥B) ({a0_p}ᶜ : Set A) := by
    intro u hu hEq
    have h1 : u = ⟨y0_p, ⟨y₀.property, trivial⟩⟩ := by
      calc u = eB (eB.symm u) := (eB.apply_symm_apply u).symm
        _ = eB a0_p := congrArg eB (Set.mem_singleton_iff.mp hEq)
        _ = ⟨y0_p, ⟨y₀.property, trivial⟩⟩ := rfl
    exact hu (Set.mem_singleton_iff.mpr h1)
  have heB_maps : Set.MapsTo (eB : C(A, ↥B)) ({a0_p}ᶜ : Set A)
      ({⟨y0_p, ⟨y₀.property, trivial⟩⟩}ᶜ : Set ↥B) :=
    fun _ hu hEq => hu (eB.injective (Set.mem_singleton_iff.mp hEq))
  have hneg_rel : RelC R ({a0_p}ᶜ : Set A) m (-z0_abs) := by
    simpa using rel_smul (-1 : R) hz0_rel
  have hpm1 := (pm_cl (R := R) (eB.symm : C(↥B, A)) heB_symm_m
    (pm_cl (R := R) (eB : C(A, ↥B)) heB_maps hpc0.1).1).2
  have hpm2 := (pm_cl (R := R) (eB.symm : C(↥B, A)) heB_symm_m
    (pm_cl (R := R) (eB : C(A, ↥B)) heB_maps hneg_rel).1).2
  have hcomp_id : (eB.symm : C(↥B, A)).comp (eB : C(A, ↥B)) = ContinuousMap.id A := by
    apply ContinuousMap.ext
    intro u
    exact eB.left_inv u
  have hpull1 : push R m (eB.symm : C(↥B, A)) (push R m (eB : C(A, ↥B)) a0_p_ch) = a0_p_ch := by
    rw [← push_comp, hcomp_id, push_id]
  have hpull2 : push R m (eB.symm : C(↥B, A)) (push R m (eB : C(A, ↥B)) (-z0_abs)) = -z0_abs := by
    rw [← push_comp, hcomp_id, push_id]
  rw [hpull1] at hpm1
  rw [hpull2] at hpm2
  have hcl_neg : cl R ({a0_p}ᶜ : Set A) m (-z0_abs) = -α₀ := by
    have h := cl_smul (-1 : R) hz0_rel
    rw [neg_one_smul, neg_one_smul, hz0_cl] at h
    exact h
  have heq_neg : cl R ({a0_p}ᶜ : Set A) m a0_p_ch = -α₀ := by
    rw [← hpm1, hbd_eq, hpm2, hcl_neg]
  exact neg_eq_iff_eq_neg.mp heq_neg.symm

/-- Given a `ProdCornerRel` splitting of `HA.pointCross ... (c1 ⊗ₜ v)` against `α0` and
relief-cycle data `(a0, b0)` on `closedAtlas SA hv t` and `a1` on
`BoundaryRegular (closedAtlas SA hv s) I` matching `GermBoundary`, deduces
`α0 = -(HA.pointCross ... (c0 ⊗ₜ v))`. -/
theorem prodCornerRel_relief_neg
    {X S ι : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [PartialOrder S] [Fintype S] [DecidableEq ι] [Fintype ι] {d : ℤ}
    (SA : StratifiedAtlas X S ι d) (hv : ClosedStratumValid SA)
    (R : Type) [CommRing R] (hl : HA.RelativeShuffleLeibniz R)
    (t s : S) (hts : t < s) (hsat : ∀ r : S, t < r → r < s → False)
    (hdim : SA.baseStrata.dim s = SA.baseStrata.dim t + 1)
    (I : Finset ι) (y0 : GA.BoundaryRegular (closedAtlas SA hv t) I)
    (U : Opens ((closedAtlas SA hv t).Regular I)) (hy0U : y0.val ∈ U)
    (a0 : singularChain R (↑(bdSet (closedAtlas SA hv t) I))
      (GA.regDim (closedAtlas SA hv t) I - 1))
    (b0 : singularChain R ((closedAtlas SA hv t).Regular I)
      (GA.regDim (closedAtlas SA hv t) I))
    (hdata0 : Data (R := R) (B := bdSet (closedAtlas SA hv t) I)
      (GA.regDim (closedAtlas SA hv t) I) (U : Set _) a0 b0)
    (a1 : singularChain R (GA.BoundaryRegular (closedAtlas SA hv s) I)
      (GA.regDim (closedAtlas SA hv t) I))
    (ha1_y1 : RelC R ({inclBd SA hv t s hts I y0}ᶜ : Set _)
      (GA.regDim (closedAtlas SA hv t) I) a1)
    (hgerm : ∀ y' ∈ (U : Set _), y' ∉ bdSet (closedAtlas SA hv t) I →
      RelC R ({faceIncl SA hv t s hts I y'}ᶜ : Set _) (GA.regDim (closedAtlas SA hv t) I) a1 ∧
      ∀ (hm : Set.MapsTo (faceIncl SA hv t s hts I)
          ({y'}ᶜ : Set _) ({faceIncl SA hv t s hts I y'}ᶜ : Set _)),
        pm (R := R) ({y'}ᶜ : Set _) ({faceIncl SA hv t s hts I y'}ᶜ : Set _)
          (faceIncl SA hv t s hts I) hm (GA.regDim (closedAtlas SA hv t) I)
          (cl R ({y'}ᶜ : Set _) (GA.regDim (closedAtlas SA hv t) I) b0) =
        cl R ({faceIncl SA hv t s hts I y'}ᶜ : Set _) (GA.regDim (closedAtlas SA hv t) I) a1)
    (v : GA.ObsLine SA.atlas.lab (Finset.univ \ I) R)
    (α0 : (boundarySlicePair (closedAtlas SA hv t) R I y0).homology
      (GA.regDim (closedAtlas SA hv t) I - 1 + GA.dimE SA.atlas.lab (Finset.univ \ I)))
    (hdeg : GA.regDim (closedAtlas SA hv t) I = GA.regDim (closedAtlas SA hv s) I - 1)
    (hrel : ProdCornerRel SA hv R t s hts I y0
      (HA.pointCross R hl (inclBd SA hv t s hts I y0)
        (0 : GA.E SA.atlas.lab (Finset.univ \ I))
        (GA.regDim (closedAtlas SA hv s) I - 1)
        (GA.dimE SA.atlas.lab (Finset.univ \ I))
        (((eqToHom (congrArg (fun k => (HA.singularPair R
            ({inclBd SA hv t s hts I y0}ᶜ : Set _)).homology k) hdeg)).hom
          (cl R ({inclBd SA hv t s hts I y0}ᶜ : Set _)
            (GA.regDim (closedAtlas SA hv t) I) a1)) ⊗ₜ[R] v))
      α0) :
    α0 = -(HA.pointCross R hl y0 (0 : GA.E SA.atlas.lab (Finset.univ \ I))
      (GA.regDim (closedAtlas SA hv t) I - 1)
      (GA.dimE SA.atlas.lab (Finset.univ \ I))
      ((cl R ({y0}ᶜ : Set _) (GA.regDim (closedAtlas SA hv t) I - 1) a0) ⊗ₜ[R] v)) := by
  obtain ⟨mt, hmt, χ0, hy0χ0, hχ0⟩ := half_chart (closedAtlas SA hv t) I y0.val y0.property
  obtain ⟨v_ch, hv_rel, hv_cl⟩ :=
    cl_surj (R := R) ({(0 : GA.E SA.atlas.lab (Finset.univ \ I))}ᶜ : Set _)
      (GA.dimE SA.atlas.lab (Finset.univ \ I)) v
  have hf0_inj : Function.Injective (faceIncl SA hv t s hts I) := fun x y h =>
    kappaReg_injective SA hv t s hts.le I (congrArg Subtype.val h)
  have hf0_ind : Topology.IsInducing (faceIncl SA hv t s hts I) := by
    have h1 : Topology.IsInducing (fun z : (closedAtlas SA hv t).Regular I => z.val.val) :=
      Topology.IsInducing.subtypeVal.comp Topology.IsInducing.subtypeVal
    exact Topology.IsInducing.of_comp (faceIncl SA hv t s hts I).continuous
      (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_subtype_val)) h1
  have hB0_closed : IsClosed (bdSet (closedAtlas SA hv t) I) :=
    ((closedAtlas SA hv t).charts.bd_closed I).preimage continuous_subtype_val
  have hG0_closed : IsClosed (otherFaces SA hv t s hts I) := by
    have hGeq : otherFaces SA hv t s hts I = ⋃ (r : S) (_ : r < s ∧ r ≠ t),
        {z : GA.BoundaryRegular (closedAtlas SA hv s) I | SA.chartLevel I z.val.val.val ≤ r} := by
      ext z
      simp only [otherFaces, Set.mem_setOf_eq, Set.mem_iUnion]
      constructor
      · rintro ⟨r, h1, h2, h3⟩; exact ⟨r, ⟨h1, h2⟩, h3⟩
      · rintro ⟨r, ⟨h1, h2⟩, h3⟩; exact ⟨r, h1, h2, h3⟩
    rw [hGeq]
    refine isClosed_iUnion_of_finite fun r => isClosed_iUnion_of_finite fun _ => ?_
    have hc : IsClosed {x : SA.atlas.charts.space I | SA.chartLevel I x ≤ r} :=
      VA.isClosed_closedStratum (SA.chartStratification I) r
    exact hc.preimage (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_subtype_val))
  have hf0_open_img : faceIncl SA hv t s hts I '' ((bdSet (closedAtlas SA hv t) I)ᶜ : Set _) =
      (otherFaces SA hv t s hts I)ᶜ := by
    ext z
    constructor
    · rintro ⟨y', hy', rfl⟩ ⟨r, hrs, hrt, hle⟩
      have hlt_y' : ¬ SA.chartLevel I y'.val.val < t := hy'
      have heq_t : SA.chartLevel I y'.val.val = t :=
        lt_or_eq_of_le y'.val.property |>.resolve_left hlt_y'
      change SA.chartLevel I y'.val.val ≤ r at hle
      rw [heq_t] at hle
      exact hsat r (lt_of_le_of_ne hle hrt.symm) hrs
    · intro hz
      have hzs : SA.chartLevel I z.val.val.val < s := z.property
      have heq_t : SA.chartLevel I z.val.val.val = t := by
        by_contra hne
        exact hz ⟨SA.chartLevel I z.val.val.val, hzs, hne, le_rfl⟩
      let y' : (closedAtlas SA hv t).Regular I := ⟨⟨z.val.val.val, le_of_eq heq_t⟩, z.val.property⟩
      refine ⟨y', ?_, Subtype.ext (Subtype.ext (Subtype.ext rfl))⟩
      intro hlt
      change SA.chartLevel I z.val.val.val < t at hlt
      rw [heq_t] at hlt
      exact lt_irrefl t hlt
  have hfq : Module.finrank ℝ (GA.E SA.atlas.lab (Finset.univ \ I)) =
      GA.dimE SA.atlas.lab (Finset.univ \ I) :=
    VA.finrank_obstruction SA.atlas.lab (Finset.univ \ I)
  -- Identify `pointCross` with `cl` of `sh` and cast `hrel` from `regDim s - 1 + q` to `regDim t + q`
  have ha0_y0 : RelC R ({y0}ᶜ : Set _) (GA.regDim (closedAtlas SA hv t) I - 1) a0 :=
    data_relB hdata0 y0 hy0U
  have hpc0 := pointCross_cl (R := R) hl y0 (0 : GA.E SA.atlas.lab (Finset.univ \ I))
    (GA.regDim (closedAtlas SA hv t) I - 1) (GA.dimE SA.atlas.lab (Finset.univ \ I))
    a0 v_ch ha0_y0 hv_rel
  have hpc1 := pointCross_cl (R := R) hl (inclBd SA hv t s hts I y0)
    (0 : GA.E SA.atlas.lab (Finset.univ \ I))
    (GA.regDim (closedAtlas SA hv t) I) (GA.dimE SA.atlas.lab (Finset.univ \ I))
    a1 v_ch ha1_y1 hv_rel
  have hpc1_cast :
      (eqToHom (congrArg (fun k => (HA.singularPair R
        ({(inclBd SA hv t s hts I y0, (0 : GA.E SA.atlas.lab (Finset.univ \ I)))}ᶜ : Set _)).homology k)
        (show GA.regDim (closedAtlas SA hv t) I + GA.dimE SA.atlas.lab (Finset.univ \ I) =
          GA.regDim (closedAtlas SA hv s) I - 1 + GA.dimE SA.atlas.lab (Finset.univ \ I) by omega))).hom
        (cl R ({(inclBd SA hv t s hts I y0, (0 : GA.E SA.atlas.lab (Finset.univ \ I)))}ᶜ : Set _)
          (GA.regDim (closedAtlas SA hv t) I + GA.dimE SA.atlas.lab (Finset.univ \ I))
          (sh R (GA.regDim (closedAtlas SA hv t) I) (GA.dimE SA.atlas.lab (Finset.univ \ I))
            (GA.regDim (closedAtlas SA hv t) I + GA.dimE SA.atlas.lab (Finset.univ \ I)) rfl a1 v_ch)) =
      HA.pointCross R hl (inclBd SA hv t s hts I y0) (0 : GA.E SA.atlas.lab (Finset.univ \ I))
        (GA.regDim (closedAtlas SA hv s) I - 1) (GA.dimE SA.atlas.lab (Finset.univ \ I))
        (((eqToHom (congrArg (fun k => (HA.singularPair R
            ({inclBd SA hv t s hts I y0}ᶜ : Set _)).homology k) hdeg)).hom
          (cl R ({inclBd SA hv t s hts I y0}ᶜ : Set _)
            (GA.regDim (closedAtlas SA hv t) I) a1)) ⊗ₜ[R] v) := by
    have aux : ∀ (n1 n2 : ℕ) (hn : n1 = n2)
        (x : (HA.singularPair R ({inclBd SA hv t s hts I y0}ᶜ : Set _)).homology n1),
        (eqToHom (congrArg (fun k => (HA.singularPair R
          ({(inclBd SA hv t s hts I y0, (0 : GA.E SA.atlas.lab (Finset.univ \ I)))}ᶜ : Set _)).homology k)
          (congrArg (· + GA.dimE SA.atlas.lab (Finset.univ \ I)) hn))).hom
          (HA.pointCross R hl (inclBd SA hv t s hts I y0)
            (0 : GA.E SA.atlas.lab (Finset.univ \ I)) n1
            (GA.dimE SA.atlas.lab (Finset.univ \ I)) (x ⊗ₜ[R] v)) =
        HA.pointCross R hl (inclBd SA hv t s hts I y0)
          (0 : GA.E SA.atlas.lab (Finset.univ \ I)) n2
          (GA.dimE SA.atlas.lab (Finset.univ \ I))
          (((eqToHom (congrArg (fun k => (HA.singularPair R
              ({inclBd SA hv t s hts I y0}ᶜ : Set _)).homology k) hn)).hom x) ⊗ₜ[R] v) := by
      intro n1 n2 hn x; subst hn; rfl
    rw [← hpc1.2, hv_cl]
    exact aux (GA.regDim (closedAtlas SA hv t) I) (GA.regDim (closedAtlas SA hv s) I - 1) hdeg _
  have hrel_deg := cornerSplitRel_cast_n1_prod R
    (inclBd SA hv t s hts I y0, (0 : GA.E SA.atlas.lab (Finset.univ \ I)))
    (y0.val, (0 : GA.E SA.atlas.lab (Finset.univ \ I)))
    (y0, (0 : GA.E SA.atlas.lab (Finset.univ \ I)))
    ⟨fun z => (faceIncl SA hv t s hts I z.1, z.2),
      (faceIncl SA hv t s hts I).continuous.prodMap continuous_id⟩
    (fun _ hz h => by
      obtain ⟨h1, h2⟩ := Prod.ext_iff.mp (Set.mem_singleton_iff.mp h)
      exact hz (Prod.ext (kappaReg_injective SA hv t s hts.le I (congrArg Subtype.val h1)) h2))
    ⟨fun z => (z.1.val, z.2), continuous_subtype_val.prodMap continuous_id⟩
    (fun _ hz h => by
      obtain ⟨h1, h2⟩ := Prod.ext_iff.mp (Set.mem_singleton_iff.mp h)
      exact hz (Prod.ext (Subtype.ext h1) h2))
    (otherFaces SA hv t s hts I ×ˢ (Set.univ : Set (GA.E SA.atlas.lab (Finset.univ \ I))))
    (show GA.regDim (closedAtlas SA hv t) I + GA.dimE SA.atlas.lab (Finset.univ \ I) =
      GA.regDim (closedAtlas SA hv s) I - 1 + GA.dimE SA.atlas.lab (Finset.univ \ I) by omega)
    _ α0 (by rw [hpc1_cast]; exact hrel)
  -- Abstract `GA.regDim (closedAtlas SA hv t) I = mt + 1` to call `cornerSplitRel_relief_neg_abstract`
  have hwrap : ∀ (n : ℕ) (hn : n = mt + 1)
      (a0' : singularChain R (↑(bdSet (closedAtlas SA hv t) I)) (n - 1))
      (b0' : singularChain R ((closedAtlas SA hv t).Regular I) n)
      (hdata0' : Data (R := R) (B := bdSet (closedAtlas SA hv t) I) n (U : Set _) a0' b0')
      (a1' : singularChain R (GA.BoundaryRegular (closedAtlas SA hv s) I) n)
      (ha1_y1' : RelC R ({inclBd SA hv t s hts I y0}ᶜ : Set _) n a1')
      (hgerm' : ∀ y' ∈ (U : Set _), y' ∉ bdSet (closedAtlas SA hv t) I →
        RelC R ({faceIncl SA hv t s hts I y'}ᶜ : Set _) n a1' ∧
        ∀ (hm : Set.MapsTo (faceIncl SA hv t s hts I)
            ({y'}ᶜ : Set _) ({faceIncl SA hv t s hts I y'}ᶜ : Set _)),
          pm (R := R) ({y'}ᶜ : Set _) ({faceIncl SA hv t s hts I y'}ᶜ : Set _)
            (faceIncl SA hv t s hts I) hm n
            (cl R ({y'}ᶜ : Set _) n b0') =
          cl R ({faceIncl SA hv t s hts I y'}ᶜ : Set _) n a1')
      (α0' : (HA.singularPair R ({(y0, (0 : GA.E SA.atlas.lab (Finset.univ \ I)))}ᶜ : Set _)).homology
        (n - 1 + GA.dimE SA.atlas.lab (Finset.univ \ I)))
      (hrel' : CornerSplitRel R
        (inclBd SA hv t s hts I y0, (0 : GA.E SA.atlas.lab (Finset.univ \ I)))
        (y0.val, (0 : GA.E SA.atlas.lab (Finset.univ \ I)))
        (y0, (0 : GA.E SA.atlas.lab (Finset.univ \ I)))
        ⟨fun z => (faceIncl SA hv t s hts I z.1, z.2),
          (faceIncl SA hv t s hts I).continuous.prodMap continuous_id⟩
        (fun _ hz h => by
          obtain ⟨h1, h2⟩ := Prod.ext_iff.mp (Set.mem_singleton_iff.mp h)
          exact hz (Prod.ext (kappaReg_injective SA hv t s hts.le I (congrArg Subtype.val h1)) h2))
        ⟨fun z => (z.1.val, z.2), continuous_subtype_val.prodMap continuous_id⟩
        (fun _ hz h => by
          obtain ⟨h1, h2⟩ := Prod.ext_iff.mp (Set.mem_singleton_iff.mp h)
          exact hz (Prod.ext (Subtype.ext h1) h2))
        (otherFaces SA hv t s hts I ×ˢ (Set.univ : Set (GA.E SA.atlas.lab (Finset.univ \ I))))
        (n + GA.dimE SA.atlas.lab (Finset.univ \ I))
        (n - 1 + GA.dimE SA.atlas.lab (Finset.univ \ I))
        (cl R ({(inclBd SA hv t s hts I y0, (0 : GA.E SA.atlas.lab (Finset.univ \ I)))}ᶜ : Set _)
          (n + GA.dimE SA.atlas.lab (Finset.univ \ I))
          (sh R n (GA.dimE SA.atlas.lab (Finset.univ \ I))
            (n + GA.dimE SA.atlas.lab (Finset.univ \ I)) rfl a1' v_ch))
        α0'),
      α0' = -(cl R ({(y0, (0 : GA.E SA.atlas.lab (Finset.univ \ I)))}ᶜ : Set _)
        (n - 1 + GA.dimE SA.atlas.lab (Finset.univ \ I))
        (sh R (n - 1) (GA.dimE SA.atlas.lab (Finset.univ \ I))
          (n - 1 + GA.dimE SA.atlas.lab (Finset.univ \ I)) rfl a0' v_ch)) := by
    intro n hn a0' b0' hdata0' a1' ha1_y1' hgerm' α0' hrel'
    subst hn
    exact cornerSplitRel_relief_neg_abstract R hl
      (bdSet (closedAtlas SA hv t) I) hB0_closed
      (otherFaces SA hv t s hts I) hG0_closed
      (faceIncl SA hv t s hts I) hf0_ind hf0_inj hf0_open_img
      y0 mt (GA.dimE SA.atlas.lab (Finset.univ \ I)) hfq
      χ0 hy0χ0 hχ0 U hy0U a0' b0' hdata0' a1' ha1_y1' hgerm' v_ch hv_rel α0'
      (by
        refine cornerSplitRel_cast_n1_prod R _ _ _ _ _ _ _ _
          (show mt + GA.dimE SA.atlas.lab (Finset.univ \ I) + 1 =
            mt + 1 + GA.dimE SA.atlas.lab (Finset.univ \ I) by omega) _ α0' ?_
        have hsh_eq : (eqToHom (congrArg (fun k => (HA.singularPair R
            ({(inclBd SA hv t s hts I y0, (0 : GA.E SA.atlas.lab (Finset.univ \ I)))}ᶜ : Set _)).homology k)
            (show mt + GA.dimE SA.atlas.lab (Finset.univ \ I) + 1 =
              mt + 1 + GA.dimE SA.atlas.lab (Finset.univ \ I) by omega))).hom
            (cl R ({(inclBd SA hv t s hts I y0, (0 : GA.E SA.atlas.lab (Finset.univ \ I)))}ᶜ : Set _)
              (mt + GA.dimE SA.atlas.lab (Finset.univ \ I) + 1)
              (sh R (mt + 1) (GA.dimE SA.atlas.lab (Finset.univ \ I))
                (mt + GA.dimE SA.atlas.lab (Finset.univ \ I) + 1) (by omega) a1' v_ch)) =
            cl R ({(inclBd SA hv t s hts I y0, (0 : GA.E SA.atlas.lab (Finset.univ \ I)))}ᶜ : Set _)
              (mt + 1 + GA.dimE SA.atlas.lab (Finset.univ \ I))
              (sh R (mt + 1) (GA.dimE SA.atlas.lab (Finset.univ \ I))
                (mt + 1 + GA.dimE SA.atlas.lab (Finset.univ \ I)) rfl a1' v_ch) := by
          have aux : ∀ (k1 k2 : ℕ) (h1 : mt + 1 + GA.dimE SA.atlas.lab (Finset.univ \ I) = k1)
              (h2 : mt + 1 + GA.dimE SA.atlas.lab (Finset.univ \ I) = k2) (hk : k1 = k2),
              (eqToHom (congrArg (fun k => (HA.singularPair R
                ({(inclBd SA hv t s hts I y0, (0 : GA.E SA.atlas.lab (Finset.univ \ I)))}ᶜ : Set _)).homology k)
                hk)).hom
                (cl R _ k1 (sh R (mt + 1) (GA.dimE SA.atlas.lab (Finset.univ \ I)) k1 h1 a1' v_ch)) =
              cl R _ k2 (sh R (mt + 1) (GA.dimE SA.atlas.lab (Finset.univ \ I)) k2 h2 a1' v_ch) := by
            intro k1 k2 h1 h2 hk; subst hk; rfl
          exact aux _ _ (by omega) rfl (by omega)
        change CornerSplitRel R (inclBd SA hv t s hts I y0, 0) (y0.val, 0) (y0, 0) _ _ _ _ _ _ _
          ((eqToHom (congrArg (fun k => (HA.singularPair R
            ({(inclBd SA hv t s hts I y0, (0 : GA.E SA.atlas.lab (Finset.univ \ I)))}ᶜ : Set _)).homology k)
            (show mt + GA.dimE SA.atlas.lab (Finset.univ \ I) + 1 =
              mt + 1 + GA.dimE SA.atlas.lab (Finset.univ \ I) by omega))).hom
            (cl R ({(inclBd SA hv t s hts I y0, (0 : GA.E SA.atlas.lab (Finset.univ \ I)))}ᶜ : Set _)
              (mt + GA.dimE SA.atlas.lab (Finset.univ \ I) + 1)
              (sh R (mt + 1) (GA.dimE SA.atlas.lab (Finset.univ \ I))
                (mt + GA.dimE SA.atlas.lab (Finset.univ \ I) + 1) (by omega) a1' v_ch)))
          α0'
        rw [hsh_eq]
        exact hrel')
  have hres := hwrap (GA.regDim (closedAtlas SA hv t) I) hmt a0 b0 hdata0 a1 ha1_y1 hgerm α0 hrel_deg
  exact hres.trans (congrArg Neg.neg (by rw [← hv_cl]; exact hpc0.2.symm))

/-- Sign-correct relief-cycle matching between a boundary class `α1` on `s` and a boundary class `α0`
on `t`, directly matching the mapping-cone differential `d b0_c + (i0)_* a0_c = 0` near `(y0, 0)`
and the face comparison `f0_* [b0_c] = [a1_c]` at nearby interior points `(x1, 0)`. -/
def CornerReliefMatch
    {X S ι : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [PartialOrder S] [Fintype S] [DecidableEq ι] [Fintype ι] {d : ℤ}
    (SA : StratifiedAtlas X S ι d) (hv : ClosedStratumValid SA)
    (R : Type) [CommRing R] (t s : S) (hts : t < s)
    (I : Finset ι) (y0 : GA.BoundaryRegular (closedAtlas SA hv t) I)
    (α1 : (boundarySlicePair (closedAtlas SA hv s) R I (inclBd SA hv t s hts I y0)).homology
      (GA.regDim (closedAtlas SA hv s) I - 1 + GA.dimE SA.atlas.lab (Finset.univ \ I)))
    (α0 : (boundarySlicePair (closedAtlas SA hv t) R I y0).homology
      (GA.regDim (closedAtlas SA hv t) I - 1 + GA.dimE SA.atlas.lab (Finset.univ \ I))) : Prop :=
  let A := BoundarySliceSpace (closedAtlas SA hv t) I
  let M := SliceSpace (closedAtlas SA hv t) I
  let Y := BoundarySliceSpace (closedAtlas SA hv s) I
  let f0 : C(M, Y) :=
    ⟨fun z => (faceIncl SA hv t s hts I z.1, z.2),
      (faceIncl SA hv t s hts I).continuous.prodMap continuous_id⟩
  let i0 : C(A, M) :=
    ⟨fun z => (z.1.val, z.2), continuous_subtype_val.prodMap continuous_id⟩
  let m0 := GA.regDim (closedAtlas SA hv t) I - 1 + GA.dimE SA.atlas.lab (Finset.univ \ I)
  let m1 := GA.regDim (closedAtlas SA hv t) I + GA.dimE SA.atlas.lab (Finset.univ \ I)
  let m1s := GA.regDim (closedAtlas SA hv s) I - 1 + GA.dimE SA.atlas.lab (Finset.univ \ I)
  ∃ (N0 : Opens M)
    (a0_c : singularChain R A m0)
    (b0_c : singularChain R M m1)
    (a1_c : singularChain R Y m1s),
    (y0.val, (0 : GA.E SA.atlas.lab (Finset.univ \ I))) ∈ N0 ∧
    RelC R (i0 ⁻¹' (N0 : Set M)ᶜ) m0 a0_c ∧
    cl R ({(y0, (0 : GA.E SA.atlas.lab (Finset.univ \ I)))}ᶜ : Set A) m0 a0_c = α0 ∧
    (∀ (hm : m0 + 1 = m1),
      bd R m0 (hm ▸ b0_c) + push R m0 i0 a0_c ∈ supp R (N0 : Set M)ᶜ m0) ∧
    RelC R ({(inclBd SA hv t s hts I y0, (0 : GA.E SA.atlas.lab (Finset.univ \ I)))}ᶜ : Set Y) m1s a1_c ∧
    cl R ({(inclBd SA hv t s hts I y0, (0 : GA.E SA.atlas.lab (Finset.univ \ I)))}ᶜ : Set Y) m1s a1_c = α1 ∧
    (∀ (x1 : (closedAtlas SA hv t).Regular I),
      (x1, (0 : GA.E SA.atlas.lab (Finset.univ \ I))) ∈ (N0 : Set M) →
      x1 ∉ bdSet (closedAtlas SA hv t) I →
      RelC R ({(faceIncl SA hv t s hts I x1, (0 : GA.E SA.atlas.lab (Finset.univ \ I)))}ᶜ : Set Y) m1s a1_c ∧
      ∀ (hdeg_m : m1 = m1s)
        (hm : Set.MapsTo f0 ({(x1, (0 : GA.E SA.atlas.lab (Finset.univ \ I)))}ᶜ : Set M)
          ({(faceIncl SA hv t s hts I x1, (0 : GA.E SA.atlas.lab (Finset.univ \ I)))}ᶜ : Set Y)),
        (eqToHom (congrArg (fun k => (HA.singularPair R
          ({(faceIncl SA hv t s hts I x1, (0 : GA.E SA.atlas.lab (Finset.univ \ I)))}ᶜ : Set Y)).homology k) hdeg_m)).hom
          (pm (R := R) ({(x1, (0 : GA.E SA.atlas.lab (Finset.univ \ I)))}ᶜ : Set M)
            ({(faceIncl SA hv t s hts I x1, (0 : GA.E SA.atlas.lab (Finset.univ \ I)))}ᶜ : Set Y)
            f0 hm m1 (cl R ({(x1, (0 : GA.E SA.atlas.lab (Finset.univ \ I)))}ᶜ : Set M) m1 b0_c)) =
        cl R ({(faceIncl SA hv t s hts I x1, (0 : GA.E SA.atlas.lab (Finset.univ \ I)))}ᶜ : Set Y) m1s a1_c)

private theorem relief_match_eq_abstract
    (R : Type) [CommRing R] (hl : HA.RelativeShuffleLeibniz R)
    {M₀ Y₀ E_comp : Type} [TopologicalSpace M₀] [T2Space M₀]
    [TopologicalSpace Y₀] [T2Space Y₀]
    [NormedAddCommGroup E_comp] [NormedSpace ℝ E_comp] [FiniteDimensional ℝ E_comp]
    (B₀ : Set M₀) (hB₀_closed : IsClosed B₀)
    (G₀ : Set Y₀) (hG₀_closed : IsClosed G₀)
    (f₀ : C(M₀, Y₀)) (hf₀_ind : Topology.IsInducing f₀) (hf₀_inj : Function.Injective f₀)
    (hf₀_open_img : f₀ '' (B₀ᶜ : Set M₀) = G₀ᶜ)
    (y₀ : ↥B₀) (mt q : ℕ) (hfq : Module.finrank ℝ E_comp = q)
    (χ₀ : PartialHomeomorph M₀ (Half mt)) (hy₀χ₀ : y₀.val ∈ χ₀.source)
    (hχ₀ : ∀ w ∈ χ₀.source, w ∈ B₀ ↔ (χ₀ w).1.1 = 0)
    (U₀ : Opens M₀) (hy₀U₀ : y₀.val ∈ U₀)
    (a₀ : singularChain R ↥B₀ mt) (b₀ : singularChain R M₀ (mt + 1))
    (hdata₀ : Data (R := R) (B := B₀) (mt + 1) (U₀ : Set M₀) a₀ b₀)
    (a₁ : singularChain R Y₀ (mt + 1))
    (ha₁_y₁ : RelC R ({f₀ y₀.val}ᶜ : Set Y₀) (mt + 1) a₁)
    (hgerm : ∀ y' ∈ (U₀ : Set M₀), y' ∉ B₀ →
      RelC R ({f₀ y'}ᶜ : Set Y₀) (mt + 1) a₁ ∧
      ∀ (hm : Set.MapsTo f₀ ({y'}ᶜ : Set M₀) ({f₀ y'}ᶜ : Set Y₀)),
        pm (R := R) ({y'}ᶜ : Set M₀) ({f₀ y'}ᶜ : Set Y₀) f₀ hm (mt + 1)
          (cl R ({y'}ᶜ : Set M₀) (mt + 1) b₀) =
        cl R ({f₀ y'}ᶜ : Set Y₀) (mt + 1) a₁)
    (v_ch : singularChain R E_comp q)
    (hv_rel : RelC R ({(0 : E_comp)}ᶜ : Set E_comp) q v_ch)
    (N0 : Opens (M₀ × E_comp))
    (hy0N0 : (y₀.val, (0 : E_comp)) ∈ N0)
    (a0_c : singularChain R (↥B₀ × E_comp) (mt + q))
    (b0_c : singularChain R (M₀ × E_comp) (mt + q + 1))
    (a1_c : singularChain R (Y₀ × E_comp) (mt + q + 1))
    (ha0c_rel : RelC R
      ((⟨fun z : ↥B₀ × E_comp => (z.1.val, z.2),
        continuous_subtype_val.prodMap continuous_id⟩ : C(↥B₀ × E_comp, M₀ × E_comp)) ⁻¹'
        (N0 : Set (M₀ × E_comp))ᶜ)
      (mt + q) a0_c)
    (hb0c_bd : bd R (mt + q) b0_c +
      push R (mt + q)
        (⟨fun z : ↥B₀ × E_comp => (z.1.val, z.2),
          continuous_subtype_val.prodMap continuous_id⟩ : C(↥B₀ × E_comp, M₀ × E_comp))
        a0_c ∈ supp R (N0 : Set (M₀ × E_comp))ᶜ (mt + q))
    (ha1c_y1 : RelC R ({(f₀ y₀.val, (0 : E_comp))}ᶜ : Set (Y₀ × E_comp)) (mt + q + 1) a1_c)
    (ha1c_eq : cl R ({(f₀ y₀.val, (0 : E_comp))}ᶜ : Set (Y₀ × E_comp)) (mt + q + 1) a1_c =
      cl R ({(f₀ y₀.val, (0 : E_comp))}ᶜ : Set (Y₀ × E_comp)) (mt + q + 1)
        (sh R (mt + 1) q (mt + q + 1) (by omega) a₁ v_ch))
    (hgerm_c : ∀ (x1 : M₀), (x1, (0 : E_comp)) ∈ (N0 : Set (M₀ × E_comp)) → x1 ∉ B₀ →
      RelC R ({(f₀ x1, (0 : E_comp))}ᶜ : Set (Y₀ × E_comp)) (mt + q + 1) a1_c ∧
      ∀ (hm : Set.MapsTo
          (⟨fun z : M₀ × E_comp => (f₀ z.1, z.2), f₀.continuous.prodMap continuous_id⟩ :
            C(M₀ × E_comp, Y₀ × E_comp))
          ({(x1, (0 : E_comp))}ᶜ : Set (M₀ × E_comp))
          ({(f₀ x1, (0 : E_comp))}ᶜ : Set (Y₀ × E_comp))),
        pm (R := R) ({(x1, (0 : E_comp))}ᶜ : Set (M₀ × E_comp))
          ({(f₀ x1, (0 : E_comp))}ᶜ : Set (Y₀ × E_comp))
          ⟨fun z => (f₀ z.1, z.2), f₀.continuous.prodMap continuous_id⟩ hm (mt + q + 1)
          (cl R ({(x1, (0 : E_comp))}ᶜ : Set (M₀ × E_comp)) (mt + q + 1) b0_c) =
        cl R ({(f₀ x1, (0 : E_comp))}ᶜ : Set (Y₀ × E_comp)) (mt + q + 1) a1_c) :
    cl R ({(y₀, (0 : E_comp))}ᶜ : Set (↥B₀ × E_comp)) (mt + q) a0_c =
      cl R ({(y₀, (0 : E_comp))}ᶜ : Set (↥B₀ × E_comp)) (mt + q)
        (sh R mt q (mt + q) rfl a₀ v_ch) := by
  let m : ℕ := mt + q
  let M := M₀ × E_comp
  let A := ↥B₀ × E_comp
  let Y := Y₀ × E_comp
  let B : Set M := B₀ ×ˢ (Set.univ : Set E_comp)
  let G_p : Set Y := G₀ ×ˢ (Set.univ : Set E_comp)
  let f0_p : C(M, Y) := ⟨fun z => (f₀ z.1, z.2), f₀.continuous.prodMap continuous_id⟩
  let i0_p : C(A, M) := ⟨fun z => (z.1.val, z.2), continuous_subtype_val.prodMap continuous_id⟩
  let y1_p : Y := (f₀ y₀.val, (0 : E_comp))
  let y0_p : M := (y₀.val, (0 : E_comp))
  let a0_p : A := (y₀, (0 : E_comp))
  have hf0p_inj : Function.Injective f0_p := fun x y h =>
    Prod.ext (hf₀_inj (Prod.ext_iff.mp h).1) (Prod.ext_iff.mp h).2
  have hf₀_not_G : ∀ y' : M₀, y' ∉ B₀ → f₀ y' ∉ G₀ := by
    intro y' hy'
    have hmem : f₀ y' ∈ f₀ '' (B₀ᶜ : Set M₀) := ⟨y', hy', rfl⟩
    rw [hf₀_open_img] at hmem
    exact hmem
  obtain ⟨Kv, hKv, hKvc, hv_Kv⟩ := compact_rel hv_rel
  let B_E : Opens E_comp := ⟨Kvᶜ, hKvc.isClosed.isOpen_compl⟩
  have h0BE : (0 : E_comp) ∈ B_E := fun h0 => hKv h0 rfl
  have hv_BE : RelC R (B_E : Set E_comp)ᶜ q v_ch :=
    rel_mono (A := Kv) (B := (B_E : Set E_comp)ᶜ) (fun _ he hmem => hmem he) hv_Kv
  let a0_p_ch : singularChain R A m := sh R mt q m rfl a₀ v_ch
  let b0_p_ch : singularChain R M (m + 1) := sh R (mt + 1) q (m + 1) (by omega) b₀ v_ch
  let a1_p_ch : singularChain R Y (m + 1) := sh R (mt + 1) q (m + 1) (by omega) a₁ v_ch
  have ha0_y0 : RelC R ({y₀}ᶜ : Set ↥B₀) mt a₀ := data_relB hdata₀ y₀ hy₀U₀
  have hpc0 := pointCross_cl (R := R) hl y₀ (0 : E_comp) mt q a₀ v_ch ha0_y0 hv_rel
  have ha1_rel : RelC R ({y1_p}ᶜ : Set Y) (m + 1) a1_p_ch := by
    have hpc1 := pointCross_cl (R := R) hl (f₀ y₀.val) (0 : E_comp) (mt + 1) q a₁ v_ch ha₁_y₁ hv_rel
    have aux : ∀ (n : ℕ) (hn : mt + 1 + q = n),
        RelC R ({y1_p}ᶜ : Set Y) n (sh R (mt + 1) q n hn a₁ v_ch) := by
      intro n hn; subst hn; exact hpc1.1
    exact aux (m + 1) (by omega)
  let eB : A ≃ₜ ↥B :=
    { toFun := fun p => ⟨(p.1.val, p.2), ⟨p.1.property, trivial⟩⟩
      invFun := fun u => (⟨u.1.1, u.2.1⟩, u.1.2)
      left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
      right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl
      continuous_toFun :=
        ((continuous_subtype_val.comp continuous_fst).prod_mk continuous_snd).subtype_mk _
      continuous_invFun :=
        ((continuous_fst.comp continuous_subtype_val).subtype_mk _).prod_mk
          (continuous_snd.comp continuous_subtype_val) }
  have hB_closed : IsClosed B := hB₀_closed.prod isClosed_univ
  have heB_comp : (jB B).comp (eB : C(A, ↥B)) = i0_p := by ext ⟨⟨_, _⟩, _⟩ <;> rfl
  let U_p : Opens M := ⟨(U₀ : Set M₀) ×ˢ (B_E : Set E_comp), U₀.2.prod B_E.2⟩
  have hy0Up : y0_p ∈ U_p := ⟨hy₀U₀, h0BE⟩
  have hUp_compl : (U_p : Set M)ᶜ = relativeShuffleSet (U₀ : Set M₀)ᶜ (B_E : Set E_comp)ᶜ := by
    ext ⟨x, e⟩
    constructor
    · intro h
      by_cases hx : x ∈ (U₀ : Set M₀)
      · exact Or.inr ⟨trivial, fun he => h ⟨hx, he⟩⟩
      · exact Or.inl ⟨hx, trivial⟩
    · rintro (⟨hx, _⟩ | ⟨_, he⟩) ⟨hx', he'⟩
      · exact hx hx'
      · exact he he'
  have hdata0_p : Data (R := R) (B := B) (m + 1) (U_p : Set M)
      (push R m (eB : C(A, ↥B)) a0_p_ch) b0_p_ch := by
    constructor
    · have hrel_sh : RelC R (relativeShuffleSet (jB B₀ ⁻¹' (U₀ : Set M₀)ᶜ) (B_E : Set E_comp)ᶜ)
          m a0_p_ch :=
        rel_sh R hl (jB B₀ ⁻¹' (U₀ : Set M₀)ᶜ) (B_E : Set E_comp)ᶜ mt q m rfl a₀ v_ch hdata₀.1 hv_BE
      have hm_eB : Set.MapsTo (eB : C(A, ↥B))
          (relativeShuffleSet (jB B₀ ⁻¹' (U₀ : Set M₀)ᶜ) (B_E : Set E_comp)ᶜ)
          (jB B ⁻¹' (U_p : Set M)ᶜ) := by
        intro ⟨y, e⟩ hmem
        rcases hmem with hy | he
        · exact fun h => hy.1 h.1
        · exact fun h => he.2 h.2
      exact (pm_cl (R := R) (eB : C(A, ↥B)) hm_eB hrel_sh).1
    · change bd R m b0_p_ch + push R m (jB B) (push R m (eB : C(A, ↥B)) a0_p_ch) ∈
        supp R (U_p : Set M)ᶜ m
      rw [hUp_compl]
      have h1 : bd R m b0_p_ch - sh R mt q m rfl (bd R mt b₀) v_ch ∈
          supp R (relativeShuffleSet (U₀ : Set M₀)ᶜ (B_E : Set E_comp)ᶜ) m :=
        sh_bd_left R hl (U₀ : Set M₀)ᶜ (B_E : Set E_comp)ᶜ mt q m rfl (by omega) b₀ v_ch hv_BE
      have h2 : sh R mt q m rfl (bd R mt b₀ + push R mt (jB B₀) a₀) v_ch ∈
          supp R (relativeShuffleSet (U₀ : Set M₀)ᶜ (B_E : Set E_comp)ᶜ) m :=
        sh_supp_left R (U₀ : Set M₀)ᶜ (B_E : Set E_comp)ᶜ mt q m rfl _ v_ch hdata₀.2
      have hpush : push R m (jB B) (push R m (eB : C(A, ↥B)) a0_p_ch) =
          sh R mt q m rfl (push R mt (jB B₀) a₀) v_ch := by
        rw [← push_comp, heB_comp]
        have hid : i0_p = (jB B₀).prodMap (ContinuousMap.id E_comp) := by
          ext ⟨_, _⟩ <;> rfl
        rw [hid, push_sh, push_id]
      have hsum : bd R m b0_p_ch + push R m (jB B) (push R m (eB : C(A, ↥B)) a0_p_ch) =
          (bd R m b0_p_ch - sh R mt q m rfl (bd R mt b₀) v_ch) +
          sh R mt q m rfl (bd R mt b₀ + push R mt (jB B₀) a₀) v_ch := by
        rw [hpush, map_add, LinearMap.add_apply]
        abel
      rw [hsum]
      exact Submodule.add_mem _ h1 h2
  -- Compact support `C2 ⊆ {y1_p}ᶜ` for the homology `a1_c - a1_p_ch = bd w_abs`
  have hdiff_rel : RelC R ({y1_p}ᶜ : Set Y) (m + 1) (a1_c - a1_p_ch) := rel_sub ha1c_y1 ha1_rel
  have hdiff_cl : cl R ({y1_p}ᶜ : Set Y) (m + 1) (a1_c - a1_p_ch) = 0 := by
    rw [cl_sub ha1c_y1 ha1_rel, ha1c_eq, sub_self]
  obtain ⟨w_abs, hw_supp⟩ := (cl_eq_zero_iff hdiff_rel).mp hdiff_cl
  obtain ⟨C2, hC2, hC2c, hwC2⟩ := compact_supp hw_supp
  let Nset : Set M := (U_p : Set M) ∩ (N0 : Set M) ∩ f0_p ⁻¹' C2ᶜ
  have hNopen : IsOpen Nset :=
    (U_p.2.inter N0.2).inter (hC2c.isClosed.isOpen_compl.preimage f0_p.continuous)
  let N : Opens M := ⟨Nset, hNopen⟩
  have hy0N : y0_p ∈ N := ⟨⟨hy0Up, hy0N0⟩, fun h2 => hC2 h2 rfl⟩
  have hdata_c : Data (R := R) (B := B) (m + 1) (N : Set M)
      (push R m (eB : C(A, ↥B)) a0_c) b0_c := by
    constructor
    · have hm_eB : Set.MapsTo (eB : C(A, ↥B)) (i0_p ⁻¹' (N0 : Set M)ᶜ) (jB B ⁻¹' (N : Set M)ᶜ) := by
        intro w hw hmem
        exact hw hmem.1.2
      exact (pm_cl (R := R) (eB : C(A, ↥B)) hm_eB ha0c_rel).1
    · change bd R m b0_c + push R m (jB B) (push R m (eB : C(A, ↥B)) a0_c) ∈
        supp R (N : Set M)ᶜ m
      rw [← push_comp, heB_comp]
      exact supp_mono (A := (N0 : Set M)ᶜ) (B := (N : Set M)ᶜ) (fun z hz hmem => hz hmem.1.2) m hb0c_bd
  have hf0p_bij : ∀ (x : M) (hx : x ∉ B)
      (hm : Set.MapsTo f0_p ({x}ᶜ : Set M) ({f0_p x}ᶜ : Set Y)),
      Function.Bijective (pm (R := R) ({x}ᶜ : Set M) ({f0_p x}ᶜ : Set Y) f0_p hm (m + 1)) := by
    intro x hx hm
    let V : Set M := Bᶜ
    let inclV : C(↥V, M) := ⟨Subtype.val, continuous_subtype_val⟩
    let fV : C(↥V, Y) := f0_p.comp inclV
    have hV_open : IsOpen V := hB_closed.isOpen_compl
    have hfV_emb : IsOpenEmbedding fV := by
      have h_emb : Topology.IsEmbedding fV :=
        ((Topology.IsEmbedding.mk hf₀_ind hf₀_inj).prodMap Topology.IsEmbedding.id).comp
          Topology.IsEmbedding.subtypeVal
      refine Topology.IsOpenEmbedding.mk h_emb ?_
      have hr : Set.range fV = G₀ᶜ ×ˢ (Set.univ : Set E_comp) := by
        ext ⟨z, e⟩
        simp only [Set.mem_range, fV, inclV, f0_p, ContinuousMap.comp_apply,
          ContinuousMap.coe_mk, Subtype.exists, Set.mem_prod, Set.mem_univ, and_true]
        constructor
        · rintro ⟨⟨w, ew⟩, hwB, hEq⟩
          have hz : f₀ w = z := congrArg Prod.fst hEq
          rw [← hz]
          exact ⟨hf₀_not_G w (fun h => hwB ⟨h, trivial⟩), trivial⟩
        · intro hz
          have hz' : z ∈ f₀ '' (B₀ᶜ : Set M₀) := by rw [hf₀_open_img]; exact hz.1
          obtain ⟨w, hw, rfl⟩ := hz'
          exact ⟨(w, e), fun h => hw h.1, rfl⟩
      rw [hr]
      exact hG₀_closed.isOpen_compl.prod isOpen_univ
    let A' : Set ↥V := Subtype.val ⁻¹' ({x}ᶜ : Set M)
    have h1 : Set.MapsTo inclV A' ({x}ᶜ : Set M) := fun _ h => h
    have h2 : Set.MapsTo fV A' ({f0_p x}ᶜ : Set Y) := fun u hu => hm hu
    have b1 := emb_bij (R := R) inclV hV_open.isOpenEmbedding_subtypeVal {x} isClosed_singleton
      (Set.singleton_subset_iff.mpr ⟨⟨x, hx⟩, rfl⟩) A' rfl h1 (m + 1)
    have b2 := emb_bij (R := R) fV hfV_emb {f0_p x} isClosed_singleton
      (Set.singleton_subset_iff.mpr ⟨⟨x, hx⟩, rfl⟩) A' (by
        ext u
        simp only [A', Set.mem_preimage, Set.mem_compl_iff, Set.mem_singleton_iff, fV, inclV,
          ContinuousMap.comp_apply, ContinuousMap.coe_mk]
        exact ⟨fun h e => h (hf0p_inj e), fun h e => h (congrArg f0_p e)⟩) h2 (m + 1)
    have hcomp : (pm (R := R) ({x}ᶜ : Set M) ({f0_p x}ᶜ : Set Y) f0_p hm (m + 1) : _ → _) ∘
        pm A' ({x}ᶜ : Set M) inclV h1 (m + 1) =
        pm A' ({f0_p x}ᶜ : Set Y) fV h2 (m + 1) := by
      funext u
      exact pm_comp (R := R) inclV h1 f0_p hm (m + 1) u
    rw [← Function.Bijective.of_comp_iff _ b1, hcomp]
    exact b2
  obtain ⟨χ, hχ_src, hχ_fst⟩ := prodHalfChart_aux mt q hfq χ₀
  have hy0χ : y0_p ∈ χ.source := (hχ_src y0_p).mpr hy₀χ₀
  have hχ : ∀ z ∈ χ.source, z ∈ B ↔ (χ z).1.1 = 0 := fun z hz => by
    rw [hχ_src] at hz
    rw [hχ_fst]
    exact ⟨fun hzB => (hχ₀ z.1 hz).mp hzB.1, fun h0 => ⟨(hχ₀ z.1 hz).mpr h0, trivial⟩⟩
  obtain ⟨D⟩ := exists_datum R hB_closed m χ hχ ⟨y0_p, ⟨y₀.property, trivial⟩⟩ hy0χ N hy0N
  have hdata0_N : Data (R := R) (B := B) (m + 1) (N : Set M)
      (push R m (eB : C(A, ↥B)) a0_p_ch) b0_p_ch :=
    data_mono (fun x hx => hx.1.1) hdata0_p
  obtain ⟨r0, hI0, hBd0⟩ := D.main (N : Set M) (push R m (eB : C(A, ↥B)) a0_p_ch) b0_p_ch
    hdata0_N D.hKN
  obtain ⟨rc, hIc, hBdc⟩ := D.main (N : Set M) (push R m (eB : C(A, ↥B)) a0_c) b0_c
    hdata_c D.hKN
  -- Pick an interior point `x = (x1, 0) ∈ D.W \ B`
  obtain ⟨x1, hx1W, hx1_notB⟩ : ∃ x1 : M₀, (x1, (0 : E_comp)) ∈ (D.W : Set M) ∧ x1 ∉ B₀ := by
    let W0 : Set M₀ := {z | (z, (0 : E_comp)) ∈ (D.W : Set M)}
    have hW0_open : IsOpen W0 :=
      D.W.isOpen.preimage (continuous_id.prod_mk continuous_const)
    have hy0W0 : y₀.val ∈ W0 := D.hzW
    let V : Set (Half mt) := χ₀.target ∩ χ₀.symm ⁻¹' (W0 ∩ χ₀.source)
    have hV_open : IsOpen V :=
      χ₀.continuousOn_invFun.isOpen_inter_preimage χ₀.open_target (hW0_open.inter χ₀.open_source)
    have hy0V : χ₀ y₀.val ∈ V :=
      ⟨χ₀.map_source hy₀χ₀, by
        change χ₀.symm (χ₀ y₀.val) ∈ W0 ∩ χ₀.source
        rw [χ₀.left_inv hy₀χ₀]
        exact ⟨hy0W0, hy₀χ₀⟩⟩
    let γ : ℝ → Half mt := fun t => (⟨max t 0, le_max_right t 0⟩, (χ₀ y₀.val).2)
    have hγ_cont : Continuous γ :=
      ((continuous_id.max continuous_const).subtype_mk _).prod_mk continuous_const
    have hγ0 : γ 0 = χ₀ y₀.val := by
      have h0 : (χ₀ y₀.val).1.1 = 0 := (hχ₀ y₀.val hy₀χ₀).mp y₀.property
      ext
      · change max (0 : ℝ) 0 = (χ₀ y₀.val).1.1
        rw [max_self, h0]
      · rfl
    have hpre_open : IsOpen (γ ⁻¹' V) := hV_open.preimage hγ_cont
    have h0_mem : (0 : ℝ) ∈ γ ⁻¹' V := by simpa [hγ0] using hy0V
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hpre_open 0 h0_mem
    have hhalf_mem : ε / 2 ∈ γ ⁻¹' V := hball (by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hε)]
      linarith)
    let p : Half mt := γ (ε / 2)
    have hpV : p ∈ V := hhalf_mem
    refine ⟨χ₀.symm p, hpV.2.1, ?_⟩
    intro hB
    have h0 : (χ₀ (χ₀.symm p)).1.1 = 0 := (hχ₀ (χ₀.symm p) hpV.2.2).mp hB
    rw [χ₀.right_inv hpV.1] at h0
    have hpos : (0 : ℝ) < p.1.1 := by
      change (0 : ℝ) < max (ε / 2) 0
      exact lt_max_of_lt_left (half_pos hε)
    linarith
  let x : M := (x1, (0 : E_comp))
  have hxW : x ∈ D.W := hx1W
  have hxB : x ∉ B := fun h => hx1_notB h.1
  have hxK : x ∈ D.K := D.hWK hxW
  have hxN : x ∈ (N : Set M) := D.hKN hxK
  -- Compare `cl {x}ᶜ b0_c` and `cl {x}ᶜ b0_p_ch` via `f0_p`
  have hcl_eq_x : cl R ({x}ᶜ : Set M) (m + 1) b0_c = cl R ({x}ᶜ : Set M) (m + 1) b0_p_ch := by
    have hm : Set.MapsTo f0_p ({x}ᶜ : Set M) ({f0_p x}ᶜ : Set Y) :=
      fun _ hz h => hz (hf0p_inj (Set.mem_singleton_iff.mp h))
    apply (hf0p_bij x hxB hm).injective
    obtain ⟨ha1_x1, hgm_x1⟩ := hgerm x1 hxN.1.1.1 hx1_notB
    have hv_x2 : RelC R ({(0 : E_comp)}ᶜ : Set E_comp) q v_ch := hv_rel
    have hb0_x1 : RelC R ({x1}ᶜ : Set M₀) (mt + 1) b₀ :=
      data_relI hdata₀ x1 hxN.1.1.1 hx1_notB
    have hpc_b0 := pointCross_cl (R := R) hl x1 (0 : E_comp) (mt + 1) q b₀ v_ch hb0_x1 hv_x2
    have hpc_a1 := pointCross_cl (R := R) hl (f₀ x1) (0 : E_comp) (mt + 1) q a₁ v_ch ha1_x1 hv_x2
    have hnat : pm (R := R) ({x}ᶜ : Set M) ({f0_p x}ᶜ : Set Y) f0_p hm (m + 1)
        (cl R ({x}ᶜ : Set M) (m + 1) b0_p_ch) =
        cl R ({f0_p x}ᶜ : Set Y) (m + 1) a1_p_ch := by
      have aux_nat : ∀ (n : ℕ) (hn : mt + 1 + q = n)
          (hm' : Set.MapsTo f₀ ({x1}ᶜ : Set M₀) ({f₀ x1}ᶜ : Set Y₀)),
          pm (R := R) ({x}ᶜ : Set M) ({f0_p x}ᶜ : Set Y) f0_p hm n
            (cl R ({x}ᶜ : Set M) n (sh R (mt + 1) q n hn b₀ v_ch)) =
          cl R ({f0_p x}ᶜ : Set Y) n (sh R (mt + 1) q n hn a₁ v_ch) := by
        intro n hn hm'
        subst hn
        change pm (R := R) ({(x1, (0 : E_comp))}ᶜ : Set M) ({(f₀ x1, (0 : E_comp))}ᶜ : Set Y)
            f0_p hm (mt + 1 + q)
            (cl R ({(x1, (0 : E_comp))}ᶜ : Set M) (mt + 1 + q)
              (sh R (mt + 1) q (mt + 1 + q) rfl b₀ v_ch)) =
          cl R ({(f₀ x1, (0 : E_comp))}ᶜ : Set Y) (mt + 1 + q)
            (sh R (mt + 1) q (mt + 1 + q) rfl a₁ v_ch)
        rw [← hpc_b0.2, ← hpc_a1.2, ← hgm_x1 hm']
        have hcn := HA.Impl.LocalCross.pointCross_natural R hl x1 (0 : E_comp) (f₀ x1) (0 : E_comp)
          f₀ (ContinuousMap.id E_comp) hm' (fun _ h => h) hm (mt + 1) q
          (cl R ({x1}ᶜ : Set M₀) (mt + 1) b₀) (cl R ({(0 : E_comp)}ᶜ : Set E_comp) q v_ch)
        have hid_v : pm (R := R) ({(0 : E_comp)}ᶜ : Set E_comp) ({(0 : E_comp)}ᶜ : Set E_comp)
            (ContinuousMap.id E_comp) (fun _ h => h) q
            (cl R ({(0 : E_comp)}ᶜ : Set E_comp) q v_ch) =
            cl R ({(0 : E_comp)}ᶜ : Set E_comp) q v_ch := by
          rw [(pm_cl (R := R) (ContinuousMap.id E_comp) (fun _ h => h) hv_x2).2, push_id]
        have hf0p_eq : f0_p = f₀.prodMap (ContinuousMap.id E_comp) := by ext ⟨_, _⟩ <;> rfl
        have hpm_eq : pm (R := R) ({(x1, (0 : E_comp))}ᶜ : Set M) ({(f₀ x1, (0 : E_comp))}ᶜ : Set Y)
              f0_p hm (mt + 1 + q) =
            pm (R := R) ({(x1, (0 : E_comp))}ᶜ : Set M) ({(f₀ x1, (0 : E_comp))}ᶜ : Set Y)
              (f₀.prodMap (ContinuousMap.id E_comp)) (hf0p_eq ▸ hm) (mt + 1 + q) := by
          have aux : ∀ (g1 g2 : C(M, Y)) (hg : g1 = g2)
              (hm1 : Set.MapsTo g1 ({(x1, (0 : E_comp))}ᶜ : Set M) ({(f₀ x1, (0 : E_comp))}ᶜ : Set Y)),
              pm (R := R) ({(x1, (0 : E_comp))}ᶜ : Set M) ({(f₀ x1, (0 : E_comp))}ᶜ : Set Y) g1 hm1 (mt + 1 + q) =
              pm (R := R) ({(x1, (0 : E_comp))}ᶜ : Set M) ({(f₀ x1, (0 : E_comp))}ᶜ : Set Y) g2 (hg ▸ hm1) (mt + 1 + q) := by
            intro g1 g2 hg hm1; subst hg; rfl
          exact aux f0_p (f₀.prodMap (ContinuousMap.id E_comp)) hf0p_eq hm
        rw [hpm_eq]
        have hcn' : pm (R := R) ({(x1, (0 : E_comp))}ᶜ : Set M) ({(f₀ x1, (0 : E_comp))}ᶜ : Set Y)
              (f₀.prodMap (ContinuousMap.id E_comp)) (hf0p_eq ▸ hm) (mt + 1 + q)
              (HA.pointCross R hl x1 (0 : E_comp) (mt + 1) q
                (cl R ({x1}ᶜ : Set M₀) (mt + 1) b₀ ⊗ₜ[R] cl R ({(0 : E_comp)}ᶜ : Set E_comp) q v_ch)) =
            HA.pointCross R hl (f₀ x1) (0 : E_comp) (mt + 1) q
              (pm (R := R) ({x1}ᶜ : Set M₀) ({f₀ x1}ᶜ : Set Y₀) f₀ hm' (mt + 1)
                (cl R ({x1}ᶜ : Set M₀) (mt + 1) b₀) ⊗ₜ[R]
              pm (R := R) ({(0 : E_comp)}ᶜ : Set E_comp) ({(0 : E_comp)}ᶜ : Set E_comp)
                (ContinuousMap.id E_comp) (fun _ h => h) q
                (cl R ({(0 : E_comp)}ᶜ : Set E_comp) q v_ch)) := hcn
        rw [hid_v] at hcn'
        exact hcn'
      exact aux_nat (m + 1) (by omega) (fun _ hz h => hz (hf₀_inj (Set.mem_singleton_iff.mp h)))
    rw [hnat]
    obtain ⟨ha1c_x, hgm_c_x⟩ := hgerm_c x1 hxN.1.2 hx1_notB
    refine (hgm_c_x hm).trans ?_
    have ha1_p_x : RelC R ({f0_p x}ᶜ : Set Y) (m + 1) a1_p_ch := by
      have aux_rel : ∀ (n : ℕ) (hn : mt + 1 + q = n),
          RelC R ({f0_p x}ᶜ : Set Y) n (sh R (mt + 1) q n hn a₁ v_ch) := by
        intro n hn; subst hn; exact hpc_a1.1
      exact aux_rel (m + 1) (by omega)
    have hC2_sub : C2 ⊆ ({f0_p x}ᶜ : Set Y) := fun z hz h =>
      hxN.2 (Set.mem_singleton_iff.mp h ▸ hz)
    have hw' : (a1_c - a1_p_ch) - bd R (m + 1) w_abs ∈ supp R ({f0_p x}ᶜ : Set Y) (m + 1) :=
      supp_mono hC2_sub (m + 1) hwC2
    have ha1c_x' : RelC R ({f0_p x}ᶜ : Set Y) (m + 1) a1_c := ha1c_x
    have hzero : cl R ({f0_p x}ᶜ : Set Y) (m + 1) (a1_c - a1_p_ch) = 0 :=
      (cl_eq_zero_iff (rel_sub ha1c_x' ha1_p_x)).mpr ⟨w_abs, hw'⟩
    rw [cl_sub ha1c_x' ha1_p_x, sub_eq_zero] at hzero
    exact hzero
  have hr_eq : r0 = rc := by
    have h1 := hI0 x hxK hxB
    have h2 := hIc x hxK hxB
    rw [hcl_eq_x, h1] at h2
    exact (D.genI x hxW hxB).1 h2
  have hbd_eq : cl R ({⟨y0_p, ⟨y₀.property, trivial⟩⟩}ᶜ : Set ↥B) m
      (push R m (eB : C(A, ↥B)) a0_c) =
      cl R ({⟨y0_p, ⟨y₀.property, trivial⟩⟩}ᶜ : Set ↥B) m
      (push R m (eB : C(A, ↥B)) a0_p_ch) := by
    change cl R ({⟨y0_p, ⟨y₀.property, trivial⟩⟩}ᶜ : Set ↥B) (m + 1 - 1) _ =
      cl R ({⟨y0_p, ⟨y₀.property, trivial⟩⟩}ᶜ : Set ↥B) (m + 1 - 1) _
    rw [hBdc ⟨y0_p, ⟨y₀.property, trivial⟩⟩ (D.hWK D.hzW),
      hBd0 ⟨y0_p, ⟨y₀.property, trivial⟩⟩ (D.hWK D.hzW), hr_eq]
  have heB_symm_m : Set.MapsTo (eB.symm : C(↥B, A))
      ({⟨y0_p, ⟨y₀.property, trivial⟩⟩}ᶜ : Set ↥B) ({a0_p}ᶜ : Set A) := by
    intro u hu hEq
    have h1 : u = ⟨y0_p, ⟨y₀.property, trivial⟩⟩ := by
      calc u = eB (eB.symm u) := (eB.apply_symm_apply u).symm
        _ = eB a0_p := congrArg eB (Set.mem_singleton_iff.mp hEq)
        _ = ⟨y0_p, ⟨y₀.property, trivial⟩⟩ := rfl
    exact hu (Set.mem_singleton_iff.mpr h1)
  have heB_maps : Set.MapsTo (eB : C(A, ↥B)) ({a0_p}ᶜ : Set A)
      ({⟨y0_p, ⟨y₀.property, trivial⟩⟩}ᶜ : Set ↥B) :=
    fun _ hu hEq => hu (eB.injective (Set.mem_singleton_iff.mp hEq))
  have ha0c_y0 : RelC R ({a0_p}ᶜ : Set A) m a0_c :=
    rel_mono (A := i0_p ⁻¹' (N0 : Set M)ᶜ) (B := {a0_p}ᶜ)
      (fun w hw hEq => hw (Set.mem_singleton_iff.mp hEq ▸ hy0N0)) ha0c_rel
  have hpm1 := (pm_cl (R := R) (eB.symm : C(↥B, A)) heB_symm_m
    (pm_cl (R := R) (eB : C(A, ↥B)) heB_maps ha0c_y0).1).2
  have hpm2 := (pm_cl (R := R) (eB.symm : C(↥B, A)) heB_symm_m
    (pm_cl (R := R) (eB : C(A, ↥B)) heB_maps hpc0.1).1).2
  have hcomp_id : (eB.symm : C(↥B, A)).comp (eB : C(A, ↥B)) = ContinuousMap.id A := by
    apply ContinuousMap.ext; intro u; exact eB.left_inv u
  have hpull1 : push R m (eB.symm : C(↥B, A)) (push R m (eB : C(A, ↥B)) a0_c) = a0_c := by
    rw [← push_comp, hcomp_id, push_id]
  have hpull2 : push R m (eB.symm : C(↥B, A)) (push R m (eB : C(A, ↥B)) a0_p_ch) = a0_p_ch := by
    rw [← push_comp, hcomp_id, push_id]
  rw [hpull1] at hpm1
  rw [hpull2] at hpm2
  rw [← hpm1, hbd_eq, hpm2]

/-- Sign-correct analogue of `prodCornerRel_relief_neg`: given `CornerReliefMatch` between
`HA.pointCross ... (c1 ⊗ₜ v)` and `α0` plus relief-cycle data `(a0, b0)` and `a1` matching
`GermBoundary`, deduces `α0 = HA.pointCross ... (c0 ⊗ₜ v)` directly. -/
theorem prodCornerRelief_eq
    {X S ι : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [PartialOrder S] [Fintype S] [DecidableEq ι] [Fintype ι] {d : ℤ}
    (SA : StratifiedAtlas X S ι d) (hv : ClosedStratumValid SA)
    (R : Type) [CommRing R] (hl : HA.RelativeShuffleLeibniz R)
    (t s : S) (hts : t < s) (hsat : ∀ r : S, t < r → r < s → False)
    (hdim : SA.baseStrata.dim s = SA.baseStrata.dim t + 1)
    (I : Finset ι) (y0 : GA.BoundaryRegular (closedAtlas SA hv t) I)
    (U : Opens ((closedAtlas SA hv t).Regular I)) (hy0U : y0.val ∈ U)
    (a0 : singularChain R (↑(bdSet (closedAtlas SA hv t) I))
      (GA.regDim (closedAtlas SA hv t) I - 1))
    (b0 : singularChain R ((closedAtlas SA hv t).Regular I)
      (GA.regDim (closedAtlas SA hv t) I))
    (hdata0 : Data (R := R) (B := bdSet (closedAtlas SA hv t) I)
      (GA.regDim (closedAtlas SA hv t) I) (U : Set _) a0 b0)
    (a1 : singularChain R (GA.BoundaryRegular (closedAtlas SA hv s) I)
      (GA.regDim (closedAtlas SA hv t) I))
    (ha1_y1 : RelC R ({inclBd SA hv t s hts I y0}ᶜ : Set _)
      (GA.regDim (closedAtlas SA hv t) I) a1)
    (hgerm : ∀ y' ∈ (U : Set _), y' ∉ bdSet (closedAtlas SA hv t) I →
      RelC R ({faceIncl SA hv t s hts I y'}ᶜ : Set _) (GA.regDim (closedAtlas SA hv t) I) a1 ∧
      ∀ (hm : Set.MapsTo (faceIncl SA hv t s hts I)
          ({y'}ᶜ : Set _) ({faceIncl SA hv t s hts I y'}ᶜ : Set _)),
        pm (R := R) ({y'}ᶜ : Set _) ({faceIncl SA hv t s hts I y'}ᶜ : Set _)
          (faceIncl SA hv t s hts I) hm (GA.regDim (closedAtlas SA hv t) I)
          (cl R ({y'}ᶜ : Set _) (GA.regDim (closedAtlas SA hv t) I) b0) =
        cl R ({faceIncl SA hv t s hts I y'}ᶜ : Set _) (GA.regDim (closedAtlas SA hv t) I) a1)
    (v : GA.ObsLine SA.atlas.lab (Finset.univ \ I) R)
    (α0 : (boundarySlicePair (closedAtlas SA hv t) R I y0).homology
      (GA.regDim (closedAtlas SA hv t) I - 1 + GA.dimE SA.atlas.lab (Finset.univ \ I)))
    (hdeg : GA.regDim (closedAtlas SA hv t) I = GA.regDim (closedAtlas SA hv s) I - 1)
    (hmatch : CornerReliefMatch SA hv R t s hts I y0
      (HA.pointCross R hl (inclBd SA hv t s hts I y0)
        (0 : GA.E SA.atlas.lab (Finset.univ \ I))
        (GA.regDim (closedAtlas SA hv s) I - 1)
        (GA.dimE SA.atlas.lab (Finset.univ \ I))
        (((eqToHom (congrArg (fun k => (HA.singularPair R
            ({inclBd SA hv t s hts I y0}ᶜ : Set _)).homology k) hdeg)).hom
          (cl R ({inclBd SA hv t s hts I y0}ᶜ : Set _)
            (GA.regDim (closedAtlas SA hv t) I) a1)) ⊗ₜ[R] v))
      α0) :
    α0 = HA.pointCross R hl y0 (0 : GA.E SA.atlas.lab (Finset.univ \ I))
      (GA.regDim (closedAtlas SA hv t) I - 1)
      (GA.dimE SA.atlas.lab (Finset.univ \ I))
      ((cl R ({y0}ᶜ : Set _) (GA.regDim (closedAtlas SA hv t) I - 1) a0) ⊗ₜ[R] v) := by
  obtain ⟨mt, hmt, χ0, hy0χ0, hχ0⟩ := half_chart (closedAtlas SA hv t) I y0.val y0.property
  obtain ⟨v_ch, hv_rel, hv_cl⟩ :=
    cl_surj (R := R) ({(0 : GA.E SA.atlas.lab (Finset.univ \ I))}ᶜ : Set _)
      (GA.dimE SA.atlas.lab (Finset.univ \ I)) v
  have hf0_inj : Function.Injective (faceIncl SA hv t s hts I) := fun x y h =>
    kappaReg_injective SA hv t s hts.le I (congrArg Subtype.val h)
  have hf0_ind : Topology.IsInducing (faceIncl SA hv t s hts I) := by
    have h1 : Topology.IsInducing (fun z : (closedAtlas SA hv t).Regular I => z.val.val) :=
      Topology.IsInducing.subtypeVal.comp Topology.IsInducing.subtypeVal
    exact Topology.IsInducing.of_comp (faceIncl SA hv t s hts I).continuous
      (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_subtype_val)) h1
  have hB0_closed : IsClosed (bdSet (closedAtlas SA hv t) I) :=
    ((closedAtlas SA hv t).charts.bd_closed I).preimage continuous_subtype_val
  have hG0_closed : IsClosed (otherFaces SA hv t s hts I) := by
    have hGeq : otherFaces SA hv t s hts I = ⋃ (r : S) (_ : r < s ∧ r ≠ t),
        {z : GA.BoundaryRegular (closedAtlas SA hv s) I | SA.chartLevel I z.val.val.val ≤ r} := by
      ext z
      simp only [otherFaces, Set.mem_setOf_eq, Set.mem_iUnion]
      constructor
      · rintro ⟨r, h1, h2, h3⟩; exact ⟨r, ⟨h1, h2⟩, h3⟩
      · rintro ⟨r, ⟨h1, h2⟩, h3⟩; exact ⟨r, h1, h2, h3⟩
    rw [hGeq]
    refine isClosed_iUnion_of_finite fun r => isClosed_iUnion_of_finite fun _ => ?_
    have hc : IsClosed {x : SA.atlas.charts.space I | SA.chartLevel I x ≤ r} :=
      VA.isClosed_closedStratum (SA.chartStratification I) r
    exact hc.preimage (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_subtype_val))
  have hf0_open_img : faceIncl SA hv t s hts I '' ((bdSet (closedAtlas SA hv t) I)ᶜ : Set _) =
      (otherFaces SA hv t s hts I)ᶜ := by
    ext z
    constructor
    · rintro ⟨y', hy', rfl⟩ ⟨r, hrs, hrt, hle⟩
      have hlt_y' : ¬ SA.chartLevel I y'.val.val < t := hy'
      have heq_t : SA.chartLevel I y'.val.val = t :=
        lt_or_eq_of_le y'.val.property |>.resolve_left hlt_y'
      change SA.chartLevel I y'.val.val ≤ r at hle
      rw [heq_t] at hle
      exact hsat r (lt_of_le_of_ne hle hrt.symm) hrs
    · intro hz
      have hzs : SA.chartLevel I z.val.val.val < s := z.property
      have heq_t : SA.chartLevel I z.val.val.val = t := by
        by_contra hne
        exact hz ⟨SA.chartLevel I z.val.val.val, hzs, hne, le_rfl⟩
      let y' : (closedAtlas SA hv t).Regular I := ⟨⟨z.val.val.val, le_of_eq heq_t⟩, z.val.property⟩
      refine ⟨y', ?_, Subtype.ext (Subtype.ext (Subtype.ext rfl))⟩
      intro hlt
      change SA.chartLevel I z.val.val.val < t at hlt
      rw [heq_t] at hlt
      exact lt_irrefl t hlt
  have hfq : Module.finrank ℝ (GA.E SA.atlas.lab (Finset.univ \ I)) =
      GA.dimE SA.atlas.lab (Finset.univ \ I) :=
    VA.finrank_obstruction SA.atlas.lab (Finset.univ \ I)
  have ha0_y0 : RelC R ({y0}ᶜ : Set _) (GA.regDim (closedAtlas SA hv t) I - 1) a0 :=
    data_relB hdata0 y0 hy0U
  have hpc0 := pointCross_cl (R := R) hl y0 (0 : GA.E SA.atlas.lab (Finset.univ \ I))
    (GA.regDim (closedAtlas SA hv t) I - 1) (GA.dimE SA.atlas.lab (Finset.univ \ I))
    a0 v_ch ha0_y0 hv_rel
  have hpc1 := pointCross_cl (R := R) hl (inclBd SA hv t s hts I y0)
    (0 : GA.E SA.atlas.lab (Finset.univ \ I))
    (GA.regDim (closedAtlas SA hv t) I) (GA.dimE SA.atlas.lab (Finset.univ \ I))
    a1 v_ch ha1_y1 hv_rel
  obtain ⟨N0, a0_c, b0_c, a1_c, hy0N0, ha0c_rel, ha0c_cl, hb0c_bd, ha1c_y1, ha1c_cl, hgerm_c⟩ :=
    hmatch
  -- Cast `b0_c`, `a1_c`, `a0`, `b0`, `a1` across `GA.regDim t I = mt + 1` and `hdeg`
  have hwrap : ∀ (n1 n2 : ℕ) (hn1 : n1 = mt + 1) (hn2 : n1 = n2)
      (a0' : singularChain R (↑(bdSet (closedAtlas SA hv t) I)) (n1 - 1))
      (b0' : singularChain R ((closedAtlas SA hv t).Regular I) n1)
      (hdata0' : Data (R := R) (B := bdSet (closedAtlas SA hv t) I) n1 (U : Set _) a0' b0')
      (a1' : singularChain R (GA.BoundaryRegular (closedAtlas SA hv s) I) n1)
      (ha1_y1' : RelC R ({inclBd SA hv t s hts I y0}ᶜ : Set _) n1 a1')
      (hgerm' : ∀ y' ∈ (U : Set _), y' ∉ bdSet (closedAtlas SA hv t) I →
        RelC R ({faceIncl SA hv t s hts I y'}ᶜ : Set _) n1 a1' ∧
        ∀ (hm : Set.MapsTo (faceIncl SA hv t s hts I)
            ({y'}ᶜ : Set _) ({faceIncl SA hv t s hts I y'}ᶜ : Set _)),
          pm (R := R) ({y'}ᶜ : Set _) ({faceIncl SA hv t s hts I y'}ᶜ : Set _)
            (faceIncl SA hv t s hts I) hm n1
            (cl R ({y'}ᶜ : Set _) n1 b0') =
          cl R ({faceIncl SA hv t s hts I y'}ᶜ : Set _) n1 a1')
      (a0_c' : singularChain R (BoundarySliceSpace (closedAtlas SA hv t) I)
        (n1 - 1 + GA.dimE SA.atlas.lab (Finset.univ \ I)))
      (b0_c' : singularChain R (SliceSpace (closedAtlas SA hv t) I)
        (n1 + GA.dimE SA.atlas.lab (Finset.univ \ I)))
      (a1_c' : singularChain R (BoundarySliceSpace (closedAtlas SA hv s) I)
        (n2 + GA.dimE SA.atlas.lab (Finset.univ \ I)))
      (ha0c_rel' : RelC R
        ((⟨fun z : BoundarySliceSpace (closedAtlas SA hv t) I => (z.1.val, z.2),
          continuous_subtype_val.prodMap continuous_id⟩ :
          C(BoundarySliceSpace (closedAtlas SA hv t) I, SliceSpace (closedAtlas SA hv t) I)) ⁻¹'
          (N0 : Set _)ᶜ)
        (n1 - 1 + GA.dimE SA.atlas.lab (Finset.univ \ I)) a0_c')
      (hb0c_bd' : ∀ (hm : n1 - 1 + GA.dimE SA.atlas.lab (Finset.univ \ I) + 1 =
          n1 + GA.dimE SA.atlas.lab (Finset.univ \ I)),
        bd R (n1 - 1 + GA.dimE SA.atlas.lab (Finset.univ \ I)) (hm ▸ b0_c') +
        push R (n1 - 1 + GA.dimE SA.atlas.lab (Finset.univ \ I))
          ⟨fun z => (z.1.val, z.2), continuous_subtype_val.prodMap continuous_id⟩ a0_c' ∈
          HA.Impl.LocalExcision.supp R (N0 : Set (SliceSpace (closedAtlas SA hv t) I))ᶜ
            (n1 - 1 + GA.dimE SA.atlas.lab (Finset.univ \ I)))
      (ha1c_y1' : RelC R ({(inclBd SA hv t s hts I y0,
        (0 : GA.E SA.atlas.lab (Finset.univ \ I)))}ᶜ : Set _)
        (n2 + GA.dimE SA.atlas.lab (Finset.univ \ I)) a1_c')
      (ha1c_cl' : cl R ({(inclBd SA hv t s hts I y0,
        (0 : GA.E SA.atlas.lab (Finset.univ \ I)))}ᶜ : Set _)
        (n2 + GA.dimE SA.atlas.lab (Finset.univ \ I)) a1_c' =
        HA.pointCross R hl (inclBd SA hv t s hts I y0)
          (0 : GA.E SA.atlas.lab (Finset.univ \ I)) n2
          (GA.dimE SA.atlas.lab (Finset.univ \ I))
          (((eqToHom (congrArg (fun k => (HA.singularPair R
              ({inclBd SA hv t s hts I y0}ᶜ : Set _)).homology k) hn2)).hom
            (cl R ({inclBd SA hv t s hts I y0}ᶜ : Set _) n1 a1')) ⊗ₜ[R] v))
      (hgerm_c' : ∀ (x1 : (closedAtlas SA hv t).Regular I),
        (x1, (0 : GA.E SA.atlas.lab (Finset.univ \ I))) ∈
          (N0 : Set (SliceSpace (closedAtlas SA hv t) I)) →
        x1 ∉ bdSet (closedAtlas SA hv t) I →
        RelC R ({(faceIncl SA hv t s hts I x1,
          (0 : GA.E SA.atlas.lab (Finset.univ \ I)))}ᶜ : Set _)
          (n2 + GA.dimE SA.atlas.lab (Finset.univ \ I)) a1_c' ∧
        ∀ (hdeg_m : n1 + GA.dimE SA.atlas.lab (Finset.univ \ I) =
            n2 + GA.dimE SA.atlas.lab (Finset.univ \ I))
          (hm : Set.MapsTo
            (⟨fun z => (faceIncl SA hv t s hts I z.1, z.2),
              (faceIncl SA hv t s hts I).continuous.prodMap continuous_id⟩ :
              C(SliceSpace (closedAtlas SA hv t) I, BoundarySliceSpace (closedAtlas SA hv s) I))
            ({(x1, (0 : GA.E SA.atlas.lab (Finset.univ \ I)))}ᶜ : Set _)
            ({(faceIncl SA hv t s hts I x1, (0 : GA.E SA.atlas.lab (Finset.univ \ I)))}ᶜ : Set _)),
          (eqToHom (congrArg (fun k => (HA.singularPair R
            ({(faceIncl SA hv t s hts I x1,
              (0 : GA.E SA.atlas.lab (Finset.univ \ I)))}ᶜ : Set _)).homology k) hdeg_m)).hom
            (pm (R := R) ({(x1, (0 : GA.E SA.atlas.lab (Finset.univ \ I)))}ᶜ : Set _)
              ({(faceIncl SA hv t s hts I x1, (0 : GA.E SA.atlas.lab (Finset.univ \ I)))}ᶜ : Set _)
              ⟨fun z => (faceIncl SA hv t s hts I z.1, z.2),
                (faceIncl SA hv t s hts I).continuous.prodMap continuous_id⟩
              hm (n1 + GA.dimE SA.atlas.lab (Finset.univ \ I))
              (cl R ({(x1, (0 : GA.E SA.atlas.lab (Finset.univ \ I)))}ᶜ : Set _)
                (n1 + GA.dimE SA.atlas.lab (Finset.univ \ I)) b0_c')) =
          cl R ({(faceIncl SA hv t s hts I x1,
            (0 : GA.E SA.atlas.lab (Finset.univ \ I)))}ᶜ : Set _)
            (n2 + GA.dimE SA.atlas.lab (Finset.univ \ I)) a1_c'),
      cl R ({(y0, (0 : GA.E SA.atlas.lab (Finset.univ \ I)))}ᶜ : Set _)
        (n1 - 1 + GA.dimE SA.atlas.lab (Finset.univ \ I)) a0_c' =
      cl R ({(y0, (0 : GA.E SA.atlas.lab (Finset.univ \ I)))}ᶜ : Set _)
        (n1 - 1 + GA.dimE SA.atlas.lab (Finset.univ \ I))
        (sh R (n1 - 1) (GA.dimE SA.atlas.lab (Finset.univ \ I))
          (n1 - 1 + GA.dimE SA.atlas.lab (Finset.univ \ I)) rfl a0' v_ch) := by
    intro n1 n2 hn1 hn2 a0' b0' hdata0' a1' ha1_y1' hgerm' a0_c' b0_c' a1_c'
      ha0c_rel' hb0c_bd' ha1c_y1' ha1c_cl' hgerm_c'
    subst hn2; subst hn1
    let q := GA.dimE SA.atlas.lab (Finset.univ \ I)
    have hq_eq : mt + 1 + q = mt + q + 1 := by omega
    let b0_c'' : singularChain R (SliceSpace (closedAtlas SA hv t) I) (mt + q + 1) := hq_eq ▸ b0_c'
    let a1_c'' : singularChain R (BoundarySliceSpace (closedAtlas SA hv s) I) (mt + q + 1) :=
      hq_eq ▸ a1_c'
    have hb0_bd'' : bd R (mt + q) b0_c'' +
        push R (mt + q) ⟨fun z => (z.1.val, z.2), continuous_subtype_val.prodMap continuous_id⟩ a0_c' ∈
        HA.Impl.LocalExcision.supp R (N0 : Set _)ᶜ (mt + q) := by
      have h := hb0c_bd' hq_eq.symm
      simpa [b0_c''] using h
    have ha1_y1'' : RelC R ({(inclBd SA hv t s hts I y0,
        (0 : GA.E SA.atlas.lab (Finset.univ \ I)))}ᶜ : Set _) (mt + q + 1) a1_c'' := by
      have aux : ∀ (S : Set (BoundarySliceSpace (closedAtlas SA hv s) I))
          (k1 k2 : ℕ) (hk : k1 = k2) (c : singularChain R _ k1),
          RelC R S k1 c → RelC R S k2 (hk ▸ c) := by
        intro S k1 k2 hk c hc; subst hk; exact hc
      exact aux _ _ _ hq_eq a1_c' ha1c_y1'
    have hpc1' := pointCross_cl (R := R) hl (inclBd SA hv t s hts I y0)
      (0 : GA.E SA.atlas.lab (Finset.univ \ I)) (mt + 1) q a1' v_ch ha1_y1' hv_rel
    have ha1_eq'' : cl R ({(inclBd SA hv t s hts I y0,
        (0 : GA.E SA.atlas.lab (Finset.univ \ I)))}ᶜ : Set _) (mt + q + 1) a1_c'' =
        cl R ({(inclBd SA hv t s hts I y0,
        (0 : GA.E SA.atlas.lab (Finset.univ \ I)))}ᶜ : Set _) (mt + q + 1)
          (sh R (mt + 1) q (mt + q + 1) (by omega) a1' v_ch) := by
      have h1 : cl R ({(inclBd SA hv t s hts I y0,
          (0 : GA.E SA.atlas.lab (Finset.univ \ I)))}ᶜ : Set _) (mt + 1 + q) a1_c' =
          cl R ({(inclBd SA hv t s hts I y0,
          (0 : GA.E SA.atlas.lab (Finset.univ \ I)))}ᶜ : Set _) (mt + 1 + q)
            (sh R (mt + 1) q (mt + 1 + q) rfl a1' v_ch) := by
        rw [ha1c_cl', ← hv_cl, ← hpc1'.2]; rfl
      have aux : ∀ (S : Set (BoundarySliceSpace (closedAtlas SA hv s) I))
          (k1 k2 : ℕ) (hk : k1 = k2) (h1' : mt + 1 + q = k1)
          (c : singularChain R _ k1),
          cl R S k1 c = cl R S k1 (sh R (mt + 1) q k1 h1' a1' v_ch) →
          cl R S k2 (hk ▸ c) = cl R S k2 (sh R (mt + 1) q k2 (h1'.trans hk) a1' v_ch) := by
        intro S k1 k2 hk h1' c hc; subst hk; exact hc
      exact aux _ _ _ hq_eq rfl a1_c' h1
    have hgerm_c'' : ∀ (x1 : (closedAtlas SA hv t).Regular I),
        (x1, (0 : GA.E SA.atlas.lab (Finset.univ \ I))) ∈ N0.carrier →
        x1 ∉ bdSet (closedAtlas SA hv t) I →
        RelC R ({(faceIncl SA hv t s hts I x1,
          (0 : GA.E SA.atlas.lab (Finset.univ \ I)))}ᶜ : Set _) (mt + q + 1) a1_c'' ∧
        ∀ (hm : Set.MapsTo
            (⟨fun z => (faceIncl SA hv t s hts I z.1, z.2),
              (faceIncl SA hv t s hts I).continuous.prodMap continuous_id⟩ :
              C(SliceSpace (closedAtlas SA hv t) I, BoundarySliceSpace (closedAtlas SA hv s) I))
            ({(x1, (0 : GA.E SA.atlas.lab (Finset.univ \ I)))}ᶜ : Set _)
            ({(faceIncl SA hv t s hts I x1, (0 : GA.E SA.atlas.lab (Finset.univ \ I)))}ᶜ : Set _)),
          pm (R := R) ({(x1, (0 : GA.E SA.atlas.lab (Finset.univ \ I)))}ᶜ : Set _)
            ({(faceIncl SA hv t s hts I x1, (0 : GA.E SA.atlas.lab (Finset.univ \ I)))}ᶜ : Set _)
            ⟨fun z => (faceIncl SA hv t s hts I z.1, z.2),
              (faceIncl SA hv t s hts I).continuous.prodMap continuous_id⟩ hm (mt + q + 1)
            (cl R ({(x1, (0 : GA.E SA.atlas.lab (Finset.univ \ I)))}ᶜ : Set _) (mt + q + 1) b0_c'') =
          cl R ({(faceIncl SA hv t s hts I x1,
            (0 : GA.E SA.atlas.lab (Finset.univ \ I)))}ᶜ : Set _) (mt + q + 1) a1_c'' := by
      intro x1 hx1 hx1B
      obtain ⟨hr, hpm⟩ := hgerm_c' x1 hx1 hx1B
      refine ⟨?_, fun hm => ?_⟩
      · have aux : ∀ (S : Set (BoundarySliceSpace (closedAtlas SA hv s) I))
            (k1 k2 : ℕ) (hk : k1 = k2) (c : singularChain R _ k1),
            RelC R S k1 c → RelC R S k2 (hk ▸ c) := by
          intro S k1 k2 hk c hc; subst hk; exact hc
        exact aux _ _ _ hq_eq a1_c' hr
      · have hpm0 := hpm rfl hm
        have aux : ∀ (k1 k2 : ℕ) (hk : k1 = k2)
            (b : singularChain R _ k1) (a : singularChain R _ k1),
            pm (R := R) _ _ _ hm k1 (cl R _ k1 b) = cl R _ k1 a →
            pm (R := R) _ _ _ hm k2 (cl R _ k2 (hk ▸ b)) = cl R _ k2 (hk ▸ a) := by
          intro k1 k2 hk b a h; subst hk; exact h
        exact aux _ _ hq_eq b0_c' a1_c' (by simpa using hpm0)
    exact relief_match_eq_abstract R hl
      (bdSet (closedAtlas SA hv t) I) hB0_closed
      (otherFaces SA hv t s hts I) hG0_closed
      (faceIncl SA hv t s hts I) hf0_ind hf0_inj hf0_open_img
      y0 mt q hfq χ0 hy0χ0 hχ0 U hy0U a0' b0' hdata0' a1' ha1_y1' hgerm'
      v_ch hv_rel N0 hy0N0 a0_c' b0_c'' a1_c'' ha0c_rel' hb0_bd'' ha1_y1'' ha1_eq'' hgerm_c''
  have hres := hwrap (GA.regDim (closedAtlas SA hv t) I) (GA.regDim (closedAtlas SA hv s) I - 1)
    hmt hdeg a0 b0 hdata0 a1 ha1_y1 hgerm a0_c b0_c a1_c ha0c_rel hb0c_bd ha1c_y1 ha1c_cl hgerm_c
  rw [← ha0c_cl, hres, ← hv_cl]
  exact hpc0.2.symm

end ProdReliefSign

end ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.StepCorner.Orient

end

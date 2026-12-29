import ImplicitAtlas.Impl.Full.VA.PartialOrientationStalk.Off.Basic

/-!
# General degree-independent obstruction-line action for `StepCorner`

Proves `acts_idProd_rhoMap`: for any topological space `W`, closed subset `Z ⊆ W`,
finite-dimensional obstruction space `E = GA.E L S`, `g : GA.Gamma L S`, and **every**
homological degree `n : ℕ`, the map `id_W × rhoMap L S g` acts on
`H_n(W × E, (W × E) \ (Z × {0}))` by the scalar `obsC R L S g`.

Proof:
1. `refl_acts_neg`: the reflection `(t, w) ↦ (-t, w)` on `ℝ × W` acts by `-1` on
   `H_n(ℝ × W, slot ℝ Z)` for every `W`, closed `Z`, and `n : ℕ`.
2. `glReach_id_or_refl`: every invertible real matrix `A ∈ GL(k, ℝ)` is connected by a
   finite chain of continuous paths in `GL(k, ℝ)` to either `1` or `reflMat k` (diagonal
   `(-1, 1, ..., 1)`).
3. Combining (1) and (2) gives `acts_idProd_rhoMap` in all degrees `n : ℕ`.
-/

noncomputable section
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 800000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Set
open ImplicitAtlas.Full ImplicitAtlas.Full.HA ImplicitAtlas.Full.HA.SmallChains
open ImplicitAtlas.Full.HA.Impl.LocalExcision ImplicitAtlas.Full.VA.PartialPurity
open ImplicitAtlas.Impl.Full.VA.PartialOrientationStalk.Off

namespace ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.StepCorner.ActAll

section Reflection

variable {R : Type} [CommRing R] {W : Type} [TopologicalSpace W]

/-- Reflection in the first coordinate `(t, w) ↦ (-t, w)`. -/
def reflMap (W : Type) [TopologicalSpace W] : C(ℝ × W, ℝ × W) :=
  ⟨fun p => (-p.1, p.2), (continuous_fst.neg).prod_mk continuous_snd⟩

theorem mapsTo_reflMap (Z : Set W) :
    MapsTo (reflMap W) (slot ℝ Z) (slot ℝ Z) := by
  intro p hp
  rw [mem_slot] at hp ⊢
  intro h
  exact hp (neg_eq_zero.mp h)

private theorem zero_hom_slot (Z : Set W) (x : (singularPair R (slot ℝ Z)).homology 0) :
    x = 0 := by
  let A : Set (ℝ × W) := {p | 0 < p.1 ∨ p.2 ∉ Z}
  have hAA : A ⊆ slot ℝ Z := fun p hp => mem_slot.2 fun h0 =>
    hp.elim (fun h => absurd (h0 ▸ h) (lt_irrefl 0)) id
  obtain ⟨z, hz, rfl⟩ := cls_surj (R := R) (slot ℝ Z) 0 x
  have h := Hm_cls (R := R) A (slot ℝ Z) (ContinuousMap.id _) hAA 0 z (cyc_zero _ _)
  simp only [up_zero Z 0 (cls A 0 z (cyc_zero _ _)), map_zero, push_id] at h
  exact h.symm

/-- Reflection `(t, w) ↦ (-t, w)` acts by `-1` on `H_n(ℝ × W, slot ℝ Z)` for every `W`,
closed `Z ⊆ W`, and `n : ℕ`. -/
theorem refl_acts_neg (Z : Set W) (hZ : IsClosed Z) (n : ℕ) :
    Acts R (slot ℝ Z) (reflMap W) (mapsTo_reflMap Z) n (-1 : R) := by
  cases n with
  | zero =>
    intro x
    rw [zero_hom_slot Z x, map_zero, smul_zero]
  | succ m =>
    set A : Set (ℝ × W) := {p : ℝ × W | 0 < p.1 ∨ p.2 ∉ Z} with hA
    set A' : Set (ℝ × W) := slot ℝ Z with hA'
    have hAA : A ⊆ A' := by
      rintro p (hp | hp)
      · exact mem_slot.2 fun h => absurd h hp.ne'
      · exact mem_slot.2 fun _ => hp
    set V : Set (ℝ × W) := {p : ℝ × W | p.1 < 0 ∨ p.2 ∉ Z} with hV
    have hVA : V ⊆ A' := by
      rintro p (hp | hp)
      · exact mem_slot.2 fun h => absurd h hp.ne
      · exact mem_slot.2 fun _ => hp
    let VA : Set A' := Subtype.val ⁻¹' V
    let Zc : Set A' := {p | p.val.1 ≤ 0 ∧ p.val.2 ∈ Z}
    have hZc : IsClosed Zc :=
      (isClosed_le (continuous_fst.comp continuous_subtype_val) continuous_const).inter
        (hZ.preimage (continuous_snd.comp continuous_subtype_val))
    have hVo : IsOpen VA :=
      (IsOpen.union (isOpen_lt continuous_fst continuous_const)
        (hZ.isOpen_compl.preimage continuous_snd)).preimage continuous_subtype_val
    have hZcV : Zc ⊆ VA := by
      intro p hp
      exact Or.inl (lt_of_le_of_ne hp.1 (fun h => mem_slot.1 p.property h hp.2))
    have hZcA : Zcᶜ = (Subtype.val ⁻¹' A : Set A') := by
      ext p
      have hp := mem_slot.1 p.property
      constructor
      · intro hn
        by_cases hz : p.val.2 ∈ Z
        · left; by_contra hc; exact hn ⟨not_lt.1 hc, hz⟩
        · exact Or.inr hz
      · rintro (h1 | h1) ⟨h2, h3⟩
        · exact absurd h1 (not_lt.2 h2)
        · exact h1 h3
    -- Retract `VA` onto `W` via `(-1, w)` and projection `p_W`.
    have hm1 : (-1 : ℝ) < 0 := by norm_num
    have hsA : ∀ w : W, ((-1 : ℝ), w) ∈ A' := fun w => mem_slot.2 fun h => absurd h hm1.ne
    have hsV : ∀ w : W, (⟨(-1, w), hsA w⟩ : A') ∈ VA := fun _ => Or.inl hm1
    let s : C(W, VA) := ⟨fun w => ⟨⟨(-1, w), hsA w⟩, hsV w⟩,
      ((continuous_const.prod_mk continuous_id).subtype_mk hsA).subtype_mk hsV⟩
    let rW : C(VA, W) := ⟨fun p => p.val.val.2,
      continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val)⟩
    have hs : MapsTo s Zᶜ (Subtype.val ⁻¹' Zcᶜ : Set VA) := fun w hw h => hw h.2
    have hrW : MapsTo rW (Subtype.val ⁻¹' Zcᶜ : Set VA) Zᶜ := by
      intro p hp hz
      refine hp ⟨?_, hz⟩
      rcases p.property with h | h
      · exact h.le
      · exact absurd hz h
    have hconv : ∀ (p : VA) (u : unitInterval),
        ((1 - (u : ℝ)) * p.val.val.1 + (u : ℝ) * (-1), p.val.val.2) ∈ V := by
      intro p u
      rcases p.property with hp | hp
      · left
        have h := den_pos (neg_pos.2 hp) u.2.1 u.2.2
        show (1 - (u : ℝ)) * p.val.val.1 + (u : ℝ) * (-1) < 0
        linarith
      · exact Or.inr hp
    let H : C(VA × unitInterval, VA) := ⟨fun q =>
      ⟨⟨_, hVA (hconv q.1 q.2)⟩, hconv q.1 q.2⟩, by
        refine Continuous.subtype_mk (Continuous.subtype_mk (Continuous.prod_mk ?_ ?_) _) _
        · exact ((continuous_const.sub (continuous_subtype_val.comp continuous_snd)).mul
            (continuous_fst.comp (continuous_subtype_val.comp (continuous_subtype_val.comp
              continuous_fst)))).add
            ((continuous_subtype_val.comp continuous_snd).mul continuous_const)
        · exact continuous_snd.comp (continuous_subtype_val.comp (continuous_subtype_val.comp
            continuous_fst))⟩
    have hsb : Function.Bijective (Hm R Zᶜ (Subtype.val ⁻¹' Zcᶜ : Set VA) s hs m) :=
      homotopy_bij (R := R) (Subtype.val ⁻¹' Zcᶜ : Set VA) Zᶜ s rW hs hrW (fun _ => rfl) H
        (fun p => Subtype.ext (Subtype.ext (Prod.ext (by
          show (1 - (0 : ℝ)) * p.val.val.1 + (0 : ℝ) * (-1) = p.val.val.1; ring) rfl)))
        (fun p => Subtype.ext (Subtype.ext (Prod.ext (by
          show (1 - (1 : ℝ)) * p.val.val.1 + (1 : ℝ) * (-1) = -1; ring) rfl)))
        (fun p hp u hz => hp ⟨by rcases p.property with h | h; exact h.le; exact absurd hz.2 h, hz.2⟩) m
    have hrW_inj : Function.Injective (Hm R (Subtype.val ⁻¹' Zcᶜ : Set VA) Zᶜ rW hrW m) := by
      have hcomp : ∀ x, Hm R (Subtype.val ⁻¹' Zcᶜ : Set VA) Zᶜ rW hrW m
          (Hm R Zᶜ (Subtype.val ⁻¹' Zcᶜ : Set VA) s hs m x) = x :=
        fun x => Hm_inv Zᶜ (Subtype.val ⁻¹' Zcᶜ : Set VA) s rW hs hrW (fun _ => rfl) m x
      intro y1 y2 hy
      obtain ⟨x1, rfl⟩ := hsb.2 y1
      obtain ⟨x2, rfl⟩ := hsb.2 y2
      have hx : x1 = x2 := by rw [← hcomp x1, ← hcomp x2, hy]
      rw [hx]
    have hexc : MapsTo (incl VA) (Subtype.val ⁻¹' Zcᶜ : Set VA) Zcᶜ := fun _ h => h
    have hexc_bij := closedExcision R VA Zc hVo hZc hZcV m hexc
    -- Reflection on `A'`
    let rA' : C(A', A') := ⟨fun p => ⟨reflMap W p.val, mapsTo_reflMap Z p.property⟩,
      ((reflMap W).continuous.comp continuous_subtype_val).subtype_mk _⟩
    have hrA'_A_V : MapsTo rA' (Subtype.val ⁻¹' A : Set A') VA := by
      rintro p (hp | hp)
      · exact Or.inl (neg_lt_zero.mpr hp)
      · exact Or.inr hp
    have hrA'_V_A : MapsTo rA' VA (Subtype.val ⁻¹' A : Set A') := by
      rintro p (hp | hp)
      · exact Or.inl (neg_pos.mpr hp)
      · exact Or.inr hp
    -- Now prove `Acts` at the cycle level via `acts_iff`
    rw [acts_iff]
    intro z hz
    rw [cyc_succ] at hz
    obtain ⟨b, hb⟩ := supp_le_range R A' m hz
    have hbc_A' : Cyc R (Subtype.val ⁻¹' A : Set A') m b := by
      apply cyc_incl
      rw [hb]
      cases m with
      | zero => exact cyc_zero _ _
      | succ k => rw [cyc_succ, bd_bd]; exact zero_mem _
    have hbc_Zc : Cyc R Zcᶜ m b := by rwa [hZcA]
    -- Use excision `hexc_bij.2` to represent `b` in `H_m(A', Zcᶜ)` by a cycle `bV` in `(VA, VA ∩ Zcᶜ)`
    obtain ⟨yV, hyV⟩ := hexc_bij.2 (cls Zcᶜ m b hbc_Zc)
    obtain ⟨bV, hbV_cyc, rfl⟩ := cls_surj (R := R) (Subtype.val ⁻¹' Zcᶜ : Set VA) m yV
    change Hm R (Subtype.val ⁻¹' Zcᶜ : Set VA) Zcᶜ (incl VA) hexc m
      (cls (Subtype.val ⁻¹' Zcᶜ) m bV hbV_cyc) = cls Zcᶜ m b hbc_Zc at hyV
    rw [Hm_cls] at hyV
    obtain ⟨eA, heA⟩ := (cls_eq_iff Zcᶜ m _ _ _ _).1 hyV.symm
    -- So `bA := b - push (incl VA) bV - bd eA` lies in `supp Zcᶜ = supp (Subtype.val ⁻¹' A)`.
    set bA : singularChain R A' m := b - push R m (incl VA) bV - bd R m eA with hbA_def
    have hbA_supp : bA ∈ supp R (Subtype.val ⁻¹' A : Set A') m := by rwa [← hZcA]
    -- Lift `rA'_* bA` into `VA` (since `rA'` maps `A` into `VA`).
    have hrbA_supp : push R m rA' bA ∈ supp R VA m := push_supp rA' hrA'_A_V hbA_supp
    obtain ⟨rbA_V, hrbA_V⟩ := supp_le_range R VA m hrbA_supp
    have hrbA_V_cyc : Cyc R (Subtype.val ⁻¹' Zcᶜ : Set VA) m rbA_V := by
      apply cyc_incl
      rw [hrbA_V, hZcA]
      -- `bd (push rA' bA) = push rA' (bd bA) = push rA' (bd b - bd (push (incl VA) bV))`
      cases m with
      | zero => exact cyc_zero _ _
      | succ k =>
        rw [cyc_succ, push_bd]
        have hbd_bA : bd R k bA ∈ supp R VA k := by
          rw [hbA_def, map_sub, map_sub, bd_bd, sub_zero]
          have hbd_b : bd R k b = 0 := by
            apply push_incl_injective A' k
            rw [map_zero, ← push_bd, hb, bd_bd]
          rw [hbd_b, zero_sub, push_bd]
          exact neg_mem (push_mem_supp R VA k (bd R k bV))
        exact push_supp rA' hrA'_V_A hbd_bA
    -- Show `[bV + rbA_V] = 0` in `H_m(VA, VA ∩ Zcᶜ)` by applying the injective map `rW_*`!
    have hsum_cyc : Cyc R (Subtype.val ⁻¹' Zcᶜ : Set VA) m (bV + rbA_V) := by
      cases m with
      | zero => exact cyc_zero _ _
      | succ k =>
        rw [cyc_succ, map_add]
        exact add_mem ((cyc_succ _ _ _).1 hbV_cyc) ((cyc_succ _ _ _).1 hrbA_V_cyc)
    have hsum_zero : cls (Subtype.val ⁻¹' Zcᶜ : Set VA) m (bV + rbA_V) hsum_cyc = 0 := by
      apply hrW_inj
      rw [map_zero, Hm_cls, cls_zero_iff]
      -- `push rW (bV + rbA_V) = push pW (b - bd eA) = bd (push pW z - push pW (incl A' eA))`!
      let pW : C(ℝ × W, W) := ⟨Prod.snd, continuous_snd⟩
      have h1 : push R m rW bV = push R m pW (push R m (incl A') (push R m (incl VA) bV)) := by
        rw [← push_comp, ← push_comp]; rfl
      have h2 : push R m rW rbA_V = push R m pW (push R m (incl A') bA) := by
        have hcomp1 : push R m rW rbA_V =
            push R m pW (push R m (incl A') (push R m (incl VA) rbA_V)) := by
          rw [← push_comp, ← push_comp]; rfl
        rw [hcomp1, hrbA_V, ← push_comp, ← push_comp, ← push_comp]
        exact congrArg (fun f : C(A', W) => push R m f bA) (ContinuousMap.ext fun _ => rfl)
      refine ⟨push R (m + 1) pW (z - push R (m + 1) (incl A') eA), ?_⟩
      have heq : push R m rW (bV + rbA_V) -
          bd R m (push R (m + 1) pW (z - push R (m + 1) (incl A') eA)) = 0 := by
        have hbd : bd R m (push R (m + 1) pW (z - push R (m + 1) (incl A') eA)) =
            push R m pW (push R m (incl A') (b - bd R m eA)) := by
          rw [push_bd, map_sub, push_bd, ← hb, ← map_sub]
        have hsum : push R m rW (bV + rbA_V) =
            push R m pW (push R m (incl A') (push R m (incl VA) bV + bA)) := by
          rw [map_add, h1, h2, ← map_add, ← map_add]
        rw [hsum, hbd, ← map_sub, ← map_sub]
        have hcancel : push R m (incl VA) bV + bA - (b - bd R m eA) = 0 := by
          rw [hbA_def]; abel
        rw [hcancel, map_zero, map_zero]
      rw [heq]
      exact zero_mem _
    obtain ⟨uV, huV⟩ := (cls_zero_iff _ _ _ _).1 hsum_zero
    -- Lift `e := push (incl VA) uV + eA + push rA' eA` to `A'`, so `b + push rA' b - bd e ∈ supp A`!
    let e : singularChain R A' (m + 1) := push R (m + 1) (incl VA) uV + eA + push R (m + 1) rA' eA
    have hbe : b + push R m rA' b - bd R m e ∈ supp R (Subtype.val ⁻¹' A : Set A') m := by
      have h1 : push R m (incl VA) (bV + rbA_V - bd R m uV) ∈
          supp R (Subtype.val ⁻¹' A : Set A') m := by
        rw [← hZcA]; exact push_supp (incl VA) hexc huV
      have h2 : push R m rA' (push R m (incl VA) bV) ∈
          supp R (Subtype.val ⁻¹' A : Set A') m :=
        push_supp rA' hrA'_V_A (push_mem_supp R VA m bV)
      have heq : b + push R m rA' b - bd R m e =
          push R m (incl VA) (bV + rbA_V - bd R m uV) + bA +
          push R m rA' (push R m (incl VA) bV) := by
        simp only [e, map_add, map_sub, push_bd, hrbA_V, hbA_def]
        abel
      rw [heq]
      exact add_mem (add_mem h1 hbA_supp) h2
    -- Set `z' := push (reflMap W) z + z - push (incl A') e`; its boundary lies in `supp A m`!
    set z' : singularChain R (ℝ × W) (m + 1) :=
      push R (m + 1) (reflMap W) z - (-1 : R) • z - push R (m + 1) (incl A') e with hz'
    have hbd_z' : bd R m z' ∈ supp R A m := by
      have h4 := push_supp (R := R) (B := A) (incl A') (mapsTo_preimage _ _) hbe
      have h5 : push R m (incl A') (push R m rA' b) = push R m (reflMap W) (bd R m z) := by
        rw [← hb, ← push_comp, ← push_comp]; rfl
      rw [hz', neg_one_smul, sub_neg_eq_add, map_sub, map_add, push_bd, push_bd]
      rw [map_sub, map_add, h5, hb] at h4
      have : push R m (reflMap W) (bd R m z) + bd R m z - push R m (incl A') (bd R m e) =
          bd R m z + push R m (reflMap W) (bd R m z) - push R m (incl A') (bd R m e) := by
        abel
      rwa [this]
    have hz'c : Cyc R A (m + 1) z' := (cyc_succ A m z').2 hbd_z'
    have hzero : Acts R A (ContinuousMap.id _) (mapsTo_id A) (m + 1) (0 : R) := fun x => by
      rw [up_zero Z (m + 1) x, map_zero, smul_zero]
    obtain ⟨w, hw⟩ := (acts_iff _ _ _ _ _).1 hzero z' hz'c
    rw [push_id, zero_smul, sub_zero] at hw
    refine ⟨w, ?_⟩
    have e5 : push R (m + 1) (reflMap W) z - (-1 : R) • z - bd R (m + 1) w =
        (z' - bd R (m + 1) w) + push R (m + 1) (incl A') e := by
      rw [hz']; abel
    rw [e5]
    exact add_mem (supp_mono' hAA _ hw) (push_mem_supp R A' _ e)

end Reflection

/-! ## Path-connectedness of `GL(k, ℝ)` up to `reflMat k` -/

section GLHomotopy

open Matrix

/-- Diagonal matrix `diag(-1, 1, ..., 1)` (equals `1` when `k = 0`). -/
def reflMat (k : ℕ) : Matrix (Fin k) (Fin k) ℝ :=
  Matrix.diagonal fun i => if i.val = 0 then (-1 : ℝ) else 1

/-- Continuous map `(Fin k → ℝ) → (Fin k → ℝ)` given by matrix-vector multiplication. -/
def matMap {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ) : C(Fin k → ℝ, Fin k → ℝ) :=
  ⟨fun x => Matrix.mulVec A x, (Matrix.toLin' A).toContinuousLinearMap.continuous⟩

theorem matMap_mapsTo {k : ℕ} {A : Matrix (Fin k) (Fin k) ℝ} (hA : A.det ≠ 0) :
    MapsTo (matMap A) ({0}ᶜ : Set (Fin k → ℝ)) ({0}ᶜ : Set (Fin k → ℝ)) := by
  intro x hx h0
  apply hx
  have h0' : Matrix.mulVec A x = 0 := mem_singleton_iff.mp h0
  have hunit : IsUnit A.det := isUnit_iff_ne_zero.mpr hA
  have h1 : Matrix.mulVec A⁻¹ (Matrix.mulVec A x) = Matrix.mulVec A⁻¹ 0 :=
    congrArg (Matrix.mulVec A⁻¹) h0'
  rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hunit, Matrix.one_mulVec,
    Matrix.mulVec_zero] at h1

/-- Two invertible matrices are `GLReach`-related if connected by a finite chain of
continuous paths in `GL(k, ℝ)`. -/
inductive GLReach {k : ℕ} : Matrix (Fin k) (Fin k) ℝ → Matrix (Fin k) (Fin k) ℝ → Prop
  | refl (A : Matrix (Fin k) (Fin k) ℝ) : GLReach A A
  | trans {A B C} : GLReach A B → GLReach B C → GLReach A C
  | path {A B} (γ : C(unitInterval, Matrix (Fin k) (Fin k) ℝ))
      (h0 : γ 0 = A) (h1 : γ 1 = B) (hdet : ∀ t, (γ t).det ≠ 0) : GLReach A B

theorem GLReach.symm {k : ℕ} {A B : Matrix (Fin k) (Fin k) ℝ} (h : GLReach A B) :
    GLReach B A := by
  induction h with
  | refl A => exact GLReach.refl A
  | trans _ _ ih1 ih2 => exact ih2.trans ih1
  | path γ h0 h1 hdet =>
    let γ' : C(unitInterval, Matrix (Fin k) (Fin k) ℝ) :=
      γ.comp ⟨fun t => ⟨1 - (t : ℝ), sub_nonneg.2 t.2.2, sub_le_self 1 t.2.1⟩,
        (continuous_const.sub continuous_subtype_val).subtype_mk _⟩
    refine GLReach.path γ' ?_ ?_ (fun t => hdet _)
    · dsimp [γ']; convert h1; simp
    · dsimp [γ']; convert h0; simp

theorem GLReach.mul_right {k : ℕ} {A B : Matrix (Fin k) (Fin k) ℝ} (C : Matrix (Fin k) (Fin k) ℝ)
    (hC : C.det ≠ 0) (h : GLReach A B) : GLReach (A * C) (B * C) := by
  induction h with
  | refl A => exact GLReach.refl _
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
  | path γ h0 h1 hdet =>
    refine GLReach.path ⟨fun t => γ t * C, γ.continuous.mul continuous_const⟩
      (by simp [h0]) (by simp [h1]) (fun t => by
        change (γ t * C).det ≠ 0; rw [Matrix.det_mul]; exact mul_ne_zero (hdet t) hC)

theorem GLReach.mul_left {k : ℕ} (C : Matrix (Fin k) (Fin k) ℝ) (hC : C.det ≠ 0)
    {A B : Matrix (Fin k) (Fin k) ℝ} (h : GLReach A B) : GLReach (C * A) (C * B) := by
  induction h with
  | refl A => exact GLReach.refl _
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
  | path γ h0 h1 hdet =>
    refine GLReach.path ⟨fun t => C * γ t, continuous_const.mul γ.continuous⟩
      (by simp [h0]) (by simp [h1]) (fun t => by
        change (C * γ t).det ≠ 0; rw [Matrix.det_mul]; exact mul_ne_zero hC (hdet t))

/-- Elementary transvection `I + c • E_{i, j}` (`i ≠ j`) is connected to `1` in `GL(k, ℝ)`. -/
private theorem glReach_transvection {k : ℕ} (i j : Fin k) (hij : i ≠ j) (c : ℝ) :
    GLReach (1 + c • Matrix.stdBasisMatrix i j (1 : ℝ)) 1 := by
  let γ : C(unitInterval, Matrix (Fin k) (Fin k) ℝ) :=
    ⟨fun t => 1 + ((1 - (t : ℝ)) * c) • Matrix.stdBasisMatrix i j (1 : ℝ),
      continuous_const.add (((continuous_const.sub continuous_subtype_val).mul continuous_const).smul
        continuous_const)⟩
  refine GLReach.path γ (by simp [γ]) (by simp [γ]) (fun t => ?_)
  have h1 : γ t = Matrix.transvection i j ((1 - (t : ℝ)) * c) := by
    ext a b
    simp [γ, Matrix.transvection, Matrix.stdBasisMatrix]
  rw [h1, Matrix.det_transvection_of_ne i j hij]
  exact one_ne_zero

/-- Positive diagonal scaling at coordinate `i` is connected to `1` in `GL(k, ℝ)`. -/
private theorem glReach_posDiag {k : ℕ} (i : Fin k) (c : ℝ) (hc : 0 < c) :
    GLReach (Matrix.diagonal fun a => if a = i then c else 1) 1 := by
  let γ : C(unitInterval, Matrix (Fin k) (Fin k) ℝ) :=
    ⟨fun t => Matrix.diagonal fun a => if a = i then (1 - (t : ℝ)) * c + (t : ℝ) else 1, by
      refine continuous_pi fun a => continuous_pi fun b => ?_
      simp only [Matrix.diagonal_apply]
      split_ifs
      · exact ((continuous_const.sub continuous_subtype_val).mul continuous_const).add
          continuous_subtype_val
      · exact continuous_const
      · exact continuous_const⟩
  refine GLReach.path γ ?_ ?_ (fun t => ?_)
  · ext a b; simp [γ, Matrix.diagonal_apply]
  · ext a b; simp [γ, Matrix.diagonal_apply, Matrix.one_apply]
  · change (Matrix.diagonal _).det ≠ 0
    rw [Matrix.det_diagonal]
    refine Finset.prod_ne_zero_iff.mpr fun a _ => ?_
    split_ifs
    · linarith [mul_nonneg (sub_nonneg.2 t.2.2) hc.le, den_pos hc t.2.1 t.2.2]
    · exact one_ne_zero

/-- 2D rotation in the `(i, j)` plane (`i ≠ j`) by angle `θ` is connected to `1` in `GL(k, ℝ)`. -/
private def rotMat {k : ℕ} (i j : Fin k) (θ : ℝ) : Matrix (Fin k) (Fin k) ℝ :=
  Matrix.of fun a b =>
    if a = i ∧ b = i then Real.cos θ
    else if a = i ∧ b = j then -Real.sin θ
    else if a = j ∧ b = i then Real.sin θ
    else if a = j ∧ b = j then Real.cos θ
    else if a = b then 1
    else 0

private theorem det_rotMat_ne_zero {k : ℕ} (i j : Fin k) (hij : i ≠ j) (θ : ℝ) :
    (rotMat i j θ).det ≠ 0 := by
  have hmul : rotMat i j θ * rotMat i j (-θ) = 1 := by
    ext a b
    simp only [Matrix.mul_apply, rotMat, Matrix.of_apply, Matrix.one_apply,
      Real.cos_neg, Real.sin_neg, neg_neg]
    by_cases hai : a = i
    · rw [Finset.sum_eq_add i j hij]
      · by_cases hbi : b = i
        · simp [hai, hbi, hij, hij.symm]; rw [← sq, ← sq]; exact Real.cos_sq_add_sin_sq θ
        · by_cases hbj : b = j
          · simp [hai, hbi, hbj, hij, hij.symm]; ring
          · simp [hai, hbi, hbj, Ne.symm hbi, Ne.symm hbj, hij, hij.symm]
      · rintro c _ ⟨hci, hcj⟩; simp [hai, hci, hcj, hci.symm, hcj.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
      · intro h; exact absurd (Finset.mem_univ _) h
    · by_cases haj : a = j
      · rw [Finset.sum_eq_add i j hij]
        · by_cases hbi : b = i
          · simp [hai, haj, hbi, hij, hij.symm]; ring
          · by_cases hbj : b = j
            · simp [hai, haj, hbi, hbj, hij, hij.symm]; rw [← sq, ← sq]; exact Real.sin_sq_add_cos_sq θ
            · simp [hai, haj, hbi, hbj, Ne.symm hbi, Ne.symm hbj, hij, hij.symm]
        · rintro c _ ⟨hci, hcj⟩; simp [hai, haj, hci, hcj, hci.symm, hcj.symm]
        · intro h; exact absurd (Finset.mem_univ _) h
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [Finset.sum_eq_single a]
        · simp [hai, haj, eq_comm]
        · intro c _ hca; simp [hai, haj, hca.symm]
        · intro h; exact absurd (Finset.mem_univ a) h
  have hdet_mul : (rotMat i j θ).det * (rotMat i j (-θ)).det = 1 := by
    rw [← Matrix.det_mul, hmul, Matrix.det_one]
  exact left_ne_zero_of_mul_eq_one hdet_mul

private theorem glReach_rotMat {k : ℕ} (i j : Fin k) (hij : i ≠ j) (θ : ℝ) :
    GLReach (rotMat i j θ) 1 := by
  let γ : C(unitInterval, Matrix (Fin k) (Fin k) ℝ) :=
    ⟨fun t => rotMat i j ((1 - (t : ℝ)) * θ), by
      refine continuous_pi fun a => continuous_pi fun b => ?_
      simp only [rotMat, Matrix.of_apply]
      have hθ : Continuous (fun t : unitInterval => (1 - (t : ℝ)) * θ) :=
        (continuous_const.sub continuous_subtype_val).mul continuous_const
      split_ifs
      · exact Real.continuous_cos.comp hθ
      · exact (Real.continuous_sin.comp hθ).neg
      · exact Real.continuous_sin.comp hθ
      · exact Real.continuous_cos.comp hθ
      · exact continuous_const
      · exact continuous_const⟩
  refine GLReach.path γ ?_ ?_ (fun t => det_rotMat_ne_zero i j hij _)
  · ext a b; simp [γ]
  · ext a b
    have h1 : ((1 : unitInterval) : ℝ) = 1 := rfl
    simp only [γ, ContinuousMap.coe_mk, h1, sub_self, zero_mul, rotMat,
      Matrix.of_apply, Real.cos_zero, Real.sin_zero, neg_zero, Matrix.one_apply]
    by_cases hai : a = i <;> by_cases haj : a = j <;>
      by_cases hbi : b = i <;> by_cases hbj : b = j <;>
      simp [hai, haj, hbi, hbj, hij, hij.symm]

/-- Block diagonal matrix `diag(s, B)` of size `k + 1`. -/
private def blockDiag {k : ℕ} (s : ℝ) (B : Matrix (Fin k) (Fin k) ℝ) :
    Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ :=
  Matrix.of fun a b =>
    Fin.cases (Fin.cases s (fun _ => 0) b) (fun i => Fin.cases 0 (fun j => B i j) b) a

private theorem det_blockDiag {k : ℕ} (s : ℝ) (B : Matrix (Fin k) (Fin k) ℝ) :
    (blockDiag s B).det = s * B.det := by
  rw [Matrix.det_succ_row_zero]
  rw [Finset.sum_eq_single (0 : Fin (k + 1))]
  · simp only [Fin.val_zero, pow_zero, one_mul]
    have h00 : blockDiag s B 0 0 = s := rfl
    have hsub : (blockDiag s B).submatrix Fin.succ (0 : Fin (k + 1)).succAbove = B := by
      ext i j
      simp [blockDiag, Fin.succAbove_zero]
    rw [h00, hsub]
  · intro j _ hj
    obtain ⟨j', rfl⟩ := Fin.exists_succ_eq.mpr hj
    simp [blockDiag]
  · intro h; exact absurd (Finset.mem_univ _) h

private theorem glReach_blockDiag {k : ℕ} (s : ℝ) (hs : s ≠ 0)
    {A B : Matrix (Fin k) (Fin k) ℝ} (h : GLReach A B) :
    GLReach (blockDiag s A) (blockDiag s B) := by
  induction h with
  | refl A => exact GLReach.refl _
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
  | path γ h0 h1 hdet =>
    let γ' : C(unitInterval, Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ) :=
      ⟨fun t => blockDiag s (γ t), by
        refine continuous_pi fun a => continuous_pi fun b => ?_
        refine Fin.cases ?_ (fun i => ?_) a <;> refine Fin.cases ?_ (fun j => ?_) b
        · exact continuous_const
        · exact continuous_const
        · exact continuous_const
        · exact (continuous_apply j).comp ((continuous_apply i).comp γ.continuous)⟩
    refine GLReach.path γ' (by simp [γ', h0]) (by simp [γ', h1]) (fun t => ?_)
    show (blockDiag s (γ t)).det ≠ 0
    rw [det_blockDiag]
    exact mul_ne_zero hs (hdet t)

/-- Every invertible real matrix is connected in `GL(k, ℝ)` to either `1` or `reflMat k`. -/
theorem glReach_id_or_refl {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ) (hA : A.det ≠ 0) :
    GLReach A 1 ∨ GLReach A (reflMat k) := by
  induction k with
  | zero =>
    left
    have : A = 1 := by ext i; exact Fin.elim0 i
    rw [this]; exact GLReach.refl 1
  | succ k ih =>
    -- Step 1: ensure (0, 0) entry is nonzero using a transvection if needed.
    have hcol : ∃ i : Fin (k + 1), A i 0 ≠ 0 := by
      by_contra h
      push_neg at h
      exact hA (Matrix.det_eq_zero_of_column_eq_zero 0 h)
    obtain ⟨A1, hA1_reach, hA1_det, hA1_00⟩ :
        ∃ A1 : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ,
          GLReach A A1 ∧ A1.det ≠ 0 ∧ A1 0 0 ≠ 0 := by
      by_cases h00 : A 0 0 ≠ 0
      · exact ⟨A, GLReach.refl A, hA, h00⟩
      · push_neg at h00
        obtain ⟨i, hi⟩ := hcol
        have hi0 : i ≠ 0 := fun h => hi (h ▸ h00)
        let E := (1 : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ) +
          (1 : ℝ) • Matrix.stdBasisMatrix 0 i (1 : ℝ)
        have hE_reach : GLReach E 1 := glReach_transvection 0 i hi0.symm 1
        have hE_det : E.det ≠ 0 := by
          have h1 : E = Matrix.transvection 0 i (1 : ℝ) := by
            ext a b; simp [E, Matrix.transvection, Matrix.stdBasisMatrix]
          rw [h1, Matrix.det_transvection_of_ne 0 i hi0.symm]; exact one_ne_zero
        have hEA_reach : GLReach (E * A) A := by
          simpa [one_mul] using hE_reach.mul_right A hA
        refine ⟨E * A, hEA_reach.symm, ?_, ?_⟩
        · rw [Matrix.det_mul]; exact mul_ne_zero hE_det hA
        · have hEA : (E * A) 0 0 = A 0 0 + A i 0 := by
            simp only [E, Matrix.add_mul, one_mul, Matrix.add_apply, Matrix.smul_mul,
              Matrix.smul_apply, smul_eq_mul, one_mul]
            congr 1
            rw [Matrix.mul_apply, Finset.sum_eq_single i]
            · simp [Matrix.stdBasisMatrix]
            · intro c _ hci; simp [Matrix.stdBasisMatrix, hci.symm]
            · intro h; exact absurd (Finset.mem_univ i) h
          rw [hEA, h00, zero_add]; exact hi
    -- Step 2: eliminate column 0 below row 0 with lower-triangular `L` and row 0 right of col 0
    -- with upper-triangular `U`.
    let L : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ :=
      Matrix.of fun a b => if a = b then 1 else if b = 0 then -(A1 a 0 / A1 0 0) else 0
    let U : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ :=
      Matrix.of fun a b => if a = b then 1 else if a = 0 then -(A1 0 b / A1 0 0) else 0
    have hL_reach : GLReach L 1 := by
      let γ : C(unitInterval, Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ) :=
        ⟨fun t => Matrix.of fun a b =>
          if a = b then 1 else if b = 0 then (1 - (t : ℝ)) * (-(A1 a 0 / A1 0 0)) else 0, by
          refine continuous_pi fun a => continuous_pi fun b => ?_
          simp only [Matrix.of_apply]
          split_ifs
          · exact continuous_const
          · exact (continuous_const.sub continuous_subtype_val).mul continuous_const
          · exact continuous_const⟩
      refine GLReach.path γ (by ext a b; simp [γ, L]) (by ext a b; simp [γ, Matrix.one_apply])
        (fun t => ?_)
      have hlt : (γ t).BlockTriangular OrderDual.toDual := by
        intro a b hab
        have hba : (a : ℕ) < (b : ℕ) := hab
        have hne : a ≠ b := Fin.ne_of_lt hba
        have hb0 : b ≠ 0 := by intro h; subst h; simp at hba
        simp [γ, hne, hb0]
      rw [Matrix.det_of_lowerTriangular (γ t) hlt]
      have hprod : ∏ a : Fin (k + 1), γ t a a = 1 := by
        refine Finset.prod_eq_one fun a _ => ?_
        simp [γ]
      rw [hprod]; exact one_ne_zero
    have hU_reach : GLReach U 1 := by
      let γ : C(unitInterval, Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ) :=
        ⟨fun t => Matrix.of fun a b =>
          if a = b then 1 else if a = 0 then (1 - (t : ℝ)) * (-(A1 0 b / A1 0 0)) else 0, by
          refine continuous_pi fun a => continuous_pi fun b => ?_
          simp only [Matrix.of_apply]
          split_ifs
          · exact continuous_const
          · exact (continuous_const.sub continuous_subtype_val).mul continuous_const
          · exact continuous_const⟩
      refine GLReach.path γ (by ext a b; simp [γ, U]) (by ext a b; simp [γ, Matrix.one_apply])
        (fun t => ?_)
      have hut : (γ t).BlockTriangular id := by
        intro a b hab
        have hba : (b : ℕ) < (a : ℕ) := hab
        have hne : a ≠ b := (Fin.ne_of_lt hba).symm
        have ha0 : a ≠ 0 := by intro h; subst h; simp at hba
        simp [γ, hne, ha0]
      rw [Matrix.det_of_upperTriangular hut]
      have hprod : ∏ a : Fin (k + 1), γ t a a = 1 := by
        refine Finset.prod_eq_one fun a _ => ?_
        simp [γ]
      rw [hprod]; exact one_ne_zero
    have hL_det : L.det ≠ 0 := by
      have hlt : L.BlockTriangular OrderDual.toDual := by
        intro a b hab
        have hba : (a : ℕ) < (b : ℕ) := hab
        have hne : a ≠ b := Fin.ne_of_lt hba
        have hb0 : b ≠ 0 := by intro h; subst h; simp at hba
        simp [L, hne, hb0]
      rw [Matrix.det_of_lowerTriangular L hlt]
      have : ∏ a : Fin (k + 1), L a a = 1 := Finset.prod_eq_one fun a _ => by simp [L]
      rw [this]; exact one_ne_zero
    have hU_det : U.det ≠ 0 := by
      have hut : U.BlockTriangular id := by
        intro a b hab
        have hba : (b : ℕ) < (a : ℕ) := hab
        have hne : a ≠ b := (Fin.ne_of_lt hba).symm
        have ha0 : a ≠ 0 := by intro h; subst h; simp at hba
        simp [U, hne, ha0]
      rw [Matrix.det_of_upperTriangular hut]
      have : ∏ a : Fin (k + 1), U a a = 1 := Finset.prod_eq_one fun a _ => by simp [U]
      rw [this]; exact one_ne_zero
    let A2 := L * A1 * U
    have hA2_reach : GLReach A1 A2 := by
      have h1 : GLReach (L * A1) A1 := by
        simpa [one_mul] using hL_reach.mul_right A1 hA1_det
      have h2 : GLReach (L * A1 * U) (L * A1) := by
        simpa [mul_one] using hU_reach.mul_left (L * A1)
          (by rw [Matrix.det_mul]; exact mul_ne_zero hL_det hA1_det)
      exact (h2.trans h1).symm
    have hA2_det : A2.det ≠ 0 := by
      simp only [A2, Matrix.det_mul]
      exact mul_ne_zero (mul_ne_zero hL_det hA1_det) hU_det
    -- Check block-diagonal structure of `A2`.
    have hLA1_0 : ∀ j, (L * A1) 0 j = A1 0 j := by
      intro j
      rw [Matrix.mul_apply, Finset.sum_eq_single (0 : Fin (k + 1))]
      · simp [L]
      · intro c _ hc; simp [L, hc, hc.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hLA1_col0 : ∀ i : Fin k, (L * A1) i.succ 0 = 0 := by
      intro i
      rw [Matrix.mul_apply, Finset.sum_eq_add (0 : Fin (k + 1)) i.succ (Fin.succ_ne_zero i).symm]
      · simp only [L, Matrix.of_apply, (Fin.succ_ne_zero i), ↓reduceIte, one_mul, neg_mul]
        rw [div_mul_cancel₀ _ hA1_00, neg_add_cancel]
      · rintro c _ ⟨hc0, hci⟩
        simp [L, hci.symm, hc0]
      · intro h; exact absurd (Finset.mem_univ _) h
      · intro h; exact absurd (Finset.mem_univ _) h
    have hA2_00 : A2 0 0 = A1 0 0 := by
      change (L * A1 * U) 0 0 = A1 0 0
      rw [Matrix.mul_apply, Finset.sum_eq_single (0 : Fin (k + 1))]
      · simp [U, hLA1_0]
      · intro c _ hc; simp [U, hc]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hA2_row0 : ∀ j : Fin k, A2 0 j.succ = 0 := by
      intro j
      change (L * A1 * U) 0 j.succ = 0
      rw [Matrix.mul_apply, Finset.sum_eq_add (0 : Fin (k + 1)) j.succ (Fin.succ_ne_zero j).symm]
      · simp only [U, Matrix.of_apply, (Fin.succ_ne_zero j).symm, ↓reduceIte, hLA1_0, mul_one,
          mul_neg]
        rw [mul_div_cancel₀ _ hA1_00, neg_add_cancel]
      · rintro c _ ⟨hc0, hcj⟩
        simp [U, hcj, hc0]
      · intro h; exact absurd (Finset.mem_univ _) h
      · intro h; exact absurd (Finset.mem_univ _) h
    have hA2_col0 : ∀ i : Fin k, A2 i.succ 0 = 0 := by
      intro i
      change (L * A1 * U) i.succ 0 = 0
      rw [Matrix.mul_apply, Finset.sum_eq_single (0 : Fin (k + 1))]
      · simp [U, hLA1_col0]
      · intro c _ hc; simp [U, hc]
      · intro h; exact absurd (Finset.mem_univ _) h
    let B' : Matrix (Fin k) (Fin k) ℝ := Matrix.of fun i j => A2 i.succ j.succ
    have hA2_eq : A2 = blockDiag (A1 0 0) B' := by
      ext a b
      refine Fin.cases ?_ (fun i => ?_) a <;> refine Fin.cases ?_ (fun j => ?_) b
      · exact hA2_00
      · exact hA2_row0 j
      · exact hA2_col0 i
      · rfl
    have hB'_det : B'.det ≠ 0 := by
      rw [hA2_eq, det_blockDiag] at hA2_det
      exact right_ne_zero_of_mul hA2_det
    -- Step 3: scale `(0, 0)` to `s ∈ {1, -1}`.
    let c : ℝ := |A1 0 0|
    have hc : 0 < c := abs_pos.mpr hA1_00
    let s : ℝ := if 0 < A1 0 0 then 1 else -1
    have hs_ne : s ≠ 0 := by simp only [s]; split_ifs <;> norm_num
    have hcs : c⁻¹ * A1 0 0 = s := by
      simp only [c, s]
      by_cases hpos : 0 < A1 0 0
      · rw [if_pos hpos, abs_of_pos hpos, inv_mul_cancel₀ hA1_00]
      · rw [if_neg hpos]
        have hneg : A1 0 0 < 0 := lt_of_le_of_ne (not_lt.mp hpos) hA1_00
        rw [abs_of_neg hneg, inv_neg, neg_mul, inv_mul_cancel₀ hA1_00]
    let D : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ :=
      Matrix.diagonal fun a => if a = 0 then c⁻¹ else 1
    have hD_reach : GLReach D 1 := glReach_posDiag 0 c⁻¹ (inv_pos.mpr hc)
    have hDA2 : D * A2 = blockDiag s B' := by
      rw [hA2_eq]
      ext a b
      rw [Matrix.diagonal_mul]
      refine Fin.cases ?_ (fun i => ?_) a <;> refine Fin.cases ?_ (fun j => ?_) b
      · simp [blockDiag, hcs]
      · simp [blockDiag]
      · simp [blockDiag, Fin.succ_ne_zero]
      · simp [blockDiag, Fin.succ_ne_zero]
    have hA_to_blk : GLReach A (blockDiag s B') := by
      have hD_mul : GLReach (D * A2) A2 := by
        simpa [one_mul] using hD_reach.mul_right A2 hA2_det
      exact hA1_reach.trans (hA2_reach.trans (hDA2 ▸ hD_mul.symm))
    -- Step 4: apply IH to `B'`.
    rcases ih B' hB'_det with hB1 | hBr
    · have h1 := hA_to_blk.trans (glReach_blockDiag s hs_ne hB1)
      by_cases hpos : 0 < A1 0 0
      · left
        have hs1 : s = 1 := if_pos hpos
        have hblk1 : blockDiag s (1 : Matrix (Fin k) (Fin k) ℝ) = 1 := by
          rw [hs1]; ext a b
          refine Fin.cases ?_ (fun i => ?_) a <;> refine Fin.cases ?_ (fun j => ?_) b <;>
            simp [blockDiag, Matrix.one_apply, Fin.succ_ne_zero, (Fin.succ_ne_zero _).symm]
        rwa [hblk1] at h1
      · right
        have hsm1 : s = -1 := if_neg hpos
        have hblkr : blockDiag s (1 : Matrix (Fin k) (Fin k) ℝ) = reflMat (k + 1) := by
          rw [hsm1]; ext a b
          refine Fin.cases ?_ (fun i => ?_) a <;> refine Fin.cases ?_ (fun j => ?_) b <;>
            simp [blockDiag, reflMat, Matrix.diagonal_apply, Matrix.one_apply,
              Fin.succ_ne_zero, (Fin.succ_ne_zero _).symm]
        rwa [hblkr] at h1
    · have h1 := hA_to_blk.trans (glReach_blockDiag s hs_ne hBr)
      cases k with
      | zero =>
        have hr0 : reflMat 0 = 1 := by ext i; exact Fin.elim0 i
        rw [hr0] at h1
        by_cases hpos : 0 < A1 0 0
        · left
          have hs1 : s = 1 := if_pos hpos
          have hblk1 : blockDiag s (1 : Matrix (Fin 0) (Fin 0) ℝ) = 1 := by
            rw [hs1]; ext a b; fin_cases a; fin_cases b; simp [blockDiag]
          rwa [hblk1] at h1
        · right
          have hsm1 : s = -1 := if_neg hpos
          have hblkr : blockDiag s (1 : Matrix (Fin 0) (Fin 0) ℝ) = reflMat 1 := by
            rw [hsm1]; ext a b; fin_cases a; fin_cases b; simp [blockDiag, reflMat]
          rwa [hblkr] at h1
      | succ k' =>
        have h01 : (0 : Fin (k' + 2)) ≠ (1 : Fin (k' + 2)) := Fin.ne_of_lt (by simp)
        have hrot_pi : rotMat (0 : Fin (k' + 2)) 1 Real.pi =
            Matrix.diagonal fun a => if a = 0 ∨ a = 1 then (-1 : ℝ) else 1 := by
          ext a b
          simp only [rotMat, Matrix.of_apply, Real.cos_pi, Real.sin_pi, neg_zero,
            Matrix.diagonal_apply]
          by_cases hab : a = b
          · subst hab
            by_cases ha0 : a = 0
            · subst ha0; simp [h01]
            · by_cases ha1 : a = 1
              · subst ha1; simp [h01, h01.symm]
              · simp [ha0, ha1]
          · by_cases ha0 : a = 0
            · subst ha0; simp [hab, Ne.symm hab]
            · by_cases ha1 : a = 1
              · subst ha1; simp [hab, Ne.symm hab]
              · simp [ha0, ha1, hab]
        have hrot_reach : GLReach (rotMat (0 : Fin (k' + 2)) 1 Real.pi) 1 :=
          glReach_rotMat 0 1 h01 Real.pi
        by_cases hpos : 0 < A1 0 0
        · right
          have hs1 : s = 1 := if_pos hpos
          have hmul : rotMat (0 : Fin (k' + 2)) 1 Real.pi * blockDiag s (reflMat (k' + 1)) =
              reflMat (k' + 2) := by
            rw [hrot_pi, hs1]
            ext a b
            rw [Matrix.diagonal_mul]
            refine Fin.cases ?_ (fun i => ?_) a <;> refine Fin.cases ?_ (fun j => ?_) b
            · simp [blockDiag, reflMat]
            · simp [blockDiag, reflMat, (Fin.succ_ne_zero j).symm]
            · simp [blockDiag, reflMat, Fin.succ_ne_zero i]
            · simp only [blockDiag, reflMat, Matrix.of_apply, Fin.cases_succ,
                Matrix.diagonal_apply, Fin.succ_ne_zero, false_or]
              have h1eq : (i.succ = (1 : Fin (k' + 2))) ↔ i = 0 := by
                change (i.succ = (0 : Fin (k' + 1)).succ) ↔ i = 0
                exact Fin.succ_inj
              have h1j : ((1 : Fin (k' + 2)) = j.succ) ↔ (0 : Fin (k' + 1)) = j := by
                change ((0 : Fin (k' + 1)).succ = j.succ) ↔ 0 = j
                exact Fin.succ_inj
              by_cases hi0 : i = 0 <;> by_cases hj0 : j = 0 <;> by_cases hij : i = j
              all_goals
                first
                | (subst hij; simp [h1eq, h1j, hi0, hj0, Fin.succ_inj]; try (have hi' : (i : ℕ) ≠ 0 := fun h => hi0 (Fin.ext h); simp [hi']))
                | simp [h1eq, h1j, hi0, hj0, hij, Fin.succ_inj]
          have hdet_blk : (blockDiag s (reflMat (k' + 1))).det ≠ 0 := by
            rw [det_blockDiag, reflMat, Matrix.det_diagonal]
            refine mul_ne_zero hs_ne (Finset.prod_ne_zero_iff.mpr fun a _ => ?_)
            split_ifs <;> norm_num
          have h2 : GLReach (reflMat (k' + 2)) (blockDiag s (reflMat (k' + 1))) := by
            rw [← hmul]
            simpa [one_mul] using hrot_reach.mul_right _ hdet_blk
          exact h1.trans h2.symm
        · left
          have hsm1 : s = -1 := if_neg hpos
          have heq : blockDiag s (reflMat (k' + 1)) = rotMat (0 : Fin (k' + 2)) 1 Real.pi := by
            rw [hrot_pi, hsm1]
            ext a b
            refine Fin.cases ?_ (fun i => ?_) a <;> refine Fin.cases ?_ (fun j => ?_) b
            · simp [blockDiag]
            · simp [blockDiag, Matrix.diagonal_apply, (Fin.succ_ne_zero j).symm]
            · simp [blockDiag, Matrix.diagonal_apply, Fin.succ_ne_zero i]
            · simp only [blockDiag, reflMat, Matrix.of_apply, Fin.cases_succ,
                Matrix.diagonal_apply, Fin.succ_ne_zero, false_or]
              have h1eq : (i.succ = (1 : Fin (k' + 2))) ↔ i = 0 := by
                change (i.succ = (0 : Fin (k' + 1)).succ) ↔ i = 0
                exact Fin.succ_inj
              have h1j : ((1 : Fin (k' + 2)) = j.succ) ↔ (0 : Fin (k' + 1)) = j := by
                change ((0 : Fin (k' + 1)).succ = j.succ) ↔ 0 = j
                exact Fin.succ_inj
              by_cases hi0 : i = 0 <;> by_cases hj0 : j = 0 <;> by_cases hij : i = j
              all_goals
                first
                | (subst hij; simp [h1eq, h1j, hi0, hj0, Fin.succ_inj]; try (have hi' : (i : ℕ) ≠ 0 := fun h => hi0 (Fin.ext h); simp [hi']))
                | simp [h1eq, h1j, hi0, hj0, hij, Fin.succ_inj]
          exact h1.trans (heq ▸ hrot_reach)

end GLHomotopy

/-! ## Obstruction-line action in all degrees -/

section ObstructionAction

variable {R : Type} [CommRing R]

/-- Map on the first factor of a product `V × W`. -/
def mapId {V W : Type} [TopologicalSpace V] [TopologicalSpace W] (f : C(V, V)) :
    C(V × W, V × W) :=
  ⟨fun p => (f p.1, p.2), (f.continuous.comp continuous_fst).prod_mk continuous_snd⟩

theorem mapsTo_mapId {V W : Type} [TopologicalSpace V] [TopologicalSpace W] [Zero V]
    {Z : Set W} {f : C(V, V)} (hf : MapsTo f ({0}ᶜ : Set V) ({0}ᶜ : Set V)) :
    MapsTo (mapId (W := W) f) (slot V Z) (slot V Z) := by
  intro p hp
  rw [mem_slot] at hp ⊢
  intro h0 hz
  exact hf (fun h => hp h hz) h0

private theorem hm_mapId_of_glReach {W : Type} [TopologicalSpace W] (Z : Set W)
    {k : ℕ} {A B : Matrix (Fin k) (Fin k) ℝ} (hA : A.det ≠ 0) (hB : B.det ≠ 0)
    (h : GLReach A B) (n : ℕ) :
    Hm R (slot (Fin k → ℝ) Z) (slot (Fin k → ℝ) Z) (mapId (matMap A))
      (mapsTo_mapId (matMap_mapsTo hA)) n =
    Hm R (slot (Fin k → ℝ) Z) (slot (Fin k → ℝ) Z) (mapId (matMap B))
      (mapsTo_mapId (matMap_mapsTo hB)) n := by
  induction h with
  | refl A => rfl
  | trans h1 h2 ih1 ih2 =>
    have hM : ∀ {X Y : Matrix (Fin k) (Fin k) ℝ}, GLReach X Y → X.det ≠ 0 → Y.det ≠ 0 := by
      intro X Y hXY hX
      induction hXY with
      | refl _ => exact hX
      | trans _ _ i1 i2 => exact i2 (i1 hX)
      | path γ h0 h1 hdet => rw [← h1]; exact hdet 1
    have hmid := hM h1 hA
    exact (ih1 hA hmid).trans (ih2 hmid hB)
  | path γ h0 h1 hdet =>
    let H : C(((Fin k → ℝ) × W) × unitInterval, (Fin k → ℝ) × W) :=
      ⟨fun p => (Matrix.mulVec (γ p.2) p.1.1, p.1.2), by
        show Continuous fun p : ((Fin k → ℝ) × W) × unitInterval =>
          (fun i => ∑ j : Fin k, γ p.2 i j * p.1.1 j, p.1.2)
        exact (continuous_pi fun i => continuous_finset_sum Finset.univ fun j _ =>
          (((continuous_apply j).comp ((continuous_apply i).comp
            (γ.continuous.comp continuous_snd))).mul
            ((continuous_apply j).comp (continuous_fst.comp continuous_fst)))).prod_mk
          (continuous_snd.comp continuous_fst)⟩
    ext x
    exact Hm_homotopy (R := R) (slot (Fin k → ℝ) Z) (slot (Fin k → ℝ) Z) n H
      _ _
      (fun p => by simp [H, mapId, matMap, h0])
      (fun p => by simp [H, mapId, matMap, h1])
      (fun p hp t => mapsTo_mapId (matMap_mapsTo (hdet t)) hp)
      _ _ x

private theorem det_one_ne_zero (k : ℕ) :
    (1 : Matrix (Fin k) (Fin k) ℝ).det ≠ 0 := by
  rw [Matrix.det_one]
  exact one_ne_zero

private theorem acts_mapId_one {W : Type} [TopologicalSpace W] (Z : Set W) (k n : ℕ) :
    Acts R (slot (Fin k → ℝ) Z) (mapId (matMap (1 : Matrix (Fin k) (Fin k) ℝ)))
      (mapsTo_mapId (matMap_mapsTo (det_one_ne_zero k))) n 1 := by
  intro x
  rw [one_smul]
  exact Hm_self (R := R) (slot (Fin k → ℝ) Z)
    (mapId (matMap (1 : Matrix (Fin k) (Fin k) ℝ)))
    (mapsTo_mapId (matMap_mapsTo (det_one_ne_zero k)))
    (fun p => Prod.ext (Matrix.one_mulVec p.1) rfl) n x

private theorem acts_mapId_reflMat {W : Type} [TopologicalSpace W] (Z : Set W) (hZ : IsClosed Z)
    (k n : ℕ) :
    Acts R (slot (Fin (k + 1) → ℝ) Z) (mapId (matMap (reflMat (k + 1))))
      (mapsTo_mapId (matMap_mapsTo (by
        rw [reflMat, Matrix.det_diagonal]
        refine Finset.prod_ne_zero_iff.mpr fun a _ => ?_
        split_ifs <;> norm_num))) n (-1) := by
  let Z' : Set ((Fin k → ℝ) × W) := ({0} : Set (Fin k → ℝ)) ×ˢ Z
  have hZ' : IsClosed Z' := isClosed_singleton.prod hZ
  have hrefl : Acts R (slot ℝ Z') (reflMap ((Fin k → ℝ) × W)) (mapsTo_reflMap Z') n (-1) :=
    refl_acts_neg Z' hZ' n
  let e := consEquiv (W := W) k
  have hmem : ∀ p, e p ∈ slot (Fin (k + 1) → ℝ) Z ↔ p ∈ slot ℝ Z' := by
    intro p
    simp only [mem_slot, Z', mem_prod, mem_singleton_iff, not_and]
    constructor
    · intro hp h0 htail hz
      refine hp ?_ hz
      funext i
      refine Fin.cases h0 (fun j => ?_) i
      exact congrFun htail j
    · intro hp h0 hz
      have h1 : p.1 = 0 := by have := congrFun h0 0; simpa [e, consEquiv] using this
      have h2 : p.2.1 = 0 := by
        funext j; have := congrFun h0 j.succ; simpa [e, consEquiv] using this
      exact hp h1 h2 hz
  have hcomm : ∀ p, e (reflMap ((Fin k → ℝ) × W) p) = mapId (matMap (reflMat (k + 1))) (e p) := by
    intro p
    refine Prod.ext (funext fun i => ?_) rfl
    change (Fin.cons (-p.1) p.2.1 : Fin (k + 1) → ℝ) i =
      Matrix.mulVec (reflMat (k + 1)) (Fin.cons p.1 p.2.1) i
    rw [reflMat, Matrix.mulVec_diagonal]
    refine Fin.cases ?_ (fun j => ?_) i
    · simp
    · simp [Fin.succ_ne_zero]
  exact acts_homeo (slot ℝ Z') (slot (Fin (k + 1) → ℝ) Z)
    (reflMap _) (mapId (matMap (reflMat (k + 1)))) e
    (mapsTo_reflMap Z') _ hmem hcomm n (-1) hrefl

private theorem acts_mapId_of_det_ne_zero {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ) (hA : A.det ≠ 0) :
    (∀ {W : Type} [TopologicalSpace W] (Z : Set W) (hZ : IsClosed Z) (m : ℕ),
      Acts R (slot (Fin k → ℝ) Z) (mapId (matMap A))
        (mapsTo_mapId (matMap_mapsTo hA)) m 1) ∨
    (∀ {W : Type} [TopologicalSpace W] (Z : Set W) (hZ : IsClosed Z) (m : ℕ),
      Acts R (slot (Fin k → ℝ) Z) (mapId (matMap A))
        (mapsTo_mapId (matMap_mapsTo hA)) m (-1)) := by
  rcases glReach_id_or_refl A hA with h1 | hr
  · left
    intro W _ Z _ m x
    rw [hm_mapId_of_glReach Z hA (det_one_ne_zero k) h1 m]
    exact acts_mapId_one Z k m x
  · cases k with
    | zero =>
      left
      have hr0 : reflMat 0 = 1 := by ext i; exact Fin.elim0 i
      rw [hr0] at hr
      intro W _ Z _ m x
      rw [hm_mapId_of_glReach Z hA (det_one_ne_zero 0) hr m]
      exact acts_mapId_one Z 0 m x
    | succ k' =>
      right
      have hr_det : (reflMat (k' + 1)).det ≠ 0 := by
        rw [reflMat, Matrix.det_diagonal]
        refine Finset.prod_ne_zero_iff.mpr fun a _ => ?_
        split_ifs <;> norm_num
      intro W _ Z hZ m x
      rw [hm_mapId_of_glReach Z hA hr_det hr m]
      exact acts_mapId_reflMat Z hZ k' m x

/-- Degree-independent obstruction-line action on `GA.E L S × W` for any topological space `W`,
closed subset `Z ⊆ W`, `g : GA.Gamma L S`, and `n : ℕ`. -/
theorem acts_mapId_rhoMap {ι : Type} [DecidableEq ι] [Fintype ι]
    (L : GA.Labels.{0,0} ι) (S : Finset ι) {W : Type} [TopologicalSpace W]
    (Z : Set W) (hZ : IsClosed Z) (g : GA.Gamma L S) (n : ℕ) :
    Acts R (slot (GA.E L S) Z) (mapId (GA.rhoMap L S g))
      (mapsTo_mapId (GA.rhoMap_mapsTo L S g)) n (obsC R L S g) := by
  let k := GA.dimE L S
  have hk : Module.finrank ℝ (GA.E L S) = k := by
    rw [Module.finrank_pi_fintype ℝ]
    exact Finset.sum_coe_sort S (fun a => L.dim a)
  let l : (Fin k → ℝ) ≃L[ℝ] GA.E L S :=
    ContinuousLinearEquiv.ofFinrankEq (by rw [hk, Module.finrank_fin_fun])
  let fLin : (Fin k → ℝ) →ₗ[ℝ] (Fin k → ℝ) :=
    l.symm.toLinearMap.comp ((GA.rhoI L S g).toLinearMap.comp l.toLinearMap)
  let fLinInv : (Fin k → ℝ) →ₗ[ℝ] (Fin k → ℝ) :=
    l.symm.toLinearMap.comp ((GA.rhoI L S g⁻¹).toLinearMap.comp l.toLinearMap)
  let A : Matrix (Fin k) (Fin k) ℝ := LinearMap.toMatrix' fLin
  let Ainv : Matrix (Fin k) (Fin k) ℝ := LinearMap.toMatrix' fLinInv
  have hAAinv : A * Ainv = 1 := by
    rw [← LinearMap.toMatrix'_comp]
    have hcomp : fLin.comp fLinInv = LinearMap.id := by
      refine LinearMap.ext fun x => ?_
      change l.symm (GA.rhoI L S g (l (l.symm (GA.rhoI L S g⁻¹ (l x))))) = x
      rw [l.apply_symm_apply]
      have hcancel : GA.rhoI L S g (GA.rhoI L S g⁻¹ (l x)) = l x := by
        rw [← ContinuousLinearMap.mul_apply, ← map_mul, mul_inv_cancel, map_one,
          ContinuousLinearMap.one_apply]
      rw [hcancel, l.symm_apply_apply]
    rw [hcomp, LinearMap.toMatrix'_id]
  have hA : A.det ≠ 0 := by
    have hmul : A.det * Ainv.det = 1 := by rw [← Matrix.det_mul, hAAinv, Matrix.det_one]
    exact left_ne_zero_of_mul_eq_one hmul
  -- Transfer any `Acts` of `matMap A` on `Fin k → ℝ` to `GA.rhoMap L S g` on `GA.E L S`.
  have transfer : ∀ {W' : Type} [TopologicalSpace W'] (Z' : Set W') (m : ℕ) (c : R),
      Acts R (slot (Fin k → ℝ) Z') (mapId (matMap A))
        (mapsTo_mapId (matMap_mapsTo hA)) m c →
      Acts R (slot (GA.E L S) Z') (mapId (GA.rhoMap L S g))
        (mapsTo_mapId (GA.rhoMap_mapsTo L S g)) m c := by
    intro W' _ Z' m c hact
    let e : (Fin k → ℝ) × W' ≃ₜ GA.E L S × W' := l.toHomeomorph.prodCongr (Homeomorph.refl W')
    have hmem : ∀ p, e p ∈ slot (GA.E L S) Z' ↔ p ∈ slot (Fin k → ℝ) Z' := by
      intro p
      simp only [mem_slot]
      change (l p.1 = 0 → p.2 ∉ Z') ↔ (p.1 = 0 → p.2 ∉ Z')
      constructor <;> intro h h0
      · exact h (by rw [h0, map_zero])
      · exact h (l.injective (h0.trans (map_zero l).symm))
    have hcomm : ∀ p, e (mapId (matMap A) p) = mapId (GA.rhoMap L S g) (e p) := by
      intro p
      refine Prod.ext ?_ rfl
      change l (Matrix.mulVec A p.1) = GA.rhoI L S g (l p.1)
      have h1 : Matrix.mulVec A p.1 = fLin p.1 := by
        change Matrix.toLin' (LinearMap.toMatrix' fLin) p.1 = fLin p.1
        rw [Matrix.toLin'_toMatrix']
      rw [h1]
      exact l.apply_symm_apply _
    exact acts_homeo _ _ _ _ e _ _ hmem hcomm m c hact
  -- Extracting `obsC` from `Acts` on `W' = PUnit`, `Z' = Set.univ`, `m = k`.
  have obsC_of_acts : ∀ (c : R),
      Acts R (slot (GA.E L S) (Set.univ : Set PUnit)) (mapId (GA.rhoMap L S g))
        (mapsTo_mapId (GA.rhoMap_mapsTo L S g)) k c →
      obsC R L S g = c := by
    intro c hact
    let e0 : GA.E L S × PUnit ≃ₜ GA.E L S :=
      { toFun := Prod.fst
        invFun := fun v => (v, PUnit.unit)
        left_inv := fun ⟨_, PUnit.unit⟩ => rfl
        right_inv := fun _ => rfl
        continuous_toFun := continuous_fst
        continuous_invFun := continuous_id.prod_mk continuous_const }
    have hmem0 : ∀ p, e0 p ∈ ({0}ᶜ : Set (GA.E L S)) ↔
        p ∈ slot (GA.E L S) (Set.univ : Set PUnit) := by
      intro p
      change p.1 ≠ 0 ↔ p ∉ ({0} : Set (GA.E L S)) ×ˢ (Set.univ : Set PUnit)
      simp only [mem_prod, mem_singleton_iff, mem_univ, and_true]
    have hact0 : Acts R ({0}ᶜ : Set (GA.E L S)) (GA.rhoMap L S g) (GA.rhoMap_mapsTo L S g) k c :=
      acts_homeo _ _ _ _ e0 _ _ hmem0 (fun _ => rfl) k c hact
    have h1 := hact0 ((obsE R L S).symm 1)
    have h2 : obsAct R L S g ((obsE R L S).symm 1) = c • (obsE R L S).symm 1 := h1
    have h3 := congrArg (obsE R L S) h2
    simpa [obsC] using h3
  rcases acts_mapId_of_det_ne_zero (R := R) A hA with h1 | hm1
  · have hc : obsC R L S g = 1 :=
      obsC_of_acts 1 (transfer Set.univ k 1 (h1 Set.univ isClosed_univ k))
    rw [hc]; exact transfer Z n 1 (h1 Z hZ n)
  · have hc : obsC R L S g = -1 :=
      obsC_of_acts (-1) (transfer Set.univ k (-1) (hm1 Set.univ isClosed_univ k))
    rw [hc]; exact transfer Z n (-1) (hm1 Z hZ n)

/-- Same theorem with factors ordered as `W × GA.E L S` (matching `idProd W (GA.rhoMap L S g)`). -/
theorem acts_idProd_rhoMap {ι : Type} [DecidableEq ι] [Fintype ι]
    (L : GA.Labels.{0,0} ι) (S : Finset ι) {W : Type} [TopologicalSpace W]
    (Z : Set W) (hZ : IsClosed Z) (g : GA.Gamma L S) (n : ℕ) :
    Acts R ((Z ×ˢ ({0} : Set (GA.E L S)))ᶜ : Set (W × GA.E L S))
      (idProd W (GA.rhoMap L S g))
      (fun p hp => by
        simp only [mem_compl_iff, mem_prod, mem_singleton_iff, not_and] at hp ⊢
        intro hz h0
        exact GA.rhoMap_mapsTo L S g (fun h => hp hz h) h0)
      n (obsC R L S g) := by
  let e : GA.E L S × W ≃ₜ W × GA.E L S := Homeomorph.prodComm (GA.E L S) W
  have hmem : ∀ p, e p ∈ ((Z ×ˢ ({0} : Set (GA.E L S)))ᶜ : Set (W × GA.E L S)) ↔
      p ∈ slot (GA.E L S) Z := by
    intro p
    change (p.2, p.1) ∈ ((Z ×ˢ ({0} : Set (GA.E L S)))ᶜ : Set (W × GA.E L S)) ↔
      p ∈ slot (GA.E L S) Z
    simp only [mem_compl_iff, mem_prod, mem_singleton_iff, mem_slot]
    tauto
  exact acts_homeo _ _ _ _ e _ _ hmem (fun _ => rfl) n (obsC R L S g)
    (acts_mapId_rhoMap L S Z hZ g n)

end ObstructionAction

end ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.StepCorner.ActAll

end

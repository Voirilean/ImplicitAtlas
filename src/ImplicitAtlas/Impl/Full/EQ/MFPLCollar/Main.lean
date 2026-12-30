import ImplicitAtlas.Impl.Full.EQ.MFPLCollar.SingleChart

/-!
# PL Collar Theorem (Pardon §8.7)

Glues single-chart collar equivalences over a finite cover of the compact boundary `B`,
rescales the resulting uniform collar of height `ε > 0` to height `1`, and proves
`ImplicitAtlas.Full.EQ.MFPLCollar.proved`.
-/

noncomputable section

open Set Metric Topology Classical
open ImplicitAtlas.Full.EQ
open ImplicitAtlas.Full.EQ.MFChainOps

namespace ImplicitAtlas.Full.EQ.MFPLCollar

/-! ### Base case: zero-height collar -/

lemma zero_height_collar {N : ℕ} {P B : Set (Euc N)}
    (hP : IsCompactPolyhedron P) (hBP : B ⊆ P) :
    ∃ e : PLEquiv (Subtype.val : partialCollar P B (fun _ => 0) → Euc (N + 1)) (Subtype.val : P → Euc N),
      ∀ (v : partialCollar P B (fun _ => 0)) (x : Euc N), x ∈ B → v.1 = ins 0 x → (e.toEquiv v).1 = x := by
  have hW_eq : partialCollar P B (fun _ => 0) = ins 0 '' P := by
    ext v
    constructor
    · rintro (⟨x, hxP, rfl⟩ | ⟨x, hxB, t, ⟨ht0, ht1⟩, rfl⟩)
      · exact ⟨x, hxP, rfl⟩
      · have ht : t = 0 := le_antisymm (by simpa using ht1) ht0
        rw [ht]; exact ⟨x, hBP hxB, rfl⟩
    · exact Or.inl
  have hW_poly : IsCompactPolyhedron (partialCollar P B (fun _ => 0)) := by
    rw [hW_eq]; exact isCompactPolyhedron_affine_image hP (ins0Aff N)
  let eEquiv : partialCollar P B (fun _ => 0) ≃ P :=
    { toFun := fun v => ⟨Fin.tail v.1, (partialCollar_tail_mem hBP v.2).1⟩
      invFun := fun x => ⟨ins 0 x.1, Or.inl ⟨x.1, x.2, rfl⟩⟩
      left_inv := fun v => Subtype.ext <| by
        have hv : v.1 ∈ ins 0 '' P := hW_eq ▸ v.2
        obtain ⟨x, -, hx⟩ := hv
        dsimp only
        rw [← hx, tail_ins]
      right_inv := fun x => Subtype.ext (tail_ins 0 x.1) }
  have hpl : IsPLMap (Subtype.val : partialCollar P B (fun _ => 0) → Euc (N + 1))
      (fun v => (eEquiv v).1) :=
    isPLMap_affine hW_poly (tailAff N)
  have hpl_symm : IsPLMap (Subtype.val : P → Euc N) (fun x => (eEquiv.symm x).1) :=
    isPLMap_affine hP (ins0Aff N)
  exact ⟨⟨eEquiv, hpl, hpl_symm⟩, fun v x _ hv => by show Fin.tail v.1 = x; rw [hv, tail_ins]⟩

/-! ### Collar addition: stacking a layer `h` on top of `H` -/

lemma collar_add {N : ℕ} {P B : Set (Euc N)}
    (hP : IsCompactPolyhedron P) (hB : IsCompactPolyhedron B) (hBP : B ⊆ P)
    {H h : Euc N → ℝ}
    (hH_pl : IsPLReal B H) (hH0 : ∀ x ∈ B, 0 ≤ H x)
    (hh_pl : IsPLReal B h) (hh0 : ∀ x ∈ B, 0 ≤ h x)
    (eH : PLEquiv (Subtype.val : partialCollar P B H → Euc (N + 1)) (Subtype.val : P → Euc N))
    (heH_top : ∀ (v : partialCollar P B H) (x : Euc N), x ∈ B → v.1 = ins (H x) x → (eH.toEquiv v).1 = x)
    (eh : PLEquiv (Subtype.val : partialCollar P B h → Euc (N + 1)) (Subtype.val : P → Euc N))
    (heh_top : ∀ (v : partialCollar P B h) (x : Euc N), x ∈ B → v.1 = ins (h x) x → (eh.toEquiv v).1 = x) :
    ∃ e : PLEquiv (Subtype.val : partialCollar P B (fun x => H x + h x) → Euc (N + 1)) (Subtype.val : P → Euc N),
      ∀ (v : partialCollar P B (fun x => H x + h x)) (x : Euc N),
        x ∈ B → v.1 = ins (H x + h x) x → (e.toEquiv v).1 = x := by
  have hWH_poly : IsCompactPolyhedron (partialCollar P B H) :=
    isCompactPolyhedron_partialCollar hP hB hH_pl hH0
  have hLay_poly : IsCompactPolyhedron (collarLayer B H h) :=
    isCompactPolyhedron_collarLayer hB hH_pl hh_pl hh0
  have hBase_poly : IsCompactPolyhedron (ins 0 '' P) :=
    isCompactPolyhedron_affine_image hP (ins0Aff N)
  have hLay0_poly : IsCompactPolyhedron (collarLayer B (fun _ => 0) h) :=
    isCompactPolyhedron_collarLayer hB (isPLReal_const hB 0) hh_pl hh0
  have hDecomp_Hh : partialCollar P B (fun x => H x + h x) = partialCollar P B H ∪ collarLayer B H h := by
    ext v; constructor
    · rintro (⟨x, hxP, rfl⟩ | ⟨x, hxB, t, ⟨ht0, htHh⟩, rfl⟩)
      · exact Or.inl (Or.inl ⟨x, hxP, rfl⟩)
      · dsimp only at ht0 htHh
        rcases le_total t (H x) with hle | hge
        · exact Or.inl (Or.inr ⟨x, hxB, t, ⟨by dsimp only; linarith, by dsimp only; linarith⟩, rfl⟩)
        · exact Or.inr ⟨x, hxB, t, ⟨hge, by linarith⟩, rfl⟩
    · rintro ((⟨x, hxP, rfl⟩ | ⟨x, hxB, t, ⟨ht0, htH⟩, rfl⟩) | ⟨x, hxB, t, ⟨htH, htHh⟩, rfl⟩)
      · exact Or.inl ⟨x, hxP, rfl⟩
      · dsimp only at ht0 htH
        exact Or.inr ⟨x, hxB, t, ⟨by dsimp only; linarith, by dsimp only; linarith [hh0 x hxB]⟩, rfl⟩
      · exact Or.inr ⟨x, hxB, t, ⟨by dsimp only; linarith [hH0 x hxB], by dsimp only; linarith⟩, rfl⟩
  have hDecomp_h : partialCollar P B h = (ins 0 '' P) ∪ collarLayer B (fun _ => 0) h := by
    ext v; simp [partialCollar, collarLayer]
  have heH_symm_bdry : ∀ x (hxB : x ∈ B),
      (eH.toEquiv.symm ⟨x, hBP hxB⟩).1 = ins (H x) x := fun x hxB => by
    have hv_mem : ins (H x) x ∈ partialCollar P B H :=
      Or.inr ⟨x, hxB, H x, ⟨by dsimp only; linarith [hH0 x hxB], by dsimp only; linarith⟩, rfl⟩
    have h1 : eH.toEquiv ⟨ins (H x) x, hv_mem⟩ = ⟨x, hBP hxB⟩ :=
      Subtype.ext (heH_top ⟨ins (H x) x, hv_mem⟩ x hxB rfl)
    have h2 := congrArg eH.toEquiv.symm h1
    rw [Equiv.symm_apply_apply] at h2
    exact congrArg Subtype.val h2.symm
  -- Forward and inverse total functions for `eStep : partialCollar P B (H + h) ≃ partialCollar P B h`.
  let fwdFn : Euc (N + 1) → Euc (N + 1) := fun v =>
    if hv : v ∈ partialCollar P B H then ins 0 (eH.toEquiv ⟨v, hv⟩).1
    else ins (v 0 - H (Fin.tail v)) (Fin.tail v)
  let invFn : Euc (N + 1) → Euc (N + 1) := fun v =>
    if hv : v ∈ ins 0 '' P then (eH.toEquiv.symm ⟨Fin.tail v, by obtain ⟨x, hxP, hx⟩ := hv; rw [← hx, tail_ins]; exact hxP⟩).1
    else ins (v 0 + H (Fin.tail v)) (Fin.tail v)
  have hfwd_on_lay : ∀ v ∈ collarLayer B H h, fwdFn v = ins (v 0 - H (Fin.tail v)) (Fin.tail v) := by
    rintro v ⟨x, hxB, t, ⟨htH, htHh⟩, rfl⟩
    by_cases hv : ins t x ∈ partialCollar P B H
    · simp only [fwdFn, dif_pos hv, tail_ins, ins_zero_apply]
      obtain ⟨-, -, hpos⟩ := partialCollar_tail_mem hBP hv
      have ht_eq : t = H x := by
        rcases eq_or_lt_of_le (le_trans (hH0 x hxB) htH) with h0 | hgt
        · linarith [hH0 x hxB]
        · have hle := (hpos (by simpa [ins_zero_apply] using hgt)).2
          simp only [ins_zero_apply, tail_ins] at hle
          exact le_antisymm hle htH
      rw [heH_top ⟨ins t x, hv⟩ x hxB (show ins t x = ins (H x) x by rw [ht_eq]), ht_eq, sub_self]
    · simp only [fwdFn, dif_neg hv]
  have hinv_on_lay0 : ∀ v ∈ collarLayer B (fun _ => 0) h, invFn v = ins (v 0 + H (Fin.tail v)) (Fin.tail v) := by
    rintro v ⟨x, hxB, t, ⟨ht0, hth⟩, rfl⟩
    by_cases hv : ins t x ∈ ins 0 '' P
    · obtain ⟨y, hyP, hy⟩ := hv
      have ht_eq : t = 0 := by have := congrFun hy 0; simpa [ins] using this.symm
      subst ht_eq
      have hv0 : ins 0 x ∈ ins 0 '' P := ⟨x, hBP hxB, rfl⟩
      simp only [invFn, dif_pos hv0, tail_ins, ins_zero_apply, zero_add]
      exact heH_symm_bdry x hxB
    · simp only [invFn, dif_neg hv]
  have hfwd_mem : ∀ v ∈ partialCollar P B (fun x => H x + h x), fwdFn v ∈ partialCollar P B h := fun v hv => by
    rw [hDecomp_Hh] at hv
    rcases hv with hvH | hvL
    · simp only [fwdFn, dif_pos hvH]
      exact Or.inl ⟨(eH.toEquiv ⟨v, hvH⟩).1, (eH.toEquiv ⟨v, hvH⟩).2, rfl⟩
    · rw [hfwd_on_lay v hvL]
      obtain ⟨x, hxB, t, ⟨htH, htHh⟩, rfl⟩ := hvL
      simp only [ins_zero_apply, tail_ins]
      exact Or.inr ⟨x, hxB, t - H x, ⟨by dsimp only; linarith, by dsimp only; linarith⟩, rfl⟩
  have hinv_mem : ∀ v ∈ partialCollar P B h, invFn v ∈ partialCollar P B (fun x => H x + h x) := fun v hv => by
    rw [hDecomp_h] at hv
    rcases hv with hv0 | hvL
    · simp only [invFn, dif_pos hv0]
      rw [hDecomp_Hh]; exact Or.inl (eH.toEquiv.symm _).2
    · rw [hinv_on_lay0 v hvL]
      obtain ⟨x, hxB, t, ⟨ht0, hth⟩, rfl⟩ := hvL
      dsimp only at ht0 hth
      simp only [ins_zero_apply, tail_ins]
      rw [hDecomp_Hh]; exact Or.inr ⟨x, hxB, t + H x, ⟨by linarith, by linarith⟩, rfl⟩
  have hinv_fwd : ∀ v ∈ partialCollar P B (fun x => H x + h x), invFn (fwdFn v) = v := fun v hv => by
    rw [hDecomp_Hh] at hv
    rcases hv with hvH | hvL
    · have h1 : fwdFn v = ins 0 (eH.toEquiv ⟨v, hvH⟩).1 := dif_pos hvH
      have h2 : fwdFn v ∈ ins 0 '' P := h1 ▸ ⟨_, (eH.toEquiv ⟨v, hvH⟩).2, rfl⟩
      rw [show invFn (fwdFn v) = _ from dif_pos h2]
      have hsub : (⟨Fin.tail (fwdFn v), by obtain ⟨x, hxP, hx⟩ := h2; rw [← hx, tail_ins]; exact hxP⟩ : P) =
          eH.toEquiv ⟨v, hvH⟩ :=
        Subtype.ext (show Fin.tail (fwdFn v) = (eH.toEquiv ⟨v, hvH⟩).1 by rw [h1, tail_ins])
      rw [hsub, Equiv.symm_apply_apply]
    · rw [hfwd_on_lay v hvL]
      obtain ⟨x, hxB, t, ⟨htH, htHh⟩, rfl⟩ := hvL
      simp only [ins_zero_apply, tail_ins]
      have hmem0 : ins (t - H x) x ∈ collarLayer B (fun _ => 0) h :=
        ⟨x, hxB, t - H x, ⟨by dsimp only; linarith, by dsimp only; linarith⟩, rfl⟩
      rw [hinv_on_lay0 _ hmem0, ins_zero_apply, tail_ins, sub_add_cancel]
  have hfwd_inv : ∀ v ∈ partialCollar P B h, fwdFn (invFn v) = v := fun v hv => by
    rw [hDecomp_h] at hv
    rcases hv with hv0 | hvL
    · obtain ⟨x, hxP, rfl⟩ := hv0
      have hv0' : ins 0 x ∈ ins 0 '' P := ⟨x, hxP, rfl⟩
      have h1 : invFn (ins 0 x) = (eH.toEquiv.symm ⟨x, hxP⟩).1 := by
        simp only [invFn, dif_pos hv0']
        exact congrArg (fun u => (eH.toEquiv.symm u).1) (Subtype.ext (tail_ins 0 x))
      have h2 : invFn (ins 0 x) ∈ partialCollar P B H := h1 ▸ (eH.toEquiv.symm ⟨x, hxP⟩).2
      rw [show fwdFn (invFn (ins 0 x)) = ins 0 (eH.toEquiv ⟨invFn (ins 0 x), h2⟩).1 from dif_pos h2]
      have hsub : (⟨invFn (ins 0 x), h2⟩ : partialCollar P B H) = eH.toEquiv.symm ⟨x, hxP⟩ :=
        Subtype.ext h1
      rw [hsub, Equiv.apply_symm_apply]
    · rw [hinv_on_lay0 v hvL]
      obtain ⟨x, hxB, t, ⟨ht0, hth⟩, rfl⟩ := hvL
      dsimp only at ht0 hth
      simp only [ins_zero_apply, tail_ins]
      have hmemH : ins (t + H x) x ∈ collarLayer B H h :=
        ⟨x, hxB, t + H x, ⟨by linarith, by linarith⟩, rfl⟩
      rw [hfwd_on_lay _ hmemH, ins_zero_apply, tail_ins, add_sub_cancel_right]
  -- PL regularity via `isPLMap_glue_poly`.
  have hfwd_pl : IsPLMap (Subtype.val : partialCollar P B (fun x => H x + h x) → Euc (N + 1)) (fun v => fwdFn v.1) := by
    have h1 : IsPLMap (Subtype.val : partialCollar P B H → Euc (N + 1)) (fun v => fwdFn v.1) := by
      have hcomp := IsPLMap.comp (e' := Subtype.val) (h := fun v : partialCollar P B H => eH.toEquiv v)
        eH.pl (isPLMap_affine hP (ins0Aff N))
      convert hcomp using 1
      funext v; simp [fwdFn, v.2, ins0Aff]
    have h2 : IsPLMap (Subtype.val : collarLayer B H h → Euc (N + 1)) (fun v => fwdFn v.1) := by
      have htail_pl : IsPLMap (Subtype.val : collarLayer B H h → Euc (N + 1)) (fun v => Fin.tail v.1) :=
        isPLMap_affine hLay_poly (tailAff N)
      have htail_mem : ∀ v ∈ collarLayer B H h, Fin.tail v ∈ B := fun v ⟨x, hxB, t, _, hv⟩ => by
        rw [hv, tail_ins]; exact hxB
      have hH_v : IsPLReal (collarLayer B H h) (fun v => H (Fin.tail v)) :=
        isPLReal_comp_pl htail_pl htail_mem hH_pl
      have hv0_v : IsPLReal (collarLayer B H h) (fun v => v 0) :=
        isPLReal_affine hLay_poly (LinearMap.toAffineMap (LinearMap.proj 0))
      have hpair := isPLMap_ins_pair (isPLReal_sub hv0_v hH_v) htail_pl
      convert hpair using 1
      funext v; exact hfwd_on_lay v.1 v.2
    rw [hDecomp_Hh]
    exact isPLMap_glue_poly hWH_poly hLay_poly h1 h2
  have hinv_pl : IsPLMap (Subtype.val : partialCollar P B h → Euc (N + 1)) (fun v => invFn v.1) := by
    have h1 : IsPLMap (Subtype.val : (ins 0 '' P : Set (Euc (N + 1))) → Euc (N + 1)) (fun v => invFn v.1) := by
      have htail_pl : IsPLMap (Subtype.val : (ins 0 '' P : Set (Euc (N + 1))) → Euc (N + 1)) (fun v => Fin.tail v.1) :=
        isPLMap_affine hBase_poly (tailAff N)
      have htail_mem : ∀ v : ↥(ins 0 '' P), Fin.tail v.1 ∈ P := fun v => by
        obtain ⟨x, hxP, hx⟩ := v.2; rw [← hx, tail_ins]; exact hxP
      have hcomp := IsPLMap.comp (e' := Subtype.val)
        (h := fun v : ↥(ins 0 '' P) => (⟨Fin.tail v.1, htail_mem v⟩ : P)) htail_pl eH.pl_symm
      convert hcomp using 1
      funext v; simp only [invFn, dif_pos v.2]
    have h2 : IsPLMap (Subtype.val : collarLayer B (fun _ => 0) h → Euc (N + 1)) (fun v => invFn v.1) := by
      have htail_pl : IsPLMap (Subtype.val : collarLayer B (fun _ => 0) h → Euc (N + 1)) (fun v => Fin.tail v.1) :=
        isPLMap_affine hLay0_poly (tailAff N)
      have htail_mem : ∀ v ∈ collarLayer B (fun _ => 0) h, Fin.tail v ∈ B := fun v ⟨x, hxB, t, _, hv⟩ => by
        rw [hv, tail_ins]; exact hxB
      have hH_v : IsPLReal (collarLayer B (fun _ => 0) h) (fun v => H (Fin.tail v)) :=
        isPLReal_comp_pl htail_pl htail_mem hH_pl
      have hv0_v : IsPLReal (collarLayer B (fun _ => 0) h) (fun v => v 0) :=
        isPLReal_affine hLay0_poly (LinearMap.toAffineMap (LinearMap.proj 0))
      have hpair := isPLMap_ins_pair (isPLReal_add hv0_v hH_v) htail_pl
      convert hpair using 1
      funext v; exact hinv_on_lay0 v.1 v.2
    rw [hDecomp_h]
    exact isPLMap_glue_poly hBase_poly hLay0_poly h1 h2
  let eStepEquiv : partialCollar P B (fun x => H x + h x) ≃ partialCollar P B h :=
    { toFun := fun v => ⟨fwdFn v.1, hfwd_mem v.1 v.2⟩
      invFun := fun v => ⟨invFn v.1, hinv_mem v.1 v.2⟩
      left_inv := fun v => Subtype.ext (hinv_fwd v.1 v.2)
      right_inv := fun v => Subtype.ext (hfwd_inv v.1 v.2) }
  let eStep : PLEquiv (Subtype.val : partialCollar P B (fun x => H x + h x) → Euc (N + 1))
      (Subtype.val : partialCollar P B h → Euc (N + 1)) :=
    ⟨eStepEquiv, hfwd_pl, hinv_pl⟩
  refine ⟨plTrans eStep eh, fun v x hxB hv => ?_⟩
  have hvL : v.1 ∈ collarLayer B H h := ⟨x, hxB, H x + h x, ⟨by linarith [hh0 x hxB], le_rfl⟩, hv⟩
  have hstep_val : (eStep.toEquiv v).1 = ins (h x) x := by
    show fwdFn v.1 = ins (h x) x
    rw [hfwd_on_lay v.1 hvL, hv, ins_zero_apply, tail_ins, add_sub_cancel_left]
  exact heh_top (eStep.toEquiv v) x hxB hstep_val

/-! ### Finite induction over a list of flat charts -/

private def sumTent {N k : ℕ} {hk : 0 < k} {P B : Set (Euc N)}
    (L : List (Σ x₀ : Euc N, FlatChart hk P B x₀)) (x : Euc N) : ℝ :=
  (L.map fun c => c.2.tent x).sum

private lemma sumTent_nonneg {N k : ℕ} {hk : 0 < k} {P B : Set (Euc N)}
    (L : List (Σ x₀ : Euc N, FlatChart hk P B x₀)) (x : Euc N) :
    0 ≤ sumTent L x := by
  induction L with
  | nil => simp [sumTent]
  | cons c L ih =>
    have hcons : sumTent (c :: L) x = c.2.tent x + sumTent L x := rfl
    rw [hcons]
    linarith [c.2.tent_nonneg x, ih]

private lemma isPLReal_sumTent {N k : ℕ} {hk : 0 < k} {P B : Set (Euc N)}
    (hB : IsCompactPolyhedron B) (hBP : B ⊆ P)
    (L : List (Σ x₀ : Euc N, FlatChart hk P B x₀)) :
    IsPLReal B (sumTent L) := by
  induction L with
  | nil => simpa [sumTent] using isPLReal_const hB 0
  | cons c L ih =>
    have h1 := isPLReal_add (c.2.isPLReal_tent hB hBP) ih
    convert h1 using 1

private lemma list_collar_ind {N k : ℕ} {hk : 0 < k} {P B : Set (Euc N)}
    (hP : IsCompactPolyhedron P) (hB : IsCompactPolyhedron B) (hBP : B ⊆ P)
    {ε : ℝ} (hε : 0 < ε) (L : List (Σ x₀ : Euc N, FlatChart hk P B x₀)) :
    ∃ e : PLEquiv (Subtype.val : partialCollar P B (fun x => min ε (sumTent L x)) → Euc (N + 1))
        (Subtype.val : P → Euc N),
      ∀ (v : partialCollar P B (fun x => min ε (sumTent L x))) (x : Euc N),
        x ∈ B → v.1 = ins (min ε (sumTent L x)) x → (e.toEquiv v).1 = x := by
  induction L with
  | nil =>
    have hEq_pt : ∀ x, min ε (sumTent ([] : List (Σ x₀ : Euc N, FlatChart hk P B x₀)) x) = 0 :=
      fun x => by simp [sumTent, min_eq_right hε.le]
    have hEq : (fun x => min ε (sumTent ([] : List (Σ x₀ : Euc N, FlatChart hk P B x₀)) x)) =
        fun _ => 0 := funext hEq_pt
    rw [hEq]
    simp_rw [hEq_pt]
    exact zero_height_collar hP hBP
  | cons c L ih =>
    obtain ⟨eL, heL_top⟩ := ih
    let H : Euc N → ℝ := fun x => min ε (sumTent L x)
    let h : Euc N → ℝ := fun x => min (c.2.tent x) (ε - H x)
    have hH_pl : IsPLReal B H :=
      isPLReal_min (isPLReal_const hB ε) (isPLReal_sumTent hB hBP L)
    have hH0 : ∀ x ∈ B, 0 ≤ H x := fun x _ => le_min hε.le (sumTent_nonneg L x)
    have hh_pl : IsPLReal B h :=
      isPLReal_min (c.2.isPLReal_tent hB hBP) (isPLReal_sub (isPLReal_const hB ε) hH_pl)
    have hh0 : ∀ x ∈ B, 0 ≤ h x := fun x _ =>
      le_min (c.2.tent_nonneg x) (sub_nonneg.2 (min_le_left _ _))
    have hh_le : ∀ x ∈ B, h x ≤ c.2.tent x := fun x _ => min_le_left _ _
    obtain ⟨eh, heh_top⟩ := single_chart_collar hP hB hBP c.2 hh_pl hh0 hh_le
    obtain ⟨e, he_top⟩ := collar_add hP hB hBP hH_pl hH0 hh_pl hh0 eL heL_top eh heh_top
    have hsum_eq : (fun x => H x + h x) = fun x => min ε (sumTent (c :: L) x) := by
      funext x
      have hcons : sumTent (c :: L) x = c.2.tent x + sumTent L x := rfl
      rw [hcons]
      simp only [H, h]
      have ht0 := c.2.tent_nonneg x
      rcases le_total ε (sumTent L x) with hge | hle
      · rw [min_eq_left hge, sub_self, min_eq_right ht0, add_zero, min_eq_left (by linarith)]
      · rw [min_eq_right hle]
        rcases le_total (c.2.tent x) (ε - sumTent L x) with h1 | h1
        · rw [min_eq_left h1, min_eq_right (by linarith)]; ring
        · rw [min_eq_right h1, min_eq_left (by linarith)]; ring
    have hsum_pt : ∀ x, H x + h x = min ε (sumTent (c :: L) x) := congrFun hsum_eq
    generalize hfun : (fun x => H x + h x) = F at e he_top hsum_eq
    subst hsum_eq
    exact ⟨e, fun v x hxB hv => he_top v x hxB (by rw [hsum_pt x]; exact hv)⟩

/-! ### Rescaling a uniform collar of height `ε > 0` to height `1` -/

private def scaleCollarAff (N : ℕ) (c : ℝ) : Euc (N + 1) →ᵃ[ℝ] Euc (N + 1) :=
  LinearMap.toAffineMap
    { toFun := fun v => ins (c * v 0) (Fin.tail v)
      map_add' := fun x y => by
        funext i
        refine Fin.cases ?_ (fun j => ?_) i
        · simp [ins, mul_add]
        · simp [ins, Fin.tail]
      map_smul' := fun a x => by
        funext i
        refine Fin.cases ?_ (fun j => ?_) i
        · simp [ins]; ring
        · simp [ins, Fin.tail] }

private lemma rescale_collar {N : ℕ} {P B : Set (Euc N)}
    (hP : IsCompactPolyhedron P) (hB : IsCompactPolyhedron B)
    {ε : ℝ} (hε : 0 < ε)
    (eε : PLEquiv (Subtype.val : partialCollar P B (fun _ => ε) → Euc (N + 1)) (Subtype.val : P → Euc N))
    (heε_top : ∀ (v : partialCollar P B (fun _ => ε)) (x : Euc N), x ∈ B → v.1 = ins ε x → (eε.toEquiv v).1 = x) :
    ∃ e : PLEquiv (Subtype.val : partialCollar P B (fun _ => 1) → Euc (N + 1)) (Subtype.val : P → Euc N),
      ∀ (v : partialCollar P B (fun _ => 1)) (x : Euc N), x ∈ B → v.1 = ins 1 x → (e.toEquiv v).1 = x := by
  have hW1_poly : IsCompactPolyhedron (partialCollar P B (fun _ => 1)) :=
    isCompactPolyhedron_partialCollar hP hB (isPLReal_const hB 1) (fun _ _ => zero_le_one)
  have hWε_poly : IsCompactPolyhedron (partialCollar P B (fun _ => ε)) :=
    isCompactPolyhedron_partialCollar hP hB (isPLReal_const hB ε) (fun _ _ => hε.le)
  let S := scaleCollarAff N ε
  let Sinv := scaleCollarAff N ε⁻¹
  have hS_mem : ∀ v ∈ partialCollar P B (fun _ => 1), S v ∈ partialCollar P B (fun _ => ε) := by
    rintro v (⟨x, hxP, rfl⟩ | ⟨x, hxB, t, ⟨ht0, ht1⟩, rfl⟩)
    · left; refine ⟨x, hxP, ?_⟩; simp [S, scaleCollarAff, ins_zero_apply, tail_ins]
    · dsimp only at ht0 ht1
      right; refine ⟨x, hxB, ε * t, ⟨by dsimp only; positivity, by dsimp only; nlinarith⟩, ?_⟩
      simp [S, scaleCollarAff, ins_zero_apply, tail_ins]
  have hSinv_mem : ∀ v ∈ partialCollar P B (fun _ => ε), Sinv v ∈ partialCollar P B (fun _ => 1) := by
    rintro v (⟨x, hxP, rfl⟩ | ⟨x, hxB, t, ⟨ht0, htε⟩, rfl⟩)
    · left; refine ⟨x, hxP, ?_⟩; simp [Sinv, scaleCollarAff, ins_zero_apply, tail_ins]
    · dsimp only at ht0 htε
      right; refine ⟨x, hxB, ε⁻¹ * t, ⟨by dsimp only; positivity, ?_⟩, ?_⟩
      · dsimp only; rw [inv_mul_le_iff₀ hε]; linarith
      · simp [Sinv, scaleCollarAff, ins_zero_apply, tail_ins]
  have hSinv_S : ∀ v, Sinv (S v) = v := fun v => by
    change ins (ε⁻¹ * (ins (ε * v 0) (Fin.tail v) 0)) (Fin.tail (ins (ε * v 0) (Fin.tail v))) = v
    rw [ins_zero_apply, tail_ins, ← mul_assoc, inv_mul_cancel₀ hε.ne', one_mul, ins_head_tail]
  have hS_Sinv : ∀ v, S (Sinv v) = v := fun v => by
    change ins (ε * (ins (ε⁻¹ * v 0) (Fin.tail v) 0)) (Fin.tail (ins (ε⁻¹ * v 0) (Fin.tail v))) = v
    rw [ins_zero_apply, tail_ins, ← mul_assoc, mul_inv_cancel₀ hε.ne', one_mul, ins_head_tail]
  let eScaleEquiv : partialCollar P B (fun _ => 1) ≃ partialCollar P B (fun _ => ε) :=
    { toFun := fun v => ⟨S v.1, hS_mem v.1 v.2⟩
      invFun := fun v => ⟨Sinv v.1, hSinv_mem v.1 v.2⟩
      left_inv := fun v => Subtype.ext (hSinv_S v.1)
      right_inv := fun v => Subtype.ext (hS_Sinv v.1) }
  let eScale : PLEquiv (Subtype.val : partialCollar P B (fun _ => 1) → Euc (N + 1))
      (Subtype.val : partialCollar P B (fun _ => ε) → Euc (N + 1)) :=
    ⟨eScaleEquiv, isPLMap_affine hW1_poly S, isPLMap_affine hWε_poly Sinv⟩
  refine ⟨plTrans eScale eε, fun v x hxB hv => ?_⟩
  have hSv : (eScale.toEquiv v).1 = ins ε x := by
    show S v.1 = ins ε x
    rw [hv]; simp [S, scaleCollarAff, ins_zero_apply, tail_ins]
  exact heε_top (eScale.toEquiv v) x hxB hSv

/-! ### Main theorem -/

theorem proved :
    ∀ (M : PLCellsData), M.IsPLCells →
      let B := M.emb '' {x : M.space | M.strat x ≠ M.top}
      let ins := fun (r : ℝ) (v : Euc M.amb) => (Fin.cons r v : Euc (M.amb + 1))
      let W : Set (Euc (M.amb + 1)) :=
        (ins 0 '' M.carrier) ∪ {v | ∃ x ∈ B, ∃ t ∈ Set.Icc (0 : ℝ) 1, v = ins t x}
      ∃ e : PLEquiv (Subtype.val : W → Euc (M.amb + 1))
          (Subtype.val : M.carrier → Euc M.amb),
        ∀ (v : W) (x : Euc M.amb), x ∈ B → v.val = ins 1 x → (e.toEquiv v).val = x := by
  intro M hM
  dsimp only
  set P : Set (Euc M.amb) := M.carrier
  set B : Set (Euc M.amb) := M.emb '' {x : M.space | M.strat x ≠ M.top}
  have hMan : IsPLManifold M.topDim P := by
    have h := (hM.2.2.2.2 M.top).2.2.1
    have e : M.closedFace M.top = univ := eq_univ_of_forall fun y => hM.2.2.2.1 _
    rwa [e, image_univ] at h
  have hP : IsCompactPolyhedron P := hMan.1
  have hB : IsCompactPolyhedron B := isCompactPolyhedron_bdry M hM
  have hBP : B ⊆ P := by rintro _ ⟨x, -, rfl⟩; exact ⟨x, rfl⟩
  -- Handle empty vs. nonempty boundary.
  rcases B.eq_empty_or_nonempty with hBemp | ⟨x₀, hx₀⟩
  · -- Empty boundary: `W = ins 0 '' P = partialCollar P ∅ 0`.
    have hW_eq : (ins 0 '' P) ∪ {v | ∃ x ∈ B, ∃ t ∈ Icc (0 : ℝ) 1, v = ins t x} =
        partialCollar P B (fun _ => 0) := by
      ext v; simp [hBemp, partialCollar, collarLayer]
    obtain ⟨e, _⟩ := zero_height_collar hP hBP
    rw [← hW_eq] at e
    exact ⟨e, fun _ _ hxB _ => by rw [hBemp] at hxB; exact hxB.elim⟩
  · have hk : 0 < M.topDim := topDim_pos_of_bdry_nonempty M hM hx₀
    -- Choose a `FlatChart` at every boundary point.
    have hfc_ex : ∀ x : B, Nonempty (FlatChart hk P B x.1) := fun x => exists_flatChart M hM x.2
    let fcs : ∀ x : B, FlatChart hk P B x.1 := fun x => Classical.choice (hfc_ex x)
    -- Open cover of compact `B` by `{y ∈ B | 0 < (fcs x).tent y}`.
    have hopen : ∀ x : B, ∃ U : Set (Euc M.amb), IsOpen U ∧ U ∩ B = {y ∈ B | 0 < (fcs x).tent y} := by
      intro x
      have hcont : ContinuousOn (fcs x).tent B := isPLReal_continuousOn ((fcs x).isPLReal_tent hB hBP)
      obtain ⟨U, hUo, hUeq⟩ := isOpen_induced_iff.1 (by
        rw [continuousOn_iff_continuous_restrict] at hcont
        exact (isOpen_Ioi (a := (0 : ℝ))).preimage hcont)
      refine ⟨U, hUo, ?_⟩
      ext y; constructor
      · rintro ⟨hyU, hyB⟩
        have : (⟨y, hyB⟩ : B) ∈ Subtype.val ⁻¹' U := hyU
        rw [hUeq] at this
        exact ⟨hyB, this⟩
      · rintro ⟨hyB, hpos⟩
        have : (⟨y, hyB⟩ : B) ∈ Subtype.val ⁻¹' U := by rw [hUeq]; exact hpos
        exact ⟨this, hyB⟩
    choose U hUo hUeq using hopen
    have hcov : B ⊆ ⋃ x : B, U x := fun y hyB => by
      refine mem_iUnion.2 ⟨⟨y, hyB⟩, ?_⟩
      have hmem : y ∈ U ⟨y, hyB⟩ ∩ B := by
        rw [hUeq ⟨y, hyB⟩]; exact ⟨hyB, (fcs ⟨y, hyB⟩).tent_pos_at_center⟩
      exact hmem.1
    have hBcomp : IsCompact B := isCompactPolyhedron_isCompact hB
    obtain ⟨S, hScov⟩ := hBcomp.elim_finite_subcover U hUo hcov
    let L : List (Σ y₀ : Euc M.amb, FlatChart hk P B y₀) :=
      S.toList.map fun x => ⟨x.1, fcs x⟩
    have hsum_pos : ∀ y ∈ B, 0 < sumTent L y := fun y hyB => by
      have hyS := hScov hyB
      simp only [mem_iUnion] at hyS
      obtain ⟨x, hxS, hyUx⟩ := hyS
      have hpos_x : 0 < (fcs x).tent y := by
        have hmem : y ∈ U x ∩ B := ⟨hyUx, hyB⟩
        rw [hUeq x] at hmem; exact hmem.2
      have hmemL : (⟨x.1, fcs x⟩ : Σ y₀ : Euc M.amb, FlatChart hk P B y₀) ∈ L :=
        List.mem_map.2 ⟨x, Finset.mem_toList.2 hxS, rfl⟩
      have hle : (fcs x).tent y ≤ sumTent L y := by
        unfold sumTent
        exact List.single_le_sum (fun r hr => by
          obtain ⟨c, -, rfl⟩ := List.mem_map.1 hr; exact c.2.tent_nonneg y)
          _ (List.mem_map.2 ⟨⟨x.1, fcs x⟩, hmemL, rfl⟩)
      linarith
    have hsum_cont : ContinuousOn (sumTent L) B :=
      isPLReal_continuousOn (isPLReal_sumTent hB hBP L)
    obtain ⟨ymin, hyminB, hymin⟩ := hBcomp.exists_isMinOn ⟨x₀, hx₀⟩ hsum_cont
    set ε : ℝ := sumTent L ymin
    have hε : 0 < ε := hsum_pos ymin hyminB
    obtain ⟨eL, heL_top⟩ := list_collar_ind hP hB hBP hε L
    have hEq_ε : partialCollar P B (fun y => min ε (sumTent L y)) = partialCollar P B (fun _ => ε) := by
      ext v
      simp only [mem_partialCollar_iff hBP]
      refine and_congr_right fun _ => and_congr_right fun _ => or_congr_right
        (and_congr_right fun hyB => by rw [min_eq_left (hymin hyB)])
    have heε_top : ∀ (v : partialCollar P B (fun _ => ε)) (x : Euc M.amb),
        x ∈ B → v.1 = ins ε x → (eL.toEquiv ⟨v.1, hEq_ε.symm ▸ v.2⟩).1 = x := fun v x hxB hv => by
      have hmin : min ε (sumTent L x) = ε := min_eq_left (hymin hxB)
      exact heL_top ⟨v.1, hEq_ε.symm ▸ v.2⟩ x hxB (by rw [hmin]; exact hv)
    let eε : PLEquiv (Subtype.val : partialCollar P B (fun _ => ε) → Euc (M.amb + 1))
        (Subtype.val : P → Euc M.amb) :=
      { toEquiv := (Equiv.setCongr hEq_ε.symm).trans eL.toEquiv
        pl := by
          obtain ⟨T, hcov, haff⟩ := eL.pl
          refine ⟨T, ?_, fun σ hσ => ?_⟩
          · rintro _ ⟨v, rfl⟩; exact hcov ⟨⟨v.1, hEq_ε.symm ▸ v.2⟩, rfl⟩
          · obtain ⟨A, hA⟩ := haff σ hσ
            exact ⟨A, fun v hv => hA ⟨v.1, hEq_ε.symm ▸ v.2⟩ hv⟩
        pl_symm := eL.pl_symm }
    obtain ⟨e1, he1_top⟩ := rescale_collar hP hB hε eε heε_top
    have hW_eq1 : partialCollar P B (fun _ => 1) =
        (ins 0 '' P) ∪ {v | ∃ x ∈ B, ∃ t ∈ Icc (0 : ℝ) 1, v = ins t x} := by
      ext v; simp [partialCollar, collarLayer]
    generalize hW_gen : partialCollar P B (fun _ => 1) = W' at e1 he1_top hW_eq1
    subst hW_eq1
    exact ⟨e1, he1_top⟩

end ImplicitAtlas.Full.EQ.MFPLCollar

end

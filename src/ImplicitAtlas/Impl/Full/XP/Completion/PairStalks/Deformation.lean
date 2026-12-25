import ImplicitAtlas.Impl.Full.XP.Completion.PairStalks.Topology
import ImplicitAtlas.Specs.TwoChart

/-!
# The endpoint inclusions of the double deformation near the arc over a common zero

In product charts of the overlap at the two ends, `atOne` and `atZero` induce isomorphisms from
the point pair onto the pair `(M, M ∖ arc)`.
-/

open CategoryTheory CategoryTheory.Limits Set Metric
open ImplicitAtlas ImplicitAtlas.Full.HA

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.PairStalks

section

variable {Z : Type} [TopologicalSpace Z] {a b : ℕ}
  (f : C(Z, VFC.Rn a)) (g : C(Z, VFC.Rn b)) (p : Z)

/-- The arc over `p`. -/
def arc : Set (doubleDeformation f g) := {m | m.val.2.2 = p ∧ m.val.1 = 0}

theorem isClosed_arc [T2Space Z] : IsClosed (arc f g p) :=
  (isClosed_eq (continuous_snd.comp (continuous_snd.comp continuous_subtype_val))
      continuous_const).inter
    (isClosed_eq (continuous_fst.comp continuous_subtype_val) continuous_const)

/-- Convex combination in the unit interval. -/
def lerp (t s l : unitInterval) : unitInterval :=
  ⟨(1 - (l : ℝ)) * (t : ℝ) + (l : ℝ) * (s : ℝ), by
    have h := (convex_Icc (0 : ℝ) 1) t.2 s.2 (sub_nonneg.2 l.2.2) l.2.1 (by ring)
    simpa only [smul_eq_mul] using h⟩

theorem continuous_lerp {W : Type} [TopologicalSpace W] {t s l : W → unitInterval}
    (ht : Continuous t) (hs : Continuous s) (hl : Continuous l) :
    Continuous fun w => lerp (t w) (s w) (l w) :=
  (((continuous_const.sub (continuous_subtype_val.comp hl)).mul
    (continuous_subtype_val.comp ht)).add
    ((continuous_subtype_val.comp hl).mul (continuous_subtype_val.comp hs))).subtype_mk _

@[simp] theorem lerp_zero (t s : unitInterval) : lerp t s 0 = t :=
  Subtype.ext (by simp [lerp])

@[simp] theorem lerp_one (t s : unitInterval) : lerp t s 1 = s :=
  Subtype.ext (by simp [lerp])

theorem lt_lerp {c : ℝ} {t s : unitInterval} (ht : c < t) (hs : c < s) (l : unitInterval) :
    c < (lerp t s l : ℝ) :=
  (convex_Ioi c) ht hs (sub_nonneg.2 l.2.2) l.2.1 (by ring)

theorem lerp_lt {c : ℝ} {t s : unitInterval} (ht : (t : ℝ) < c) (hs : (s : ℝ) < c)
    (l : unitInterval) : (lerp t s l : ℝ) < c :=
  (convex_Iio c) ht hs (sub_nonneg.2 l.2.2) l.2.1 (by ring)

theorem norm_smul_lt {k : ℕ} {c r : ℝ} (h0 : 0 ≤ c) (h1 : c ≤ 1) {v : VFC.Rn k} (hv : ‖v‖ < r) :
    ‖c • v‖ < r := by
  rw [norm_smul, Real.norm_of_nonneg h0]
  exact (mul_le_of_le_one_left (norm_nonneg _) h1).trans_lt hv

/-- A product neighbourhood in a chart whose second coordinate is `g`. -/
theorem product_nbhd {k : ℕ} {E : Type} [TopologicalSpace E] (g : C(Z, VFC.Rn k)) (p : Z)
    (hgp : g p = 0) (e : PartialHomeomorph Z (E × VFC.Rn k)) (hpe : p ∈ e.source)
    (heg : ∀ z ∈ e.source, (e z).2 = g z) :
    ∃ (B : Set E) (r : ℝ), IsOpen B ∧ (e p).1 ∈ B ∧ 0 < r ∧ B ×ˢ ball 0 r ⊆ e.target := by
  have h0 : ((e p).1, (0 : VFC.Rn k)) ∈ e.target := by
    have : e p = ((e p).1, 0) := Prod.ext rfl ((heg p hpe).trans hgp)
    exact this ▸ e.map_source hpe
  obtain ⟨u, v, hu, hv, hwu, h0v, huv⟩ := isOpen_prod_iff.1 e.open_target _ _ h0
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hv 0 h0v
  exact ⟨u, r, hu, hwu, hr, (Set.prod_mono Subset.rfl hball).trans huv⟩

/-- If the projection of `z` to the zero set of `g` is `p` and `g z = 0`, then `z = p`. -/
theorem eq_of_proj {k : ℕ} {E : Type} [TopologicalSpace E] (g : C(Z, VFC.Rn k)) (p : Z)
    (hgp : g p = 0) (e : PartialHomeomorph Z (E × VFC.Rn k)) (hpe : p ∈ e.source)
    (heg : ∀ z ∈ e.source, (e z).2 = g z) {z : Z} (hz : z ∈ e.source)
    (hmem : ((e z).1, (0 : VFC.Rn k)) ∈ e.target) (h : e.symm ((e z).1, 0) = p)
    (hgz : g z = 0) : z = p := by
  have h1 : ((e z).1, (0 : VFC.Rn k)) = e p := by
    rw [← h, e.right_inv hmem]
  have h2 : e z = e p := by
    rw [← h1]
    exact Prod.ext rfl ((heg z hz).trans hgz)
  exact e.injOn hz hpe h2

variable [T2Space Z]

set_option maxHeartbeats 1600000 in
theorem atOne_qiso (hfp : f p = 0) (hgp : g p = 0)
    {E E' : Type} [TopologicalSpace E] [TopologicalSpace E']
    (e : PartialHomeomorph Z (E × VFC.Rn b)) (hpe : p ∈ e.source)
    (heg : ∀ z ∈ e.source, (e z).2 = g z)
    (e' : PartialHomeomorph Z (E' × VFC.Rn a)) (hpe' : p ∈ e'.source)
    (hef : ∀ z ∈ e'.source, (e' z).2 = f z)
    (hf : Set.MapsTo (atOne f g) ({((⟨p, hgp⟩ : ↥{z : Z | g z = 0}), (0 : VFC.Rn b))}ᶜ)
      (arc f g p)ᶜ) :
    QIso (pairMap ℚ _ _ (atOne f g) hf) := by
  obtain ⟨B0, r, hB0, hpB0, hr, hBr⟩ := product_nbhd g p hgp e hpe heg
  obtain ⟨B1, r', hB1, hpB1, hr', hBr'⟩ := product_nbhd f p hfp e' hpe' hef
  set q : ↥{z : Z | g z = 0} × VFC.Rn b := (⟨p, hgp⟩, 0) with hq
  set S : Set Z := e.source ∩ e ⁻¹' (B0 ×ˢ ball 0 r) with hSdef
  set S' : Set Z := e'.source ∩ e' ⁻¹' (B1 ×ˢ ball 0 r') with hSdef'
  have hS : IsOpen S := e.isOpen_inter_preimage (hB0.prod isOpen_ball)
  have hS' : IsOpen S' := e'.isOpen_inter_preimage (hB1.prod isOpen_ball)
  have hpS : p ∈ S := by
    refine ⟨hpe, hpB0, ?_⟩
    rw [mem_ball_zero_iff, heg p hpe, hgp, norm_zero]
    exact hr
  have hpS' : p ∈ S' := by
    refine ⟨hpe', hpB1, ?_⟩
    rw [mem_ball_zero_iff, hef p hpe', hfp, norm_zero]
    exact hr'
  let T : doubleDeformation f g → ℝ := fun m => (m.val.2.1 : ℝ)
  have hT : Continuous T :=
    continuous_subtype_val.comp (continuous_fst.comp (continuous_snd.comp continuous_subtype_val))
  set F0 : Set (doubleDeformation f g) := arc f g p ∩ {m | T m ≤ 3/4} with hF0def
  have hF0 : IsClosed F0 := (isClosed_arc f g p).inter (isClosed_le hT continuous_const)
  -- the pair (M, M ∖ F0) is acyclic
  have hac : ∀ n, Ex (singularPair ℚ F0ᶜ) n := by
    intro n
    set W' : Set (doubleDeformation f g) :=
      {m | T m < 7/8 ∧ m.val.2.2 ∈ S' ∧ ‖m.val.1.1‖ < r'} with hW'def
    have hW' : IsOpen W' :=
      (isOpen_lt hT continuous_const).inter
        ((hS'.preimage (continuous_snd.comp (continuous_snd.comp continuous_subtype_val))).inter
          (isOpen_lt (continuous_norm.comp (continuous_fst.comp
            (continuous_fst.comp continuous_subtype_val))) continuous_const))
    have hF0W : F0 ⊆ W' := by
      rintro m ⟨⟨h1, h2⟩, h3⟩
      have h3' : T m ≤ 3/4 := h3
      refine ⟨by linarith, h1 ▸ hpS', ?_⟩
      rw [show m.val.1.1 = 0 from congrArg Prod.fst h2, norm_zero]
      exact hr'
    set A' : Set W' := {w | w.1 ∉ F0} with hA'def
    have hexc := excision W' F0 hW' hF0 hF0W A' (fun _ => Iff.rfl) (fun w hw => hw)
    refine ex_of_qiso' hexc n ?_
    let t1 : unitInterval := ⟨13/16, by norm_num, by norm_num⟩
    -- the deformation of W' to the slice t = 13/16
    let tt : W' × unitInterval → unitInterval := fun x => lerp x.1.1.val.2.1 t1 x.2
    have htt : Continuous tt :=
      continuous_lerp (continuous_fst.comp (continuous_snd.comp
        (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_fst))))
        continuous_const continuous_snd
    have htt1 : ∀ x, (tt x : ℝ) < 7/8 := fun x =>
      lerp_lt x.1.2.1 (show (13/16 : ℝ) < 7/8 by norm_num) x.2
    let zz : W' × unitInterval → Z := fun x => x.1.1.val.2.2
    have hzz : Continuous zz := continuous_snd.comp (continuous_snd.comp
        (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_fst)))
    let uu : W' × unitInterval → VFC.Rn a := fun x => x.1.1.val.1.1
    have huu : Continuous uu := continuous_fst.comp (continuous_fst.comp
        (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_fst)))
    let w : W' × unitInterval → E' × VFC.Rn a := fun x => ((e' (zz x)).1, (tt x : ℝ) • uu x)
    have hw : Continuous w :=
      (continuous_fst.comp (e'.continuousOn.comp_continuous hzz fun x => x.1.2.2.1.1)).prod_mk
        ((continuous_subtype_val.comp htt).smul huu)
    have hwt : ∀ x, w x ∈ B1 ×ˢ ball 0 r' := fun x =>
      ⟨x.1.2.2.1.2.1, mem_ball_zero_iff.2
        (norm_smul_lt (tt x).2.1 (tt x).2.2 x.1.2.2.2)⟩
    let z' : W' × unitInterval → Z := fun x => e'.symm (w x)
    have hz' : Continuous z' := e'.continuousOn_symm.comp_continuous hw fun x => hBr' (hwt x)
    have hz'S : ∀ x, z' x ∈ S' := fun x => by
      refine ⟨e'.map_target (hBr' (hwt x)), ?_⟩
      change e' (e'.symm (w x)) ∈ B1 ×ˢ ball 0 r'
      rw [e'.right_inv (hBr' (hwt x))]
      exact hwt x
    have hfz : ∀ x, f (z' x) = (tt x : ℝ) • uu x := fun x => by
      rw [← hef _ (hz'S x).1]
      change (e' (e'.symm (w x))).2 = _
      rw [e'.right_inv (hBr' (hwt x))]
    have hne : ∀ x, (1 - (tt x : ℝ)) ≠ 0 := fun x => by
      have := htt1 x
      intro h
      linarith
    let vv : W' × unitInterval → VFC.Rn b := fun x => (1 - (tt x : ℝ))⁻¹ • g (z' x)
    have hvv : Continuous vv :=
      ((continuous_const.sub (continuous_subtype_val.comp htt)).inv₀ hne).smul
        (g.continuous.comp hz')
    have hmem : ∀ x, ((uu x, vv x), tt x, z' x) ∈ doubleDeformation f g := fun x => by
      refine ⟨hfz x, ?_⟩
      change g (z' x) = (1 - (tt x : ℝ)) • ((1 - (tt x : ℝ))⁻¹ • g (z' x))
      rw [smul_inv_smul₀ (hne x)]
    let H0 : W' × unitInterval → doubleDeformation f g := fun x => ⟨_, hmem x⟩
    have hH0 : Continuous H0 :=
      ((huu.prod_mk hvv).prod_mk (htt.prod_mk hz')).subtype_mk _
    have hH0W : ∀ x, H0 x ∈ W' := fun x => ⟨htt1 x, hz'S x, x.1.2.2.2⟩
    let H : C(W' × unitInterval, W') := ⟨fun x => ⟨H0 x, hH0W x⟩, hH0.subtype_mk _⟩
    refine ex_of_deform A' H (fun m => ?_) (fun m => ?_) (fun m hm l => ?_) n
    · have ht : tt (m, 0) = m.1.val.2.1 := lerp_zero _ _
      have hfm : f m.1.val.2.2 = (m.1.val.2.1 : ℝ) • m.1.val.1.1 := m.1.property.1
      have hgm : g m.1.val.2.2 = (1 - (m.1.val.2.1 : ℝ)) • m.1.val.1.2 := m.1.property.2
      have hzm : z' (m, 0) = m.1.val.2.2 := by
        have : w (m, 0) = e' m.1.val.2.2 := by
          refine Prod.ext rfl ?_
          change (tt (m, 0) : ℝ) • m.1.val.1.1 = (e' m.1.val.2.2).2
          rw [ht, hef _ m.2.2.1.1, hfm]
        change e'.symm (w (m, 0)) = _
        rw [this, e'.left_inv m.2.2.1.1]
      have hvm : vv (m, 0) = m.1.val.1.2 := by
        have h1 := hne (m, 0)
        rw [ht] at h1
        change (1 - (tt (m, 0) : ℝ))⁻¹ • g (z' (m, 0)) = _
        rw [hzm, ht, hgm, inv_smul_smul₀ h1]
      apply Subtype.ext
      apply Subtype.ext
      exact Prod.ext (Prod.ext rfl hvm) (Prod.ext ht hzm)
    · intro h
      have h1 : T (H0 (m, 1)) ≤ 3/4 := h.2
      have h2 : T (H0 (m, 1)) = 13/16 := by
        change (tt (m, 1) : ℝ) = 13/16
        rw [show tt (m, 1) = t1 from lerp_one _ _]
      rw [h2] at h1
      norm_num at h1
    · intro h
      apply hm
      have hz1 : z' (m, l) = p := h.1.1
      have hu1 : m.1.val.1.1 = 0 := congrArg Prod.fst h.1.2
      have h3 : (tt (m, l) : ℝ) ≤ 3/4 := h.2
      have hfm : f m.1.val.2.2 = (m.1.val.2.1 : ℝ) • m.1.val.1.1 := m.1.property.1
      have hgm : g m.1.val.2.2 = (1 - (m.1.val.2.1 : ℝ)) • m.1.val.1.2 := m.1.property.2
      have hfz0 : f m.1.val.2.2 = 0 := by rw [hfm, hu1, smul_zero]
      have hwm : w (m, l) = ((e' m.1.val.2.2).1, 0) := by
        refine Prod.ext rfl ?_
        change (tt (m, l) : ℝ) • m.1.val.1.1 = 0
        rw [hu1, smul_zero]
      have hzp : m.1.val.2.2 = p := by
        refine eq_of_proj f p hfp e' hpe' hef m.2.2.1.1 ?_ ?_ hfz0
        · rw [← hwm]
          exact hBr' (hwt (m, l))
        · rw [← hwm]
          exact hz1
      have hT78 : (m.1.val.2.1 : ℝ) < 7/8 := m.2.1
      have hv0 : m.1.val.1.2 = 0 := by
        have h4 : (1 - (m.1.val.2.1 : ℝ)) • m.1.val.1.2 = 0 := by rw [← hgm, hzp, hgp]
        rcases smul_eq_zero.1 h4 with h5 | h5
        · exact absurd h5 (by intro h6; linarith)
        · exact h5
      have harc : m.1 ∈ arc f g p := ⟨hzp, Prod.ext hu1 hv0⟩
      refine ⟨harc, ?_⟩
      change (m.1.val.2.1 : ℝ) ≤ 3/4
      by_contra hc
      exact absurd (lt_lerp (not_le.1 hc) (show (3/4 : ℝ) < 13/16 by norm_num) l) (not_lt.2 h3)
  -- the factorisation through a product neighbourhood of the arc near t = 1
  set N : Set (↥{z : Z | g z = 0} × VFC.Rn b) := {y | y.1.1 ∈ S ∧ ‖y.2‖ < r} with hNdef
  have hN : IsOpen N :=
    (hS.preimage (continuous_subtype_val.comp continuous_fst)).inter
      (isOpen_lt (continuous_norm.comp continuous_snd) continuous_const)
  have hqN : ({q} : Set _) ⊆ N := by
    intro y hy
    rw [mem_singleton_iff] at hy
    subst hy
    refine ⟨hpS, ?_⟩
    change ‖(0 : VFC.Rn b)‖ < r
    rw [norm_zero]
    exact hr
  set W : Set ↥(F0ᶜ) :=
    {m | 3/4 < T m.1 ∧ m.1.val.2.2 ∈ S ∧ ‖m.1.val.1.2‖ < r} with hWdef
  have hTX : Continuous fun m : ↥(F0ᶜ) => T m.1 := hT.comp continuous_subtype_val
  have hW : IsOpen W :=
    (isOpen_lt continuous_const hTX).inter
      ((hS.preimage (continuous_snd.comp (continuous_snd.comp
        (continuous_subtype_val.comp continuous_subtype_val)))).inter
        (isOpen_lt (continuous_norm.comp (continuous_snd.comp
          (continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val))))
          continuous_const))
  set FX : Set ↥(F0ᶜ) := {m | m.1 ∈ arc f g p} with hFXdef
  have hFX : IsClosed FX := (isClosed_arc f g p).preimage continuous_subtype_val
  have hFXW : FX ⊆ W := by
    intro m hm
    have h1 : 3/4 < T m.1 := by
      by_contra hc
      exact m.2 ⟨hm, not_lt.1 hc⟩
    refine ⟨h1, hm.1 ▸ hpS, ?_⟩
    rw [show m.1.val.1.2 = 0 from congrArg Prod.snd hm.2, norm_zero]
    exact hr
  have h1T : ∀ y : N, T (atOne f g y.1) = 1 := fun _ => rfl
  have hcX : ∀ y : N, atOne f g y.1 ∈ F0ᶜ := fun y h => by
    have h2 : T (atOne f g y.1) ≤ 3/4 := h.2
    rw [h1T] at h2
    norm_num at h2
  have hcW : ∀ y : N, (⟨atOne f g y.1, hcX y⟩ : ↥(F0ᶜ)) ∈ W := fun y => by
    refine ⟨?_, y.2.1, y.2.2⟩
    change 3/4 < T (atOne f g y.1)
    rw [h1T]
    norm_num
  have hcc : Continuous fun y : N => atOne f g y.1 :=
    (atOne f g).continuous.comp continuous_subtype_val
  let c : C(N, W) := ⟨fun y => ⟨⟨atOne f g y.1, hcX y⟩, hcW y⟩,
    (hcc.subtype_mk _).subtype_mk _⟩
  -- the retraction
  let mz : W → Z := fun m => m.1.1.val.2.2
  have hmz : Continuous mz := continuous_snd.comp (continuous_snd.comp
    (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_subtype_val)))
  let mv : W → VFC.Rn b := fun m => m.1.1.val.1.2
  have hmv : Continuous mv := continuous_snd.comp (continuous_fst.comp
    (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_subtype_val)))
  have hmw : Continuous fun m : W => (e (mz m)).1 :=
    continuous_fst.comp (e.continuousOn.comp_continuous hmz fun m => m.2.2.1.1)
  have hw0 : ∀ m : W, ((e (mz m)).1, (0 : VFC.Rn b)) ∈ B0 ×ˢ ball 0 r := fun m =>
    ⟨m.2.2.1.2.1, mem_ball_self hr⟩
  have hw0S : ∀ m : W, e.symm ((e (mz m)).1, 0) ∈ S := fun m => by
    refine ⟨e.map_target (hBr (hw0 m)), ?_⟩
    change e (e.symm ((e (mz m)).1, 0)) ∈ B0 ×ˢ ball 0 r
    rw [e.right_inv (hBr (hw0 m))]
    exact hw0 m
  have hg0 : ∀ m : W, g (e.symm ((e (mz m)).1, 0)) = 0 := fun m => by
    rw [← heg _ (hw0S m).1, e.right_inv (hBr (hw0 m))]
  have hz1c : Continuous fun m : W => e.symm ((e (mz m)).1, (0 : VFC.Rn b)) :=
    e.continuousOn_symm.comp_continuous (hmw.prod_mk continuous_const) fun m => hBr (hw0 m)
  let ρ : C(W, N) := ⟨fun m => ⟨(⟨_, hg0 m⟩, mv m), hw0S m, m.2.2.2⟩,
    ((hz1c.subtype_mk _).prod_mk hmv).subtype_mk _⟩
  set AN : Set N := {y | y.1 ∉ ({q} : Set _)} with hANdef
  set AW : Set W := {m | m.1.1 ∉ arc f g p} with hAWdef
  have hιN : Set.MapsTo (Full.HA.Impl.LocalExcision.incl N) AN ({q} : Set _)ᶜ := fun y hy => hy
  have hc : Set.MapsTo c AN AW := by
    intro y hy h
    apply hy
    have h1 : y.1.1.1 = p := h.1
    have h2 : y.1.2 = 0 := congrArg Prod.snd h.2
    exact Prod.ext (Subtype.ext h1) h2
  have hρ : Set.MapsTo ρ AW AN := by
    intro m hm h
    apply hm
    rw [mem_singleton_iff] at h
    have hz1 : e.symm ((e (mz m)).1, 0) = p := congrArg (fun y : ↥{z : Z | g z = 0} × _ => y.1.1) h
    have hv0 : m.1.1.val.1.2 = 0 := congrArg Prod.snd h
    have hgm : g m.1.1.val.2.2 = (1 - (m.1.1.val.2.1 : ℝ)) • m.1.1.val.1.2 := m.1.1.property.2
    have hfm : f m.1.1.val.2.2 = (m.1.1.val.2.1 : ℝ) • m.1.1.val.1.1 := m.1.1.property.1
    have hgz : g (mz m) = 0 := by
      change g m.1.1.val.2.2 = 0
      rw [hgm, hv0, smul_zero]
    have hzp : mz m = p :=
      eq_of_proj g p hgp e hpe heg m.2.2.1.1 (hBr (hw0 m)) hz1 hgz
    have hu0 : m.1.1.val.1.1 = 0 := by
      have h4 : (m.1.1.val.2.1 : ℝ) • m.1.1.val.1.1 = 0 := by
        rw [← hfm]
        change f (mz m) = 0
        rw [hzp, hfp]
      rcases smul_eq_zero.1 h4 with h5 | h5
      · have h6 : 3/4 < (m.1.1.val.2.1 : ℝ) := m.2.1
        rw [h5] at h6
        norm_num at h6
      · exact h5
    exact ⟨hzp, Prod.ext hu0 hv0⟩
  -- c is a deformation retract
  have hcq : QIso (pairMap ℚ AN AW c hc) := by
    let tt : W × unitInterval → unitInterval := fun x => lerp x.1.1.1.val.2.1 1 x.2
    have htt : Continuous tt :=
      continuous_lerp (continuous_fst.comp (continuous_snd.comp (continuous_subtype_val.comp
        (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_fst)))))
        continuous_const continuous_snd
    have htt1 : ∀ x, 3/4 < (tt x : ℝ) := fun x =>
      lt_lerp x.1.2.1 (show (3/4 : ℝ) < (1 : ℝ) by norm_num) x.2
    have hne : ∀ x, (tt x : ℝ) ≠ 0 := fun x h => by
      have := htt1 x
      rw [h] at this
      norm_num at this
    let w : W × unitInterval → E × VFC.Rn b :=
      fun x => ((e (mz x.1)).1, (1 - (tt x : ℝ)) • mv x.1)
    have hw : Continuous w :=
      (hmw.comp continuous_fst).prod_mk
        ((continuous_const.sub (continuous_subtype_val.comp htt)).smul (hmv.comp continuous_fst))
    have hwt : ∀ x, w x ∈ B0 ×ˢ ball 0 r := fun x =>
      ⟨x.1.2.2.1.2.1, mem_ball_zero_iff.2
        (norm_smul_lt (sub_nonneg.2 (tt x).2.2) (sub_le_self _ (tt x).2.1) x.1.2.2.2)⟩
    let z' : W × unitInterval → Z := fun x => e.symm (w x)
    have hz' : Continuous z' := e.continuousOn_symm.comp_continuous hw fun x => hBr (hwt x)
    have hz'S : ∀ x, z' x ∈ S := fun x => by
      refine ⟨e.map_target (hBr (hwt x)), ?_⟩
      change e (e.symm (w x)) ∈ B0 ×ˢ ball 0 r
      rw [e.right_inv (hBr (hwt x))]
      exact hwt x
    have hgz : ∀ x, g (z' x) = (1 - (tt x : ℝ)) • mv x.1 := fun x => by
      rw [← heg _ (hz'S x).1]
      change (e (e.symm (w x))).2 = _
      rw [e.right_inv (hBr (hwt x))]
    let uu : W × unitInterval → VFC.Rn a := fun x => (tt x : ℝ)⁻¹ • f (z' x)
    have huu : Continuous uu :=
      ((continuous_subtype_val.comp htt).inv₀ hne).smul (f.continuous.comp hz')
    have hmem : ∀ x, ((uu x, mv x.1), tt x, z' x) ∈ doubleDeformation f g := fun x => by
      refine ⟨?_, hgz x⟩
      change f (z' x) = (tt x : ℝ) • ((tt x : ℝ)⁻¹ • f (z' x))
      rw [smul_inv_smul₀ (hne x)]
    let H0 : W × unitInterval → doubleDeformation f g := fun x => ⟨_, hmem x⟩
    have hH0 : Continuous H0 :=
      ((huu.prod_mk (hmv.comp continuous_fst)).prod_mk (htt.prod_mk hz')).subtype_mk _
    have hH0X : ∀ x, H0 x ∈ F0ᶜ := fun x h => by
      have h2 : (tt x : ℝ) ≤ 3/4 := h.2
      exact absurd (htt1 x) (not_lt.2 h2)
    have hH0W : ∀ x, (⟨H0 x, hH0X x⟩ : ↥(F0ᶜ)) ∈ W := fun x =>
      ⟨htt1 x, hz'S x, x.1.2.2.2⟩
    let H : C(W × unitInterval, W) := ⟨fun x => ⟨⟨H0 x, hH0X x⟩, hH0W x⟩,
      (hH0.subtype_mk _).subtype_mk _⟩
    refine qiso_equiv c ρ hc hρ (fun y => ?_) H (fun m => ?_) (fun m => ?_) (fun m hm l h => ?_)
    · have hzS : y.1.1.1 ∈ S := y.2.1
      have h0 : (e y.1.1.1).2 = 0 := (heg _ hzS.1).trans y.1.1.2
      have h1 : e.symm ((e y.1.1.1).1, 0) = y.1.1.1 := by
        have : ((e y.1.1.1).1, (0 : VFC.Rn b)) = e y.1.1.1 := Prod.ext rfl h0.symm
        rw [this, e.left_inv hzS.1]
      apply Subtype.ext
      exact Prod.ext (Subtype.ext h1) rfl
    · have ht : tt (m, 0) = m.1.1.val.2.1 := lerp_zero _ _
      have hfm : f m.1.1.val.2.2 = (m.1.1.val.2.1 : ℝ) • m.1.1.val.1.1 := m.1.1.property.1
      have hgm : g m.1.1.val.2.2 = (1 - (m.1.1.val.2.1 : ℝ)) • m.1.1.val.1.2 := m.1.1.property.2
      have hzm : z' (m, 0) = m.1.1.val.2.2 := by
        have : w (m, 0) = e (mz m) := by
          refine Prod.ext rfl ?_
          change (1 - (tt (m, 0) : ℝ)) • mv m = (e (mz m)).2
          rw [ht, heg _ m.2.2.1.1]
          exact hgm.symm
        change e.symm (w (m, 0)) = _
        rw [this, e.left_inv m.2.2.1.1]
      have hum : uu (m, 0) = m.1.1.val.1.1 := by
        have h1 := hne (m, 0)
        rw [ht] at h1
        change (tt (m, 0) : ℝ)⁻¹ • f (z' (m, 0)) = _
        rw [hzm, ht, hfm, inv_smul_smul₀ h1]
      apply Subtype.ext
      apply Subtype.ext
      apply Subtype.ext
      exact Prod.ext (Prod.ext hum rfl) (Prod.ext ht hzm)
    · have ht : tt (m, 1) = 1 := lerp_one _ _
      have hzm : z' (m, 1) = e.symm ((e (mz m)).1, 0) := by
        change e.symm (w (m, 1)) = _
        refine congrArg e.symm (Prod.ext rfl ?_)
        change (1 - (tt (m, 1) : ℝ)) • mv m = 0
        rw [ht]
        simp
      have hum : uu (m, 1) = f (e.symm ((e (mz m)).1, 0)) := by
        change (tt (m, 1) : ℝ)⁻¹ • f (z' (m, 1)) = _
        rw [hzm, ht]
        simp
      apply Subtype.ext
      apply Subtype.ext
      apply Subtype.ext
      exact Prod.ext (Prod.ext hum rfl) (Prod.ext ht hzm)
    · apply hm
      have hz1 : z' (m, l) = p := h.1
      have hv0 : m.1.1.val.1.2 = 0 := congrArg Prod.snd h.2
      have hgm : g m.1.1.val.2.2 = (1 - (m.1.1.val.2.1 : ℝ)) • m.1.1.val.1.2 := m.1.1.property.2
      have hfm : f m.1.1.val.2.2 = (m.1.1.val.2.1 : ℝ) • m.1.1.val.1.1 := m.1.1.property.1
      have hgz0 : g (mz m) = 0 := by
        change g m.1.1.val.2.2 = 0
        rw [hgm, hv0, smul_zero]
      have hwm : w (m, l) = ((e (mz m)).1, 0) := by
        refine Prod.ext rfl ?_
        change (1 - (tt (m, l) : ℝ)) • mv m = 0
        rw [show mv m = 0 from hv0, smul_zero]
      have hzp : mz m = p := by
        refine eq_of_proj g p hgp e hpe heg m.2.2.1.1 (hBr (hw0 m)) ?_ hgz0
        rw [← hwm]
        exact hz1
      have hu0 : m.1.1.val.1.1 = 0 := by
        have h4 : (m.1.1.val.2.1 : ℝ) • m.1.1.val.1.1 = 0 := by
          rw [← hfm]
          change f (mz m) = 0
          rw [hzp, hfp]
        rcases smul_eq_zero.1 h4 with h5 | h5
        · have h6 : 3/4 < (m.1.1.val.2.1 : ℝ) := m.2.1
          rw [h5] at h6
          norm_num at h6
        · exact h5
      exact ⟨hzp, Prod.ext hu0 hv0⟩
  -- assemble
  set AX : Set ↥(F0ᶜ) := FXᶜ with hAXdef
  have hd : Set.MapsTo (Full.HA.Impl.LocalExcision.incl W) AW AX := fun m hm => hm
  have hdq : QIso (pairMap ℚ AW AX (Full.HA.Impl.LocalExcision.incl W) hd) :=
    excision W FX hW hFX hFXW AW (fun _ => Iff.rfl) hd
  have hBS : (arc f g p)ᶜ ⊆ F0ᶜ := fun m hm h => hm h.1
  have he1 : Set.MapsTo (Full.HA.Impl.LocalExcision.incl (F0ᶜ)) AX (arc f g p)ᶜ := fun m hm => hm
  have heq : QIso (pairMap ℚ AX (arc f g p)ᶜ (Full.HA.Impl.LocalExcision.incl (F0ᶜ)) he1) :=
    triple (F0ᶜ) (arc f g p)ᶜ hBS AX (fun _ => Iff.rfl) he1 hac
  have hNq : QIso (pairMap ℚ AN ({q} : Set _)ᶜ (Full.HA.Impl.LocalExcision.incl N) hιN) :=
    excision N {q} hN isClosed_singleton hqN AN (fun _ => Iff.rfl) hιN
  have hsq : pairMap ℚ AN ({q} : Set _)ᶜ (Full.HA.Impl.LocalExcision.incl N) hιN ≫
        pairMap ℚ _ _ (atOne f g) hf =
      pairMap ℚ AN AW c hc ≫ pairMap ℚ AW AX (Full.HA.Impl.LocalExcision.incl W) hd ≫
        pairMap ℚ AX (arc f g p)ᶜ (Full.HA.Impl.LocalExcision.incl (F0ᶜ)) he1 := by
    rw [pairMap_comp, pairMap_comp, pairMap_comp]
    rfl
  refine qiso_left hNq ?_
  rw [hsq]
  exact qiso_comp hcq (qiso_comp hdq heq)

/-- Exchange of the two ends of the deformation. -/
def swapEnds : doubleDeformation f g ≃ₜ doubleDeformation g f where
  toFun m := ⟨((m.val.1.2, m.val.1.1), unitInterval.symm m.val.2.1, m.val.2.2), by
    refine ⟨?_, ?_⟩
    · change g m.val.2.2 = (unitInterval.symm m.val.2.1 : ℝ) • m.val.1.2
      rw [unitInterval.coe_symm_eq]
      exact m.property.2
    · change f m.val.2.2 = (1 - (unitInterval.symm m.val.2.1 : ℝ)) • m.val.1.1
      rw [unitInterval.coe_symm_eq, sub_sub_cancel]
      exact m.property.1⟩
  invFun m := ⟨((m.val.1.2, m.val.1.1), unitInterval.symm m.val.2.1, m.val.2.2), by
    refine ⟨?_, ?_⟩
    · change f m.val.2.2 = (unitInterval.symm m.val.2.1 : ℝ) • m.val.1.2
      rw [unitInterval.coe_symm_eq]
      exact m.property.2
    · change g m.val.2.2 = (1 - (unitInterval.symm m.val.2.1 : ℝ)) • m.val.1.1
      rw [unitInterval.coe_symm_eq, sub_sub_cancel]
      exact m.property.1⟩
  left_inv m := by
    apply Subtype.ext
    exact Prod.ext rfl (Prod.ext (unitInterval.symm_symm _) rfl)
  right_inv m := by
    apply Subtype.ext
    exact Prod.ext rfl (Prod.ext (unitInterval.symm_symm _) rfl)
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    exact ((continuous_snd.comp (continuous_fst.comp continuous_subtype_val)).prod_mk
      (continuous_fst.comp (continuous_fst.comp continuous_subtype_val))).prod_mk
      ((unitInterval.continuous_symm.comp (continuous_fst.comp
        (continuous_snd.comp continuous_subtype_val))).prod_mk
        (continuous_snd.comp (continuous_snd.comp continuous_subtype_val)))
  continuous_invFun := by
    refine Continuous.subtype_mk ?_ _
    exact ((continuous_snd.comp (continuous_fst.comp continuous_subtype_val)).prod_mk
      (continuous_fst.comp (continuous_fst.comp continuous_subtype_val))).prod_mk
      ((unitInterval.continuous_symm.comp (continuous_fst.comp
        (continuous_snd.comp continuous_subtype_val))).prod_mk
        (continuous_snd.comp (continuous_snd.comp continuous_subtype_val)))

theorem atZero_qiso (hfp : f p = 0) (hgp : g p = 0)
    {E E' : Type} [TopologicalSpace E] [TopologicalSpace E']
    (e : PartialHomeomorph Z (E × VFC.Rn b)) (hpe : p ∈ e.source)
    (heg : ∀ z ∈ e.source, (e z).2 = g z)
    (e' : PartialHomeomorph Z (E' × VFC.Rn a)) (hpe' : p ∈ e'.source)
    (hef : ∀ z ∈ e'.source, (e' z).2 = f z)
    (hf : Set.MapsTo (atZero f g) ({((0 : VFC.Rn a), (⟨p, hfp⟩ : ↥{z : Z | f z = 0}))}ᶜ)
      (arc f g p)ᶜ) :
    QIso (pairMap ℚ _ _ (atZero f g) hf) := by
  set q0 : VFC.Rn a × ↥{z : Z | f z = 0} := (0, ⟨p, hfp⟩) with hq0
  set q1 : ↥{z : Z | f z = 0} × VFC.Rn a := (⟨p, hfp⟩, 0) with hq1
  let κ : VFC.Rn a × ↥{z : Z | f z = 0} ≃ₜ ↥{z : Z | f z = 0} × VFC.Rn a := Homeomorph.prodComm _ _
  have hκm : Set.MapsTo (⟨κ, κ.continuous⟩ : C(_, _)) ({q0}ᶜ : Set _) ({q1}ᶜ : Set _) := by
    intro y hy h
    apply hy
    rw [mem_singleton_iff] at h ⊢
    exact congrArg κ.symm h
  have hκ : QIso (pairMap ℚ ({q0}ᶜ : Set _) ({q1}ᶜ : Set _) ⟨κ, κ.continuous⟩ hκm) := by
    refine qiso_homeo κ _ _ (fun y => ?_) _ (fun _ => rfl) hκm
    refine not_congr ⟨fun h => ?_, fun h => ?_⟩
    · rw [mem_singleton_iff] at h ⊢
      rw [h]
      rfl
    · rw [mem_singleton_iff] at h ⊢
      exact congrArg κ.symm h
  have h1m : Set.MapsTo (atOne g f) ({q1}ᶜ : Set _) (arc g f p)ᶜ := by
    intro y hy h
    apply hy
    have h1 : y.1.1 = p := h.1
    have h2 : y.2 = 0 := congrArg Prod.snd h.2
    exact Prod.ext (Subtype.ext h1) h2
  have h1 := atOne_qiso g f p hgp hfp e' hpe' hef e hpe heg h1m
  let σ := (swapEnds f g).symm
  have hσ : ∀ m, m ∈ (arc g f p)ᶜ ↔ σ m ∈ (arc f g p)ᶜ := by
    intro m
    refine not_congr ⟨fun h => ⟨h.1, ?_⟩, fun h => ⟨h.1, ?_⟩⟩
    · exact Prod.ext (congrArg Prod.snd h.2) (congrArg Prod.fst h.2)
    · exact Prod.ext (congrArg Prod.snd h.2) (congrArg Prod.fst h.2)
  have hσm : Set.MapsTo (⟨σ, σ.continuous⟩ : C(_, _)) (arc g f p)ᶜ (arc f g p)ᶜ :=
    fun m hm => (hσ m).1 hm
  have hσq : QIso (pairMap ℚ (arc g f p)ᶜ (arc f g p)ᶜ ⟨σ, σ.continuous⟩ hσm) :=
    qiso_homeo σ _ _ hσ _ (fun _ => rfl) hσm
  have hsq : pairMap ℚ _ _ (atZero f g) hf =
      pairMap ℚ ({q0}ᶜ : Set _) ({q1}ᶜ : Set _) ⟨κ, κ.continuous⟩ hκm ≫
        pairMap ℚ _ _ (atOne g f) h1m ≫
          pairMap ℚ (arc g f p)ᶜ (arc f g p)ᶜ ⟨σ, σ.continuous⟩ hσm := by
    rw [pairMap_comp, pairMap_comp]
    have e0 : atZero f g = ((⟨σ, σ.continuous⟩ : C(_, _)).comp (atOne g f)).comp
        ⟨κ, κ.continuous⟩ := by
      apply ContinuousMap.ext
      intro y
      apply Subtype.ext
      refine Prod.ext rfl (Prod.ext ?_ rfl)
      exact (unitInterval.symm_one).symm
    congr 1
  rw [hsq]
  exact qiso_comp hκ (qiso_comp h1 hσq)

end

end ImplicitAtlas.Impl.Full.XP.Completion.PairStalks

end

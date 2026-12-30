import ImplicitAtlas.Impl.Full.EQ.MFPLCollar.FlatChart

/-!
# Local 1D collar push and single-chart collar equivalence

Defines the 1D piecewise-linear push `push1D` / `unpush1D`, constructs the compactly supported
PL tent function `FlatChart.tent`, and proves `single_chart_collar`: for any non-negative PL
height `h ≤ fc.tent`, `partialCollar P B h` is PL-equivalent to `P` with top boundary mapped
to the identity on `B`.
-/

noncomputable section

open Set Metric Topology Classical
open ImplicitAtlas.Full.EQ
open ImplicitAtlas.Full.EQ.MFChainOps

namespace ImplicitAtlas.Full.EQ.MFPLCollar

/-! ### 1D piecewise-linear push -/

def push1D (h s : ℝ) : ℝ := s + max 0 (h - max 0 s / 2)

def unpush1D (h s' : ℝ) : ℝ := s' - max 0 (min h (2 * h - s'))

lemma push1D_mem_Icc {h r s : ℝ} (hh0 : 0 ≤ h) (hhr : 2 * h ≤ r)
    (hs1 : -h ≤ s) (hs2 : s ≤ 2 * r) :
    0 ≤ push1D h s ∧ push1D h s ≤ 2 * r := by
  unfold push1D
  rcases le_total s 0 with hle0 | hge0
  · rw [max_eq_left hle0]; simp only [zero_div, sub_zero, max_eq_right hh0]
    exact ⟨by linarith, by linarith⟩
  · rw [max_eq_right hge0]
    rcases le_total (h - s / 2) 0 with hle | hge
    · rw [max_eq_left hle]; exact ⟨by linarith, by linarith⟩
    · rw [max_eq_right hge]; exact ⟨by linarith, by linarith⟩

lemma unpush1D_mem_Icc {h r s' : ℝ} (hh0 : 0 ≤ h) (hhr : 2 * h ≤ r)
    (hs1 : 0 ≤ s') (hs2 : s' ≤ 2 * r) :
    -h ≤ unpush1D h s' ∧ unpush1D h s' ≤ 2 * r := by
  unfold unpush1D
  rcases le_total s' h with h1 | h1
  · have hm : min h (2 * h - s') = h := min_eq_left (by linarith)
    rw [hm, max_eq_right hh0]; exact ⟨by linarith, by linarith⟩
  · rcases le_total s' (2 * h) with h2 | h2
    · have hm : min h (2 * h - s') = 2 * h - s' := min_eq_right (by linarith)
      rw [hm, max_eq_right (by linarith)]; exact ⟨by linarith, by linarith⟩
    · have hm : min h (2 * h - s') = 2 * h - s' := min_eq_right (by linarith)
      rw [hm, max_eq_left (by linarith)]; exact ⟨by linarith, by linarith⟩

lemma unpush1D_push1D {h s : ℝ} (hh0 : 0 ≤ h) (hs1 : -h ≤ s) :
    unpush1D h (push1D h s) = s := by
  unfold push1D unpush1D
  rcases le_total s 0 with hle0 | hge0
  · rw [max_eq_left hle0]; simp only [zero_div, sub_zero, max_eq_right hh0]
    have hm : min h (2 * h - (s + h)) = h := min_eq_left (by linarith)
    rw [hm, max_eq_right hh0]; ring
  · rw [max_eq_right hge0]
    rcases le_total s (2 * h) with hle | hge
    · rw [max_eq_right (by linarith)]
      have hm : min h (2 * h - (s + (h - s / 2))) = 2 * h - (s + (h - s / 2)) :=
        min_eq_right (by linarith)
      rw [hm, max_eq_right (by linarith)]; ring
    · rw [max_eq_left (by linarith), add_zero]
      have hm : min h (2 * h - s) = 2 * h - s := min_eq_right (by linarith)
      rw [hm, max_eq_left (by linarith)]; ring

lemma push1D_unpush1D {h s' : ℝ} (hh0 : 0 ≤ h) (hs1 : 0 ≤ s') :
    push1D h (unpush1D h s') = s' := by
  unfold push1D unpush1D
  rcases le_total s' h with h1 | h1
  · have hm : min h (2 * h - s') = h := min_eq_left (by linarith)
    rw [hm, max_eq_right hh0, max_eq_left (by linarith : s' - h ≤ 0)]
    simp only [zero_div, sub_zero, max_eq_right hh0]; ring
  · rcases le_total s' (2 * h) with h2 | h2
    · have hm : min h (2 * h - s') = 2 * h - s' := min_eq_right (by linarith)
      rw [hm, max_eq_right (by linarith), max_eq_right (by linarith : 0 ≤ s' - (2 * h - s'))]
      rw [max_eq_right (by linarith)]; ring
    · have hm : min h (2 * h - s') = 2 * h - s' := min_eq_right (by linarith)
      rw [hm, max_eq_left (by linarith), sub_zero, max_eq_right hs1, max_eq_left (by linarith)]
      ring

lemma push1D_neg_self {h : ℝ} (hh0 : 0 ≤ h) : push1D h (-h) = 0 := by
  unfold push1D
  rw [max_eq_left (by linarith : -h ≤ 0), zero_div, sub_zero, max_eq_right hh0]; ring

lemma push1D_zero_h (s : ℝ) : push1D 0 s = s := by
  unfold push1D
  have h1 : 0 - max 0 s / 2 ≤ 0 := by linarith [le_max_left (0 : ℝ) s]
  rw [max_eq_left h1, add_zero]

lemma unpush1D_zero_h (s' : ℝ) : unpush1D 0 s' = s' := by
  unfold unpush1D
  have h1 : min (0 : ℝ) (2 * 0 - s') ≤ 0 := min_le_left _ _
  rw [max_eq_left h1, sub_zero]

/-! ### Small PL combinators for coordinates and `ins` -/

lemma isPLReal_smul {a : ℕ} {S : Set (Euc a)} {f : Euc a → ℝ} (c : ℝ) (hf : IsPLReal S f) :
    IsPLReal S (fun x => c * f x) := by
  rw [isPLReal_iff] at hf ⊢
  obtain ⟨T, hcov, haff⟩ := hf
  refine ⟨T, hcov, fun σ hσ => ?_⟩
  obtain ⟨L, hL⟩ := haff σ hσ
  refine ⟨c • L, fun x hxS hxσ => ?_⟩
  simp [hL x hxS hxσ]

lemma isPLReal_comp_pl {a b : ℕ} {S : Set (Euc a)} {D : Set (Euc b)}
    {g : Euc a → Euc b} {f : Euc b → ℝ}
    (hg : IsPLMap (Subtype.val : S → Euc a) (fun x => g x.1))
    (hmap : ∀ x ∈ S, g x ∈ D) (hf : IsPLReal D f) :
    IsPLReal S (fun x => f (g x)) :=
  IsPLMap.comp (e' := Subtype.val) (h := fun x : S => (⟨g x.1, hmap x.1 x.2⟩ : D)) hg hf

lemma isPLMap_ins_pair {a b : ℕ} {S : Set (Euc a)} {f : Euc a → ℝ} {g : Euc a → Euc b}
    (hf : IsPLReal S f) (hg : IsPLMap (Subtype.val : S → Euc a) (fun x => g x.1)) :
    IsPLMap (Subtype.val : S → Euc a) (fun x => ins (f x.1) (g x.1)) := by
  rw [isPLReal_iff] at hf
  obtain ⟨T₁, hcov₁, haff₁⟩ := hf
  obtain ⟨T₂, hcov₂, haff₂⟩ := hg
  choose C hC using fun p : Finset (Euc a) × Finset (Euc a) =>
    exists_polytope_inter_preimage p.1 p.2 (AffineMap.id ℝ (Euc a))
  refine ⟨(T₁ ×ˢ T₂).image C, ?_, ?_⟩
  · rintro _ ⟨⟨x, hxS⟩, rfl⟩
    have h1 := hcov₁ hxS; simp only [mem_iUnion] at h1
    obtain ⟨σ₁, hσ₁, hx₁⟩ := h1
    have h2 := hcov₂ ⟨⟨x, hxS⟩, rfl⟩; simp only [mem_iUnion] at h2
    obtain ⟨σ₂, hσ₂, hx₂⟩ := h2
    refine mem_biUnion (Finset.mem_image.2 ⟨(σ₁, σ₂), Finset.mem_product.2 ⟨hσ₁, hσ₂⟩, rfl⟩) ?_
    rw [hC]; exact ⟨hx₁, hx₂⟩
  · intro ρ hρ
    obtain ⟨⟨σ₁, σ₂⟩, hp, rfl⟩ := Finset.mem_image.1 hρ
    obtain ⟨hσ₁, hσ₂⟩ := Finset.mem_product.1 hp
    obtain ⟨L₁, hL₁⟩ := haff₁ σ₁ hσ₁
    obtain ⟨L₂, hL₂⟩ := haff₂ σ₂ hσ₂
    let L : Euc a →ᵃ[ℝ] Euc (b + 1) :=
      { toFun := fun x => ins (L₁ x) (L₂ x)
        linear :=
          { toFun := fun v => ins (L₁.linear v) (L₂.linear v)
            map_add' := fun x y => by funext i; refine Fin.cases (by simp [ins]) (fun j => by simp [ins]) i
            map_smul' := fun c x => by funext i; refine Fin.cases (by simp [ins]) (fun j => by simp [ins]) i }
        map_vadd' := fun p v => by
          funext i
          refine Fin.cases ?_ (fun j => ?_) i
          · simpa [ins, vadd_eq_add] using L₁.map_vadd p v
          · simpa [ins, vadd_eq_add] using congrFun (L₂.map_vadd p v) j }
    refine ⟨L, fun x hx => ?_⟩
    rw [hC] at hx
    change ins (f x.1) (g x.1) = ins (L₁ x.1) (L₂ x.1)
    have h2 : g x.1 = L₂ x.1 := hL₂ x hx.2
    rw [hL₁ x.1 x.2 hx.1, h2]

def set0 {k : ℕ} (hk : 0 < k) (s : ℝ) (w : Euc k) : Euc k :=
  fun j => if j = ⟨0, hk⟩ then s else w j

lemma isPLMap_set0 {a k : ℕ} (hk : 0 < k) {S : Set (Euc a)}
    {f : Euc a → ℝ} {g : Euc a → Euc k}
    (hf : IsPLReal S f) (hg : IsPLMap (Subtype.val : S → Euc a) (fun x => g x.1)) :
    IsPLMap (Subtype.val : S → Euc a) (fun x => set0 hk (f x.1) (g x.1)) := by
  let L0 : Euc (k + 1) →ᵃ[ℝ] Euc k :=
    LinearMap.toAffineMap
      { toFun := fun v j => if j = ⟨0, hk⟩ then v 0 else v j.succ
        map_add' := fun x y => by funext j; simp only [Pi.add_apply]; split_ifs <;> rfl
        map_smul' := fun c x => by
          funext j; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> rfl }
  have h1 := isPLMap_ins_pair hf hg
  obtain ⟨T, hcov, haff⟩ := h1
  refine ⟨T, hcov, fun σ hσ => ?_⟩
  obtain ⟨L, hL⟩ := haff σ hσ
  refine ⟨L0.comp L, fun x hx => ?_⟩
  have hx' := hL x hx
  change set0 hk (f x.1) (g x.1) = L0 (L x.1)
  rw [← hx']
  funext j
  unfold set0 L0
  simp only [LinearMap.coe_toAffineMap, LinearMap.coe_mk, AddHom.coe_mk, ins]
  split_ifs <;> rfl

/-! ### Tent function on a `FlatChart` -/

def maxAbsRest {k : ℕ} (hk : 0 < k) (w : Euc k) : ℝ :=
  Finset.univ.sup' ⟨⟨0, hk⟩, Finset.mem_univ _⟩ fun j => if j = ⟨0, hk⟩ then 0 else |w j|

lemma maxAbsRest_nonneg {k : ℕ} (hk : 0 < k) (w : Euc k) : 0 ≤ maxAbsRest hk w := by
  have h := Finset.le_sup' (f := fun j : Fin k => if j = ⟨0, hk⟩ then 0 else |w j|)
    (Finset.mem_univ (⟨0, hk⟩ : Fin k))
  simpa [maxAbsRest] using h

lemma maxAbsRest_zero {k : ℕ} (hk : 0 < k) : maxAbsRest hk 0 = 0 := by
  apply le_antisymm
  · refine Finset.sup'_le _ _ fun j _ => ?_
    split_ifs <;> simp
  · exact maxAbsRest_nonneg hk 0

lemma abs_le_maxAbsRest {k : ℕ} (hk : 0 < k) (w : Euc k) {j : Fin k} (hj : j ≠ ⟨0, hk⟩) :
    |w j| ≤ maxAbsRest hk w := by
  have h := Finset.le_sup' (f := fun j : Fin k => if j = ⟨0, hk⟩ then 0 else |w j|) (Finset.mem_univ j)
  simpa [maxAbsRest, hj] using h

lemma isPLReal_maxAbsRest {k : ℕ} (hk : 0 < k) {P : Set (Euc k)} (hP : IsCompactPolyhedron P) :
    IsPLReal P (maxAbsRest hk) := by
  have hstep : ∀ s : Finset (Fin k),
      IsPLReal P (fun w => s.fold max 0 fun j => if j = ⟨0, hk⟩ then 0 else |w j|) := by
    intro s
    induction s using Finset.induction with
    | empty => simpa using isPLReal_const hP 0
    | @insert j s hj ih =>
      simp_rw [Finset.fold_insert hj]
      refine isPLReal_max ?_ ih
      by_cases hj0 : j = ⟨0, hk⟩
      · simp_rw [if_pos hj0]; exact isPLReal_const hP 0
      · simp_rw [if_neg hj0]
        have hproj : IsPLReal P (fun w => w j) :=
          isPLReal_affine hP (LinearMap.toAffineMap (LinearMap.proj j))
        have habs := isPLReal_max hproj (isPLReal_neg hproj)
        exact habs
  have heq : maxAbsRest hk = fun w =>
      Finset.univ.fold max 0 fun j : Fin k => if j = ⟨0, hk⟩ then 0 else |w j| := by
    funext w
    have h1 : ∀ (s : Finset (Fin k)) (hs : s.Nonempty) (f : Fin k → ℝ),
        (∀ j ∈ s, 0 ≤ f j) → s.fold max 0 f = s.sup' hs f := by
      intro s hs f hf
      induction s using Finset.induction with
      | empty => exact absurd hs Finset.not_nonempty_empty
      | @insert a s ha ih =>
        rw [Finset.fold_insert ha]
        rcases s.eq_empty_or_nonempty with rfl | hne
        · simp [max_eq_left (hf a (Finset.mem_singleton_self a))]
        · rw [Finset.sup'_insert hne, ih hne fun j hj => hf j (Finset.mem_insert_of_mem hj)]
    exact (h1 Finset.univ ⟨⟨0, hk⟩, Finset.mem_univ _⟩ _ fun j _ => by split_ifs <;> positivity).symm
  rw [heq]; exact hstep Finset.univ

def FlatChart.tentBox {N k : ℕ} {hk : 0 < k} {P B : Set (Euc N)} {x₀ : Euc N}
    (fc : FlatChart hk P B x₀) (w : Euc k) : ℝ :=
  max 0 (fc.r / 2 - maxAbsRest hk w)

def FlatChart.tent {N k : ℕ} {hk : 0 < k} {P B : Set (Euc N)} {x₀ : Euc N}
    (fc : FlatChart hk P B x₀) (x : Euc N) : ℝ :=
  if hx : x ∈ fc.dom then fc.tentBox (fc.equiv.toEquiv.symm ⟨x, hx⟩).1 else 0

lemma FlatChart.tent_nonneg {N k : ℕ} {hk : 0 < k} {P B : Set (Euc N)} {x₀ : Euc N}
    (fc : FlatChart hk P B x₀) (x : Euc N) : 0 ≤ fc.tent x := by
  unfold FlatChart.tent FlatChart.tentBox
  split_ifs <;> simp

lemma FlatChart.tent_le_half {N k : ℕ} {hk : 0 < k} {P B : Set (Euc N)} {x₀ : Euc N}
    (fc : FlatChart hk P B x₀) (x : Euc N) : fc.tent x ≤ fc.r / 2 := by
  unfold FlatChart.tent FlatChart.tentBox
  split_ifs with hx
  · exact max_le (by linarith [fc.hr]) (by linarith [maxAbsRest_nonneg hk (fc.equiv.toEquiv.symm ⟨x, hx⟩).1])
  · linarith [fc.hr]

lemma FlatChart.tent_pos_at_center {N k : ℕ} {hk : 0 < k} {P B : Set (Euc N)} {x₀ : Euc N}
    (fc : FlatChart hk P B x₀) : 0 < fc.tent x₀ := by
  have hx₀dom : x₀ ∈ fc.dom := by
    have h := (fc.equiv.toEquiv ⟨0, smallHalfBox_subset_halfBox k hk fc.hr (zero_mem_smallHalfBox k hk fc.hr)⟩).2
    rw [fc.map_zero] at h
    exact h
  have hinv : (fc.equiv.toEquiv.symm ⟨x₀, hx₀dom⟩).1 = 0 := by
    have h1 : (⟨x₀, hx₀dom⟩ : fc.dom) =
        fc.equiv.toEquiv ⟨0, smallHalfBox_subset_halfBox k hk fc.hr (zero_mem_smallHalfBox k hk fc.hr)⟩ :=
      Subtype.ext fc.map_zero.symm
    rw [h1, Equiv.symm_apply_apply]
  unfold FlatChart.tent FlatChart.tentBox
  rw [dif_pos hx₀dom, hinv, maxAbsRest_zero, sub_zero, max_eq_right (by linarith [fc.hr])]
  linarith [fc.hr]

lemma FlatChart.isPLReal_tent {N k : ℕ} {hk : 0 < k} {P B : Set (Euc N)} {x₀ : Euc N}
    (fc : FlatChart hk P B x₀) (hB : IsCompactPolyhedron B) (hBP : B ⊆ P) :
    IsPLReal B fc.tent := by
  have hhb := isCompactPolyhedron_halfBox k hk fc.hr
  have htentBox_pl : IsPLReal (halfBox k hk fc.r) fc.tentBox :=
    isPLReal_max (isPLReal_const hhb 0)
      (isPLReal_sub (isPLReal_const hhb (fc.r / 2)) (isPLReal_maxAbsRest hk hhb))
  -- `B ∩ fc.dom` is a compact polyhedron (image of the `w 0 = 0` face of `halfBox`).
  let face0 : Set (Euc k) := Set.univ.pi fun i : Fin k => if i = ⟨0, hk⟩ then Icc 0 0 else Icc (-fc.r) fc.r
  have hface0_sub : face0 ⊆ halfBox k hk fc.r := fun w hw i hi => by
    have h := hw i hi; dsimp only at h ⊢; split_ifs at h ⊢ <;> constructor <;> linarith [h.1, h.2, fc.hr]
  have hface0_poly : IsCompactPolyhedron face0 := by
    let lo : Euc k := fun i => if i = ⟨0, hk⟩ then 0 else -fc.r
    let hi : Euc k := fun i => if i = ⟨0, hk⟩ then 0 else fc.r
    obtain ⟨A, hA⟩ := exists_polytope_box lo hi fun i => by dsimp [lo, hi]; split_ifs <;> linarith [fc.hr]
    refine ⟨{A}, ?_⟩
    rw [Finset.set_biUnion_singleton, hA]
    ext w; simp only [face0, mem_univ_pi, lo, hi]
    refine forall_congr' fun i => ?_; split_ifs <;> rfl
  have hBdom_eq : B ∩ fc.dom = range (fun w : face0 => (fc.equiv.toEquiv ⟨w.1, hface0_sub w.2⟩).1) := by
    ext x
    simp only [mem_inter_iff, mem_range, Subtype.exists]
    constructor
    · rintro ⟨hxB, hxdom⟩
      let w := fc.equiv.toEquiv.symm ⟨x, hxdom⟩
      have hw0 : w.1 ⟨0, hk⟩ = 0 := by
        have := (fc.mem_bdry_iff w.1 w.2).1 (by simpa [w] using hxB)
        exact this
      refine ⟨w.1, fun i _ => ?_, by simp [w]⟩
      have hi := w.2 i (mem_univ i); dsimp only at hi ⊢
      split_ifs with h0
      · rw [h0, hw0]; exact ⟨le_rfl, le_rfl⟩
      · rw [if_neg h0] at hi; exact hi
    · rintro ⟨w, hw, rfl⟩
      have hw0 : w ⟨0, hk⟩ = 0 := by
        have h := hw ⟨0, hk⟩ (mem_univ _); dsimp only at h; rw [if_pos rfl] at h; exact le_antisymm h.2 h.1
      exact ⟨(fc.mem_bdry_iff w (hface0_sub hw)).2 hw0, (fc.equiv.toEquiv _).2⟩
  have hBdom_poly : IsCompactPolyhedron (B ∩ fc.dom) := by
    rw [hBdom_eq]
    have hpl : IsPLMap (Subtype.val : face0 → Euc k)
        (fun w => (fc.equiv.toEquiv ⟨w.1, hface0_sub w.2⟩).1) := by
      obtain ⟨T, hcov, haff⟩ := fc.equiv.pl
      refine ⟨T, fun _ ⟨w, hw⟩ => hw ▸ hcov ⟨⟨w.1, hface0_sub w.2⟩, rfl⟩, fun σ hσ => ?_⟩
      obtain ⟨L, hL⟩ := haff σ hσ
      exact ⟨L, fun w hw => hL ⟨w.1, hface0_sub w.2⟩ hw⟩
    exact isCompactPolyhedron_range hface0_poly hpl
  obtain ⟨δ, hδ, hsep⟩ := fc.sep
  let K₁B : Set (Euc N) :=
    B ∩ range (fun w : smallHalfBox k hk fc.r =>
      (fc.equiv.toEquiv ⟨w.1, smallHalfBox_subset_halfBox k hk fc.hr w.2⟩).1)
  have htent_K₂ : IsPLReal (B ∩ fc.dom) fc.tent := by
    have hinv_sub : IsPLMap (Subtype.val : (B ∩ fc.dom : Set (Euc N)) → Euc N)
        (fun x => (fc.equiv.toEquiv.symm ⟨x.1, x.2.2⟩).1) := by
      obtain ⟨T, hcov, haff⟩ := fc.equiv.pl_symm
      refine ⟨T, fun _ ⟨x, hx⟩ => hx ▸ hcov ⟨⟨x.1, x.2.2⟩, rfl⟩, fun σ hσ => ?_⟩
      obtain ⟨L, hL⟩ := haff σ hσ
      exact ⟨L, fun x hx => hL ⟨x.1, x.2.2⟩ hx⟩
    have hcomp := IsPLMap.comp (e' := Subtype.val)
      (h := fun x : ↥(B ∩ fc.dom) => fc.equiv.toEquiv.symm ⟨x.1, x.2.2⟩) hinv_sub htentBox_pl
    unfold IsPLReal
    convert hcomp using 1
    funext x _
    simp [FlatChart.tent, x.2.2]
  exact isPLMap_glue_grid (f := fun x => fun _ : Fin 1 => fc.tent x) hB hBdom_poly hδ (K₁ := K₁B)
    (fun x hx y hy => by
      obtain ⟨-, ⟨w, rfl⟩⟩ := hx
      exact hsep w.1 w.2 y ⟨hBP hy.1, fun hyd => hy.2 ⟨hy.1, hyd⟩⟩)
    (L₀ := AffineMap.const ℝ (Euc N) (0 : Euc 1)) htent_K₂
    (fun x hx => by
      funext _
      unfold FlatChart.tent FlatChart.tentBox
      dsimp only
      by_cases hxdom : x ∈ fc.dom
      · rw [dif_pos hxdom]
        let w := fc.equiv.toEquiv.symm ⟨x, hxdom⟩
        have hw0 : w.1 ⟨0, hk⟩ = 0 := (fc.mem_bdry_iff w.1 w.2).1 (by simpa [w] using hx.1)
        have hnot : w.1 ∉ smallHalfBox k hk fc.r := fun hws =>
          hx.2 ⟨hx.1, ⟨⟨w.1, hws⟩, by simp [w]⟩⟩
        have hge : fc.r / 2 ≤ maxAbsRest hk w.1 := by
          by_contra hlt; push_neg at hlt
          apply hnot; intro j _; dsimp only
          split_ifs with hj0
          · rw [hj0, hw0]; exact ⟨le_rfl, fc.hr.le⟩
          · have habs := lt_of_le_of_lt (abs_le_maxAbsRest hk w.1 hj0) hlt
            exact ⟨by linarith [(abs_lt.1 habs).1], by linarith [(abs_lt.1 habs).2]⟩
        exact max_eq_left (by linarith)
      · rw [dif_neg hxdom]; rfl)

end ImplicitAtlas.Full.EQ.MFPLCollar

end

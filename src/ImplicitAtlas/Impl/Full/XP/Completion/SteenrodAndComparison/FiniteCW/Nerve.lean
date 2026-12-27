import ImplicitAtlas.Specs.Full.SA.SteenrodChains
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.FiniteCW.Carrier

/-!
# Nerves of finite partitions: acyclicity of full subcomplexes, fine partitions
-/

open CategoryTheory ImplicitAtlas.Full ImplicitAtlas.Full.SA

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.FiniteCW

variable {X : Type} [TopologicalSpace X] (P : Pieces X)

/-! ### The augmented and based nerve complex -/

/-- The augmentation of nerve chains in degree zero. -/
def nAug : NerveGroup ℚ P 0 →ₗ[ℚ] ℚ := Finsupp.linearCombination ℚ (fun _ => (1 : ℚ))

theorem nAug_single (S : nerveFaces P 0) (r : ℚ) : nAug P (Finsupp.single S r) = r := by
  rw [nAug, Finsupp.linearCombination_single, smul_eq_mul, mul_one]

section Sign
variable {I : Type} [LinearOrder I]

private theorem faceSign_lt {T : Finset I} {a b : I} (ha : a ∈ T) (h : a < b) :
    faceSign ℚ T a * faceSign ℚ (T.erase a) b + faceSign ℚ T b * faceSign ℚ (T.erase b) a = 0 := by
  have e := Finset.card_erase_add_one
    (show a ∈ T.filter (fun c => c < b) from Finset.mem_filter.mpr ⟨ha, h⟩)
  have h' : b ∉ T.filter (fun c => c < a) :=
    fun hb => (not_lt_of_gt h) (Finset.mem_filter.mp hb).2
  unfold faceSign
  rw [Finset.filter_erase, Finset.filter_erase, Finset.erase_eq_of_not_mem h', ← e, pow_succ]
  ring

theorem faceSign_cancel' {T : Finset I} {a b : I} (ha : a ∈ T) (hb : b ∈ T) (hne : a ≠ b) :
    faceSign ℚ T a * faceSign ℚ (T.erase a) b + faceSign ℚ T b * faceSign ℚ (T.erase b) a = 0 := by
  rcases lt_or_gt_of_ne hne with h | h
  · exact faceSign_lt ha h
  · rw [add_comm]
    exact faceSign_lt hb h

theorem faceSign_singleton (w : I) : faceSign ℚ {w} w = 1 := by
  have h0 : ({w} : Finset I).filter (fun b => b < w) = ∅ := by
    rw [Finset.filter_singleton, if_neg (lt_irrefl w)]
  rw [faceSign, h0, Finset.card_empty, pow_zero]

theorem faceSign_sq (T : Finset I) (a : I) : faceSign ℚ T a * faceSign ℚ T a = 1 := by
  unfold faceSign
  rw [← mul_pow]
  norm_num

end Sign

theorem nerveBoundary_single (p : ℕ) (S : nerveFaces P (p+1)) :
    letI := nerveOrder P
    nerveBoundary ℚ P p (Finsupp.single S 1) =
      ∑ a : ↥S.val, Finsupp.single (nerveDelete S a) (faceSign ℚ S.val a.val) := by
  letI := nerveOrder P
  simp only [nerveBoundary, Finsupp.linearCombination_single, one_smul]

theorem nerveBoundary_eq_lc (p : ℕ) :
    Finsupp.linearCombination ℚ (fun S => nerveBoundary ℚ P p (Finsupp.single S 1)) =
      nerveBoundary ℚ P p := by
  refine Finsupp.lhom_ext fun S r => ?_
  rw [Finsupp.linearCombination_single, ← map_smul, Finsupp.smul_single, smul_eq_mul, mul_one]

theorem nAug_boundary (x : NerveGroup ℚ P 1) : nAug P (nerveBoundary ℚ P 0 x) = 0 := by
  letI := nerveOrder P
  have h : (nAug P).comp (nerveBoundary ℚ P 0) = 0 := by
    refine Finsupp.lhom_ext' fun S => LinearMap.ext_ring ?_
    change nAug P (nerveBoundary ℚ P 0 (Finsupp.single S 1)) = 0
    rw [nerveBoundary_single, map_sum]
    simp only [nAug_single]
    rw [Finset.sum_coe_sort S.val (fun a => faceSign ℚ S.val a)]
    obtain ⟨u, v, huv, e⟩ := Finset.card_eq_two.1 S.2.1
    have hu : u ∈ S.val := by rw [e]; simp
    have hv : v ∈ S.val := by rw [e]; simp
    have hc := faceSign_cancel' hu hv huv
    have h1 : S.val.erase u = {v} := by
      rw [e, Finset.erase_insert (by simpa using huv)]
    have h2 : S.val.erase v = {u} := by
      rw [e, Finset.pair_comm, Finset.erase_insert (by simpa using huv.symm)]
    have h3 : ∀ w : ↥P.parts, faceSign ℚ {w} w = 1 := fun w => faceSign_singleton w
    rw [h1, h2, h3, h3, mul_one, mul_one] at hc
    conv_lhs => rw [e]
    rw [Finset.sum_pair huv, ← e]
    exact hc
  exact LinearMap.congr_fun h x

/-- The augmented nerve complex. -/
def nerveAug : Aug where
  C p := NerveGroup ℚ P p
  d p := nerveBoundary ℚ P p
  aug := nAug P
  dd p x := nerveBoundary_sq ℚ P p x
  ad x := nAug_boundary P x

/-- The nerve complex with its basis of faces. -/
def nerveBased : Based where
  G p := nerveFaces P p
  β p S := nerveBoundary ℚ P p (Finsupp.single S 1)
  ββ p S := by
    rw [nerveBoundary_eq_lc]
    exact nerveBoundary_sq ℚ P p _
  βε S := nAug_boundary P _

theorem nerveBased_bd (p : ℕ) : (nerveBased P).bd p = nerveBoundary ℚ P p :=
  nerveBoundary_eq_lc P p

/-- The chain supported on the face `T` if it is one, and zero otherwise. -/
def faceGen (T : Finset ↥P.parts) (p : ℕ) (r : ℚ) : NerveGroup ℚ P p := open Classical in
  if h : T.card = p+1 ∧ ∃ y : X, ∀ E ∈ T, y ∈ closure E.val then
    Finsupp.single (⟨T, h⟩ : nerveFaces P p) r else 0

theorem faceGen_eq {T : Finset ↥P.parts} {p : ℕ} (r : ℚ)
    (h : T.card = p+1 ∧ ∃ y : X, ∀ E ∈ T, y ∈ closure E.val) :
    faceGen P T p r = Finsupp.single (⟨T, h⟩ : nerveFaces P p) r := dif_pos h

/-! ### Full subcomplexes -/

/-- Chains on the faces with all vertices in `W`. -/
def full (W : Finset ↥P.parts) (p : ℕ) : Submodule ℚ (NerveGroup ℚ P p) :=
  Finsupp.supported ℚ ℚ {S : nerveFaces P p | S.val ⊆ W}

theorem single_mem_full {W : Finset ↥P.parts} {p : ℕ} (S : nerveFaces P p) (h : S.val ⊆ W)
    (r : ℚ) : Finsupp.single S r ∈ full P W p :=
  Finsupp.single_mem_supported ℚ r h

theorem full_mono {W W' : Finset ↥P.parts} (h : W ⊆ W') (p : ℕ) : full P W p ≤ full P W' p :=
  Finsupp.supported_mono fun _ hS => Finset.Subset.trans hS h

theorem full_le_of_single {W : Finset ↥P.parts} {p : ℕ} {M : Submodule ℚ (NerveGroup ℚ P p)}
    (h : ∀ S : nerveFaces P p, S.val ⊆ W → Finsupp.single S 1 ∈ M) : full P W p ≤ M := by
  intro z hz
  have e : full P W p = Submodule.span ℚ
      ((fun S => Finsupp.single S (1 : ℚ)) '' {S : nerveFaces P p | S.val ⊆ W}) :=
    Finsupp.supported_eq_span_single ℚ _
  rw [e] at hz
  refine Submodule.span_le.2 ?_ hz
  rintro _ ⟨S, hS, rfl⟩
  exact h S hS

/-- A full simplex is acyclic: reduced cycles bound. -/
theorem full_fill (W : Finset ↥P.parts) (x : X) (hx : ∀ E ∈ W, x ∈ closure E.val)
    (v : ↥P.parts) (hv : v ∈ W) (p : ℕ) (z : NerveGroup ℚ P p) (hz : z ∈ full P W p)
    (hr : (nerveAug P).Red p z) : ∃ w ∈ full P W (p+1), nerveBoundary ℚ P p w = z := by
  letI := nerveOrder P
  have hins : ∀ {q : ℕ} (S : nerveFaces P q), v ∉ S.val → S.val ⊆ W →
      (insert v S.val).card = q+1+1 ∧ ∃ y : X, ∀ E ∈ insert v S.val, y ∈ closure E.val := by
    intro q S hvS hSW
    refine ⟨by rw [Finset.card_insert_of_not_mem hvS, S.2.1], x, fun E hE => ?_⟩
    rcases Finset.mem_insert.1 hE with rfl | hE
    · exact hx _ hv
    · exact hx E (hSW hE)
  let c : ∀ q : ℕ, nerveFaces P q → NerveGroup ℚ P (q+1) := fun q S =>
    if h : v ∉ S.val ∧ S.val ⊆ W then
      Finsupp.single (⟨insert v S.val, hins S h.1 h.2⟩ : nerveFaces P (q+1))
        (faceSign ℚ (insert v S.val) v)
    else 0
  let K : ∀ q : ℕ, NerveGroup ℚ P q →ₗ[ℚ] NerveGroup ℚ P (q+1) := fun q =>
    Finsupp.linearCombination ℚ (c q)
  have Ks : ∀ (q : ℕ) (S : nerveFaces P q), K q (Finsupp.single S 1) = c q S := by
    intro q S
    change Finsupp.linearCombination ℚ (c q) (Finsupp.single S 1) = _
    rw [Finsupp.linearCombination_single, one_smul]
  have Ks' : ∀ (q : ℕ) (S : nerveFaces P q) (r : ℚ), K q (Finsupp.single S r) = r • c q S := by
    intro q S r
    change Finsupp.linearCombination ℚ (c q) (Finsupp.single S r) = _
    rw [Finsupp.linearCombination_single]
  have Kmem : ∀ q : ℕ, full P W q ≤ (full P W (q+1)).comap (K q) := by
    intro q
    refine full_le_of_single P fun S hS => ?_
    rw [Submodule.mem_comap, Ks]
    simp only [c]
    split
    · exact single_mem_full P _ (Finset.insert_subset hv hS) _
    · exact zero_mem _
  refine ⟨K p z, Kmem p hz, ?_⟩
  cases p with
  | zero =>
    let V : nerveFaces P 0 := ⟨{v}, by simp, x, fun E hE => by
      rw [Finset.mem_singleton.1 hE]; exact hx _ hv⟩
    have h : ∀ y ∈ full P W 0, nerveBoundary ℚ P 0 (K 0 y) =
        y - nAug P y • (Finsupp.single V (1 : ℚ) : NerveGroup ℚ P 0) := by
      intro y hy
      have key : full P W 0 ≤ LinearMap.eqLocus ((nerveBoundary ℚ P 0).comp (K 0))
          (LinearMap.id - (nAug P).smulRight
            (Finsupp.single V 1 : NerveGroup ℚ P 0)) := by
        refine full_le_of_single P fun S hS => ?_
        change nerveBoundary ℚ P 0 (K 0 (Finsupp.single S 1)) =
          Finsupp.single S 1 - nAug P (Finsupp.single S 1) • Finsupp.single V 1
        rw [nAug_single, one_smul, Ks]
        obtain ⟨u, hu⟩ := Finset.card_eq_one.1 S.2.1
        by_cases hvS : v ∈ S.val
        · have e : S = V := by
            apply Subtype.ext
            rw [hu] at hvS
            change S.val = {v}
            rw [hu, Finset.mem_singleton.1 hvS]
          simp only [c]
          rw [dif_neg (fun h => h.1 hvS), map_zero, e, sub_self]
        · simp only [c]
          rw [dif_pos ⟨hvS, hS⟩]
          have hvu : v ≠ u := by
            intro h
            exact hvS (by rw [hu, h]; exact Finset.mem_singleton_self u)
          have hsingle : ∀ (T : nerveFaces P 1) (r : ℚ),
              nerveBoundary ℚ P 0 (Finsupp.single T r) =
              r • ∑ a : ↥T.val, Finsupp.single (nerveDelete T a) (faceSign ℚ T.val a.val) := by
            intro T r
            rw [← nerveBoundary_single P 0 T, ← map_smul, Finsupp.smul_single, smul_eq_mul,
              mul_one]
          rw [hsingle]
          change faceSign ℚ (insert v S.val) v •
            (∑ a : ↥(insert v S.val), Finsupp.single
              (nerveDelete (⟨insert v S.val, hins S hvS hS⟩ : nerveFaces P 1) a)
              (faceSign ℚ (insert v S.val) a.val)) = _
          set T : Finset ↥P.parts := insert v S.val with hT
          have hTu : T = {v, u} := by rw [hT, hu]
          have huT : u ∈ T := by rw [hTu]; simp
          have hvT : v ∈ T := by rw [hTu]; simp
          have h1 : T.erase u = {v} := by
            rw [hTu, Finset.pair_comm, Finset.erase_insert (by simpa using hvu.symm)]
          have h2 : T.erase v = S.val := by
            rw [hT, Finset.erase_insert hvS]
          have h3 : ∀ w : ↥P.parts, faceSign ℚ {w} w = 1 := fun w => faceSign_singleton w
          have hc := faceSign_cancel' hvT huT hvu
          rw [h1, h2, h3, hu, h3, mul_one, mul_one] at hc
          let F : ↥P.parts → NerveGroup ℚ P 0 := fun a => faceGen P (T.erase a) 0 (faceSign ℚ T a)
          have hF : ∀ a : ↥T, Finsupp.single
              (nerveDelete (⟨T, hins S hvS hS⟩ : nerveFaces P 1) a) (faceSign ℚ T a.val) =
              F a.val := by
            intro a
            have h : (T.erase a.val).card = 0 + 1 ∧
                ∃ y : X, ∀ E ∈ T.erase a.val, y ∈ closure E.val :=
              (nerveDelete (⟨T, hins S hvS hS⟩ : nerveFaces P 1) a).2
            exact (faceGen_eq P _ h).symm
          rw [Finset.sum_congr rfl (fun a _ => hF a), Finset.sum_coe_sort T F]
          have hsum : ∑ a ∈ T, F a = F v + F u := by
            rw [show (∑ a ∈ T, F a) = ∑ a ∈ ({v, u} : Finset ↥P.parts), F a by rw [← hTu],
              Finset.sum_pair hvu]
          have hFv : F v = Finsupp.single S (faceSign ℚ T v) := by
            have h : (T.erase v).card = 0 + 1 ∧ ∃ y : X, ∀ E ∈ T.erase v, y ∈ closure E.val := by
              rw [h2]; exact S.2
            exact (faceGen_eq P _ h).trans
              (congrArg (fun Z => Finsupp.single Z (faceSign ℚ T v)) (Subtype.ext h2))
          have hFu : F u = Finsupp.single V (faceSign ℚ T u) := by
            have h : (T.erase u).card = 0 + 1 ∧ ∃ y : X, ∀ E ∈ T.erase u, y ∈ closure E.val := by
              rw [h1]; exact V.2
            exact (faceGen_eq P _ h).trans
              (congrArg (fun Z => Finsupp.single Z (faceSign ℚ T u)) (Subtype.ext h1))
          rw [hsum, hFv, hFu, smul_add, Finsupp.smul_single, Finsupp.smul_single, smul_eq_mul,
            smul_eq_mul, faceSign_sq, sub_eq_add_neg, ← Finsupp.single_neg]
          congr 2
          have hvv := faceSign_sq T v
          have hu' : faceSign ℚ T u = - faceSign ℚ T v := by linear_combination hc
          rw [hu', mul_neg, hvv]
      exact key hy
    have hr' : nAug P z = 0 := hr
    rw [h z hz, hr', zero_smul, sub_zero]
  | succ p =>
    have hr' : nerveBoundary ℚ P p z = 0 := hr
    have key : full P W (p+1) ≤ LinearMap.eqLocus
        ((nerveBoundary ℚ P (p+1)).comp (K (p+1)) + (K p).comp (nerveBoundary ℚ P p))
        LinearMap.id := by
      refine full_le_of_single P fun S hS => ?_
      change nerveBoundary ℚ P (p+1) (K (p+1) (Finsupp.single S 1)) +
        K p (nerveBoundary ℚ P p (Finsupp.single S 1)) = Finsupp.single S 1
      rw [Ks, nerveBoundary_single, map_sum]
      simp only [Ks']
      by_cases hvS : v ∈ S.val
      · simp only [c]
        rw [dif_neg (fun h => h.1 hvS), map_zero, zero_add,
          Finset.sum_eq_single (⟨v, hvS⟩ : ↥S.val)]
        · have hd : v ∉ (nerveDelete S ⟨v, hvS⟩).val ∧ (nerveDelete S ⟨v, hvS⟩).val ⊆ W :=
            ⟨Finset.not_mem_erase v S.val, (Finset.erase_subset v S.val).trans hS⟩
          rw [dif_pos hd]
          have e : insert v (nerveDelete S ⟨v, hvS⟩).val = S.val := Finset.insert_erase hvS
          have e' : (⟨insert v (nerveDelete S ⟨v, hvS⟩).val, hins _ hd.1 hd.2⟩ :
              nerveFaces P (p+1)) = S := Subtype.ext e
          rw [e', e, Finsupp.smul_single, smul_eq_mul, faceSign_sq]
        · intro a _ ha
          have hmem : v ∈ (nerveDelete S a).val :=
            Finset.mem_erase.2 ⟨fun h => ha (Subtype.ext h.symm), hvS⟩
          rw [dif_neg (fun h => h.1 hmem), smul_zero]
        · exact fun h => absurd (Finset.mem_univ _) h
      · simp only [c]
        rw [dif_pos ⟨hvS, hS⟩]
        set T : Finset ↥P.parts := insert v S.val with hT
        have hTmem := hins S hvS hS
        rw [← hT] at hTmem
        have hsingle : ∀ (U : nerveFaces P (p+2)) (r : ℚ),
            nerveBoundary ℚ P (p+1) (Finsupp.single U r) =
            r • ∑ a : ↥U.val, Finsupp.single (nerveDelete U a) (faceSign ℚ U.val a.val) := by
          intro U r
          rw [← nerveBoundary_single P (p+1) U, ← map_smul, Finsupp.smul_single, smul_eq_mul,
            mul_one]
        rw [hsingle]
        have hvT : v ∈ T := by rw [hT]; exact Finset.mem_insert_self _ _
        have hST : T.erase v = S.val := by rw [hT, Finset.erase_insert hvS]
        let F : ↥P.parts → NerveGroup ℚ P (p+1) := fun a =>
          faceGen P (T.erase a) (p+1) (faceSign ℚ T a)
        have hF : ∀ a : ↥T, Finsupp.single
            (nerveDelete (⟨T, hTmem⟩ : nerveFaces P (p+2)) a) (faceSign ℚ T a.val) = F a.val := by
          intro a
          have h : (T.erase a.val).card = p+1+1 ∧
              ∃ y : X, ∀ E ∈ T.erase a.val, y ∈ closure E.val :=
            (nerveDelete (⟨T, hTmem⟩ : nerveFaces P (p+2)) a).2
          exact (faceGen_eq P _ h).symm
        have hsum1 : ∑ a : ↥T, Finsupp.single
            (nerveDelete (⟨T, hTmem⟩ : nerveFaces P (p+2)) a) (faceSign ℚ T a.val) =
            F v + ∑ a ∈ S.val, F a := by
          rw [Finset.sum_congr rfl (fun a _ => hF a), Finset.sum_coe_sort T F, hT,
            Finset.sum_insert hvS]
        have hFv : F v = Finsupp.single S (faceSign ℚ T v) := by
          have h : (T.erase v).card = p+1+1 ∧ ∃ y : X, ∀ E ∈ T.erase v, y ∈ closure E.val := by
            rw [hST]; exact S.2
          exact (faceGen_eq P _ h).trans
            (congrArg (fun Z => Finsupp.single Z (faceSign ℚ T v)) (Subtype.ext hST))
        change faceSign ℚ T v • (∑ a : ↥T, Finsupp.single
            (nerveDelete (⟨T, hTmem⟩ : nerveFaces P (p+2)) a) (faceSign ℚ T a.val)) + _ = _
        rw [hsum1, hFv, smul_add, Finsupp.smul_single, smul_eq_mul, faceSign_sq, add_assoc,
          add_right_eq_self, Finset.smul_sum, ← Finset.sum_coe_sort S.val (fun a =>
            faceSign ℚ T v • F a), ← Finset.sum_add_distrib]
        refine Finset.sum_eq_zero fun a _ => ?_
        have hav : a.val ≠ v := fun h => hvS (h ▸ a.2)
        have haT : a.val ∈ T := by rw [hT]; exact Finset.mem_insert_of_mem a.2
        have hdel : v ∉ (nerveDelete S a).val ∧ (nerveDelete S a).val ⊆ W :=
          ⟨fun h => hvS (Finset.mem_of_mem_erase h),
            (Finset.erase_subset a.val S.val).trans hS⟩
        rw [dif_pos hdel]
        have e : insert v (nerveDelete S a).val = T.erase a.val := by
          change insert v (S.val.erase a.val) = T.erase a.val
          rw [hT, Finset.erase_insert_of_ne hav.symm]
        have h : (T.erase a.val).card = p+1+1 ∧ ∃ y : X, ∀ E ∈ T.erase a.val, y ∈ closure E.val := by
          rw [← e]; exact hins _ hdel.1 hdel.2
        have hFa : F a.val = Finsupp.single (⟨T.erase a.val, h⟩ : nerveFaces P (p+1))
            (faceSign ℚ T a.val) := faceGen_eq P _ h
        have e' : (⟨insert v (nerveDelete S a).val, hins _ hdel.1 hdel.2⟩ :
            nerveFaces P (p+1)) = ⟨T.erase a.val, h⟩ := Subtype.ext e
        rw [hFa, e', e, Finsupp.smul_single, Finsupp.smul_single, smul_eq_mul, smul_eq_mul,
          ← Finsupp.single_add]
        have hc := faceSign_cancel' haT hvT hav
        rw [hST] at hc
        have h0 : faceSign ℚ T v * faceSign ℚ T a.val +
            faceSign ℚ S.val a.val * faceSign ℚ (T.erase a.val) v = 0 := by
          have h1 := faceSign_sq T a.val
          have h2 := faceSign_sq S.val a.val
          linear_combination (faceSign ℚ T a.val * faceSign ℚ S.val a.val) * hc -
            (faceSign ℚ S.val a.val * faceSign ℚ (T.erase a.val) v) * h1 -
            (faceSign ℚ T v * faceSign ℚ T a.val) * h2
        rw [h0, Finsupp.single_zero]
    have h := key hz
    change nerveBoundary ℚ P (p+1) (K (p+1) z) + K p (nerveBoundary ℚ P p z) = z at h
    rwa [hr', map_zero, add_zero] at h

/-! ### Fine partitions and separation numbers -/

section Metric
variable {X : Type} [MetricSpace X]

/-- The closures of the pieces have diameter at most `ν`. -/
def Mesh (ν : ℝ) (Q : Pieces X) : Prop :=
  ∀ E ∈ Q.parts, ∀ a ∈ closure E, ∀ b ∈ closure E, dist a b ≤ ν

theorem Mesh.refine {ν : ℝ} {P Q : Pieces X} (h : Mesh ν P) (hPQ : P ≤ Q) : Mesh ν Q := by
  intro F hF a ha b hb
  obtain ⟨E, hE, hFE⟩ := hPQ F hF
  exact h E hE a (closure_mono hFE ha) b (closure_mono hFE hb)

/-- The partition into a set and its complement. -/
def twoPieces (B : Set X) : Pieces X := by
  classical
  exact
    { parts := {B, Bᶜ}
      pairwiseDisjoint := by
        intro E hE F hF hne
        simp only [Finset.mem_insert, Finset.mem_singleton] at hE hF
        rcases hE with rfl | rfl <;> rcases hF with rfl | rfl
        · exact absurd rfl hne
        · exact disjoint_compl_right
        · exact disjoint_compl_left
        · exact absurd rfl hne
      covers := fun x => by
        by_cases h : x ∈ B
        · exact ⟨B, Finset.mem_insert_self _ _, h⟩
        · exact ⟨Bᶜ, Finset.mem_insert_of_mem (Finset.mem_singleton_self _), h⟩ }

/-- The partition consisting of the whole space. -/
def onePiece (X : Type) : Pieces X where
  parts := {Set.univ}
  pairwiseDisjoint := by
    intro E hE F hF hne
    rw [Finset.mem_singleton] at hE hF
    exact absurd (hE.trans hF.symm) hne
  covers x := ⟨Set.univ, Finset.mem_singleton_self _, Set.mem_univ x⟩

theorem exists_common (l : List (Pieces X)) : ∃ Q : Pieces X, ∀ P ∈ l, P ≤ Q := by
  induction l with
  | nil => exact ⟨onePiece X, fun P hP => absurd hP (List.not_mem_nil _)⟩
  | cons P l ih =>
    obtain ⟨Q, hQ⟩ := ih
    refine ⟨P.commonRefinement Q, fun R hR => ?_⟩
    rcases List.mem_cons.1 hR with rfl | hR
    · exact Pieces.le_commonRefinement_left _ _
    · exact le_trans (hQ R hR) (Pieces.le_commonRefinement_right _ _)

theorem exists_mesh [CompactSpace X] (ν : ℝ) (hν : 0 < ν) : ∃ M : Pieces X, Mesh ν M := by
  classical
  obtain ⟨t, -, htf, hcov⟩ :=
    finite_cover_balls_of_compact (α := X) isCompact_univ (show 0 < ν/2 by linarith)
  obtain ⟨M, hM⟩ := exists_common
    (htf.toFinset.toList.map fun c => twoPieces (Metric.ball c (ν/2)))
  refine ⟨M, fun E hE a ha b hb => ?_⟩
  have hne : E.Nonempty := by
    rcases E.eq_empty_or_nonempty with h | h
    · rw [h, closure_empty] at ha
      exact ha.elim
    · exact h
  obtain ⟨e, he⟩ := hne
  have := hcov (Set.mem_univ e)
  simp only [Set.mem_iUnion] at this
  obtain ⟨c, hc, hec⟩ := this
  have hle := hM (twoPieces (Metric.ball c (ν/2)))
    (List.mem_map.2 ⟨c, Finset.mem_toList.2 (htf.mem_toFinset.2 hc), rfl⟩)
  obtain ⟨F, hF, hEF⟩ := hle E hE
  have hF' : F = Metric.ball c (ν/2) := by
    simp only [twoPieces, Finset.mem_insert, Finset.mem_singleton] at hF
    rcases hF with h | h
    · exact h
    · rw [h] at hEF
      exact absurd hec (hEF he)
  have hsub : closure E ⊆ Metric.closedBall c (ν/2) :=
    (closure_mono (hF' ▸ hEF)).trans Metric.closure_ball_subset_closedBall
  have h1 := Metric.mem_closedBall.1 (hsub ha)
  have h2 := Metric.mem_closedBall.1 (hsub hb)
  have h3 := dist_triangle a c b
  rw [dist_comm c b] at h3
  linarith

theorem exists_fine [CompactSpace X] (l : List (Pieces X)) (ν : ℝ) (hν : 0 < ν) :
    ∃ Q : Pieces X, (∀ P ∈ l, P ≤ Q) ∧ Mesh ν Q := by
  obtain ⟨M, hM⟩ := exists_mesh (X := X) ν hν
  obtain ⟨Q, hQ⟩ := exists_common (M :: l)
  exact ⟨Q, fun P hP => hQ P (List.mem_cons_of_mem _ hP), hM.refine (hQ M (List.mem_cons_self _ _))⟩

/-- A separation number of the closed covering of a partition. -/
def Sep (P : Pieces X) (η : ℝ) : Prop :=
  ∀ (W : Finset ↥P.parts) (x : X),
    (∀ E ∈ W, E.val.Nonempty ∧ Metric.infDist x E.val < η) → ∃ y : X, ∀ E ∈ W, y ∈ closure E.val

theorem exists_sep [CompactSpace X] (P : Pieces X) (μ : ℝ) (hμ : 0 < μ) :
    ∃ η, 0 < η ∧ η ≤ μ ∧ Sep P η := by
  classical
  have h : ∀ W : Finset ↥P.parts, ∃ m : ℝ, 0 < m ∧ ∀ x : X,
      (∀ E ∈ W, E.val.Nonempty ∧ Metric.infDist x E.val < m) →
        ∃ y : X, ∀ E ∈ W, y ∈ closure E.val := by
    intro W
    by_cases hW : ∃ y : X, ∀ E ∈ W, y ∈ closure E.val
    · exact ⟨1, one_pos, fun _ _ => hW⟩
    rcases isEmpty_or_nonempty X with hX | hX
    · exact ⟨1, one_pos, fun x _ => (hX.false x).elim⟩
    by_cases hne : ∀ E ∈ W, E.val.Nonempty
    swap
    · exact ⟨1, one_pos, fun _ h => absurd (fun E hE => (h E hE).1) hne⟩
    let g : X → ℝ := fun x => ∑ E ∈ W, Metric.infDist x E.val
    have hg : Continuous g := continuous_finset_sum _ fun E _ => Metric.continuous_infDist_pt _
    obtain ⟨x0, -, hx0⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hg.continuousOn
    have hpos : 0 < g x0 := by
      refine lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => Metric.infDist_nonneg) fun e => hW ?_
      refine ⟨x0, fun E hE => ?_⟩
      have h0 : Metric.infDist x0 E.val = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => Metric.infDist_nonneg).1 e.symm E hE
      exact (Metric.mem_closure_iff_infDist_zero (hne E hE)).2 h0
    refine ⟨g x0 / (W.card + 1), by positivity, fun x h => ?_⟩
    exfalso
    have h1 : g x ≤ W.card * (g x0 / (W.card + 1)) := by
      have := Finset.sum_le_card_nsmul W (fun E => Metric.infDist x E.val)
        (g x0 / (W.card + 1)) (fun E hE => (h E hE).2.le)
      simpa [nsmul_eq_mul] using this
    have h2 : (W.card : ℝ) * (g x0 / (W.card + 1)) < g x0 := by
      rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
      nlinarith
    have h3 : g x0 ≤ g x := hx0 (Set.mem_univ x)
    linarith
  choose m hm hsep using h
  let η := Finset.univ.inf' Finset.univ_nonempty m
  have hη : 0 < η := (Finset.lt_inf'_iff _).2 fun W _ => hm W
  refine ⟨min η μ, lt_min hη hμ, min_le_right _ _, fun W x h => hsep W x fun E hE => ?_⟩
  exact ⟨(h E hE).1, (h E hE).2.trans_le ((min_le_left _ _).trans
    (Finset.inf'_le m (Finset.mem_univ W)))⟩

end Metric

end ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.FiniteCW
end

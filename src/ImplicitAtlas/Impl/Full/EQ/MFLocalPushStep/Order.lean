import ImplicitAtlas.Specs.Full.EQ.LocalizationStatement

/-!
# Order-disagreement 2-torsion for `MFPairModel` chain maps

When a chain map `g : M.C ⟶ O.C` is induced by a continuous map `f : C(X, V)` between two
`MFPairModel`s whose `AugmentedHorizontal` index orders disagree on `<`, and `∃ x₀, f x₀ ∉ U`,
every `PairChain` over `Y` is `2`-torsion (`z = -z`).
-/

noncomputable section
open scoped Classical TensorProduct DirectSum

namespace ImplicitAtlas.Full.EQ.MFLocalPushStep

open ImplicitAtlas.Full ImplicitAtlas.Full.EQ ImplicitAtlas.Full.EQ.MFChainOps
open ImplicitAtlas.Full.EQ.MFChainOps.Canonical

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 1200000

private def simplexPt (m : ℕ) : mfSimplex m :=
  ⟨fun j => if j = 0 then 1 else 0,
    fun j => by dsimp only; split_ifs <;> norm_num,
    by simp⟩

theorem neg_one_pow_smul_self {M : Type*} [AddCommGroup M]
    (h2 : ∀ x : M, x = -x) (k : ℕ) (x : M) : ((-1 : ℤ) ^ k) • x = x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, mul_smul, neg_one_zsmul, ← h2 x, ih]

private theorem post_augGen {I A X V : Type} [TopologicalSpace X] [TopologicalSpace V]
    {Y : MFSet I} (f : C(X, V)) (n : ℕ) (g : AugmentedGen Y A X) (x : AugmentedOr Y A X g) :
    mfPostcompose Y A f n (augGen n g x) =
      augGen n ⟨g.i, g.k, fun z => f (g.f z), f.continuous.comp g.cont⟩ x := by
  by_cases hg : AugmentedGen.degree Y A g = n
  · rw [augGen_of_degree hg,
      augGen_of_degree (g := ⟨g.i, g.k, fun z => f (g.f z), f.continuous.comp g.cont⟩) hg]
    unfold mfPostcompose
    exact DirectSum.toModule_lof ℤ _ _
  · rw [augGen_of_ne hg,
      augGen_of_ne (g := ⟨g.i, g.k, fun z => f (g.f z), f.continuous.comp g.cont⟩) hg, map_zero]

private theorem post_augmentedDiff {I A X V : Type} [TopologicalSpace X] [TopologicalSpace V]
    {Y : MFSet I} (f : C(X, V)) (n : ℕ) (c : augmentedChain Y A X (n + 1)) :
    mfPostcompose Y A f n (augmentedDiff Y A X n c) =
      augmentedDiff Y A V n (mfPostcompose Y A f (n + 1) c) := by
  have key : (mfPostcompose Y A f n).comp (augmentedDiff Y A X n) =
      (augmentedDiff Y A V n).comp (mfPostcompose Y A f (n + 1)) := by
    refine augChain_hom_ext _ _ fun g x _ => ?_
    letI := Fintype.ofFinite (Y.toFaceIndex.face g.i)
    rw [LinearMap.comp_apply, LinearMap.comp_apply, post_augGen,
      augmentedDiff_augGen, augmentedDiff_augGen, map_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    split_ifs with hs
    · rw [post_augGen]; rfl
    · rw [map_zero]
  exact LinearMap.congr_fun key c

private theorem post_augmentedHorizDiff {I A X V : Type} [TopologicalSpace X] [TopologicalSpace V]
    [LinearOrder A] {Y : MFSet I} (f : C(X, V)) (n : ℕ) (c : augmentedChain Y A X (n + 1)) :
    mfPostcompose Y A f n (augmentedHorizDiff Y A X n c) =
      augmentedHorizDiff Y A V n (mfPostcompose Y A f (n + 1) c) := by
  have key : (mfPostcompose Y A f n).comp (augmentedHorizDiff Y A X n) =
      (augmentedHorizDiff Y A V n).comp (mfPostcompose Y A f (n + 1)) := by
    refine augChain_hom_ext _ _ fun g x _ => ?_
    rw [LinearMap.comp_apply, LinearMap.comp_apply, post_augGen,
      augmentedHorizDiff_augGen, augmentedHorizDiff_augGen, map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs with ha
    · rw [map_smul, post_augGen]; rfl
    · rw [map_zero]
  exact LinearMap.congr_fun key c

/-- If `o1, o2` have different `<` relations, there is an inverted pair `a <₁ b` and `b <₂ a`. -/
theorem exists_inverted_pair {A : Type} (o1 o2 : LinearOrder A)
    (hne : ¬ ∀ a b : A, (@LT.lt A o1.toLT a b ↔ @LT.lt A o2.toLT a b)) :
    ∃ a b : A, @LT.lt A o1.toLT a b ∧ @LT.lt A o2.toLT b a := by
  push_neg at hne
  obtain ⟨a, b, hab⟩ := hne
  rcases hab with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hne_ab : a ≠ b := by letI := o1; exact ne_of_lt h1
    rcases (by letI := o2; exact lt_trichotomy a b) with h | h | h
    · exact absurd h (by letI := o2; exact not_lt_of_ge h2)
    · exact absurd h hne_ab
    · exact ⟨a, b, h1, h⟩
  · have hne_ab : a ≠ b := by letI := o2; exact ne_of_lt h2
    rcases (by letI := o1; exact lt_trichotomy a b) with h | h | h
    · exact absurd h h1
    · exact absurd h hne_ab
    · exact ⟨b, a, h, h2⟩

private theorem lof_component_ne {ι : Type*} [DecidableEq ι] {M : ι → Type*}
    [∀ i, AddCommGroup (M i)] {i j : ι} (h : i ≠ j) (x : M j) :
    DirectSum.component ℤ ι M i (DirectSum.lof ℤ ι M j x) = 0 := by
  rw [DirectSum.component.of, dif_neg h.symm]

private theorem lof_component_self {ι : Type*} [DecidableEq ι] {M : ι → Type*}
    [∀ i, AddCommGroup (M i)] (i : ι) (x : M i) :
    DirectSum.component ℤ ι M i (DirectSum.lof ℤ ι M i x) = x := by
  rw [DirectSum.component.of, dif_pos rfl]

/-- From a chain map `g : M.C ⟶ O.C` induced by `f : C(X, V)` with inverted orders and a point
`x₀` with `f x₀ ∉ U`, every `PairChain` over `Y` is `2`-torsion (`z = -z`). -/
theorem pairChain_two_torsion {I A X V R : Type} [TopologicalSpace X] [TopologicalSpace V]
    [CommRing R] {Y : MFSet I} {T : Set X} {U : Set V}
    (M : MFPairModel Y A T R) (O : MFPairModel Y A U R)
    (f : C(X, V)) (g : M.C ⟶ O.C) (hg : M.Induced O f g)
    (hne : ¬ ∀ a b : A, (@LT.lt A M.horiz.indexOrder.toLT a b ↔
      @LT.lt A O.horiz.indexOrder.toLT a b))
    (x₀ : X) (hx₀ : f x₀ ∉ U) :
    ∀ {B W : Type} [TopologicalSpace W] {S : Set W} {n : ℕ}
      (z : PairChain R Y B W S n), z = -z := by
  obtain ⟨a, b, hab1, hba2⟩ := exists_inverted_pair M.horiz.indexOrder O.horiz.indexOrder hne
  have hab_ne : a ≠ b := by letI := M.horiz.indexOrder; exact ne_of_lt hab1
  have hba_ne : b ≠ a := hab_ne.symm
  let k₀ : A →₀ ℕ := Finsupp.single a 1 + Finsupp.single b 2
  let k₁ : A →₀ ℕ := Finsupp.single a 1 + Finsupp.single b 1
  have hk₀_a : k₀ a = 1 := by simp [k₀, hab_ne, hba_ne]
  have hk₀_b : k₀ b = 2 := by simp [k₀, hab_ne, hba_ne]
  have hk₀_supp : k₀.support = {a, b} := by
    ext c
    simp only [Finsupp.mem_support_iff, Finset.mem_insert, Finset.mem_singleton, k₀,
      Finsupp.add_apply, Finsupp.single_apply]
    by_cases hca : c = a
    · subst hca; simp [hab_ne, hba_ne]
    · by_cases hcb : c = b
      · subst hcb; simp [hab_ne, hba_ne]
      · simp [hca, hcb, Ne.symm hca, Ne.symm hcb]
  have hk₀_sum : k₀.sum (fun _ m => m) = 3 := by
    rw [Finsupp.sum_add_index (by simp) (by simp)]
    simp [Finsupp.sum_single_index]
  have hk₁_sum : k₁.sum (fun _ m => m) = 2 := by
    rw [Finsupp.sum_add_index (by simp) (by simp)]
    simp [Finsupp.sum_single_index]
  have hdec_b : augDec k₀ b = k₁ := by
    ext c
    by_cases hcb : c = b
    · subst hcb; rw [augDec_same, hk₀_b]; simp [k₁, hab_ne, hba_ne]
    · rw [augDec_other _ hcb]; simp [k₀, k₁, hcb, Ne.symm hcb]
  have hdec_a_ne : augDec k₀ a ≠ k₁ := by
    intro h
    have := DFunLike.congr_fun h a
    rw [augDec_same, hk₀_a] at this
    simp [k₁, hab_ne, hba_ne] at this
  have hor : ∀ (i : I) (_ : Y.toFaceIndex.cell i) (r : R)
      (o : OrMod (Y.toFaceIndex.obj i).carrier),
      (r ⊗ₜ[ℤ] o : R ⊗[ℤ] OrMod (Y.toFaceIndex.obj i).carrier) = -(r ⊗ₜ[ℤ] o) := by
    intro i xi r o
    let d := (Y.toFaceIndex.obj i).topDim
    let gen₀X : AugmentedGen Y A X := ⟨i, k₀, fun _ => x₀, continuous_const⟩
    let gen₀V : AugmentedGen Y A V := ⟨i, k₀, fun _ => f x₀, continuous_const⟩
    let gen₁V : AugmentedGen Y A V := ⟨i, k₁, fun _ => f x₀, continuous_const⟩
    have hdeg₁V : AugmentedGen.degree Y A gen₁V = d + 2 := by
      show d + k₁.sum (fun _ m => m) = d + 2; rw [hk₁_sum]
    let gen₁N : AugmentedGenN Y A V (d + 2) := ⟨gen₁V, hdeg₁V⟩
    have hpt := congrArg (fun h => O.rep (d + 2) (h.hom ((M.rep (d + 3)).symm
      (r ⊗ₜ[ℤ] (mfPairSupported Y A T (d + 3)).mkQ (augGen (d + 3) gen₀X o)))))
      (g.comm (d + 3) (d + 2))
    have h1 : O.rep (d + 2) ((g.f (d + 2)).hom ((M.C.d (d + 3) (d + 2)).hom
        ((M.rep (d + 3)).symm (r ⊗ₜ[ℤ] (mfPairSupported Y A T (d + 3)).mkQ
          (augGen (d + 3) gen₀X o))))) =
        r ⊗ₜ[ℤ] (mfPairSupported Y A U (d + 2)).mkQ
          (mfPostcompose Y A f (d + 2) (augmentedTotalDiff M.horiz (d + 2)
            (augGen (d + 3) gen₀X o))) := by
      have hmd' : (M.C.d (d + 3) (d + 2)).hom ((M.rep (d + 3)).symm
            (r ⊗ₜ[ℤ] (mfPairSupported Y A T (d + 3)).mkQ (augGen (d + 3) gen₀X o))) =
          (M.rep (d + 2)).symm (r ⊗ₜ[ℤ] (mfPairSupported Y A T (d + 2)).mkQ
            (augmentedTotalDiff M.horiz (d + 2) (augGen (d + 3) gen₀X o))) :=
        (M.rep (d + 2)).injective (by
          rw [LinearEquiv.apply_symm_apply]; exact M.differential (d + 2) r _)
      rw [hmd', hg (d + 2)]
    have h2 : O.rep (d + 2) ((O.C.d (d + 3) (d + 2)).hom ((g.f (d + 3)).hom
        ((M.rep (d + 3)).symm (r ⊗ₜ[ℤ] (mfPairSupported Y A T (d + 3)).mkQ
          (augGen (d + 3) gen₀X o))))) =
        r ⊗ₜ[ℤ] (mfPairSupported Y A U (d + 2)).mkQ
          (augmentedTotalDiff O.horiz (d + 2) (mfPostcompose Y A f (d + 3)
            (augGen (d + 3) gen₀X o))) := by
      have hgf : (g.f (d + 3)).hom ((M.rep (d + 3)).symm
            (r ⊗ₜ[ℤ] (mfPairSupported Y A T (d + 3)).mkQ (augGen (d + 3) gen₀X o))) =
          (O.rep (d + 3)).symm (r ⊗ₜ[ℤ] (mfPairSupported Y A U (d + 3)).mkQ
            (mfPostcompose Y A f (d + 3) (augGen (d + 3) gen₀X o))) :=
        (O.rep (d + 3)).injective (by
          rw [LinearEquiv.apply_symm_apply]; exact hg (d + 3) _ _)
      rw [hgf, O.differential (d + 2)]
    have heq : r ⊗ₜ[ℤ] (mfPairSupported Y A U (d + 2)).mkQ
          (@augmentedHorizDiff I Y A M.horiz.indexOrder V _ (d + 2) (augGen (d + 3) gen₀V o)) =
        r ⊗ₜ[ℤ] (mfPairSupported Y A U (d + 2)).mkQ
          (@augmentedHorizDiff I Y A O.horiz.indexOrder V _ (d + 2) (augGen (d + 3) gen₀V o)) := by
      have hraw : r ⊗ₜ[ℤ] (mfPairSupported Y A U (d + 2)).mkQ
            (mfPostcompose Y A f (d + 2) (augmentedTotalDiff M.horiz (d + 2)
              (augGen (d + 3) gen₀X o))) =
          r ⊗ₜ[ℤ] (mfPairSupported Y A U (d + 2)).mkQ
            (augmentedTotalDiff O.horiz (d + 2) (mfPostcompose Y A f (d + 3)
              (augGen (d + 3) gen₀X o))) := h1.symm.trans (hpt.symm.trans h2)
      unfold augmentedTotalDiff at hraw
      rw [M.horiz.d_eq, O.horiz.d_eq, LinearMap.add_apply, LinearMap.add_apply,
        map_add, post_augmentedDiff,
        @post_augmentedHorizDiff I A X V _ _ M.horiz.indexOrder Y f (d + 2),
        post_augGen, map_add, map_add, TensorProduct.tmul_add, TensorProduct.tmul_add] at hraw
      exact add_left_cancel hraw
    let proj : augmentedChain Y A V (d + 2) →ₗ[ℤ] OrMod (Y.toFaceIndex.obj i).carrier :=
      DirectSum.component ℤ (AugmentedGenN Y A V (d + 2))
        (fun z => AugmentedOr Y A V z.1) gen₁N
    have hproj_supp : mfPairSupported Y A U (d + 2) ≤ LinearMap.ker proj := by
      rw [mfPairSupported, Submodule.span_le]
      rintro _ ⟨q, a', hq, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker]
      have hne_q : q ≠ gen₁N := by
        intro heq_q
        have hmem : f x₀ ∈ Set.range q.1.f := by
          rw [heq_q]; exact ⟨(xi, fun c => simplexPt (k₁ c)), rfl⟩
        exact hx₀ (hq hmem)
      exact lof_component_ne (M := fun z => AugmentedOr Y A V z.1) hne_q.symm a'
    let projQ : PairChain R Y A V U (d + 2) →ₗ[R]
        R ⊗[ℤ] OrMod (Y.toFaceIndex.obj i).carrier :=
      LinearMap.baseChange R ((mfPairSupported Y A U (d + 2)).liftQ proj hproj_supp)
    have heval : ∀ (ord : LinearOrder A),
        proj (@augmentedHorizDiff I Y A ord V _ (d + 2) (augGen (d + 3) gen₀V o)) =
          ((-1 : ℤ) ^ (d + if @LT.lt A ord.toLT a b then 1 else 0)) • o := by
      intro ord
      letI : LinearOrder A := ord
      rw [augmentedHorizDiff_augGen (n := d + 2) (g := gen₀V) (x := o)]
      dsimp only [gen₀V]
      have hk₀_supp' : k₀.support = {a, b} := by
        ext c; simp [hk₀_supp]
      rw [hk₀_supp', Finset.sum_pair hab_ne, map_add, map_sum, map_sum]
      have hA_zero : (∑ j : Fin (k₀ a + 1),
          proj (if ha : 0 < k₀ a then hsign Y i k₀ a j.val •
            augGen (d + 2) (hface ⟨i, k₀, fun _ => f x₀, continuous_const⟩ a ha j) o else 0)) = 0 := by
        refine Finset.sum_eq_zero fun j _ => ?_
        split_ifs with ha
        · rw [map_smul, augGen_of_degree (by
            show d + (augDec k₀ a).sum (fun _ m => m) = d + 2
            have := augDec_sum k₀ a ha; omega)]
          have hne_g : (⟨hface ⟨i, k₀, fun _ => f x₀, continuous_const⟩ a ha j, by
              show d + (augDec k₀ a).sum (fun _ m => m) = d + 2
              have := augDec_sum k₀ a ha; omega⟩ : AugmentedGenN Y A V (d + 2)) ≠ gen₁N := by
            intro h
            exact hdec_a_ne (congrArg (fun z : AugmentedGenN Y A V (d + 2) => z.1.k) h)
          dsimp only [proj]
          rw [lof_component_ne hne_g.symm, smul_zero]
        · rw [map_zero]
      rw [hA_zero, zero_add]
      have hb_pos : 0 < k₀ b := by rw [hk₀_b]; omega
      have hB_term : ∀ j : Fin (k₀ b + 1),
          proj (if hb : 0 < k₀ b then hsign Y i k₀ b j.val •
            augGen (d + 2) (hface ⟨i, k₀, fun _ => f x₀, continuous_const⟩ b hb j) o else 0) =
          ((-1 : ℤ) ^ (d + (if @LT.lt A ord.toLT a b then 1 else 0) + j.val)) • o := by
        intro j
        rw [dif_pos hb_pos, map_smul]
        have hgen_eq : proj (augGen (d + 2)
            (hface ⟨i, k₀, fun _ => f x₀, continuous_const⟩ b hb_pos j) o) = o := by
          rw [augGen_of_degree (by
            show d + (augDec k₀ b).sum (fun _ m => m) = d + 2
            rw [hdec_b, hk₁_sum])]
          have hsub : (⟨hface ⟨i, k₀, fun _ => f x₀, continuous_const⟩ b hb_pos j, by
              show d + (augDec k₀ b).sum (fun _ m => m) = d + 2
              rw [hdec_b, hk₁_sum]⟩ : AugmentedGenN Y A V (d + 2)) = gen₁N := by
            apply Subtype.ext
            unfold hface; dsimp only [gen₁V]
            refine (AugmentedGen.mk.injEq ..).mpr ⟨rfl, hdec_b, ?_⟩
            exact Function.hfunext (by rw [hdec_b]) (fun _ _ _ => HEq.rfl)
          dsimp only [proj]
          rw [DirectSum.component.of, dif_pos hsub]
          have hrec : ∀ (g₁ g₂ : AugmentedGenN Y A V (d + 2)) (hg : g₁ = g₂)
              (x : AugmentedOr Y A V g₁.1),
              HEq (Eq.recOn (motive := fun z _ => AugmentedOr Y A V z.1) hg x) x := by
            rintro _ _ rfl _; rfl
          exact eq_of_heq (hrec _ _ hsub o)
        rw [hgen_eq]
        congr 1
        show (-1 : ℤ) ^ (d + (k₀.support.filter fun c => c < b).sum (fun c => k₀ c) + j.val) = _
        have hfilt : (k₀.support.filter fun c => c < b).sum (fun c => k₀ c) =
            if a < b then 1 else 0 := by
          rw [hk₀_supp', Finset.filter_insert, Finset.filter_singleton, if_neg (lt_irrefl b)]
          split_ifs <;> simp [hk₀_a]
        rw [hfilt]
      simp_rw [hB_term]
      have hfin : ∀ (m : ℕ) (_ : m = 2),
          (∑ j : Fin (m + 1),
            ((-1 : ℤ) ^ (d + (if @LT.lt A ord.toLT a b then 1 else 0) + j.val)) • o) =
          ((-1 : ℤ) ^ (d + if @LT.lt A ord.toLT a b then 1 else 0)) • o := by
        rintro _ rfl
        change (∑ j : Fin 3,
          ((-1 : ℤ) ^ (d + (if @LT.lt A ord.toLT a b then 1 else 0) + j.val)) • o) = _
        simp only [Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two, add_zero,
          pow_succ, mul_neg_one, neg_neg, neg_smul, add_neg_cancel, zero_add]
      exact hfin (k₀ b) hk₀_b
    have hproj_eq := congrArg projQ heq
    change r ⊗ₜ[ℤ] proj (@augmentedHorizDiff I Y A M.horiz.indexOrder V _ (d + 2)
        (augGen (d + 3) gen₀V o)) =
      r ⊗ₜ[ℤ] proj (@augmentedHorizDiff I Y A O.horiz.indexOrder V _ (d + 2)
        (augGen (d + 3) gen₀V o)) at hproj_eq
    rw [heval M.horiz.indexOrder, heval O.horiz.indexOrder, if_pos hab1,
      if_neg (by letI := O.horiz.indexOrder; exact lt_asymm hba2), add_zero,
      TensorProduct.tmul_smul, TensorProduct.tmul_smul] at hproj_eq
    have hmul := congrArg (fun z : R ⊗[ℤ] OrMod (Y.toFaceIndex.obj i).carrier =>
      ((-1 : ℤ) ^ d) • z) hproj_eq
    simp only [smul_smul, ← pow_add] at hmul
    have hL : (-1 : ℤ) ^ (d + (d + 1)) = -1 := by
      have : d + (d + 1) = 2 * d + 1 := by omega
      rw [this, pow_add, pow_mul, neg_one_sq, one_pow, pow_one, one_mul]
    have hR : (-1 : ℤ) ^ (d + d) = 1 := by
      have : d + d = 2 * d := by omega
      rw [this, pow_mul, neg_one_sq, one_pow]
    rw [hL, hR, neg_one_zsmul, one_zsmul] at hmul
    exact hmul.symm
  intro B W _ S n z
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => rw [neg_add, ← hx, ← hy]
  | tmul r q =>
    obtain ⟨c, rfl⟩ := (mfPairSupported Y B S n).mkQ_surjective q
    induction c using DirectSum.induction_on with
    | H_zero => simp
    | H_plus x y hx hy =>
      rw [map_add, TensorProduct.tmul_add, neg_add, ← hx, ← hy]
    | H_basic gen o =>
      by_cases hne_cell : Nonempty (Y.toFaceIndex.cell gen.1.i)
      · obtain ⟨xi⟩ := hne_cell
        let pushOr : R ⊗[ℤ] OrMod (Y.toFaceIndex.obj gen.1.i).carrier →ₗ[R]
            PairChain R Y B W S n :=
          LinearMap.baseChange R ((mfPairSupported Y B S n).mkQ.comp
            (DirectSum.lof ℤ (AugmentedGenN Y B W n) (fun z => AugmentedOr Y B W z.1) gen))
        have h := congrArg pushOr (hor gen.1.i xi r o)
        simpa only [pushOr, LinearMap.baseChange_tmul, LinearMap.comp_apply, map_neg] using h
      · have hemp : IsEmpty (Y.toFaceIndex.cell gen.1.i) := not_nonempty_iff.mp hne_cell
        have hsub : Set.range gen.1.f ⊆ S := by
          rintro _ ⟨⟨x, _⟩, _⟩; exact hemp.elim x
        have hmem : DirectSum.lof ℤ (AugmentedGenN Y B W n)
            (fun z => AugmentedOr Y B W z.1) gen o ∈ mfPairSupported Y B S n :=
          Submodule.subset_span ⟨gen, o, hsub, rfl⟩
        rw [DirectSum.lof_eq_of] at hmem
        rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero _).2 hmem,
          TensorProduct.tmul_zero, neg_zero]

end ImplicitAtlas.Full.EQ.MFLocalPushStep
end

import ImplicitAtlas.Specs.Full.HA.RelativeShuffle

/-!
# A generic affine shuffle simplex through the origin

Pardon, Remark 4.2.2. For affine simplices in `E` and `F` containing the origin in
general position, exactly one lattice path simplex of their product passes through the
origin, so the relative shuffle product is represented by that single simplex.

The barycentric coordinates of the origin are the two projections of the barycentre of
`Δ[p+q]` along the path which first makes all `q` vertical steps and then all `p`
horizontal steps.
-/

open CategoryTheory
noncomputable section

namespace ImplicitAtlas.Full.HA

set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 1000000

namespace GenericShuffle

/-- The lattice path which goes all the way up first and then all the way right. -/
def upRightPath (p q : ℕ) : LatticePath p q where
  pos k := (⟨k.val - q, by have := k.isLt; omega⟩, ⟨min k.val q, by omega⟩)
  start := by
    refine Prod.ext (Fin.ext ?_) (Fin.ext ?_)
    · show 0 - q = 0
      omega
    · show min 0 q = 0
      omega
  stop := by
    refine Prod.ext (Fin.ext ?_) (Fin.ext ?_)
    · show p + q - q = p
      omega
    · show min (p + q) q = q
      omega
  step k := by
    rcases lt_or_ge k.val q with h | h
    · refine Or.inr ⟨?_, ?_⟩
      · show (k.val + 1) - q = k.val - q
        omega
      · show min (k.val + 1) q = min k.val q + 1
        omega
    · refine Or.inl ⟨?_, ?_⟩
      · show (k.val + 1) - q = k.val - q + 1
        omega
      · show min (k.val + 1) q = min k.val q
        omega

theorem upRightPath_fst (p q : ℕ) (k : Fin (p + q + 1)) :
    ((upRightPath p q).pos k).1.val = k.val - q := rfl

theorem upRightPath_snd (p q : ℕ) (k : Fin (p + q + 1)) :
    ((upRightPath p q).pos k).2.val = min k.val q := rfl

theorem latticePath_ext {p q : ℕ} {π π' : LatticePath p q} (h : ∀ k, π.pos k = π'.pos k) :
    π = π' := by
  obtain ⟨f, _, _, _⟩ := π
  obtain ⟨g, _, _, _⟩ := π'
  have : f = g := funext h
  subst this
  rfl

theorem fst_monotone {p q : ℕ} (π : LatticePath p q) :
    Monotone fun k => (π.pos k).1.val := by
  refine Fin.monotone_iff_le_succ.mpr fun i => ?_
  rcases π.step i with ⟨h, -⟩ | ⟨h, -⟩ <;> omega

theorem snd_monotone {p q : ℕ} (π : LatticePath p q) :
    Monotone fun k => (π.pos k).2.val := by
  refine Fin.monotone_iff_le_succ.mpr fun i => ?_
  rcases π.step i with ⟨-, h⟩ | ⟨-, h⟩ <;> omega

/-- The sum of a set of pushed forward barycentric coordinates. -/
theorem sum_pathBary_filter {p q r : ℕ} (π : LatticePath p q)
    (w : Fin (p + q + 1) → Fin (r + 1)) (u : stdSimplex (p + q))
    (P : Fin (r + 1) → Prop) [DecidablePred P] :
    ∑ i ∈ Finset.univ.filter P, pathBary π w i u =
      ∑ k ∈ Finset.univ.filter (fun k => P (w k)), u.val k := by
  unfold pathBary
  rw [Finset.sum_comm, Finset.sum_filter (fun k => P (w k))]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.mul_sum, Finset.sum_ite_eq]
  by_cases h : P (w k)
  · simp [h]
  · simp [h]

/-- The barycentre of the standard simplex. -/
def barycentre (n : ℕ) : stdSimplex n :=
  ⟨fun _ => ((n + 1 : ℕ) : NNReal)⁻¹, by
    have h : ((n + 1 : ℕ) : NNReal) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    show ∑ _k : Fin (n + 1), ((n + 1 : ℕ) : NNReal)⁻¹ = 1
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_inv_cancel₀ h]⟩

theorem barycentre_ne_zero (n : ℕ) (k : Fin (n + 1)) : (barycentre n).val k ≠ 0 :=
  inv_ne_zero (Nat.cast_ne_zero.mpr (by omega))

/-- Only the path `upRightPath` reaches the two projections of the barycentre. -/
theorem eq_upRightPath {p q : ℕ} (π : LatticePath p q) (u : stdSimplex (p + q))
    (ha : ∀ i, pathBary π (fun k => (π.pos k).1) i u =
      pathBary (upRightPath p q) (fun k => ((upRightPath p q).pos k).1) i (barycentre (p + q)))
    (hb : ∀ j, pathBary π (fun k => (π.pos k).2) j u =
      pathBary (upRightPath p q) (fun k => ((upRightPath p q).pos k).2) j (barycentre (p + q))) :
    π = upRightPath p q := by
  set c := barycentre (p + q) with hc
  have key : ∀ n (hn : n < p + q + 1), (π.pos ⟨n, hn⟩).1.val = n - q ∧
      (π.pos ⟨n, hn⟩).2.val = min n q := by
    intro n
    induction n with
    | zero =>
      intro hn
      have h0 : π.pos ⟨0, hn⟩ = (0, 0) := π.start
      rw [h0]
      exact ⟨by simp, by simp⟩
    | succ n ih =>
      intro hn
      have hn' : n < p + q + 1 := by omega
      obtain ⟨h1, h2⟩ := ih hn'
      have hk : n < p + q := by omega
      have hcast : (⟨n, hk⟩ : Fin (p + q)).castSucc = ⟨n, hn'⟩ := rfl
      have hsucc : (⟨n, hk⟩ : Fin (p + q)).succ = ⟨n + 1, hn⟩ := rfl
      have hstep := π.step ⟨n, hk⟩
      rw [hcast, hsucc] at hstep
      rcases lt_or_ge n q with hnq | hnq
      · rcases hstep with ⟨hf, hg⟩ | ⟨hf, hg⟩
        swap
        · exact ⟨by omega, by omega⟩
        exfalso
        have hf1 : (π.pos ⟨n + 1, hn⟩).1.val = 1 := by omega
        have hf0 : (π.pos ⟨n, hn'⟩).1.val = 0 := by omega
        have hg0 : (π.pos ⟨n, hn'⟩).2.val = n := by omega
        have hp : 0 < p := by
          have := (π.pos ⟨n + 1, hn⟩).1.isLt
          omega
        have hsetf : Finset.univ.filter (fun k => (π.pos k).1 = (0 : Fin (p + 1))) =
            Finset.univ.filter (fun k : Fin (p + q + 1) => k.val ≤ n) := by
          refine Finset.filter_congr fun k _ => ?_
          rw [Fin.ext_iff, Fin.val_zero]
          constructor
          · intro h
            by_contra hcon
            have hmono := fst_monotone π (show (⟨n + 1, hn⟩ : Fin (p + q + 1)) ≤ k from
              Fin.le_def.mpr (by show n + 1 ≤ k.val; omega))
            dsimp only at hmono
            omega
          · intro h
            have hmono := fst_monotone π (show k ≤ (⟨n, hn'⟩ : Fin (p + q + 1)) from
              Fin.le_def.mpr h)
            dsimp only at hmono
            omega
        have hsetf₀ : Finset.univ.filter
              (fun k => ((upRightPath p q).pos k).1 = (0 : Fin (p + 1))) =
            Finset.univ.filter (fun k : Fin (p + q + 1) => k.val ≤ q) := by
          refine Finset.filter_congr fun k _ => ?_
          rw [Fin.ext_iff, Fin.val_zero, upRightPath_fst]
          omega
        have hsetg₀ : Finset.univ.filter
              (fun k => (((upRightPath p q).pos k).2).val ≤ n) =
            Finset.univ.filter (fun k : Fin (p + q + 1) => k.val ≤ n) := by
          refine Finset.filter_congr fun k _ => ?_
          rw [upRightPath_snd]
          omega
        have hA : ∑ k ∈ Finset.univ.filter (fun k : Fin (p + q + 1) => k.val ≤ n), u.val k =
            ∑ k ∈ Finset.univ.filter (fun k : Fin (p + q + 1) => k.val ≤ q), c.val k := by
          have h := Finset.sum_congr rfl
            (fun i (_ : i ∈ Finset.univ.filter (fun i : Fin (p + 1) => i = 0)) => ha i)
          rw [sum_pathBary_filter π _ u (fun i => i = 0),
            sum_pathBary_filter (upRightPath p q) _ c (fun i => i = 0), hsetf, hsetf₀] at h
          exact h
        have hB : ∑ k ∈ Finset.univ.filter (fun k => ((π.pos k).2).val ≤ n), u.val k =
            ∑ k ∈ Finset.univ.filter (fun k : Fin (p + q + 1) => k.val ≤ n), c.val k := by
          have h := Finset.sum_congr rfl
            (fun j (_ : j ∈ Finset.univ.filter (fun j : Fin (q + 1) => j.val ≤ n)) => hb j)
          rw [sum_pathBary_filter π _ u (fun j => j.val ≤ n),
            sum_pathBary_filter (upRightPath p q) _ c (fun j => j.val ≤ n), hsetg₀] at h
          exact h
        have hle : ∑ k ∈ Finset.univ.filter (fun k : Fin (p + q + 1) => k.val ≤ n), u.val k ≤
            ∑ k ∈ Finset.univ.filter (fun k => ((π.pos k).2).val ≤ n), u.val k := by
          refine Finset.sum_le_sum_of_subset fun k hk' => ?_
          rw [Finset.mem_filter] at hk' ⊢
          refine ⟨hk'.1, ?_⟩
          have hmono := snd_monotone π (show k ≤ (⟨n, hn'⟩ : Fin (p + q + 1)) from
            Fin.le_def.mpr hk'.2)
          dsimp only at hmono
          omega
        have hlt : ∑ k ∈ Finset.univ.filter (fun k : Fin (p + q + 1) => k.val ≤ n), c.val k <
            ∑ k ∈ Finset.univ.filter (fun k : Fin (p + q + 1) => k.val ≤ q), c.val k := by
          have hq : q < p + q + 1 := by omega
          refine Finset.sum_lt_sum_of_subset (i := ⟨q, hq⟩) (fun k hk' => ?_)
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_refl q⟩) (fun h => ?_)
            (pos_iff_ne_zero.mpr (barycentre_ne_zero _ _)) (fun _ _ _ => zero_le _)
          · rw [Finset.mem_filter] at hk' ⊢
            exact ⟨hk'.1, by omega⟩
          · have := (Finset.mem_filter.mp h).2
            change q ≤ n at this
            omega
        rw [hA] at hle
        rw [hB] at hle
        exact absurd hlt (not_lt.mpr hle)
      · rcases hstep with ⟨hf, hg⟩ | ⟨hf, hg⟩
        · exact ⟨by omega, by omega⟩
        · have := (π.pos ⟨n + 1, hn⟩).2.isLt
          omega
  refine latticePath_ext fun k => Prod.ext (Fin.ext ?_) (Fin.ext ?_)
  · exact (key k.val k.isLt).1
  · exact (key k.val k.isLt).2

/-- An affine frame of a `p`-dimensional space in which the origin has prescribed
barycentric coordinates. -/
theorem exists_affine_frame (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (p : ℕ) (hp : Module.finrank ℝ E = p) (a : stdSimplex p) :
    ∃ v : Fin (p + 1) → E, AffineIndependent ℝ v ∧
      ∀ x : stdSimplex p,
        ∑ i : Fin (p + 1), ((x.val i : NNReal) : ℝ) • v i = 0 ↔
          ∀ i : Fin (p + 1), x.val i = a.val i := by
  let e : Basis (Fin p) ℝ E := Module.finBasisOfFinrankEq ℝ E hp
  let v₀ : Fin (p + 1) → E := Fin.cons 0 e
  let z : E := ∑ i : Fin (p + 1), ((a.val i : NNReal) : ℝ) • v₀ i
  let v : Fin (p + 1) → E := fun i => v₀ i - z
  have hsum : ∀ y : stdSimplex p, ∑ i : Fin (p + 1), ((y.val i : NNReal) : ℝ) = 1 := fun y => by
    rw [← NNReal.coe_sum, show ∑ i : Fin (p + 1), y.val i = 1 from y.2, NNReal.coe_one]
  have h₀ : ∀ g : Fin (p + 1) → ℝ, ∑ i, g i = 0 → ∑ i, g i • v₀ i = 0 → ∀ i, g i = 0 := by
    intro g hg hgv
    have hs : ∑ i : Fin p, g i.succ • e i = 0 := by
      rw [Fin.sum_univ_succ] at hgv
      simpa [v₀] using hgv
    have hsucc : ∀ i : Fin p, g i.succ = 0 :=
      Fintype.linearIndependent_iff.mp e.linearIndependent (fun i => g i.succ) hs
    intro i
    refine Fin.cases ?_ (fun i => hsucc i) i
    rw [Fin.sum_univ_succ] at hg
    simpa [hsucc] using hg
  have hv : ∀ g : Fin (p + 1) → ℝ, ∑ i, g i = 0 → ∑ i, g i • v i = ∑ i, g i • v₀ i := by
    intro g hg
    simp only [v, smul_sub]
    rw [Finset.sum_sub_distrib, ← Finset.sum_smul, hg, zero_smul, sub_zero]
  have haff : ∀ g : Fin (p + 1) → ℝ, ∑ i, g i = 0 → ∑ i, g i • v i = 0 → ∀ i, g i = 0 :=
    fun g hg hgv => h₀ g hg ((hv g hg).symm.trans hgv)
  have ha0 : ∑ i : Fin (p + 1), ((a.val i : NNReal) : ℝ) • v i = 0 := by
    simp only [v, smul_sub]
    rw [Finset.sum_sub_distrib, ← Finset.sum_smul, hsum a, one_smul]
    exact sub_self z
  refine ⟨v, ?_, fun x => ⟨fun hx (i : Fin (p + 1)) => ?_, fun hx => ?_⟩⟩
  · refine affineIndependent_iff.mpr fun s g hg hgv i hi => ?_
    have h := haff (fun j => if j ∈ s then g j else 0)
      (by rwa [Finset.sum_ite_mem, Finset.univ_inter])
      (by
        simp only [ite_smul, zero_smul]
        rwa [Finset.sum_ite_mem, Finset.univ_inter]) i
    simpa [hi] using h
  · have h := haff (fun i : Fin (p + 1) => ((x.val i : NNReal) : ℝ) - ((a.val i : NNReal) : ℝ))
      (by rw [Finset.sum_sub_distrib, hsum x, hsum a, sub_self])
      (by
        simp only [sub_smul]
        rw [Finset.sum_sub_distrib, hx, ha0, sub_zero]) i
    exact NNReal.coe_injective (sub_eq_zero.mp h)
  · simp only [hx]
    exact ha0

/-- The affine singular simplex with the given vertices. -/
def affineSimplex {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {p : ℕ}
    (v : Fin (p + 1) → E) : C(stdSimplex p, E) :=
  ⟨fun u => ∑ i, ((u.val i : NNReal) : ℝ) • v i,
    continuous_finset_sum _ fun i _ =>
      (NNReal.continuous_coe.comp ((continuous_apply i).comp continuous_subtype_val)).smul
        continuous_const⟩

theorem sum_pathBary_smul {M : Type} [AddCommGroup M] [Module ℝ M] {p q r : ℕ}
    (π : LatticePath p q) (w : Fin (p + q + 1) → Fin (r + 1)) (u : stdSimplex (p + q))
    (v : Fin (r + 1) → M) :
    ∑ i, ((pathBary π w i u : NNReal) : ℝ) • v i =
      ∑ k, ((u.val k : NNReal) : ℝ) • v (w k) := by
  unfold pathBary
  simp only [NNReal.coe_sum, Finset.sum_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_eq_single (w k)]
  · simp
  · intro i _ hi
    simp [Ne.symm hi]
  · exact fun h => absurd (Finset.mem_univ _) h

/-- Every pushed forward coordinate of the barycentre is nonzero. -/
theorem pathBary_barycentre_ne_zero {p q r : ℕ} (π : LatticePath p q)
    (w : Fin (p + q + 1) → Fin (r + 1)) (i : Fin (r + 1)) (k : Fin (p + q + 1))
    (hk : w k = i) : pathBary π w i (barycentre (p + q)) ≠ 0 := by
  intro h
  have h' := (Finset.sum_eq_zero_iff.mp h) k (Finset.mem_univ _)
  rw [if_pos hk, mul_one] at h'
  exact barycentre_ne_zero _ _ h'

theorem exists_upRight_fst (p q : ℕ) (i : Fin (p + 1)) :
    ∃ k, ((upRightPath p q).pos k).1 = i := by
  have := i.isLt
  rcases Nat.eq_zero_or_pos i.val with h | h
  · refine ⟨⟨0, by omega⟩, Fin.ext ?_⟩
    show 0 - q = i.val
    omega
  · refine ⟨⟨q + i.val, by omega⟩, Fin.ext ?_⟩
    rw [upRightPath_fst]
    show q + i.val - q = i.val
    omega

theorem exists_upRight_snd (p q : ℕ) (j : Fin (q + 1)) :
    ∃ k, ((upRightPath p q).pos k).2 = j := by
  have := j.isLt
  refine ⟨⟨j.val, by omega⟩, Fin.ext ?_⟩
  rw [upRightPath_snd]
  show min j.val q = j.val
  omega

/-- The vertices of the distinguished path simplex are affinely independent. -/
theorem affineIndependent_upRight {E F : Type} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] {p q : ℕ} (v : Fin (p + 1) → E) (w : Fin (q + 1) → F)
    (hv : AffineIndependent ℝ v) (hw : AffineIndependent ℝ w) :
    AffineIndependent ℝ fun k : Fin (p + q + 1) =>
      (v ((upRightPath p q).pos k).1, w ((upRightPath p q).pos k).2) := by
  refine affineIndependent_iff.mpr fun s g hg hgv => ?_
  set g' : Fin (p + q + 1) → ℝ := fun k => if k ∈ s then g k else 0 with hg'
  have hg0 : ∑ k, g' k = 0 := by
    rwa [hg', Finset.sum_ite_mem, Finset.univ_inter]
  have hgv0 : ∑ k, g' k •
      (v ((upRightPath p q).pos k).1, w ((upRightPath p q).pos k).2) = 0 := by
    simp only [hg', ite_smul, zero_smul]
    rwa [Finset.sum_ite_mem, Finset.univ_inter]
  have push : ∀ {r : ℕ} {M : Type} [AddCommGroup M] [Module ℝ M]
      (x : Fin (r + 1) → M) (_ : AffineIndependent ℝ x) (f : Fin (p + q + 1) → Fin (r + 1))
      (_ : ∑ k, g' k • x (f k) = 0) (i : Fin (r + 1)),
      ∑ k ∈ Finset.univ.filter (fun k => f k = i), g' k = 0 := by
    intro r M _ _ x hx f hf i
    refine affineIndependent_iff.mp hx Finset.univ
      (fun i => ∑ k ∈ Finset.univ.filter (fun k => f k = i), g' k) ?_ ?_ i (Finset.mem_univ _)
    · rw [Finset.sum_fiberwise]
      exact hg0
    · rw [← hf, ← Finset.sum_fiberwise Finset.univ f]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_smul]
      exact Finset.sum_congr rfl fun k hk => by rw [(Finset.mem_filter.mp hk).2]
  have h1 := push v hv (fun k => ((upRightPath p q).pos k).1) (by
    have := congrArg Prod.fst hgv0
    simpa only [Prod.fst_sum, Prod.smul_fst, Prod.fst_zero] using this)
  have h2 := push w hw (fun k => ((upRightPath p q).pos k).2) (by
    have := congrArg Prod.snd hgv0
    simpa only [Prod.snd_sum, Prod.smul_snd, Prod.snd_zero] using this)
  have hlow : ∀ k : Fin (p + q + 1), k.val < q → g' k = 0 := by
    intro k hk
    have h := h2 ⟨k.val, by omega⟩
    have hs : Finset.univ.filter
        (fun l => ((upRightPath p q).pos l).2 = (⟨k.val, by omega⟩ : Fin (q + 1))) = {k} := by
      ext l
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        Fin.ext_iff, upRightPath_snd]
      omega
    rwa [hs, Finset.sum_singleton] at h
  have hhigh : ∀ k : Fin (p + q + 1), q < k.val → g' k = 0 := by
    intro k hk
    have := k.isLt
    have h := h1 ⟨k.val - q, by omega⟩
    have hs : Finset.univ.filter
        (fun l => ((upRightPath p q).pos l).1 = (⟨k.val - q, by omega⟩ : Fin (p + 1))) = {k} := by
      ext l
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        Fin.ext_iff, upRightPath_fst]
      omega
    rwa [hs, Finset.sum_singleton] at h
  have hall : ∀ k, g' k = 0 := by
    intro k
    rcases lt_trichotomy k.val q with h | h | h
    · exact hlow k h
    · have h0 := hg0
      rw [Finset.sum_eq_single k] at h0
      · exact h0
      · intro l _ hl
        rcases lt_trichotomy l.val q with h' | h' | h'
        · exact hlow l h'
        · exact absurd (Fin.ext (h'.trans h.symm)) hl
        · exact hhigh l h'
      · exact fun h => absurd (Finset.mem_univ _) h
    · exact hhigh k h
  intro k hk
  have := hall k
  simpa only [hg', if_pos hk] using this

end GenericShuffle

open GenericShuffle

/-- Pardon Remark 4.2.2: in general position exactly one lattice path simplex of the
product of two affine simplices through the origin passes through the origin. -/
theorem genericShuffleSimplex :
  ∀ (R : Type) [CommRing R] (E F : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (p q : ℕ) (_ : Module.finrank ℝ E = p) (_ : Module.finrank ℝ F = q),
    ∃ (v : Fin (p+1) → E) (w : Fin (q+1) → F) (σ : C(stdSimplex p, E)) (τ : C(stdSimplex q, F))
      (a : stdSimplex p) (b : stdSimplex q) (π : LatticePath p q) (c : stdSimplex (p+q)),
      AffineIndependent ℝ v ∧ AffineIndependent ℝ w ∧
      (∀ u : stdSimplex p, σ u = ∑ i, ((u.val i : NNReal) : ℝ) • v i) ∧
      (∀ u : stdSimplex q, τ u = ∑ i, ((u.val i : NNReal) : ℝ) • w i) ∧
      (∀ i, a.val i ≠ 0) ∧ σ a = 0 ∧ (∀ i, b.val i ≠ 0) ∧ τ b = 0 ∧
      (∀ i, c.val i ≠ 0) ∧ shuffleSimplex π σ τ c = 0 ∧
      AffineIndependent ℝ (fun k : Fin (p+q+1) => (v (π.pos k).1, w (π.pos k).2)) ∧
      (∀ u : stdSimplex (p+q), shuffleSimplex π σ τ u =
        ∑ k : Fin (p+q+1), ((u.val k : NNReal) : ℝ) • (v (π.pos k).1, w (π.pos k).2)) ∧
      relativeShuffle R ({0}ᶜ : Set E) ({0}ᶜ : Set F) p q
          (((singularPairProj R ({0}ᶜ : Set E)).f p).hom' (Finsupp.single σ (1 : R)))
          (((singularPairProj R ({0}ᶜ : Set F)).f q).hom' (Finsupp.single τ (1 : R))) =
        (-1 : R) ^ (p*q + π.invCount) •
          ((singularPairProj R (relativeShuffleSet ({0}ᶜ : Set E) ({0}ᶜ : Set F))).f (p+q)).hom'
            (Finsupp.single (shuffleSimplex π σ τ) (1 : R)) := by
  intro R _ E F _ _ _ _ _ _ p q hp hq
  let π₀ := upRightPath p q
  let c := barycentre (p + q)
  let a : stdSimplex p := (pathSimplex π₀ c).1
  let b : stdSimplex q := (pathSimplex π₀ c).2
  obtain ⟨v, hv, hv0⟩ := exists_affine_frame E p hp a
  obtain ⟨w, hw, hw0⟩ := exists_affine_frame F q hq b
  let σ := affineSimplex v
  let τ := affineSimplex w
  have hσa : σ a = 0 := (hv0 a).2 fun _ => rfl
  have hτb : τ b = 0 := (hw0 b).2 fun _ => rfl
  have hc0 : shuffleSimplex π₀ σ τ c = 0 := Prod.ext hσa hτb
  refine ⟨v, w, σ, τ, a, b, π₀, c, hv, hw, fun _ => rfl, fun _ => rfl, ?_, hσa, ?_, hτb,
    barycentre_ne_zero _, hc0, affineIndependent_upRight v w hv hw, ?_, ?_⟩
  · intro i
    obtain ⟨k, hk⟩ := exists_upRight_fst p q i
    exact pathBary_barycentre_ne_zero π₀ _ i k hk
  · intro j
    obtain ⟨k, hk⟩ := exists_upRight_snd p q j
    exact pathBary_barycentre_ne_zero π₀ _ j k hk
  · intro u
    refine Prod.ext ?_ ?_
    · show ∑ i, ((pathBary π₀ (fun k => (π₀.pos k).1) i u : NNReal) : ℝ) • v i = _
      rw [sum_pathBary_smul, Prod.fst_sum]
      rfl
    · show ∑ j, ((pathBary π₀ (fun k => (π₀.pos k).2) j u : NNReal) : ℝ) • w j = _
      rw [sum_pathBary_smul, Prod.snd_sum]
      rfl
  · rw [relativeShuffle_apply_single, Finset.sum_eq_single π₀]
    · rw [← map_smul, Finsupp.smul_single, smul_eq_mul, one_mul, one_mul, mul_one]
    · intro π _ hπ
      refine singularPairProj_single_of_mem R _ _ _ (fun u => ?_) _
      by_contra hcon
      apply hπ
      have h1 : σ (pathSimplex π u).1 = 0 := by
        by_contra h
        exact hcon (Set.mem_union_left _ (Set.mem_prod.mpr ⟨h, Set.mem_univ _⟩))
      have h2 : τ (pathSimplex π u).2 = 0 := by
        by_contra h
        exact hcon (Set.mem_union_right _ (Set.mem_prod.mpr ⟨Set.mem_univ _, h⟩))
      exact eq_upRightPath π u ((hv0 _).1 h1) ((hw0 _).1 h2)
    · exact fun h => absurd (Finset.mem_univ _) h

end ImplicitAtlas.Full.HA

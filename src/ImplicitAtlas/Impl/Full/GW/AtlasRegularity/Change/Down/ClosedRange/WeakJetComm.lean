import ImplicitAtlas.Impl.Full.EL.SobolevChartBanach.JetAlgebra
import ImplicitAtlas.Impl.Full.EL.SobolevChartBanach.JetNorm
import ImplicitAtlas.Impl.Full.EL.SobolevChartCalculus.WeakMultiplier.Basic
import ImplicitAtlas.Specs.Full.EL.SobolevBundle
import ImplicitAtlas.Specs.Full.EL.SobolevLegality

/-!
Weak derivative commutation (`∂₁ ∂₀ = ∂₀ ∂₁`), weak-jet shifts for `∂₀` and `∂₁`,
and the Leibniz remainder decomposition for `∂_0^a ∂_1^b (m(x) * g(x))` on `EL.PlaneCoord`.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.ClosedRange

open MeasureTheory Set Filter Topology Real
open scoped ENNReal
open ImplicitAtlas.Full.EL
open ImplicitAtlas.Full.EL.Impl.SobolevChartBanach
open ImplicitAtlas.Full.EL.Impl.SobolevChartCalculus

lemma chartWeakDeriv_congr {U : Set PlaneCoord} (hU : IsOpen U) {v : PlaneCoord}
    {f f' g g' : PlaneCoord → ℝ} (h : chartWeakDeriv U v f g)
    (hf : f =ᵐ[volume.restrict U] f') (hg : g =ᵐ[volume.restrict U] g') :
    chartWeakDeriv U v f' g' := by
  have hli : ∀ {a b : PlaneCoord → ℝ}, LocallyIntegrableOn a U volume →
      a =ᵐ[volume.restrict U] b → LocallyIntegrableOn b U volume := fun ha hab =>
    (locallyIntegrableOn_iff hU.isLocallyClosed).mpr fun K hK hKc =>
      (ha.integrableOn_compact_subset hK hKc).congr_fun_ae (ae_restrict_of_ae_restrict_of_subset hK hab)
  refine ⟨hli h.1 hf, hli h.2.1 hg, fun φ hφ => ?_⟩
  have h1 : ∫ x in U, f' x * fderiv ℝ φ x v = ∫ x in U, f x * fderiv ℝ φ x v :=
    (setIntegral_congr_ae hU.measurableSet (by
      filter_upwards [(ae_restrict_iff' hU.measurableSet).mp hf] with x hx hxU
      rw [hx hxU])).symm
  have h2 : ∫ x in U, g' x * φ x = ∫ x in U, g x * φ x :=
    (setIntegral_congr_ae hU.measurableSet (by
      filter_upwards [(ae_restrict_iff' hU.measurableSet).mp hg] with x hx hxU
      rw [hx hxU])).symm
  rw [h1, h2]; exact h.2.2 φ hφ

lemma chartWeakDerivWord_ae_unique {U : Set PlaneCoord} (hU : IsOpen U)
    {w : List PlaneCoord} {f g₁ g₂ : PlaneCoord → ℝ}
    (h1 : chartWeakDerivWord U w f g₁) (h2 : chartWeakDerivWord U w f g₂) :
    g₁ =ᵐ[volume.restrict U] g₂ := by
  induction w generalizing g₁ g₂ with
  | nil => exact h1.symm.trans h2
  | cons v w ih =>
    obtain ⟨a₁, ha₁, hv₁⟩ := h1
    obtain ⟨a₂, ha₂, hv₂⟩ := h2
    have ha : a₁ =ᵐ[volume.restrict U] a₂ := ih ha₁ ha₂
    exact (chartWeakDeriv_congr hU hv₁ ha EventuallyEq.rfl).ae_unique hU hv₂

private lemma directionTest {U : Set PlaneCoord} {φ : PlaneCoord → ℝ}
    (hφ : IsChartTestFunction U φ) (v : PlaneCoord) :
    IsChartTestFunction U (fun x => fderiv ℝ φ x v) := by
  have hs : tsupport (fun x => fderiv ℝ φ x v) ⊆ tsupport φ := by
    apply closure_minimal _ isClosed_closure
    intro x hx; apply support_fderiv_subset ℝ; intro h0; exact hx (by simp [h0])
  refine ⟨fun m => ((hφ.1 (m + 1)).fderiv_right (by exact_mod_cast le_rfl)).clm_apply contDiff_const,
    hφ.2.1.of_isClosed_subset isClosed_closure hs, hs.trans hφ.2.2⟩

/-- Commutation of weak derivatives on an open set via Schwarz's symmetry for test functions. -/
lemma chartWeakDeriv_comm {U : Set PlaneCoord} (hU : IsOpen U) {v₁ v₂ : PlaneCoord}
    {f h₁ h₂ g : PlaneCoord → ℝ} (hh₁ : chartWeakDeriv U v₁ f h₁)
    (hg : chartWeakDeriv U v₂ h₁ g) (hh₂ : chartWeakDeriv U v₂ f h₂) :
    chartWeakDeriv U v₁ h₂ g := by
  refine ⟨hh₂.2.1, hg.2.1, fun φ hφ => ?_⟩
  have h1 := hh₂.2.2 _ (directionTest hφ v₁)
  have h2 := hh₁.2.2 _ (directionTest hφ v₂)
  have h3 := hg.2.2 φ hφ
  have hsymm : ∀ x : PlaneCoord,
      fderiv ℝ (fun y => fderiv ℝ φ y v₁) x v₂ = fderiv ℝ (fun y => fderiv ℝ φ y v₂) x v₁ := by
    intro x
    have hcd : ContDiff ℝ 2 φ := hφ.1 2
    have hfd_diff : DifferentiableAt ℝ (fderiv ℝ φ) x :=
      (hcd.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) x
    have hd : ∀ w : PlaneCoord,
        fderiv ℝ (fun y => fderiv ℝ φ y w) x =
          (ContinuousLinearMap.apply ℝ ℝ w).comp (fderiv ℝ (fderiv ℝ φ) x) := fun w =>
      ((ContinuousLinearMap.apply ℝ ℝ w).hasFDerivAt.comp x hfd_diff.hasFDerivAt).fderiv
    rw [hd v₁, hd v₂]
    exact (hcd.contDiffAt.isSymmSndFDerivAt (by norm_num)).eq v₂ v₁
  have hint : ∫ x in U, f x * fderiv ℝ (fun y => fderiv ℝ φ y v₁) x v₂ =
      ∫ x in U, f x * fderiv ℝ (fun y => fderiv ℝ φ y v₂) x v₁ :=
    setIntegral_congr_fun hU.measurableSet fun x _ => by rw [hsymm x]
  linarith

lemma mem_chartMultiIndices {k a b : ℕ} (h : a + b ≤ k) : (a, b) ∈ chartMultiIndices k := by
  simp only [chartMultiIndices, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  exact ⟨⟨by omega, by omega⟩, h⟩

lemma chartWeakDeriv_of_jet_d0 {U : Set PlaneCoord} (hU : IsOpen U) {k : ℕ} {p : ℝ≥0∞}
    {f : PlaneCoord → ℝ} {G : ℕ × ℕ → PlaneCoord → ℝ} (hG : HasChartWeakJet U k p f G)
    {a b : ℕ} (hab : a + b + 1 ≤ k) :
    chartWeakDeriv U (planeDir 0) (G (a, b)) (G (a + 1, b)) := by
  have h1 := (hG (a + 1, b) (mem_chartMultiIndices (by omega))).1
  have h0 := (hG (a, b) (mem_chartMultiIndices (by omega))).1
  unfold chartWeakDerivMulti chartDirectionWord at h1 h0
  rw [List.replicate_succ, List.cons_append] at h1
  obtain ⟨h, hw, hd⟩ := h1
  exact chartWeakDeriv_congr hU hd (chartWeakDerivWord_ae_unique hU hw h0) EventuallyEq.rfl

lemma chartWeakDeriv_of_jet_d1 {U : Set PlaneCoord} (hU : IsOpen U) {k : ℕ} {p : ℝ≥0∞}
    {f : PlaneCoord → ℝ} {G : ℕ × ℕ → PlaneCoord → ℝ} (hG : HasChartWeakJet U k p f G) :
    ∀ a b : ℕ, a + b + 1 ≤ k → chartWeakDeriv U (planeDir 1) (G (a, b)) (G (a, b + 1)) := by
  intro a
  induction a with
  | zero =>
    intro b hab
    have h1 := (hG (0, b + 1) (mem_chartMultiIndices (by omega))).1
    have h0 := (hG (0, b) (mem_chartMultiIndices (by omega))).1
    unfold chartWeakDerivMulti chartDirectionWord at h1 h0
    simp only [List.replicate_zero, List.nil_append, List.replicate_succ] at h1 h0
    obtain ⟨h, hw, hd⟩ := h1
    exact chartWeakDeriv_congr hU hd (chartWeakDerivWord_ae_unique hU hw h0) EventuallyEq.rfl
  | succ a ih =>
    intro b hab
    exact chartWeakDeriv_comm hU
      (ih b (by omega))
      (chartWeakDeriv_of_jet_d0 hU hG (a := a) (b := b + 1) (by omega))
      (chartWeakDeriv_of_jet_d0 hU hG (a := a) (b := b) (by omega))

lemma hasChartWeakJet_shift_d0 {U : Set PlaneCoord} (hU : IsOpen U) {k : ℕ} (hk : 1 ≤ k) {p : ℝ≥0∞}
    {f : PlaneCoord → ℝ} {G : ℕ × ℕ → PlaneCoord → ℝ} (hG : HasChartWeakJet U k p f G) :
    HasChartWeakJet U (k - 1) p (G (1, 0)) (fun ab => G (ab.1 + 1, ab.2)) := by
  intro ⟨a, b⟩ hab; have hle : a + b ≤ k - 1 := (Finset.mem_filter.mp hab).2
  refine ⟨?_, (hG (a + 1, b) (mem_chartMultiIndices (by omega))).2⟩
  have hword : ∀ a' b' : ℕ, a' + b' ≤ k - 1 → chartWeakDerivMulti U (a', b') (G (1, 0)) (G (a' + 1, b')) := by
    intro a'; induction a' with
    | zero => intro b' hb'; induction b' with
      | zero => exact EventuallyEq.rfl
      | succ b' ihb => unfold chartWeakDerivMulti chartDirectionWord; simp only [List.replicate_zero, List.nil_append, List.replicate_succ]; exact ⟨G (1, b'), ihb (by omega), chartWeakDeriv_of_jet_d1 hU hG 1 b' (by omega)⟩
    | succ a' iha => intro b' hb'; unfold chartWeakDerivMulti chartDirectionWord; rw [List.replicate_succ, List.cons_append]; exact ⟨G (a' + 1, b'), iha b' (by omega), chartWeakDeriv_of_jet_d0 hU hG (a := a' + 1) (b := b') (by omega)⟩
  exact hword a b hle
lemma hasChartWeakJet_shift_d1 {U : Set PlaneCoord} (hU : IsOpen U) {k : ℕ} (hk : 1 ≤ k) {p : ℝ≥0∞}
    {f : PlaneCoord → ℝ} {G : ℕ × ℕ → PlaneCoord → ℝ} (hG : HasChartWeakJet U k p f G) :
    HasChartWeakJet U (k - 1) p (G (0, 1)) (fun ab => G (ab.1, ab.2 + 1)) := by
  intro ⟨a, b⟩ hab; have hle : a + b ≤ k - 1 := (Finset.mem_filter.mp hab).2
  refine ⟨?_, (hG (a, b + 1) (mem_chartMultiIndices (by omega))).2⟩
  have hword : ∀ a' b' : ℕ, a' + b' ≤ k - 1 → chartWeakDerivMulti U (a', b') (G (0, 1)) (G (a', b' + 1)) := by
    intro a'; induction a' with
    | zero => intro b' hb'; induction b' with
      | zero => exact EventuallyEq.rfl
      | succ b' ihb => unfold chartWeakDerivMulti chartDirectionWord; simp only [List.replicate_zero, List.nil_append, List.replicate_succ]; exact ⟨G (0, b' + 1), ihb (by omega), chartWeakDeriv_of_jet_d1 hU hG 0 (b' + 1) (by omega)⟩
    | succ a' iha => intro b' hb'; unfold chartWeakDerivMulti chartDirectionWord; rw [List.replicate_succ, List.cons_append]; exact ⟨G (a', b' + 1), iha b' (by omega), chartWeakDeriv_of_jet_d0 hU hG (a := a') (b := b' + 1) (by omega)⟩
  exact hword a b hle
abbrev RemTerm : Type := (PlaneCoord → ℝ) × (ℕ × ℕ)
def evalRem (L : List RemTerm) (H : ℕ × ℕ → PlaneCoord → ℝ) : PlaneCoord → ℝ := fun x => (L.map fun t => t.1 x * H t.2 x).sum
private def stepRem (v : PlaneCoord) (e : ℕ × ℕ → ℕ × ℕ) (m : PlaneCoord → ℝ) (ab : ℕ × ℕ) (L : List RemTerm) : List RemTerm :=
  ((fun x => fderiv ℝ m x v), ab) :: (L.map fun t => (t.1, e t.2)) ++ L.map fun t => (fun x => fderiv ℝ t.1 x v, t.2)
private def remY (m : PlaneCoord → ℝ) : ℕ → List RemTerm | 0 => [] | b + 1 => stepRem (planeDir 1) (fun cd => (cd.1, cd.2 + 1)) m (0, b) (remY m b)
def remXY (m : PlaneCoord → ℝ) (b : ℕ) : ℕ → List RemTerm | 0 => remY m b | a + 1 => stepRem (planeDir 0) (fun cd => (cd.1 + 1, cd.2)) m (a, b) (remXY m b a)

lemma smooth_remXY {U : Set PlaneCoord} (hU : IsOpen U) {m : PlaneCoord → ℝ}
    (hm : ∀ r : ℕ, ContDiffOn ℝ r m U) (b a : ℕ) :
    ∀ t ∈ remXY m b a, (∀ r : ℕ, ContDiffOn ℝ r t.1 U) ∧ t.2.1 + t.2.2 < a + b := by
  have hstep : ∀ {v : PlaneCoord} {e : ℕ × ℕ → ℕ × ℕ} {ab : ℕ × ℕ} {L : List RemTerm} {n : ℕ},
      (∀ cd, (e cd).1 + (e cd).2 = cd.1 + cd.2 + 1) → ab.1 + ab.2 = n →
      (∀ t ∈ L, (∀ r : ℕ, ContDiffOn ℝ r t.1 U) ∧ t.2.1 + t.2.2 < n) →
      ∀ t ∈ stepRem v e m ab L, (∀ r : ℕ, ContDiffOn ℝ r t.1 U) ∧ t.2.1 + t.2.2 < n + 1 := by
    intro v e ab L n he hab hL t ht
    simp only [stepRem, List.cons_append, List.mem_cons, List.mem_append, List.mem_map] at ht
    rcases ht with rfl | ⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩
    · exact ⟨fun r => ((hm (r + 1)).fderiv_of_isOpen hU (by exact_mod_cast le_rfl)).clm_apply contDiffOn_const, by dsimp only; omega⟩
    · exact ⟨(hL s hs).1, by dsimp only; have := he s.2; have := (hL s hs).2; omega⟩
    · exact ⟨fun r => (((hL s hs).1 (r + 1)).fderiv_of_isOpen hU (by exact_mod_cast le_rfl)).clm_apply contDiffOn_const,
        by dsimp only; have := (hL s hs).2; omega⟩
  have hY : ∀ b' : ℕ, ∀ t ∈ remY m b', (∀ r : ℕ, ContDiffOn ℝ r t.1 U) ∧ t.2.1 + t.2.2 < b' := by
    intro b'
    induction b' with
    | zero => intro t ht; simp [remY] at ht
    | succ b' ih => exact hstep (fun cd => by dsimp only; omega) (by dsimp only; omega) ih
  induction a with
  | zero => simpa using hY b
  | succ a ih =>
    intro t ht
    have h := hstep (e := fun cd => (cd.1 + 1, cd.2)) (ab := (a, b))
      (fun cd => by dsimp only; omega) rfl ih t ht
    exact ⟨h.1, by have := h.2; omega⟩

private lemma weakAdd_local {U : Set PlaneCoord} (hU : IsOpen U) {v : PlaneCoord}
    {f g F G : PlaneCoord → ℝ} (hf : chartWeakDeriv U v f F) (hg : chartWeakDeriv U v g G) :
    chartWeakDeriv U v (fun x => f x + g x) (fun x => F x + G x) := by
  refine ⟨hf.1.add hg.1, hf.2.1.add hg.2.1, fun φ hφ => ?_⟩
  have hd := directionTest hφ v
  simp only [add_mul]
  rw [integral_add (hd.integrableOn_mul hU hf.1) (hd.integrableOn_mul hU hg.1),
      integral_add (hφ.integrableOn_mul hU hf.2.1) (hφ.integrableOn_mul hU hg.2.1),
      hf.2.2 φ hφ, hg.2.2 φ hφ, neg_add]

private lemma weakDeriv_evalRem {U : Set PlaneCoord} (hU : IsOpen U) {n : ℕ}
    {v : PlaneCoord} {e : ℕ × ℕ → ℕ × ℕ} {H : ℕ × ℕ → PlaneCoord → ℝ}
    (hstep : ∀ cd : ℕ × ℕ, cd.1 + cd.2 < n → chartWeakDeriv U v (H cd) (H (e cd)))
    (L : List RemTerm) (hL : ∀ t ∈ L, (∀ r : ℕ, ContDiffOn ℝ r t.1 U) ∧ t.2.1 + t.2.2 < n) :
    chartWeakDeriv U v (evalRem L H)
      (fun x => evalRem (L.map fun t => (t.1, e t.2)) H x +
        evalRem (L.map fun t => (fun y => fderiv ℝ t.1 y v, t.2)) H x) := by
  induction L with
  | nil =>
    have hz : LocallyIntegrableOn (fun _ : PlaneCoord => (0 : ℝ)) U volume := by
      intro x _; exact ⟨Set.univ, Filter.univ_mem, integrable_zero _ _ _⟩
    refine ⟨hz, by simpa [evalRem] using hz, fun φ _ => by simp [evalRem]⟩
  | cons t L ih =>
    have ht := hL t (List.mem_cons_self _ _)
    have hL' : ∀ s ∈ L, (∀ r : ℕ, ContDiffOn ℝ r s.1 U) ∧ s.2.1 + s.2.2 < n :=
      fun s hs => hL s (List.mem_cons_of_mem _ hs)
    have h1 := weakMultiplier U hU v t.1 (H t.2) (H (e t.2)) ht.1 (hstep t.2 ht.2)
    have h2 := ih hL'
    refine chartWeakDeriv_congr hU (weakAdd_local hU h1 h2)
      (EventuallyEq.of_eq (funext fun x => by simp [evalRem]))
      (EventuallyEq.of_eq (funext fun x => by simp [evalRem]; ring))

lemma weakDerivMulti_mul_split {U : Set PlaneCoord} (hU : IsOpen U) {n : ℕ} {p : ℝ≥0∞}
    {m g : PlaneCoord → ℝ} {H : ℕ × ℕ → PlaneCoord → ℝ}
    (hm : ∀ r : ℕ, ContDiffOn ℝ r m U) (hH : HasChartWeakJet U n p g H) :
    ∀ a b : ℕ, a + b ≤ n →
      chartWeakDerivMulti U (a, b) (fun x => m x * g x)
        (fun x => m x * H (a, b) x + evalRem (remXY m b a) H x) := by
  have hY : ∀ b : ℕ, b ≤ n →
      chartWeakDerivMulti U (0, b) (fun x => m x * g x)
        (fun x => m x * H (0, b) x + evalRem (remY m b) H x) := by
    intro b
    induction b with
    | zero =>
      intro _
      have h0 : g =ᵐ[volume.restrict U] H (0, 0) := (hH (0, 0) (mem_chartMultiIndices (Nat.zero_le _))).1
      filter_upwards [h0] with x hx
      simp [remY, evalRem, hx]
    | succ b ih =>
      intro hb
      unfold chartWeakDerivMulti chartDirectionWord
      simp only [List.replicate_zero, List.nil_append, List.replicate_succ]
      refine ⟨fun x => m x * H (0, b) x + evalRem (remY m b) H x, ih (by omega), ?_⟩
      have h1 := weakMultiplier U hU (planeDir 1) m (H (0, b)) (H (0, b + 1)) hm
        (chartWeakDeriv_of_jet_d1 hU hH 0 b (by omega))
      have h2 := weakDeriv_evalRem hU (n := b) (H := H)
        (fun cd hcd => chartWeakDeriv_of_jet_d1 hU hH cd.1 cd.2 (by omega))
        (remY m b) (by simpa using smooth_remXY hU hm b 0)
      refine chartWeakDeriv_congr hU (weakAdd_local hU h1 h2) EventuallyEq.rfl
        (EventuallyEq.of_eq (funext fun x => by simp [remY, stepRem, evalRem]; ring))
  intro a
  induction a with
  | zero => intro b hb; simpa [remXY] using hY b (by omega)
  | succ a ih =>
    intro b hb
    unfold chartWeakDerivMulti chartDirectionWord
    rw [List.replicate_succ, List.cons_append]
    refine ⟨fun x => m x * H (a, b) x + evalRem (remXY m b a) H x, ih b (by omega), ?_⟩
    have h1 := weakMultiplier U hU (planeDir 0) m (H (a, b)) (H (a + 1, b)) hm
      (chartWeakDeriv_of_jet_d0 hU hH (a := a) (b := b) (by omega))
    have h2 := weakDeriv_evalRem hU (n := a + b) (H := H)
      (fun cd hcd => chartWeakDeriv_of_jet_d0 hU hH (a := cd.1) (b := cd.2) (by omega))
      (remXY m b a) (smooth_remXY hU hm b a)
    refine chartWeakDeriv_congr hU (weakAdd_local hU h1 h2) EventuallyEq.rfl
      (EventuallyEq.of_eq (funext fun x => by simp [remXY, stepRem, evalRem]; ring))

lemma eLpNorm_evalRem_le {U W : Set PlaneCoord} (hW : IsOpen W)
    (hWU : IsChartRelCompact W U) {n : ℕ} {p : ℝ≥0∞} (hp : IsSobolevExponent p)
    (L : List RemTerm) (hL : ∀ t ∈ L, (∀ r : ℕ, ContDiffOn ℝ r t.1 U) ∧ t.2.1 + t.2.2 ≤ n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (H : ℕ × ℕ → PlaneCoord → ℝ),
      (∀ ab ∈ chartMultiIndices n, Memℒp (H ab) p (volume.restrict U)) →
      Memℒp (evalRem L H) p (volume.restrict W) ∧
      (eLpNorm (evalRem L H) p (volume.restrict W)).toReal ≤
        C * ∑ ab ∈ chartMultiIndices n, (eLpNorm (H ab) p (volume.restrict U)).toReal := by
  have hWsub : W ⊆ U := subset_closure.trans hWU.2
  induction L with
  | nil =>
    refine ⟨0, le_rfl, fun H _ => ?_⟩
    have h0 : evalRem [] H = (0 : PlaneCoord → ℝ) := funext fun _ => by simp [evalRem]
    rw [h0]; simp [Memℒp.zero]
  | cons t L ih =>
    have ht := hL t (List.mem_cons_self _ _)
    obtain ⟨CL, hCL0, hCL⟩ := ih fun s hs => hL s (List.mem_cons_of_mem _ hs)
    have htc : ContinuousOn t.1 (closure W) := (ht.1 0).continuousOn.mono hWU.2
    obtain ⟨Mt, hMt⟩ := hWU.1.exists_bound_of_continuousOn htc
    let M : ℝ := max Mt 0
    have hM0 : 0 ≤ M := le_max_right _ _
    have hMt_abs : ∀ x ∈ closure W, |t.1 x| ≤ M := fun x hx =>
      (by simpa only [Real.norm_eq_abs] using hMt x hx : |t.1 x| ≤ Mt).trans (le_max_left _ _)
    refine ⟨M + CL, add_nonneg hM0 hCL0, fun H hH => ?_⟩
    obtain ⟨hmemL, hbdL⟩ := hCL H hH
    have ht_mem : t.2 ∈ chartMultiIndices n := mem_chartMultiIndices ht.2
    have hHt : Memℒp (H t.2) p (volume.restrict W) :=
      (hH t.2 ht_mem).mono_measure (Measure.restrict_mono hWsub le_rfl)
    have hprod_mem : Memℒp (fun x => t.1 x * H t.2 x) p (volume.restrict W) := by
      refine Memℒp.mono (hHt.const_mul M)
        ((htc.mono subset_closure).aestronglyMeasurable hW.measurableSet |>.mul hHt.1) ?_
      filter_upwards [ae_restrict_mem hW.measurableSet] with x hx
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hM0]
      exact mul_le_mul_of_nonneg_right (hMt_abs x (subset_closure hx)) (abs_nonneg _)
    have heq : evalRem (t :: L) H = fun x => t.1 x * H t.2 x + evalRem L H x := by
      ext x; simp [evalRem]
    rw [heq]
    refine ⟨hprod_mem.add hmemL, ?_⟩
    have htri : (eLpNorm (fun x => t.1 x * H t.2 x + evalRem L H x) p (volume.restrict W)).toReal ≤
        (eLpNorm (fun x => t.1 x * H t.2 x) p (volume.restrict W)).toReal +
        (eLpNorm (evalRem L H) p (volume.restrict W)).toReal := by
      rw [← ENNReal.toReal_add hprod_mem.eLpNorm_ne_top hmemL.eLpNorm_ne_top]
      exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hprod_mem.eLpNorm_ne_top, hmemL.eLpNorm_ne_top⟩)
        (eLpNorm_add_le hprod_mem.1 hmemL.1 hp.1.le)
    have h1 : (eLpNorm (fun x => t.1 x * H t.2 x) p (volume.restrict W)).toReal ≤
        M * (eLpNorm (H t.2) p (volume.restrict U)).toReal := by
      have hle1 : eLpNorm (fun x => t.1 x * H t.2 x) p (volume.restrict W) ≤
          eLpNorm (fun x => M * H t.2 x) p (volume.restrict W) :=
        eLpNorm_mono_ae (by
          filter_upwards [ae_restrict_mem hW.measurableSet] with x hx
          rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hM0]
          exact mul_le_mul_of_nonneg_right (hMt_abs x (subset_closure hx)) (abs_nonneg _))
      have hle2 := ENNReal.toReal_mono (hHt.const_mul M).eLpNorm_ne_top hle1
      have hsmul : (eLpNorm (fun x => M * H t.2 x) p (volume.restrict W)).toReal =
          M * (eLpNorm (H t.2) p (volume.restrict W)).toReal := by
        have e : (fun x => M * H t.2 x) = M • H t.2 := rfl
        rw [e, eLpNorm_const_smul, ENNReal.toReal_mul, Real.enorm_eq_ofReal hM0, ENNReal.toReal_ofReal hM0]
      rw [hsmul] at hle2
      exact hle2.trans (mul_le_mul_of_nonneg_left
        (ENNReal.toReal_mono (hH t.2 ht_mem).eLpNorm_ne_top
          (eLpNorm_mono_measure _ (Measure.restrict_mono hWsub le_rfl))) hM0)
    have h1' : M * (eLpNorm (H t.2) p (volume.restrict U)).toReal ≤
        M * ∑ ab ∈ chartMultiIndices n, (eLpNorm (H ab) p (volume.restrict U)).toReal :=
      mul_le_mul_of_nonneg_left
        (Finset.single_le_sum (f := fun ab => (eLpNorm (H ab) p (volume.restrict U)).toReal)
          (fun _ _ => ENNReal.toReal_nonneg) ht_mem) hM0
    linarith

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.ClosedRange

end

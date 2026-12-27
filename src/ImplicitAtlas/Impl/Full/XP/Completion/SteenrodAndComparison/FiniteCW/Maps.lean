import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.FiniteCW.Singular
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.FiniteCW.Nerve

/-!
# Chain maps between small singular chains and partition nerves
-/

open CategoryTheory TopCat VFC ImplicitAtlas.Full ImplicitAtlas.Full.SA

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.FiniteCW

variable {X : Type} [MetricSpace X]

/-! ### Small singular chains as a based complex -/

/-- The faces of a small simplex. -/
def sface {δ : ℝ} {p : ℕ} (σ : {σ : C(DeltaQ (p+1), X) // Small δ (Set.range σ)})
    (i : Fin (p+2)) : {σ : C(DeltaQ p, X) // Small δ (Set.range σ)} :=
  ⟨σ.1.comp (VFC.BarySubdiv.cofaceTop p i),
    down_small δ _ _ (Set.range_comp_subset_range (VFC.BarySubdiv.cofaceTop p i) σ.1) σ.2⟩

def sbeta (δ : ℝ) (p : ℕ) (σ : {σ : C(DeltaQ (p+1), X) // Small δ (Set.range σ)}) :
    {σ : C(DeltaQ p, X) // Small δ (Set.range σ)} →₀ ℚ :=
  ∑ i : Fin (p+2), Finsupp.single (sface σ i) ((-1 : ℚ)^(i : ℕ))

/-- The inclusion of small chains. -/
def emb (δ : ℝ) (p : ℕ) :
    ({σ : C(DeltaQ p, X) // Small δ (Set.range σ)} →₀ ℚ) →ₗ[ℚ] (CQ X).X p :=
  show _ →ₗ[ℚ] (C(DeltaQ p, X) →₀ ℚ) from Finsupp.lmapDomain ℚ ℚ Subtype.val

theorem emb_single (δ : ℝ) (p : ℕ) (σ : {σ : C(DeltaQ p, X) // Small δ (Set.range σ)}) (a : ℚ) :
    emb δ p (Finsupp.single σ a) = a • (simplexChain σ.1 1 : (CQ X).X p) := by
  rw [← simplexChain_smul]
  change Finsupp.mapDomain Subtype.val (Finsupp.single σ a) = Finsupp.single σ.1 a
  exact Finsupp.mapDomain_single

theorem emb_injective (δ : ℝ) (p : ℕ) : Function.Injective (emb (X := X) δ p) :=
  Finsupp.mapDomain_injective (M := ℚ) Subtype.val_injective

theorem emb_beta (δ : ℝ) (p : ℕ) (x : {σ : C(DeltaQ (p+1), X) // Small δ (Set.range σ)} →₀ ℚ) :
    emb δ p (Finsupp.linearCombination ℚ (sbeta δ p) x) = sd X p (emb δ (p+1) x) := by
  have h : (emb δ p).comp (Finsupp.linearCombination ℚ (sbeta δ p)) =
      (sd X p).comp (emb (X := X) δ (p+1)) := by
    refine Finsupp.lhom_ext fun σ a => ?_
    rw [LinearMap.comp_apply, LinearMap.comp_apply, Finsupp.linearCombination_single, map_smul,
      emb_single, map_smul, sd_simplex]
    refine congrArg (a • ·) ?_
    rw [sbeta, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [emb_single]
    rfl
  exact LinearMap.congr_fun h x

theorem emb_aug (δ : ℝ) (x : {σ : C(DeltaQ 0, X) // Small δ (Set.range σ)} →₀ ℚ) :
    sAug X (emb δ 0 x) = Finsupp.linearCombination ℚ (fun _ => (1 : ℚ)) x := by
  have h : (sAug X).comp (emb (X := X) δ 0) =
      Finsupp.linearCombination ℚ (fun _ => (1 : ℚ)) := by
    refine Finsupp.lhom_ext fun σ a => ?_
    rw [LinearMap.comp_apply, emb_single, map_smul, sAug_simplex,
      Finsupp.linearCombination_single]
  exact LinearMap.congr_fun h x

/-- Small singular chains. -/
def smallBased (δ : ℝ) : Based where
  G p := {σ : C(DeltaQ p, X) // Small δ (Set.range σ)}
  β p σ := sbeta δ p σ
  ββ p σ := by
    change Finsupp.linearCombination ℚ (sbeta δ p) (sbeta δ (p+1) σ) = 0
    refine emb_injective δ p ?_
    rw [map_zero, emb_beta]
    have h1 : sbeta δ (p+1) σ =
        Finsupp.linearCombination ℚ (sbeta δ (p+1)) (Finsupp.single σ 1) := by
      rw [Finsupp.linearCombination_single, one_smul]
    rw [h1, emb_beta, sd_sd]
  βε σ := by
    change Finsupp.linearCombination ℚ (fun _ => (1 : ℚ)) (sbeta δ 0 σ) = 0
    rw [← emb_aug δ]
    have h1 : sbeta δ 0 σ = Finsupp.linearCombination ℚ (sbeta δ 0) (Finsupp.single σ 1) := by
      rw [Finsupp.linearCombination_single, one_smul]
    rw [h1, emb_beta, sAug_d]

theorem emb_bd (δ : ℝ) (p : ℕ) (x : (smallBased (X := X) δ).G (p+1) →₀ ℚ) :
    emb δ p ((smallBased δ).bd p x) = sd X p (emb δ (p+1) x) :=
  emb_beta δ p x

theorem emb_mem (δ : ℝ) (p : ℕ) (x : {σ : C(DeltaQ p, X) // Small δ (Set.range σ)} →₀ ℚ) :
    emb δ p x ∈ Sp (Small δ) p := by
  induction x using Finsupp.induction_linear with
  | h0 => rw [map_zero]; exact zero_mem _
  | hadd a b ha hb => rw [map_add]; exact add_mem ha hb
  | hsingle σ a => rw [emb_single]; exact Submodule.smul_mem _ _ (mem_Sp _ σ.2)

theorem exists_emb (δ : ℝ) (p : ℕ) (z : (CQ X).X p) (hz : z ∈ Sp (Small δ) p) :
    ∃ x, emb δ p x = z := by
  have h : Sp (X := X) (Small δ) p ≤ LinearMap.range (emb δ p) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨σ, hσ, rfl⟩
    exact ⟨Finsupp.single ⟨σ, hσ⟩ 1, by rw [emb_single, one_smul]⟩
  exact h hz

/-! ### From small singular chains to a nerve -/

/-- A chain map from `δ`-small singular chains to the nerve of `P`. -/
structure AData (P : Pieces X) (N : ℕ) (δ η : ℝ) where
  A : ∀ p, (CQ X).X p →ₗ[ℚ] NerveGroup ℚ P p
  comm : ∀ p < N, ∀ z ∈ Sp (Small δ) (p+1), nerveBoundary ℚ P p (A (p+1) z) = A p (sd X p z)
  aug : ∀ z ∈ Sp (Small δ) 0, nAug P (A 0 z) = sAug X z
  carried : ∀ p ≤ N, ∀ σ : C(DeltaQ p, X), Small δ (Set.range σ) → ∀ W : Finset ↥P.parts,
    (∀ E : ↥P.parts, E.val.Nonempty → (∃ u, Metric.infDist (σ u) E.val < η/3) → E ∈ W) →
    A p (simplexChain σ 1) ∈ full P W p

theorem exists_AData (P : Pieces X) (N : ℕ) (δ η : ℝ) (hη : 0 < η) (hsep : Sep P η)
    (hδη : δ ≤ η/3) : Nonempty (AData P N δ η) := by
  classical
  have u0 : ∀ p : ℕ, DeltaQ p := fun p => VFC.BarySubdiv.vertexPt 0
  let W : ∀ p, C(DeltaQ p, X) → Finset ↥P.parts := fun p σ =>
    Finset.univ.filter fun E => E.val.Nonempty ∧ ∃ u, Metric.infDist (σ u) E.val < η/3
  have hpiece : ∀ x : X, ∃ E : ↥P.parts, x ∈ E.val := fun x => by
    obtain ⟨E, hE, hx⟩ := P.covers x
    exact ⟨⟨E, hE⟩, hx⟩
  have hmem : ∀ (p : ℕ) (σ : C(DeltaQ p, X)) (E : ↥P.parts), σ (u0 p) ∈ E.val →
      E ∈ W p σ := by
    intro p σ E hE
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ⟨_, hE⟩, u0 p, ?_⟩
    rw [Metric.infDist_zero_of_mem hE]
    linarith
  have hcommon : ∀ (p : ℕ) (σ : C(DeltaQ p, X)), Small δ (Set.range σ) →
      ∃ y : X, ∀ E ∈ W p σ, y ∈ closure E.val := by
    intro p σ hσ
    refine hsep (W p σ) (σ (u0 p)) fun E hE => ?_
    obtain ⟨-, hne, u, hu⟩ := Finset.mem_filter.1 hE
    refine ⟨hne, ?_⟩
    have h1 := Metric.infDist_le_infDist_add_dist (s := E.val) (x := σ (u0 p)) (y := σ u)
    have h2 := hσ _ (Set.mem_range_self (u0 p)) _ (Set.mem_range_self u)
    linarith
  obtain ⟨f, hf, hfB⟩ := exists_chain (smallBased (X := X) δ) (nerveAug P) N
    (fun p σ => full P (W p σ.1) p) (by
      intro σ
      obtain ⟨E, hE⟩ := hpiece (σ.1 (u0 0))
      have hface : ({E} : Finset ↥P.parts).card = 0+1 ∧
          ∃ y : X, ∀ F ∈ ({E} : Finset ↥P.parts), y ∈ closure F.val :=
        ⟨by simp, σ.1 (u0 0), fun F hF => by
          rw [Finset.mem_singleton.1 hF]; exact subset_closure hE⟩
      refine ⟨(Finsupp.single (⟨{E}, hface⟩ : nerveFaces P 0) 1 : NerveGroup ℚ P 0),
        single_mem_full P _ ?_ _, nAug_single P _ _⟩
      change {E} ⊆ W 0 σ.1
      exact Finset.singleton_subset_iff.2 (hmem 0 σ.1 E hE))
    (by
      intro p _ σ z hz hr
      have hle : (⨆ h ∈ ((smallBased (X := X) δ).β p σ).support, full P (W p h.1) p) ≤
          full P (W (p+1) σ.1) p := by
        refine iSup₂_le fun h hh => ?_
        have hh' : ∃ i : Fin (p+2), h = sface σ i := by
          have h1 := Finsupp.support_finset_sum hh
          obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.1 h1
          exact ⟨i, Finset.mem_singleton.1 (Finsupp.support_single_subset hi)⟩
        obtain ⟨i, rfl⟩ := hh'
        refine full_mono P ?_ _
        intro E hE
        obtain ⟨-, hne, u, hu⟩ := Finset.mem_filter.1 hE
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hne, VFC.BarySubdiv.cofaceTop p i u, hu⟩
      obtain ⟨y, hy⟩ := hcommon (p+1) σ.1 σ.2
      obtain ⟨E, hE⟩ := hpiece (σ.1 (u0 (p+1)))
      exact full_fill P _ y hy E (hmem _ _ E hE) p z (hle hz) hr)
  let A : ∀ p, (CQ X).X p →ₗ[ℚ] NerveGroup ℚ P p := fun p =>
    show (C(DeltaQ p, X) →₀ ℚ) →ₗ[ℚ] NerveGroup ℚ P p from
      Finsupp.linearCombination ℚ fun (τ : C(DeltaQ p, X)) =>
        if h : Small δ (Set.range τ) then
          f p (Finsupp.single (⟨τ, h⟩ : {σ : C(DeltaQ p, X) // Small δ (Set.range σ)}) 1)
        else 0
  have hA : ∀ p x, A p (emb δ p x) = f p x := by
    intro p x
    have h : (A p).comp (emb (X := X) δ p) = f p := by
      refine Finsupp.lhom_ext fun σ a => ?_
      rw [LinearMap.comp_apply, emb_single, map_smul]
      have e : A p (simplexChain σ.1 1) = f p (Finsupp.single σ 1) := by
        change Finsupp.linearCombination ℚ (fun (τ : C(DeltaQ p, X)) =>
          if h : Small δ (Set.range τ) then
            f p (Finsupp.single (⟨τ, h⟩ : {σ : C(DeltaQ p, X) // Small δ (Set.range σ)}) 1)
          else 0) (Finsupp.single σ.1 1) = _
        rw [Finsupp.linearCombination_single, one_smul, dif_pos σ.2]
      rw [e]
      exact (LinearMap.map_smul (f p) a (Finsupp.single σ 1)).symm.trans
        (congrArg (f p) (by rw [Finsupp.smul_single, smul_eq_mul, mul_one]))
    exact LinearMap.congr_fun h x
  refine ⟨⟨A, fun p hp z hz => ?_, fun z hz => ?_, fun p hp σ hσ W' hW => ?_⟩⟩
  · obtain ⟨x, rfl⟩ := exists_emb δ (p+1) z hz
    rw [← emb_bd, hA, hA]
    exact hf.comm p hp x
  · obtain ⟨x, rfl⟩ := exists_emb δ 0 z hz
    rw [hA, emb_aug]
    exact hf.aug x
  · have e : (simplexChain σ 1 : (CQ X).X p) = emb δ p (Finsupp.single ⟨σ, hσ⟩ 1) := by
      rw [emb_single, one_smul]
    rw [e, hA]
    refine full_mono P ?_ p (hfB p hp ⟨σ, hσ⟩)
    intro E hE
    obtain ⟨-, hne, hu⟩ := Finset.mem_filter.1 hE
    exact hW E hne hu

/-! ### From a nerve to singular chains -/

theorem face_sub_of_mem_boundary (Q : Pieces X) {p : ℕ} (T : nerveFaces Q (p+1))
    (h : nerveFaces Q p) (hh : h ∈ (nerveBoundary ℚ Q p (Finsupp.single T 1)).support) :
    h.val ⊆ T.val := by
  letI := nerveOrder Q
  rw [nerveBoundary_single] at hh
  obtain ⟨a, -, ha⟩ := Finset.mem_biUnion.1 (Finsupp.support_finset_sum hh)
  have h2 : h = nerveDelete T a :=
    Finset.mem_singleton.1 (Finsupp.support_single_subset ha)
  rw [h2]
  intro E hE
  unfold nerveDelete at hE
  exact Finset.mem_of_mem_erase hE

/-- A chosen point in the closures of the pieces of a face. -/
def npt (Q : Pieces X) {p : ℕ} (T : nerveFaces Q p) : X := T.2.2.choose

theorem npt_mem (Q : Pieces X) {p : ℕ} (T : nerveFaces Q p) : ∀ E ∈ T.val, npt Q T ∈ closure E.val :=
  T.2.2.choose_spec

/-- A chain map from the nerve of `Q` to singular chains, supported near the faces. -/
structure BData (Q : Pieces X) (N : ℕ) (r : ℕ → ℝ) where
  b : ∀ p, NerveGroup ℚ Q p →ₗ[ℚ] (CQ X).X p
  comm : ∀ p < N, ∀ x, sd X p (b (p+1) x) = b p (nerveBoundary ℚ Q p x)
  aug : ∀ x, sAug X (b 0 x) = nAug Q x
  carried : ∀ p ≤ N, ∀ T : nerveFaces Q p,
    b p (Finsupp.single T 1) ∈ Sp (fun s => s ⊆ Metric.ball (npt Q T) (r p)) p

theorem exists_BData (Q : Pieces X) (N : ℕ) (r : ℕ → ℝ) (ν : ℝ) (hmesh : Mesh ν Q)
    (hr0 : 0 < r 0)
    (hfill : ∀ p < N, ∀ x : X, ∀ z ∈ Sp (fun s => s ⊆ Metric.ball x (r p + ν)) p,
      (singAug X).Red p z →
        ∃ w ∈ Sp (X := X) (fun s => s ⊆ Metric.ball x (r (p+1))) (p+1), sd X p w = z) :
    Nonempty (BData Q N r) := by
  classical
  obtain ⟨f, hf, hfB⟩ := exists_chain (nerveBased Q) (singAug X) N
    (fun p T => Sp (fun s => s ⊆ Metric.ball (npt Q T) (r p)) p) (by
      intro (T : nerveFaces Q 0)
      refine ⟨(simplexChain (ContinuousMap.const (DeltaQ 0) (npt Q T)) 1 : (CQ X).X 0),
        mem_Sp _ ?_, sAug_simplex _ _⟩
      rintro _ ⟨u, rfl⟩
      exact Metric.mem_ball_self hr0)
    (by
      intro p hp (T : nerveFaces Q (p+1)) z hz hr
      refine hfill p hp (npt Q T) z ?_ hr
      have hle : (⨆ h ∈ ((nerveBased Q).β p T).support,
            Sp (fun s => s ⊆ Metric.ball (npt Q h) (r p)) p) ≤
          Sp (X := X) (fun s => s ⊆ Metric.ball (npt Q T) (r p + ν)) p := by
        refine iSup₂_le fun h hh => Sp_mono (fun s hs => ?_) p
        have hsub : (h : nerveFaces Q p).val ⊆ T.val := face_sub_of_mem_boundary Q T h hh
        have hne : (h : nerveFaces Q p).val.Nonempty :=
          Finset.card_pos.1 (by rw [(h : nerveFaces Q p).2.1]; omega)
        obtain ⟨E, hE⟩ := hne
        have hd : dist (npt Q (h : nerveFaces Q p)) (npt Q T) ≤ ν :=
          hmesh E.val E.2 _ (npt_mem Q _ E hE) _ (npt_mem Q T E (hsub hE))
        refine hs.trans (Metric.ball_subset_ball' ?_)
        linarith
      exact hle hz)
  refine ⟨⟨f, fun p hp x => ?_, hf.aug, fun p hp T => hfB p hp T⟩⟩
  have h := hf.comm p hp x
  rw [nerveBased_bd] at h
  exact h

theorem BData.mem {Q : Pieces X} {N : ℕ} {r : ℕ → ℝ} (B : BData Q N r) {p : ℕ} (hp : p ≤ N)
    (A : Set X → Prop) (hA : ∀ T : nerveFaces Q p, ∀ s, s ⊆ Metric.ball (npt Q T) (r p) → A s)
    (x : NerveGroup ℚ Q p) : B.b p x ∈ Sp A p := by
  have h : ∀ x : nerveFaces Q p →₀ ℚ, B.b p x ∈ Sp A p := by
    intro x
    induction x using Finsupp.induction_linear with
    | h0 => exact (show B.b p (0 : NerveGroup ℚ Q p) = 0 from map_zero _) ▸ zero_mem _
    | hadd a b ha hb =>
      have e : B.b p (a + b : NerveGroup ℚ Q p) = B.b p a + B.b p b := map_add _ _ _
      exact e ▸ add_mem ha hb
    | hsingle T c =>
      have e : (Finsupp.single T c : NerveGroup ℚ Q p) = c • Finsupp.single T 1 := by
        rw [Finsupp.smul_single, smul_eq_mul, mul_one]
      have e' : B.b p (Finsupp.single T c) = c • B.b p (Finsupp.single T 1) := by
        rw [e, map_smul]
      rw [e']
      exact Submodule.smul_mem _ _ (Sp_mono (hA T) p (B.carried p hp T))
  exact h x

/-! ### The two composites -/

theorem pullSign_singleton {I J : Type} [LinearOrder I] [LinearOrder J] (g : I → J) (v : I) :
    pullSign g {v} = 1 := by
  have h0 : inversions g {v} = 0 := by
    rw [inversions, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro ⟨x, y⟩ hxy ⟨hlt, -⟩
    rw [Finset.mem_product, Finset.mem_singleton, Finset.mem_singleton] at hxy
    rw [hxy.1, hxy.2] at hlt
    exact lt_irrefl v hlt
  rw [pullSign, h0, pow_zero]

theorem nerveMap_single_of_injOn {P Q : Pieces X} (a : NerveArrow Q P) {p : ℕ}
    (T : nerveFaces Q p) (h : Set.InjOn a.vertex T.val) :
    ImplicitAtlas.Full.SA.nerveMap ℚ a p (Finsupp.single T 1) =
      Finsupp.single (a.imageFace T h)
        (@pullSign _ _ (nerveOrder Q) (nerveOrder P) a.vertex T.val : ℚ) := by
  simp only [ImplicitAtlas.Full.SA.nerveMap, Finsupp.linearCombination_single, one_smul]
  exact dif_pos h

theorem nerveMap_single_of_not {P Q : Pieces X} (a : NerveArrow Q P) {p : ℕ}
    (T : nerveFaces Q p) (h : ¬ Set.InjOn a.vertex T.val) :
    ImplicitAtlas.Full.SA.nerveMap ℚ a p (Finsupp.single T 1) = 0 := by
  simp only [ImplicitAtlas.Full.SA.nerveMap, Finsupp.linearCombination_single, one_smul]
  exact dif_neg h


theorem nerveMap_aug {P Q : Pieces X} (a : NerveArrow Q P) (x : NerveGroup ℚ Q 0) :
    nAug P (nerveMap ℚ a 0 x) = nAug Q x := by
  have h : (nAug P).comp (nerveMap ℚ a 0) = nAug Q := by
    refine Finsupp.lhom_ext' fun S => LinearMap.ext_ring ?_
    change nAug P (nerveMap ℚ a 0 (Finsupp.single S 1)) = nAug Q (Finsupp.single S 1)
    obtain ⟨v, hv⟩ := Finset.card_eq_one.1 S.2.1
    have hinj : Set.InjOn a.vertex S.val := by
      intro x hx y hy _
      rw [hv, Finset.coe_singleton] at hx hy
      rw [hx, hy]
    have hsign : @pullSign _ _ (nerveOrder Q) (nerveOrder P) a.vertex S.val = 1 := by
      rw [hv]
      exact @pullSign_singleton _ _ (nerveOrder Q) (nerveOrder P) a.vertex v
    have e : ImplicitAtlas.Full.SA.nerveMap ℚ a 0 (Finsupp.single S 1) =
        Finsupp.single (a.imageFace S hinj) 1 := by
      rw [nerveMap_single_of_injOn a S hinj, hsign, Int.cast_one]
    rw [e, nAug_single, nAug_single]
  exact LinearMap.congr_fun h x

theorem nerveMap_mem_full {P Q : Pieces X} (a : NerveArrow Q P) {p : ℕ} (T : nerveFaces Q p)
    (W : Finset ↥P.parts) (hW : ∀ E ∈ T.val, a.vertex E ∈ W) :
    nerveMap ℚ a p (Finsupp.single T 1) ∈ full P W p := by
  by_cases h : Set.InjOn a.vertex T.val
  · rw [nerveMap_single_of_injOn a T h]
    refine single_mem_full P _ ?_ _
    intro F hF
    unfold NerveArrow.imageFace NerveArrow.imageSet at hF
    simp only [Finset.mem_image] at hF
    obtain ⟨E, hE, rfl⟩ := hF
    exact hW E hE
  · rw [nerveMap_single_of_not a T h]
    exact zero_mem _

/-- Going from the nerve of a fine partition `Q` to singular chains and then to the nerve of `P`
is homotopic to the refinement map. -/
theorem ab_homotopy (P Q : Pieces X) (hPQ : P ≤ Q) (M : ℕ) (δ η ν ρ : ℝ) (r : ℕ → ℝ)
    (A : AData P (M+1) δ η) (B : BData Q (M+1) r) (hsep : Sep P η) (hmesh : Mesh ν Q)
    (hη : 0 < η) (hρ : 0 < ρ) (hr : ∀ p ≤ M+1, r p ≤ ρ) (hρδ : 4 * ρ ≤ δ)
    (hsum : ν + ρ + η/3 < η) :
    ∀ k ≤ M, ∀ x : NerveGroup ℚ Q k, (nerveBased Q).toAug.Cyc k x →
      ∃ w : NerveGroup ℚ P (k+1),
        nerveBoundary ℚ P k w = A.A k (B.b k x) - nerveMap ℚ (NerveArrow.refine hPQ) k x := by
  classical
  have hsmallT : ∀ p ≤ M+1, ∀ T : nerveFaces Q p, ∀ s : Set X,
      s ⊆ Metric.ball (npt Q T) (r p) → Small δ s := by
    intro p hp T s hs a ha b hb
    have h1 := Metric.mem_ball.1 (hs ha)
    have h2 := Metric.mem_ball.1 (hs hb)
    have h3 := dist_triangle a (npt Q T) b
    rw [dist_comm (npt Q T) b] at h3
    have := hr p hp
    linarith
  have hsmall : ∀ p ≤ M+1, ∀ x : NerveGroup ℚ Q p, B.b p x ∈ Sp (Small δ) p :=
    fun p hp x => B.mem hp _ (hsmallT p hp) x
  let f : ∀ p, ((nerveBased Q).G p →₀ ℚ) →ₗ[ℚ] (nerveAug P).C p := fun p =>
    (A.A p).comp (B.b p)
  let g : ∀ p, ((nerveBased Q).G p →₀ ℚ) →ₗ[ℚ] (nerveAug P).C p := fun p =>
    nerveMap ℚ (NerveArrow.refine hPQ) p
  have hf : IsChain (nerveBased Q) (nerveAug P) (M+1) f := by
    constructor
    · intro p hp x
      change nerveBoundary ℚ P p (A.A (p+1) (B.b (p+1) x)) = A.A p (B.b p ((nerveBased Q).bd p x))
      rw [A.comm p hp _ (hsmall (p+1) hp x), B.comm p hp x, nerveBased_bd]
      try rfl
    · intro x
      change nAug P (A.A 0 (B.b 0 x)) = _
      rw [A.aug _ (hsmall 0 (Nat.zero_le _) x), B.aug]
      rfl
  have hg : IsChain (nerveBased Q) (nerveAug P) (M+1) g := by
    constructor
    · intro p _ x
      change nerveBoundary ℚ P p (nerveMap ℚ (NerveArrow.refine hPQ) (p+1) x) =
        nerveMap ℚ (NerveArrow.refine hPQ) p ((nerveBased Q).bd p x)
      rw [nerveBased_bd]
      exact nerveMap_boundary ℚ (NerveArrow.refine hPQ) p x
    · intro x
      exact nerveMap_aug (NerveArrow.refine hPQ) x
  let W : ∀ p, nerveFaces Q p → Finset ↥P.parts := fun p T =>
    Finset.univ.filter fun E => E.val.Nonempty ∧
      ∃ y : X, (∃ E' ∈ T.val, ∃ y' ∈ closure E'.val, dist y y' < ρ) ∧
        Metric.infDist y E.val < η/3
  have hne : ∀ (p : ℕ) (T : nerveFaces Q p), T.val.Nonempty := fun p T =>
    Finset.card_pos.1 (by rw [T.2.1]; omega)
  have hη3 : 0 < η/3 := by linarith
  have hcoarse : ∀ (p : ℕ) (T : nerveFaces Q p), ∀ E' ∈ T.val,
      (NerveArrow.refine hPQ).vertex E' ∈ W p T := by
    intro p T E' hE'
    have hsub : E'.val ⊆ ((NerveArrow.refine hPQ).vertex E').val := Pieces.subset_coarseOf hPQ E'
    have hpt : npt Q T ∈ closure ((NerveArrow.refine hPQ).vertex E').val :=
      closure_mono hsub (npt_mem Q T E' hE')
    have hn : ((NerveArrow.refine hPQ).vertex E').val.Nonempty :=
      closure_nonempty_iff.1 ⟨_, hpt⟩
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, hn, npt Q T,
      ⟨E', hE', npt Q T, npt_mem Q T E' hE', by rw [dist_self]; exact hρ⟩, ?_⟩
    rw [(Metric.mem_closure_iff_infDist_zero hn).1 hpt]
    exact hη3
  have hcommon : ∀ (p : ℕ) (T : nerveFaces Q p), ∃ y : X, ∀ E ∈ W p T, y ∈ closure E.val := by
    intro p T
    refine hsep (W p T) (npt Q T) fun E hE => ?_
    obtain ⟨-, hn, y, ⟨E', hE', y', hy', hd⟩, hi⟩ := Finset.mem_filter.1 hE
    refine ⟨hn, ?_⟩
    have h1 := Metric.infDist_le_infDist_add_dist (s := E.val) (x := npt Q T) (y := y)
    have h2 := hmesh E'.val E'.2 _ (npt_mem Q T E' hE') _ hy'
    have h3 := dist_triangle (npt Q T) y' y
    rw [dist_comm y' y] at h3
    linarith
  have hfg := exists_homotopy (nerveBased Q) (nerveAug P) M f g hf hg
    (fun p T => full P (W p T) p) (fun p T => full P (W p T) (p+1)) (by
      intro p hp (T : nerveFaces Q p)
      refine sub_mem ?_ (nerveMap_mem_full _ T _ (hcoarse p T))
      change A.A p (B.b p (Finsupp.single T 1)) ∈ full P (W p T) p
      have hc := B.carried p (by omega) T
      have h : Sp (X := X) (fun s => s ⊆ Metric.ball (npt Q T) (r p)) p ≤
          (full P (W p T) p).comap (A.A p) := by
        refine Submodule.span_le.2 ?_
        rintro _ ⟨σ, hσ, rfl⟩
        refine A.carried p (by omega) σ (hsmallT p (by omega) T _ hσ) (W p T) fun E hn ⟨u, hu⟩ => ?_
        obtain ⟨E', hE'⟩ := hne p T
        refine Finset.mem_filter.2 ⟨Finset.mem_univ _, hn, σ u,
          ⟨E', hE', npt Q T, npt_mem Q T E' hE', ?_⟩, hu⟩
        exact (Metric.mem_ball.1 (hσ (Set.mem_range_self u))).trans_le (hr p (by omega))
      exact h hc)
    (by
      intro p _ (T : nerveFaces Q (p+1)) h hh
      refine full_mono P ?_ (p+1)
      have hsub : (h : nerveFaces Q p).val ⊆ T.val := face_sub_of_mem_boundary Q T h hh
      intro E hE
      obtain ⟨-, hn, y, ⟨E', hE', hy'⟩, hi⟩ := Finset.mem_filter.1 hE
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hn, y, ⟨E', hsub hE', hy'⟩, hi⟩)
    (by
      intro p _ (T : nerveFaces Q p) z hz hr'
      obtain ⟨y, hy⟩ := hcommon p T
      obtain ⟨E', hE'⟩ := hne p T
      exact full_fill P _ y hy _ (hcoarse p T E' hE') p z hz hr')
  intro k hk x hx
  exact hfg k hk x hx

/-- Going from small singular chains to the nerve of a fine partition and back is homotopic to
the inclusion. -/
theorem ba_homotopy (Q : Pieces X) (M : ℕ) (δ δ' η ν ρ : ℝ) (r R R' : ℕ → ℝ)
    (A : AData Q (M+1) δ η) (B : BData Q (M+1) r) (hmesh : Mesh ν Q)
    (hr : ∀ p ≤ M+1, r p ≤ ρ) (hδ : δ' ≤ δ) (hsum : ∀ p ≤ M, ν + η/3 + δ' + ρ ≤ R p)
    (hsmall : ∀ p ≤ M, δ' ≤ R p) (hEE : ∀ p < M, R' p + δ' ≤ R (p+1))
    (hfill : ∀ p ≤ M, ∀ x : X, ∀ z ∈ Sp (fun s => s ⊆ Metric.ball x (R p)) p,
      (singAug X).Red p z →
        ∃ w ∈ Sp (X := X) (fun s => s ⊆ Metric.ball x (R' p)) (p+1), sd X p w = z) :
    ∀ k ≤ M, ∀ z ∈ Sp (X := X) (Small δ') k, (singAug X).Cyc k z →
      ∃ w : (CQ X).X (k+1), sd X k w = B.b k (A.A k z) - z := by
  classical
  have u0 : ∀ p : ℕ, DeltaQ p := fun p => VFC.BarySubdiv.vertexPt 0
  have hmono : ∀ p, Sp (X := X) (Small δ') p ≤ Sp (Small δ) p := fun p =>
    Sp_mono (fun s h a ha b hb => (h a ha b hb).trans_le hδ) p
  let f : ∀ p, ((smallBased (X := X) δ').G p →₀ ℚ) →ₗ[ℚ] (singAug X).C p := fun p =>
    (B.b p).comp ((A.A p).comp (emb δ' p))
  let g : ∀ p, ((smallBased (X := X) δ').G p →₀ ℚ) →ₗ[ℚ] (singAug X).C p := fun p => emb δ' p
  have hf : IsChain (smallBased (X := X) δ') (singAug X) (M+1) f := by
    constructor
    · intro p hp x
      change sd X p (B.b (p+1) (A.A (p+1) (emb δ' (p+1) x))) =
        B.b p (A.A p (emb δ' p ((smallBased δ').bd p x)))
      rw [B.comm p hp, A.comm p hp _ (hmono _ (emb_mem δ' _ x)), emb_bd]
      try rfl
    · intro x
      change sAug X (B.b 0 (A.A 0 (emb δ' 0 x))) = _
      rw [B.aug, A.aug _ (hmono _ (emb_mem δ' _ x)), emb_aug]
      rfl
  have hg : IsChain (smallBased (X := X) δ') (singAug X) (M+1) g := by
    constructor
    · intro p _ x
      exact (emb_bd δ' p x).symm
    · intro x
      exact emb_aug δ' x
  have hfg := exists_homotopy (smallBased (X := X) δ') (singAug X) M f g hf hg
    (fun p σ => Sp (fun s => s ⊆ Metric.ball (σ.1 (u0 p)) (R p)) p)
    (fun p σ => Sp (fun s => s ⊆ Metric.ball (σ.1 (u0 p)) (R' p)) (p+1)) (by
      intro p hp σ
      have e : emb δ' p (Finsupp.single σ 1) = (simplexChain σ.1 1 : (CQ X).X p) := by
        rw [emb_single, one_smul]
      change B.b p (A.A p (emb δ' p (Finsupp.single σ 1))) - emb δ' p (Finsupp.single σ 1) ∈
        Sp (fun s => s ⊆ Metric.ball (σ.1 (u0 p)) (R p)) p
      rw [e]
      refine sub_mem ?_ (mem_Sp _ ?_)
      swap
      · rintro _ ⟨u, rfl⟩
        exact Metric.mem_ball.2 ((σ.2 _ (Set.mem_range_self u) _
          (Set.mem_range_self (u0 p))).trans_le (hsmall p hp))
      let W : Finset ↥Q.parts := Finset.univ.filter fun E =>
        E.val.Nonempty ∧ ∃ u, Metric.infDist (σ.1 u) E.val < η/3
      have hA : A.A p (simplexChain σ.1 1) ∈ full Q W p :=
        A.carried p (by omega) σ.1
          (fun a ha b hb => (σ.2 a ha b hb).trans_le hδ) W fun E hn hu =>
          Finset.mem_filter.2 ⟨Finset.mem_univ _, hn, hu⟩
      have h : full Q W p ≤
          (Sp (X := X) (fun s => s ⊆ Metric.ball (σ.1 (u0 p)) (R p)) p).comap (B.b p) := by
        refine full_le_of_single Q fun T hT => ?_
        rw [Submodule.mem_comap]
        refine Sp_mono (fun s hs => ?_) p (B.carried p (by omega) T)
        have hne : T.val.Nonempty := Finset.card_pos.1 (by rw [T.2.1]; omega)
        obtain ⟨E, hE⟩ := hne
        obtain ⟨-, hn, u, hu⟩ := Finset.mem_filter.1 (hT hE)
        obtain ⟨e', he', hd⟩ := (Metric.infDist_lt_iff hn).1 hu
        have h1 := hmesh E.val E.2 _ (npt_mem Q T E hE) _ (subset_closure he')
        have h2 := σ.2 _ (Set.mem_range_self u) _ (Set.mem_range_self (u0 p))
        refine hs.trans (Metric.ball_subset_ball' ?_)
        have h3 := dist_triangle4 (npt Q T) e' (σ.1 u) (σ.1 (u0 p))
        rw [dist_comm e' (σ.1 u)] at h3
        have h4 := hr p (by omega)
        have h5 := hsum p hp
        linarith
      exact h hA)
    (by
      intro p hp σ h hh
      have hh' : ∃ i : Fin (p+2), h = sface σ i := by
        have h1 := Finsupp.support_finset_sum hh
        obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.1 h1
        exact ⟨i, Finset.mem_singleton.1 (Finsupp.support_single_subset hi)⟩
      obtain ⟨i, rfl⟩ := hh'
      refine Sp_mono (fun s hs => hs.trans (Metric.ball_subset_ball' ?_)) (p+1)
      have h1 := σ.2 _ (Set.mem_range_self (VFC.BarySubdiv.cofaceTop p i (u0 p))) _
        (Set.mem_range_self (u0 (p+1)))
      have h2 := hEE p hp
      change R' p + dist (σ.1 (VFC.BarySubdiv.cofaceTop p i (u0 p))) (σ.1 (u0 (p+1))) ≤ R (p+1)
      linarith)
    (by
      intro p hp σ z hz hr'
      exact hfill p hp _ z hz hr')
  intro k hk z hz hc
  obtain ⟨x, rfl⟩ := exists_emb δ' k z hz
  have hx : (smallBased (X := X) δ').toAug.Cyc k x := by
    cases k with
    | zero => trivial
    | succ k =>
      change (smallBased δ').bd k x = 0
      refine emb_injective δ' k ?_
      rw [map_zero]
      exact (emb_bd δ' k x).trans hc
  exact hfg k hk x hx

end ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.FiniteCW
end

import Mathlib

/-!
Ordered simplicial chains on a set of vertices and the acyclic carrier homotopy between two
chain maps whose values on each simplex lie in one simplex of the target.
-/

noncomputable section
namespace ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.NeighborhoodShadow.Comparison

set_option maxHeartbeats 1000000

variable {W W' : Type}

abbrev Ord (W : Type) (d : ℕ) : Type := (Fin (d+1) → W) →₀ ℚ

def ob (d : ℕ) : Ord W (d+1) →ₗ[ℚ] Ord W d :=
  Finsupp.linearCombination ℚ fun w : Fin (d+2) → W =>
    ∑ i : Fin (d+2), (-1 : ℚ)^i.val • Finsupp.single (w ∘ i.succAbove) 1

def omap (f : W → W') (d : ℕ) : Ord W d →ₗ[ℚ] Ord W' d :=
  Finsupp.lmapDomain ℚ ℚ (fun w : Fin (d+1) → W => f ∘ w)

def cone (u : W) (d : ℕ) : Ord W d →ₗ[ℚ] Ord W (d+1) :=
  Finsupp.lmapDomain ℚ ℚ (fun w : Fin (d+1) → W => (Fin.cons u w : Fin (d+2) → W))

def eps (d : ℕ) : Ord W d →ₗ[ℚ] ℚ := Finsupp.linearCombination ℚ fun _ => 1

theorem ob_single (d : ℕ) (w : Fin (d+2) → W) :
    ob d (Finsupp.single w 1) =
      ∑ i : Fin (d+2), (-1 : ℚ)^i.val • Finsupp.single (w ∘ i.succAbove) 1 := by
  rw [ob, Finsupp.linearCombination_single, one_smul]

theorem omap_single (f : W → W') (d : ℕ) (w : Fin (d+1) → W) (a : ℚ) :
    omap f d (Finsupp.single w a) = Finsupp.single (f ∘ w) a := by
  rw [omap, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]

theorem cone_single (u : W) (d : ℕ) (w : Fin (d+1) → W) (a : ℚ) :
    cone u d (Finsupp.single w a) = Finsupp.single (Fin.cons u w) a := by
  rw [cone, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]

theorem eps_single (d : ℕ) (w : Fin (d+1) → W) (a : ℚ) : eps d (Finsupp.single w a) = a := by
  rw [eps, Finsupp.linearCombination_single, smul_eq_mul, mul_one]

theorem ob_omap (f : W → W') (d : ℕ) (z : Ord W (d+1)) :
    ob d (omap f (d+1) z) = omap f d (ob d z) := by
  have h : (ob d).comp (omap f (d+1)) = (omap f d).comp (ob d) := by
    refine Finsupp.lhom_ext fun w a => ?_
    rw [← Finsupp.smul_single_one]
    simp only [LinearMap.comp_apply, map_smul, omap_single, ob_single, map_sum]
    rfl
  exact LinearMap.congr_fun h z

theorem cons_succAbove {d : ℕ} (u : W) (w : Fin (d+1) → W) (j : Fin (d+1)) :
    (Fin.cons u w : Fin (d+2) → W) ∘ (j.succ).succAbove =
      (Fin.cons u (w ∘ j.succAbove) : Fin (d+1) → W) := by
  funext k
  induction k using Fin.cases with
  | zero => rw [Function.comp_apply, Fin.succ_succAbove_zero, Fin.cons_zero, Fin.cons_zero]
  | succ k =>
    rw [Function.comp_apply, Fin.succ_succAbove_succ, Fin.cons_succ, Fin.cons_succ,
      Function.comp_apply]

theorem ob_cone (u : W) (d : ℕ) (t : Ord W (d+1)) :
    ob (d+1) (cone u (d+1) t) = t - cone u d (ob d t) := by
  have h : (ob (d+1)).comp (cone u (d+1)) = LinearMap.id - (cone u d).comp (ob d) := by
    refine Finsupp.lhom_ext fun w a => ?_
    rw [← Finsupp.smul_single_one]
    simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply, map_smul]
    congr 1
    rw [cone_single, ob_single, ob_single, map_sum, Fin.sum_univ_succ]
    have h0 : (Fin.cons u w : Fin (d+3) → W) ∘ (0 : Fin (d+3)).succAbove = w := by
      funext k
      rw [Function.comp_apply, Fin.zero_succAbove, Fin.cons_succ]
    rw [Fin.val_zero, pow_zero, one_smul, h0, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [cons_succAbove, Fin.val_succ, map_smul, cone_single, pow_succ, mul_neg_one, neg_smul]
  exact LinearMap.congr_fun h t

theorem ob_cone_zero (u : W) (t : Ord W 0) :
    ob 0 (cone u 0 t) = t - eps 0 t • Finsupp.single (fun _ => u) 1 := by
  have h : (ob 0).comp (cone u 0) =
      LinearMap.id - (LinearMap.toSpanSingleton ℚ (Ord W 0) (Finsupp.single (fun _ => u) 1)).comp
        (eps 0) := by
    refine Finsupp.lhom_ext fun w a => ?_
    rw [← Finsupp.smul_single_one]
    simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply, map_smul,
      LinearMap.toSpanSingleton_apply]
    try rw [eps_single, one_smul]
    congr 1
    rw [cone_single, ob_single, Fin.sum_univ_two]
    have h0 : (Fin.cons u w : Fin 2 → W) ∘ (0 : Fin 2).succAbove = w := by
      funext k
      rw [Function.comp_apply, Fin.zero_succAbove, Fin.cons_succ]
    have h1 : (Fin.cons u w : Fin 2 → W) ∘ (1 : Fin 2).succAbove = fun _ => u := by
      funext k
      fin_cases k
      rfl
    rw [h0, h1, Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_smul, neg_one_smul,
      ← sub_eq_add_neg]
  exact LinearMap.congr_fun h t

theorem eps_ob (t : Ord W 1) : eps 0 (ob 0 t) = 0 := by
  have h : (eps 0).comp (ob 0) = (0 : Ord W 1 →ₗ[ℚ] ℚ) := by
    refine Finsupp.lhom_ext fun w a => ?_
    rw [← Finsupp.smul_single_one]
    simp only [LinearMap.comp_apply, map_smul, LinearMap.zero_apply]
    rw [ob_single, Fin.sum_univ_two]
    simp only [map_add, map_smul, eps_single, Fin.val_zero, Fin.val_one, pow_zero, pow_one,
      one_smul, neg_one_smul, map_neg, add_neg_cancel, smul_zero]
  exact LinearMap.congr_fun h t

theorem single_eq_cone (d : ℕ) (w : Fin (d+2) → W) :
    (Finsupp.single w 1 : Ord W (d+1)) = cone (w 0) d (Finsupp.single (Fin.tail w) 1) := by
  rw [cone_single, Fin.cons_self_tail]

theorem ob_ob (d : ℕ) (z : Ord W (d+2)) : ob d (ob (d+1) z) = 0 := by
  induction d with
  | zero =>
    have h : (ob 0).comp (ob 1) = (0 : Ord W 2 →ₗ[ℚ] Ord W 0) := by
      refine Finsupp.lhom_ext fun w a => ?_
      rw [← Finsupp.smul_single_one]
      simp only [LinearMap.comp_apply, map_smul, LinearMap.zero_apply]
      rw [single_eq_cone, ob_cone, map_sub, ob_cone_zero, eps_ob, zero_smul, sub_zero,
        sub_self, smul_zero]
    exact LinearMap.congr_fun h z
  | succ d ih =>
    have h : (ob (d+1)).comp (ob (d+2)) = (0 : Ord W (d+3) →ₗ[ℚ] Ord W (d+1)) := by
      refine Finsupp.lhom_ext fun w a => ?_
      rw [← Finsupp.smul_single_one]
      simp only [LinearMap.comp_apply, map_smul, LinearMap.zero_apply]
      rw [single_eq_cone, ob_cone, map_sub, ob_cone, ih, map_zero, sub_zero, sub_self, smul_zero]
    exact LinearMap.congr_fun h z

/-! ### Supports -/

/-- Chains on the simplices whose vertex set satisfies `Φ`. -/
def InF (Φ : Set W → Prop) (d : ℕ) : Submodule ℚ (Ord W d) :=
  Finsupp.supported ℚ ℚ {w : Fin (d+1) → W | Φ (Set.range w)}

theorem single_mem_InF {Φ : Set W → Prop} {d : ℕ} {w : Fin (d+1) → W} (h : Φ (Set.range w))
    (a : ℚ) : Finsupp.single w a ∈ InF Φ d :=
  Finsupp.single_mem_supported ℚ a h

theorem InF_mono {Φ Ψ : Set W → Prop} (h : ∀ s, Φ s → Ψ s) (d : ℕ) : InF Φ d ≤ InF Ψ d :=
  Finsupp.supported_mono fun _ hw => h _ hw

/-- A property of linear combinations of the generators of `InF`. -/
theorem InF_le {Φ : Set W → Prop} {d : ℕ} (T : Submodule ℚ (Ord W d))
    (h : ∀ w : Fin (d+1) → W, Φ (Set.range w) → Finsupp.single w 1 ∈ T) : InF Φ d ≤ T := by
  rw [InF, Finsupp.supported_eq_span_single]
  refine Submodule.span_le.2 ?_
  rintro _ ⟨w, hw, rfl⟩
  exact h w hw

theorem eq_on_InF {Φ : Set W → Prop} {d : ℕ} {M : Type} [AddCommGroup M] [Module ℚ M]
    {f g : Ord W d →ₗ[ℚ] M}
    (h : ∀ w : Fin (d+1) → W, Φ (Set.range w) → f (Finsupp.single w 1) = g (Finsupp.single w 1))
    {z : Ord W d} (hz : z ∈ InF Φ d) : f z = g z :=
  InF_le (LinearMap.eqLocus f g) h hz

theorem map_InF {Φ : Set W → Prop} {Ψ : Set W' → Prop} {d e : ℕ} (f : Ord W d →ₗ[ℚ] Ord W' e)
    (h : ∀ w : Fin (d+1) → W, Φ (Set.range w) → f (Finsupp.single w 1) ∈ InF Ψ e)
    {z : Ord W d} (hz : z ∈ InF Φ d) : f z ∈ InF Ψ e :=
  InF_le ((InF Ψ e).comap f) h hz

theorem ob_InF {Φ : Set W → Prop} (hΦ : ∀ s t, s ⊆ t → Φ t → Φ s) (d : ℕ) {z : Ord W (d+1)}
    (hz : z ∈ InF Φ (d+1)) : ob d z ∈ InF Φ d := by
  refine map_InF (ob d) (fun w hw => ?_) hz
  rw [ob_single]
  refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (single_mem_InF ?_ _)
  exact hΦ _ _ (Set.range_comp_subset_range _ _) hw

theorem omap_InF {Φ : Set W → Prop} {Ψ : Set W' → Prop} (f : W → W')
    (h : ∀ d (w : Fin (d+1) → W), Φ (Set.range w) → Ψ (Set.range (f ∘ w))) (d : ℕ)
    {z : Ord W d} (hz : z ∈ InF Φ d) : omap f d z ∈ InF Ψ d := by
  refine map_InF (omap f d) (fun w hw => ?_) hz
  rw [omap_single]
  exact single_mem_InF (h d w hw) _

theorem cone_InF {S : Set W} {u : W} (hu : u ∈ S) (d : ℕ) {z : Ord W d}
    (hz : z ∈ InF (fun s => s ⊆ S) d) : cone u d z ∈ InF (fun s => s ⊆ S) (d+1) := by
  refine map_InF (cone u d) (fun w hw => ?_) hz
  rw [cone_single]
  refine single_mem_InF ?_ _
  rw [Fin.range_cons]
  exact Set.insert_subset hu hw

/-! ### The acyclic carrier homotopy -/

section Carrier

variable (K : Set W → Set W') (φ ψ : (d : ℕ) → Ord W d →ₗ[ℚ] Ord W' d)

/-- The homotopy on one simplex, built by coning from a vertex of its carrier. -/
def homGen : (d : ℕ) → (Fin (d+1) → W) → Ord W' (d+1)
  | 0, w => by
    classical
    exact if h : (K (Set.range w)).Nonempty then
      cone h.some 0 (ψ 0 (Finsupp.single w 1) - φ 0 (Finsupp.single w 1)) else 0
  | d+1, w => by
    classical
    exact if h : (K (Set.range w)).Nonempty then
      cone h.some (d+1) (ψ (d+1) (Finsupp.single w 1) - φ (d+1) (Finsupp.single w 1) -
        Finsupp.linearCombination ℚ (homGen d) (ob d (Finsupp.single w 1))) else 0

def hom (d : ℕ) : Ord W d →ₗ[ℚ] Ord W' (d+1) := Finsupp.linearCombination ℚ (homGen K φ ψ d)

theorem hom_single (d : ℕ) (w : Fin (d+1) → W) :
    hom K φ ψ d (Finsupp.single w 1) = homGen K φ ψ d w := by
  rw [hom, Finsupp.linearCombination_single, one_smul]

variable {K φ ψ} {Φ : Set W → Prop} (hΦ : ∀ s t, s ⊆ t → Φ t → Φ s)
  (hmono : ∀ s t, s ⊆ t → K s ⊆ K t)
  (hne : ∀ s, Φ s → s.Nonempty → (K s).Nonempty)
  (hφ : ∀ d (w : Fin (d+1) → W), Φ (Set.range w) →
    φ d (Finsupp.single w 1) ∈ InF (fun s => s ⊆ K (Set.range w)) d)
  (hψ : ∀ d (w : Fin (d+1) → W), Φ (Set.range w) →
    ψ d (Finsupp.single w 1) ∈ InF (fun s => s ⊆ K (Set.range w)) d)
  (hcφ : ∀ d (z : Ord W (d+1)), z ∈ InF Φ (d+1) → ob d (φ (d+1) z) = φ d (ob d z))
  (hcψ : ∀ d (z : Ord W (d+1)), z ∈ InF Φ (d+1) → ob d (ψ (d+1) z) = ψ d (ob d z))
  (heps : ∀ w : Fin 1 → W, Φ (Set.range w) →
    eps 0 (ψ 0 (Finsupp.single w 1)) = eps 0 (φ 0 (Finsupp.single w 1)))

include hΦ hmono hne hφ hψ hcφ hcψ heps

theorem hom_spec (d : ℕ) (w : Fin (d+1) → W) (hw : Φ (Set.range w)) :
    homGen K φ ψ d w ∈ InF (fun s => s ⊆ K (Set.range w)) (d+1) ∧
    ob d (homGen K φ ψ d w) = ψ d (Finsupp.single w 1) - φ d (Finsupp.single w 1) -
      (match d, w with
        | 0, _ => 0
        | e+1, w => hom K φ ψ e (ob e (Finsupp.single w 1))) := by
  induction d with
  | zero =>
    have hK := hne _ hw (Set.range_nonempty w)
    have hr : ψ 0 (Finsupp.single w 1) - φ 0 (Finsupp.single w 1) ∈
        InF (fun s => s ⊆ K (Set.range w)) 0 := sub_mem (hψ 0 w hw) (hφ 0 w hw)
    have e : homGen K φ ψ 0 w =
        cone hK.some 0 (ψ 0 (Finsupp.single w 1) - φ 0 (Finsupp.single w 1)) := by
      rw [homGen, dif_pos hK]
    rw [e]
    refine ⟨cone_InF hK.some_mem 0 hr, ?_⟩
    rw [ob_cone_zero, map_sub, heps w hw, sub_self, zero_smul, sub_zero]
    try exact (sub_zero _).symm
  | succ d ih =>
    have hK := hne _ hw (Set.range_nonempty w)
    have hfaces : ∀ i : Fin (d+2), Φ (Set.range (w ∘ i.succAbove)) := fun i =>
      hΦ _ _ (Set.range_comp_subset_range _ _) hw
    set t : Ord W d := ob d (Finsupp.single w 1) with ht
    have htΦ : t ∈ InF Φ d := ob_InF hΦ d (single_mem_InF hw 1)
    have hhom : hom K φ ψ d t ∈ InF (fun s => s ⊆ K (Set.range w)) (d+1) := by
      rw [ht, ob_single, map_sum]
      refine Submodule.sum_mem _ fun i _ => ?_
      rw [map_smul, hom_single]
      refine Submodule.smul_mem _ _ (InF_mono (fun s hs => hs.trans
        (hmono _ _ (Set.range_comp_subset_range _ _))) _ (ih _ (hfaces i)).1)
    have hr : ψ (d+1) (Finsupp.single w 1) - φ (d+1) (Finsupp.single w 1) - hom K φ ψ d t ∈
        InF (fun s => s ⊆ K (Set.range w)) (d+1) :=
      sub_mem (sub_mem (hψ _ w hw) (hφ _ w hw)) hhom
    have e : homGen K φ ψ (d+1) w = cone hK.some (d+1)
        (ψ (d+1) (Finsupp.single w 1) - φ (d+1) (Finsupp.single w 1) - hom K φ ψ d t) := by
      rw [homGen, dif_pos hK]
      rfl
    rw [e]
    refine ⟨cone_InF hK.some_mem (d+1) hr, ?_⟩
    -- the chain being coned is a cycle
    have hcycle : ob d (ψ (d+1) (Finsupp.single w 1) - φ (d+1) (Finsupp.single w 1) -
        hom K φ ψ d t) = 0 := by
      rw [map_sub, map_sub, hcψ d _ (single_mem_InF hw 1), hcφ d _ (single_mem_InF hw 1), ← ht]
      rw [sub_eq_zero]
      symm
      -- the homotopy identity on the boundary
      cases d with
      | zero =>
        have key : ∀ z ∈ InF Φ 0, (ob 0).comp (hom K φ ψ 0) z = (ψ 0 - φ 0) z := by
          intro z hz
          refine eq_on_InF (fun v hv => ?_) hz
          rw [LinearMap.comp_apply, hom_single, (ih v hv).2, LinearMap.sub_apply]
          exact sub_zero _
        exact key t htΦ
      | succ d =>
        have key : ∀ z ∈ InF Φ (d+1), (ob (d+1)).comp (hom K φ ψ (d+1)) z =
            (ψ (d+1) - φ (d+1) - (hom K φ ψ d).comp (ob d)) z := by
          intro z hz
          refine eq_on_InF (fun v hv => ?_) hz
          rw [LinearMap.comp_apply, hom_single, (ih v hv).2]
          rfl
        have h := key t htΦ
        rw [LinearMap.comp_apply] at h
        rw [h, LinearMap.sub_apply, LinearMap.sub_apply, LinearMap.comp_apply, ht, ob_ob,
          map_zero, sub_zero]
    rw [ob_cone, hcycle, map_zero, sub_zero]

/-- Two chain maps carried by the same simplices are homotopic. -/
theorem carrier_homotopy :
    (∀ z ∈ InF Φ 0, ob 0 (hom K φ ψ 0 z) = ψ 0 z - φ 0 z) ∧
    (∀ d, ∀ z ∈ InF Φ (d+1), ob (d+1) (hom K φ ψ (d+1) z) =
      ψ (d+1) z - φ (d+1) z - hom K φ ψ d (ob d z)) ∧
    (∀ (Ψ : Set W' → Prop), (∀ s t, s ⊆ t → Ψ t → Ψ s) → (∀ s, Φ s → Ψ (K s)) →
      ∀ d, ∀ z ∈ InF Φ d, hom K φ ψ d z ∈ InF Ψ (d+1)) := by
  have spec := hom_spec hΦ hmono hne hφ hψ hcφ hcψ heps
  refine ⟨fun z hz => ?_, fun d z hz => ?_, fun Ψ hΨ hK d z hz => ?_⟩
  · have key : (ob 0).comp (hom K φ ψ 0) z = (ψ 0 - φ 0) z := by
      refine eq_on_InF (fun v hv => ?_) hz
      rw [LinearMap.comp_apply, hom_single, (spec 0 v hv).2, LinearMap.sub_apply]
      exact sub_zero _
    exact key
  · have key : (ob (d+1)).comp (hom K φ ψ (d+1)) z =
        (ψ (d+1) - φ (d+1) - (hom K φ ψ d).comp (ob d)) z := by
      refine eq_on_InF (fun v hv => ?_) hz
      rw [LinearMap.comp_apply, hom_single, (spec (d+1) v hv).2]
      rfl
    exact key
  · refine map_InF (hom K φ ψ d) (fun w hw => ?_) hz
    rw [hom_single]
    exact InF_mono (fun s hs => hΨ s _ hs (hK _ hw)) _ (spec d w hw).1

end Carrier

end ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.NeighborhoodShadow.Comparison

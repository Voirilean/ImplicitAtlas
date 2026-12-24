import ImplicitAtlas.Impl.Full.GA.ReliefStalk.Sheaf

/-!
# The local computations in the models (Pardon A.6.2, A.6.3, A.6.7)

At an interior point the chart is Euclidean space, at a boundary point the half space
`[0, ∞) × ℝ^m`.  Simplices give the generators; the complement of a truncated simplex in the
half space is star shaped, so the relative homology of the half space vanishes and a relative
cycle of the cone is determined by its boundary part.
-/

open CategoryTheory CategoryTheory.Limits TopologicalSpace Topology Opposite
open ImplicitAtlas.Full ImplicitAtlas.Full.GA ImplicitAtlas.Full.HA ImplicitAtlas.Full.HA.SmallChains
open ImplicitAtlas.Full.HA.Impl.LocalExcision ImplicitAtlas.Full.HA.PointHomology

noncomputable section

set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 1600000

namespace ImplicitAtlas.Full.GA.Impl.ReliefStalk

/-- Composing an open embedding into the target of a chart with the inverse chart. -/
theorem openEmbedding_symm {M H V : Type} [TopologicalSpace M] [TopologicalSpace H]
    [TopologicalSpace V] (χ : PartialHomeomorph M H) (g : V → H) (hg : IsOpenEmbedding g)
    (h : ∀ v, g v ∈ χ.target) : IsOpenEmbedding (fun v => χ.symm (g v)) := by
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap
    (χ.continuousOn_symm.comp_continuous hg.continuous h) ?_ ?_
  · intro a b hab
    have := congrArg χ hab
    rw [χ.right_inv (h a), χ.right_inv (h b)] at this
    exact hg.injective this
  · intro O hO
    have e : (fun v => χ.symm (g v)) '' O = χ.symm '' (g '' O) := by
      rw [Set.image_image]
    rw [e]
    refine χ.symm.isOpen_image_of_subset_source (hg.isOpenMap O hO) ?_
    rintro _ ⟨v, _, rfl⟩
    exact h v

variable (R : Type) [CommRing R] {M : Type} [TopologicalSpace M] [T2Space M] {B : Set M}

/-- Supports are reflected by an injective map. -/
theorem supp_comap {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X,Y))
    (hf : Function.Injective f) {A : Set X} {B : Set Y} (h : f ⁻¹' B ⊆ A) {n : ℕ}
    {c : singularChain R X n} (hc : push R n f c ∈ supp R B n) : c ∈ supp R A n := by
  have hi : Function.Injective (fun σ : C(Pt n, X) => f.comp σ) := fun σ τ e =>
    ContinuousMap.ext fun t => hf (DFunLike.congr_fun e t)
  classical
  let c' : C(Pt n, X) →₀ R := c
  refine (Finsupp.mem_supported R c').mpr fun σ hσ => ?_
  have hm : f.comp σ ∈ (show C(Pt n, Y) →₀ R from push R n f c).support := by
    rw [push_eq_mapDomain, Finsupp.mapDomain_support_of_injective hi]
    exact Finset.mem_image_of_mem _ hσ
  have := (Finsupp.mem_supported R _).mp hc hm
  rintro _ ⟨u, rfl⟩
  exact h (this ⟨u, rfl⟩)

/-! ## Interior points -/

theorem interior_nbhd (hB : IsClosed B) (n : ℕ) (e : PartialHomeomorph M (EuclideanSpace ℝ (Fin n)))
    (y : M) (hy : y ∈ e.source) (hyB : y ∉ B) (N : Opens M) (hyN : y ∈ N) :
    ∃ (W : Opens M) (K : Set M), y ∈ W ∧ (W : Set M) ⊆ K ∧ K ⊆ (N : Set M) ∧ IsCompact K ∧
      (∀ x ∈ K, x ∉ B) ∧ Good (R := R) (B := B) n W := by
  let O : Set (EuclideanSpace ℝ (Fin n)) := e.target ∩ e.symm ⁻¹' ((N : Set M) ∩ Bᶜ)
  have hO : IsOpen O :=
    e.continuousOn_symm.isOpen_inter_preimage e.open_target (N.2.inter hB.isOpen_compl)
  have hyO : e y ∈ O := by
    refine ⟨e.map_source hy, ?_⟩
    show e.symm (e y) ∈ (N : Set M) ∩ Bᶜ
    rw [e.left_inv hy]
    exact ⟨hyN, hyB⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hO (e y) hyO
  obtain ⟨p, hp, hpy⟩ := exists_basis_around (E := EuclideanSpace ℝ (Fin n)) (n := n)
    finrank_euclideanSpace_fin (e y) ε hε
  let S : Set (EuclideanSpace ℝ (Fin n)) := {x | ∀ i, 0 ≤ p.coord i x}
  have hS : IsCompact S := nonneg_compact p
  have hSO : S ⊆ O := by
    intro x hx
    refine hball ?_
    rw [← p.linear_combination_coord_eq_self x]
    exact (convex_ball (e y) ε).sum_mem (fun i _ => hx i) (p.sum_coord_apply_eq_one x)
      (fun i _ => hp i)
  let V := openPart n p (fun _ => 0)
  have hV : IsOpen V := openPart_open n p _
  have hVS : V ⊆ S := fun x hx i => (hx i).le
  have hVt : ∀ v : ↥V, v.1 ∈ e.target := fun v => (hSO (hVS v.2)).1
  have hψ : IsOpenEmbedding (fun v : ↥V => e.symm v.1) :=
    openEmbedding_symm e Subtype.val hV.isOpenEmbedding_subtypeVal hVt
  let ψ : C(↥V, M) := ⟨_, hψ.continuous⟩
  have hψB : ∀ v, ψ v ∉ B := fun v => (hSO (hVS v.2)).2.2
  let W : Opens M := ⟨e.source ∩ e ⁻¹' V, e.continuousOn.isOpen_inter_preimage e.open_source hV⟩
  have hyW : y ∈ W := by
    refine ⟨hy, fun i => ?_⟩
    rw [hpy i]
    positivity
  refine ⟨W, e.symm '' S, hyW, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    exact ⟨e x, hVS hx.2, e.left_inv hx.1⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact (hSO hx).2.1
  · exact hS.image_of_continuousOn (e.continuousOn_symm.mono fun x hx => (hSO hx).1)
  · rintro _ ⟨x, hx, rfl⟩
    exact (hSO hx).2.2
  · refine good_of_simplex n hB p (fun _ => 0) (fun _ => le_rfl) ψ hψ hψB W fun x _ => ?_
    constructor
    · intro hx
      exact ⟨⟨e x, hx.2⟩, e.left_inv hx.1⟩
    · rintro ⟨v, rfl⟩
      refine ⟨e.map_target (hVt v), ?_⟩
      show e (e.symm v.1) ∈ V
      rw [e.right_inv (hVt v)]
      exact v.2

/-! ## The half space -/

abbrev Half (m : ℕ) := Set.Ici (0 : ℝ) × EuclideanSpace ℝ (Fin m)

abbrev Amb (m : ℕ) := ℝ × EuclideanSpace ℝ (Fin m)

def incH (m : ℕ) : C(Half m, Amb m) :=
  ⟨fun w => (w.1.1, w.2), (continuous_subtype_val.comp continuous_fst).prod_mk continuous_snd⟩

theorem incH_emb (m : ℕ) : IsEmbedding (incH m) :=
  IsEmbedding.subtypeVal.prodMap IsEmbedding.id

theorem incH_range (m : ℕ) (x : Amb m) (h : 0 ≤ x.1) : x ∈ Set.range (incH m) :=
  ⟨(⟨x.1, h⟩, x.2), rfl⟩

/-- An open subset of the open half space, seen in the half space. -/
theorem openPart_half {m : ℕ} (V : Set (Amb m)) (hV : IsOpen V) (hpos : ∀ x ∈ V, 0 < x.1) :
    ∃ g : C(↥V, Half m), IsOpenEmbedding g ∧ ∀ v, incH m (g v) = v.1 := by
  let g : ↥V → Half m := fun v => (⟨v.1.1, (hpos _ v.2).le⟩, v.1.2)
  have hg : Continuous g :=
    ((continuous_fst.comp continuous_subtype_val).subtype_mk _).prod_mk
      (continuous_snd.comp continuous_subtype_val)
  refine ⟨⟨g, hg⟩, IsOpenEmbedding.of_continuous_injective_isOpenMap hg ?_ ?_, fun _ => rfl⟩
  · intro a b h
    exact Subtype.ext (congrArg (incH m) h)
  · intro O hO
    have e : g '' O = incH m ⁻¹' (Subtype.val '' O) := by
      ext w
      constructor
      · rintro ⟨v, hv, rfl⟩
        exact ⟨v, hv, rfl⟩
      · rintro ⟨v, hv, h⟩
        refine ⟨v, hv, (incH_emb m).injective ?_⟩
        exact h
    change IsOpen (g '' O)
    rw [e]
    exact (hV.isOpenMap_subtype_val O hO).preimage (incH m).continuous

/-- The inclusion of the half space is an isomorphism on local homology at interior points. -/
theorem incH_point_bij (m : ℕ) (v : Half m) (hv : 0 < v.1.1) (n : ℕ)
    (h : Set.MapsTo (incH m) ({v}ᶜ : Set (Half m)) ({incH m v}ᶜ : Set (Amb m))) :
    Function.Bijective (pm (R := R) _ _ (incH m) h n) := by
  let V : Set (Amb m) := {x | 0 < x.1}
  have hV : IsOpen V := isOpen_lt continuous_const continuous_fst
  obtain ⟨g, hg, hge⟩ := openPart_half V hV (fun _ h => h)
  let f : C(↥V, Amb m) := ⟨Subtype.val, continuous_subtype_val⟩
  have hgv : g ⟨incH m v, hv⟩ = v := (incH_emb m).injective (hge _)
  let A : Set ↥V := g ⁻¹' ({v}ᶜ : Set (Half m))
  have h1 : Set.MapsTo g A ({v}ᶜ : Set (Half m)) := fun _ hx => hx
  have h2 : Set.MapsTo f A ({incH m v}ᶜ : Set (Amb m)) := by
    intro x hx e
    refine hx ?_
    have e' : x.1 = incH m v := e
    exact (incH_emb m).injective ((hge x).trans e')
  have b1 := emb_bij (R := R) g hg {v} isClosed_singleton
    (Set.singleton_subset_iff.mpr ⟨_, hgv⟩) A rfl h1 n
  have b2 := emb_bij (R := R) f hV.isOpenEmbedding_subtypeVal {incH m v} isClosed_singleton
    (Set.singleton_subset_iff.mpr ⟨⟨_, hv⟩, rfl⟩) A (by
      ext x
      constructor
      · intro hx
        exact h2 hx
      · intro hx e
        refine hx ?_
        have e' : g x = v := e
        exact Set.mem_singleton_iff.mpr ((hge x).symm.trans (congrArg (incH m) e'))) h2 n
  have key : (pm (R := R) _ _ (incH m) h n : _ → _) ∘ pm A _ g h1 n = pm A _ f h2 n := by
    funext x
    rw [Function.comp_apply, pm_comp]
    exact pm_congr _ _ _ _ (ContinuousMap.ext fun x => hge x) _ _
  rw [← Function.Bijective.of_comp_iff _ b1, key]
  exact b2

section Boundary

variable {m : ℕ} (χ : PartialHomeomorph M (Half m))

/-- Homology of `M` near a compact set of the chart is homology of the half space. -/
theorem chart_bij (Z : Set (Half m)) (hZ : IsCompact Z) (hZt : Z ⊆ χ.target) (n : ℕ) :
    ∃ θ : (singularPair R Zᶜ).homology n ≃ₗ[R]
        (singularPair R (χ.symm '' Z)ᶜ).homology n,
      ∀ (σ : C(Pt n, Half m)) (hσ : ∀ u, σ u ∈ χ.target) (τ : C(Pt n, M)),
        (∀ u, τ u = χ.symm (σ u)) → Rel R Zᶜ n (single R σ 1) →
          Rel R (χ.symm '' Z)ᶜ n (single R τ 1) ∧
          θ (cl R Zᶜ n (single R σ 1)) = cl R (χ.symm '' Z)ᶜ n (single R τ 1) := by
  let T : Set (Half m) := χ.target
  have hT : IsOpen T := χ.open_target
  let f : C(↥T, Half m) := ⟨Subtype.val, continuous_subtype_val⟩
  have hρ : IsOpenEmbedding (fun t : ↥T => χ.symm t.1) :=
    openEmbedding_symm χ Subtype.val hT.isOpenEmbedding_subtypeVal fun t => t.2
  let ρ : C(↥T, M) := ⟨_, hρ.continuous⟩
  let A : Set ↥T := Subtype.val ⁻¹' Zᶜ
  have hK : IsCompact (χ.symm '' Z) :=
    hZ.image_of_continuousOn (χ.continuousOn_symm.mono hZt)
  have h1 : Set.MapsTo f A Zᶜ := fun _ h => h
  have eA : A = ρ ⁻¹' (χ.symm '' Z)ᶜ := by
    ext t
    constructor
    · rintro ht ⟨w, hw, e⟩
      have := congrArg χ e
      rw [χ.right_inv (hZt hw)] at this
      have e2 : χ (ρ t) = t.1 := χ.right_inv t.2
      exact ht (show t.1 ∈ Z from (this.trans e2) ▸ hw)
    · intro ht h
      exact ht ⟨t.1, h, rfl⟩
  have h2 : Set.MapsTo ρ A (χ.symm '' Z)ᶜ := by
    intro t ht
    rw [eA] at ht
    exact ht
  have b1 := emb_bij (R := R) f hT.isOpenEmbedding_subtypeVal Z hZ.isClosed
    (fun w hw => ⟨⟨w, hZt hw⟩, rfl⟩) A rfl h1 n
  have b2 := emb_bij (R := R) ρ hρ (χ.symm '' Z) hK.isClosed
    (by
      rintro _ ⟨w, hw, rfl⟩
      exact ⟨⟨w, hZt hw⟩, rfl⟩) A eA h2 n
  refine ⟨(LinearEquiv.ofBijective _ b1).symm.trans (LinearEquiv.ofBijective _ b2),
    fun σ hσ τ hτ hrel => ?_⟩
  let σT : C(Pt n, ↥T) := ⟨fun u => ⟨σ u, hσ u⟩, σ.continuous.subtype_mk _⟩
  have e1 : push R n f (single R σT 1) = single R σ 1 := by
    rw [push_single]
    congr 1
  have e2 : push R n ρ (single R σT 1) = single R τ 1 := by
    rw [push_single]
    congr 1
    exact ContinuousMap.ext fun u => (hτ u).symm
  have relT : Rel R A n (single R σT 1) := by
    cases n with
    | zero => exact rel_zero _ _
    | succ k =>
      rw [rel_succ] at hrel ⊢
      rw [← e1, push_bd] at hrel
      refine supp_reflect R T Zᶜ k _ hrel
  have p1 := pm_cl (R := R) f h1 relT
  have p2 := pm_cl (R := R) ρ h2 relT
  rw [e1] at p1
  rw [e2] at p2
  refine ⟨p2.1, ?_⟩
  rw [LinearEquiv.trans_apply]
  have e3 : (LinearEquiv.ofBijective _ b1).symm (cl R Zᶜ n (single R σ 1)) =
      cl R A n (single R σT 1) := by
    rw [LinearEquiv.symm_apply_eq]
    exact p1.2.symm
  rw [e3]
  exact p2.2

variable (hχ : ∀ z ∈ χ.source, z ∈ B ↔ (χ z).1.1 = 0)

/-- The traces of the chart on the boundary. -/
def bdPart : Set (EuclideanSpace ℝ (Fin m)) := {y | ((⟨0, Set.left_mem_Ici⟩ : Set.Ici (0 : ℝ)), y) ∈ χ.target}

theorem bdPart_open : IsOpen (bdPart χ) :=
  χ.open_target.preimage (continuous_const.prod_mk continuous_id)

theorem bd_bij (hB : IsClosed B) (hχ : ∀ z ∈ χ.source, z ∈ B ↔ (χ z).1.1 = 0)
    (Z : Set (EuclideanSpace ℝ (Fin m))) (hZ : IsCompact Z) (hZt : Z ⊆ bdPart χ)
    (K : Set ↥B) (hK : IsCompact K)
    (hKZ : ∀ w : ↥B, w ∈ K ↔ w.1 ∈ χ.source ∧ (χ w.1).2 ∈ Z) (n : ℕ) :
    ∃ θ : (singularPair R Zᶜ).homology n ≃ₗ[R] (singularPair R Kᶜ).homology n,
      ∀ (σ : C(Pt n, EuclideanSpace ℝ (Fin m))) (hσ : ∀ u, σ u ∈ bdPart χ) (τ : C(Pt n, ↥B)),
        (∀ u, (τ u).1 = χ.symm (⟨0, Set.left_mem_Ici⟩, σ u)) → Rel R Zᶜ n (single R σ 1) →
          Rel R Kᶜ n (single R τ 1) ∧
          θ (cl R Zᶜ n (single R σ 1)) = cl R Kᶜ n (single R τ 1) := by
  let T : Set (EuclideanSpace ℝ (Fin m)) := bdPart χ
  have hT : IsOpen T := bdPart_open χ
  let zero : Set.Ici (0 : ℝ) := ⟨0, Set.left_mem_Ici⟩
  have hmem : ∀ t : ↥T, χ.symm (zero, t.1) ∈ B := by
    intro t
    refine (hχ _ (χ.map_target t.2)).mpr ?_
    rw [χ.right_inv t.2]
  let ρ0 : ↥T → ↥B := fun t => ⟨χ.symm (zero, t.1), hmem t⟩
  have hρc : Continuous ρ0 :=
    (χ.continuousOn_symm.comp_continuous
      (continuous_const.prod_mk continuous_subtype_val) fun t => t.2).subtype_mk _
  have hχρ : ∀ t : ↥T, χ (ρ0 t).1 = (zero, t.1) := fun t => χ.right_inv t.2
  have hρ : IsOpenEmbedding ρ0 := by
    refine IsOpenEmbedding.of_continuous_injective_isOpenMap hρc ?_ ?_
    · intro a b h
      have := congrArg (fun w : ↥B => (χ w.1).2) h
      simp only [hχρ] at this
      exact Subtype.ext this
    · intro O hO
      have e : ρ0 '' O = Subtype.val ⁻¹'
          (χ.source ∩ χ ⁻¹' (Prod.snd ⁻¹' (Subtype.val '' O))) := by
        ext w
        constructor
        · rintro ⟨t, ht, rfl⟩
          refine ⟨χ.map_target t.2, ?_⟩
          show (χ (ρ0 t).1).2 ∈ Subtype.val '' O
          rw [hχρ]
          exact ⟨t, ht, rfl⟩
        · rintro ⟨hs, t, ht, h⟩
          refine ⟨t, ht, Subtype.ext ?_⟩
          have h0 : (χ w.1).1 = zero := Subtype.ext ((hχ _ hs).mp w.2)
          have e : χ w.1 = (zero, t.1) := Prod.ext h0 h.symm
          show χ.symm (zero, t.1) = w.1
          rw [← e, χ.left_inv hs]
      rw [e]
      refine (χ.continuousOn.isOpen_inter_preimage χ.open_source ?_).preimage continuous_subtype_val
      exact (hT.isOpenMap_subtype_val O hO).preimage continuous_snd
  let f : C(↥T, EuclideanSpace ℝ (Fin m)) := ⟨Subtype.val, continuous_subtype_val⟩
  let ρ : C(↥T, ↥B) := ⟨ρ0, hρc⟩
  let A : Set ↥T := Subtype.val ⁻¹' Zᶜ
  have h1 : Set.MapsTo f A Zᶜ := fun _ h => h
  have eA : A = ρ ⁻¹' Kᶜ := by
    ext t
    have e : ρ t ∈ K ↔ t.1 ∈ Z := by
      rw [hKZ]
      change (ρ0 t).1 ∈ χ.source ∧ (χ (ρ0 t).1).2 ∈ Z ↔ _
      rw [hχρ]
      exact ⟨fun h => h.2, fun h => ⟨χ.map_target t.2, h⟩⟩
    exact not_congr e.symm
  have h2 : Set.MapsTo ρ A Kᶜ := by
    intro t ht
    rw [eA] at ht
    exact ht
  have b1 := emb_bij (R := R) f hT.isOpenEmbedding_subtypeVal Z hZ.isClosed
    (fun w hw => ⟨⟨w, hZt hw⟩, rfl⟩) A rfl h1 n
  have hKc : IsClosed K := hK.isClosed
  have b2 := emb_bij (R := R) ρ hρ K hKc
    (by
      intro w hw
      obtain ⟨hs, hZw⟩ := (hKZ w).mp hw
      refine ⟨⟨_, hZt hZw⟩, Subtype.ext ?_⟩
      have h0 : (χ w.1).1 = zero := Subtype.ext ((hχ _ hs).mp w.2)
      have e : χ w.1 = (zero, (χ w.1).2) := Prod.ext h0 rfl
      show χ.symm (zero, (χ w.1).2) = w.1
      rw [← e, χ.left_inv hs]) A eA h2 n
  refine ⟨(LinearEquiv.ofBijective _ b1).symm.trans (LinearEquiv.ofBijective _ b2),
    fun σ hσ τ hτ hrel => ?_⟩
  let σT : C(Pt n, ↥T) := ⟨fun u => ⟨σ u, hσ u⟩, σ.continuous.subtype_mk _⟩
  have e1 : push R n f (single R σT 1) = single R σ 1 := by
    rw [push_single]
    congr 1
  have e2 : push R n ρ (single R σT 1) = single R τ 1 := by
    rw [push_single]
    congr 1
    exact ContinuousMap.ext fun u => Subtype.ext (hτ u).symm
  have relT : Rel R A n (single R σT 1) := by
    cases n with
    | zero => exact rel_zero _ _
    | succ k =>
      rw [rel_succ] at hrel ⊢
      rw [← e1, push_bd] at hrel
      refine supp_reflect R T Zᶜ k _ hrel
  have p1 := pm_cl (R := R) f h1 relT
  have p2 := pm_cl (R := R) ρ h2 relT
  rw [e1] at p1
  rw [e2] at p2
  refine ⟨p2.1, ?_⟩
  rw [LinearEquiv.trans_apply]
  have e3 : (LinearEquiv.ofBijective _ b1).symm (cl R Zᶜ n (single R σ 1)) =
      cl R A n (single R σT 1) := by
    rw [LinearEquiv.symm_apply_eq]
    exact p1.2.symm
  rw [e3]
  exact p2.2

end Boundary

/-! ## The truncated simplex in the half space -/

section Truncated

variable {m : ℕ} (Q : AffineBasis (Fin (m+2)) ℝ (Amb m)) (c : Fin (m+2) → ℝ) (h : ℝ)

/-- The complement of a truncated simplex in the half space has no relative homology. -/
theorem half_zero (hh : 0 < h) (hQ0 : (Q 0).1 = h) (hc0 : c 0 = 0) (hc : ∀ i : Fin (m+1), 0 < c i.succ)
    (coord0 : ∀ x : Amb m, Q.coord 0 x = x.1 / h) (Z : Set (Half m))
    (hZ : Z = incH m ⁻¹' {x | ∀ i, c i ≤ Q.coord i x})
    (v : (singularPair R Zᶜ).homology (m+1)) : v = 0 := by
  obtain ⟨β, hβ, rfl⟩ := cl_surj Zᶜ (m+1) v
  rw [cl_eq_zero_iff hβ]
  rw [rel_succ] at hβ
  let H : Set (Amb m) := {x | 0 ≤ x.1}
  let Y : Set (Amb m) := ⋃ i : Fin (m+1), H ∩ {x | Q.coord i.succ x < c i.succ}
  have hQ0H : Q 0 ∈ H := by
    show 0 ≤ (Q 0).1
    rw [hQ0]
    exact hh.le
  have hH : Convex ℝ H := (convex_Ici (0 : ℝ)).linear_preimage (LinearMap.fst ℝ ℝ _)
  have hY : StarConvex ℝ (Q 0) Y := by
    refine starConvex_iUnion fun i => ?_
    refine (hH.inter ((convex_Iio (c i.succ)).affine_preimage (Q.coord i.succ))).starConvex
      ⟨hQ0H, ?_⟩
    show Q.coord i.succ (Q 0) < c i.succ
    rw [Q.coord_apply_ne (Fin.succ_ne_zero i)]
    exact hc i
  have hYimg : incH m '' Zᶜ = Y := by
    ext x
    constructor
    · rintro ⟨w, hw, rfl⟩
      have hx0 : 0 ≤ (incH m w).1 := w.1.2
      have : ¬ ∀ i, c i ≤ Q.coord i (incH m w) := fun hall => hw (by rw [hZ]; exact hall)
      obtain ⟨j, hj⟩ := not_forall.mp this
      rw [not_le] at hj
      rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨i, rfl⟩
      · rw [hc0, coord0] at hj
        exact absurd hj (not_lt.mpr (div_nonneg hx0 hh.le))
      · exact Set.mem_iUnion.mpr ⟨i, hx0, hj⟩
    · intro hx
      obtain ⟨i, hx0, hi⟩ := Set.mem_iUnion.mp hx
      obtain ⟨w, rfl⟩ := incH_range m x hx0
      refine ⟨w, fun hw => ?_, rfl⟩
      rw [hZ] at hw
      exact absurd (hw i.succ) (not_le.mpr hi)
  let β' := push R (m+1) (incH m) β
  have hβ'H : β' ∈ supp R H (m+1) := by
    have : push R (m+1) (incH m) β ∈ supp R (Set.range (incH m)) (m+1) := by
      have huniv : β ∈ supp R (Set.univ : Set (Half m)) (m+1) :=
        (Finsupp.mem_supported R _).mpr fun _ _ => Set.subset_univ _
      exact push_supp (incH m) (fun w _ => Set.mem_range_self w) huniv
    refine supp_mono ?_ _ this
    rintro _ ⟨w, rfl⟩
    exact w.1.2
  have hdβ : bd R m β' ∈ supp R Y m := by
    rw [push_bd, ← hYimg]
    exact push_supp (incH m) (Set.mapsTo_image _ _) hβ
  obtain ⟨t, ht, htb⟩ := acyclic_red R hY m (bd R m β') hdβ (isRed_bd R m β')
  have htH : t ∈ supp R H (m+1) := by
    refine supp_mono ?_ _ ht
    exact Set.iUnion_subset fun _ => Set.inter_subset_left
  obtain ⟨q, hq, hqb⟩ := acyclic_succ R (hH.starConvex hQ0H) (q := m) (c := β' - t)
    (Submodule.sub_mem _ hβ'H htH) (by rw [map_sub, htb, sub_self])
  have hqimg : q ∈ supp R (incH m '' Set.univ) (m+2) := by
    refine supp_mono ?_ _ hq
    intro x hx
    rw [Set.image_univ]
    exact incH_range m x hx
  obtain ⟨q₀, _, hq₀⟩ := lift_supp (incH m) (incH_emb m) Set.univ (m+2) q hqimg
  obtain ⟨t₀, ht₀, ht₀e⟩ := lift_supp (incH m) (incH_emb m) Zᶜ (m+1) t (by rw [hYimg]; exact ht)
  refine ⟨q₀, ?_⟩
  have e : β - bd R (m+1) q₀ = t₀ := by
    refine push_inj (incH m) (incH_emb m).injective _ ?_
    rw [map_sub, ← push_bd, hq₀, ht₀e, hqb]
    exact sub_sub_cancel _ _
  rw [e]
  exact ht₀

end Truncated

/-! ## Boundary points -/

theorem exists_datum (hB : IsClosed B) (m : ℕ) (χ : PartialHomeomorph M (Half m))
    (hχ : ∀ z ∈ χ.source, z ∈ B ↔ (χ z).1.1 = 0) (z : ↥B) (hz : z.1 ∈ χ.source)
    (N₀ : Opens M) (hzN : z.1 ∈ N₀) : Nonempty (Datum R B (m+1) N₀ z) := by
  let y₀ : EuclideanSpace ℝ (Fin m) := (χ z.1).2
  let zero : Set.Ici (0 : ℝ) := ⟨0, Set.left_mem_Ici⟩
  have hχz : χ z.1 = (zero, y₀) := Prod.ext (Subtype.ext ((hχ _ hz).mp z.2)) rfl
  let O : Set (Half m) := χ.target ∩ χ.symm ⁻¹' (N₀ : Set M)
  have hO : IsOpen O := χ.continuousOn_symm.isOpen_inter_preimage χ.open_target N₀.2
  have hzO : χ z.1 ∈ O := by
    refine ⟨χ.map_source hz, ?_⟩
    show χ.symm (χ z.1) ∈ (N₀ : Set M)
    rw [χ.left_inv hz]
    exact hzN
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hO (χ z.1) hzO
  have hball' : ∀ w : Half m, incH m w ∈ Metric.ball ((0 : ℝ), y₀) ε → w ∈ O := by
    intro w hw
    refine hball ?_
    rw [hχz]
    exact hw
  obtain ⟨P, hP, hPy⟩ := exists_basis_around (E := EuclideanSpace ℝ (Fin m)) (n := m)
    finrank_euclideanSpace_fin y₀ (ε/2) (half_pos hε)
  let h : ℝ := ε/2
  have hh : 0 < h := half_pos hε
  let q : Fin (m+2) → Amb m := Fin.cons (h, y₀) (fun i => (0, P i))
  have hq0 : q 0 = (h, y₀) := rfl
  have hqs : ∀ i : Fin (m+1), q i.succ = (0, P i) := fun i => rfl
  have hind : AffineIndependent ℝ q := by
    rw [affineIndependent_iff]
    intro s w hs hv i hi
    classical
    let w' : Fin (m+2) → ℝ := fun j => if j ∈ s then w j else 0
    have h1 : ∑ j, w' j = 0 := by
      simp only [w']
      rw [Finset.sum_ite_mem, Finset.univ_inter]
      exact hs
    have h2 : ∑ j, w' j • q j = 0 := by
      have e : ∀ j, w' j • q j = if j ∈ s then w j • q j else 0 := fun j => by
        simp only [w']
        split
        · rfl
        · exact zero_smul _ _
      simp only [e]
      rw [Finset.sum_ite_mem, Finset.univ_inter]
      exact hv
    rw [Fin.sum_univ_succ] at h1 h2
    have h21 := congrArg Prod.fst h2
    have h22 := congrArg Prod.snd h2
    simp only [Prod.fst_add, Prod.fst_sum, Prod.smul_fst, hq0, hqs, smul_eq_mul, mul_zero,
      Finset.sum_const_zero, add_zero, Prod.fst_zero] at h21
    have hw0 : w' 0 = 0 := (mul_eq_zero.mp h21).resolve_right hh.ne'
    simp only [Prod.snd_add, Prod.snd_sum, Prod.smul_snd, hq0, hqs, hw0, zero_smul, zero_add,
      Prod.snd_zero] at h22
    rw [hw0, zero_add] at h1
    have h3 := (affineIndependent_iff.mp P.ind) Finset.univ (fun j => w' j.succ) h1 h22
    have h4 : ∀ j, w' j = 0 := by
      intro j
      refine Fin.cases hw0 (fun j => ?_) j
      exact h3 j (Finset.mem_univ _)
    have := h4 i
    simpa [w', hi] using this
  have hspan : affineSpan ℝ (Set.range q) = ⊤ :=
    hind.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr (by
      rw [Fintype.card_fin, Module.finrank_prod, Module.finrank_self,
        finrank_euclideanSpace_fin]
      omega)
  let Q : AffineBasis (Fin (m+2)) ℝ (Amb m) := ⟨q, hind, hspan⟩
  have hQ : ∀ i, Q i = q i := fun _ => rfl
  have hQval : ∀ (w : Fin (m+2) → ℝ), ∑ i, w i = 1 → ∀ i, Q.coord i (∑ j, w j • q j) = w i := by
    intro w hw i
    have e := Q.coord_apply_combination_of_mem (Finset.mem_univ i) (w := w) hw
    rw [Finset.univ.affineCombination_eq_linear_combination _ _ hw] at e
    exact e
  have hPval : ∀ (w : Fin (m+1) → ℝ), ∑ i, w i = 1 → ∀ i, P.coord i (∑ j, w j • P j) = w i := by
    intro w hw i
    have e := P.coord_apply_combination_of_mem (Finset.mem_univ i) (w := w) hw
    rw [Finset.univ.affineCombination_eq_linear_combination _ _ hw] at e
    exact e
  have expand : ∀ x : Amb m, x = Q.coord 0 x • (h, y₀) + ∑ i : Fin (m+1), Q.coord i.succ x • (0, P i) := by
    intro x
    conv_lhs => rw [← Q.linear_combination_coord_eq_self x]
    rw [Fin.sum_univ_succ]
    rfl
  have coord0 : ∀ x : Amb m, Q.coord 0 x = x.1 / h := by
    intro x
    have e := congrArg Prod.fst (expand x)
    simp only [Prod.fst_add, Prod.fst_sum, Prod.smul_fst, smul_eq_mul, mul_zero,
      Finset.sum_const_zero, add_zero] at e
    rw [eq_div_iff hh.ne']
    exact e.symm
  have coordb : ∀ (y : EuclideanSpace ℝ (Fin m)) (i : Fin (m+1)),
      Q.coord i.succ ((0 : ℝ), y) = P.coord i y := by
    intro y i
    have h0 : Q.coord 0 ((0 : ℝ), y) = 0 := by
      rw [coord0]
      exact zero_div _
    have e := congrArg Prod.snd (expand ((0 : ℝ), y))
    simp only [Prod.snd_add, Prod.snd_sum, Prod.smul_snd, h0, zero_smul, zero_add] at e
    have s := Q.sum_coord_apply_eq_one ((0 : ℝ), y)
    rw [Fin.sum_univ_succ, h0, zero_add] at s
    have := hPval (fun j => Q.coord j.succ ((0 : ℝ), y)) s i
    rw [← e] at this
    exact this.symm
  have hqball : ∀ i, q i ∈ Metric.ball ((0 : ℝ), y₀) ε := by
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [hq0, Metric.mem_ball, Prod.dist_eq]
      simp only [dist_zero_right, Real.norm_of_nonneg hh.le, dist_self]
      exact max_lt (half_lt_self hε) hε
    · rw [hqs, Metric.mem_ball, Prod.dist_eq]
      simp only [dist_self]
      exact max_lt hε ((Metric.mem_ball.mp (hP j)).trans (half_lt_self hε))
  let S0 : Set (Amb m) := {x | ∀ i, 0 ≤ Q.coord i x}
  have hS0c : IsCompact S0 := nonneg_compact Q
  have hS0ball : S0 ⊆ Metric.ball ((0 : ℝ), y₀) ε := by
    intro x hx
    rw [← Q.linear_combination_coord_eq_self x]
    exact (convex_ball ((0 : ℝ), y₀) ε).sum_mem (fun i _ => hx i) (Q.sum_coord_apply_eq_one x)
      (fun i _ => hqball i)
  have hS0pos : ∀ x ∈ S0, 0 ≤ x.1 := by
    intro x hx
    have := hx 0
    rw [coord0] at this
    exact nonneg_of_mul_nonneg_left (by rwa [div_eq_mul_inv] at this) (inv_pos.mpr hh)
  have hS0O : ∀ w : Half m, incH m w ∈ S0 → w ∈ O := fun w hw => hball' w (hS0ball hw)
  -- the truncation
  let κ : ℝ := ((2 * (m+1) : ℕ) : ℝ)⁻¹
  have hκ : 0 < κ := inv_pos.mpr (Nat.cast_pos.mpr (by omega))
  let c : Fin (m+2) → ℝ := Fin.cons 0 (fun _ => κ)
  have hc0 : c 0 = 0 := rfl
  have hcs : ∀ i : Fin (m+1), c i.succ = κ := fun _ => rfl
  have hcnn : ∀ i, 0 ≤ c i := fun i => Fin.cases le_rfl (fun _ => hκ.le) i
  have hmean : κ < ((m+1 : ℕ) : ℝ)⁻¹ := by
    refine (inv_lt_inv₀ (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr (by omega))).mpr ?_
    exact_mod_cast (by omega : m+1 < 2 * (m+1))
  let KE : Set (Amb m) := {x | ∀ i, c i ≤ Q.coord i x}
  have hKEc : IsCompact KE := shrunk_compact Q c hcnn
  have hKES : KE ⊆ S0 := fun x hx i => (hcnn i).trans (hx i)
  let Kh : Set (Half m) := incH m ⁻¹' KE
  have hKhc : IsCompact Kh := by
    refine (incH_emb m).isInducing.isCompact_preimage' hKEc fun x hx => ?_
    exact incH_range m x (hS0pos x (hKES hx))
  have hKhO : Kh ⊆ O := fun w hw => hS0O w (hKES hw)
  let K : Set M := χ.symm '' Kh
  have hK : IsCompact K :=
    hKhc.image_of_continuousOn (χ.continuousOn_symm.mono fun w hw => (hKhO hw).1)
  have hKN : K ⊆ (N₀ : Set M) := by
    rintro _ ⟨w, hw, rfl⟩
    exact (hKhO hw).2
  let WH : Set (Half m) := {w | ∀ i : Fin (m+1), c i.succ < Q.coord i.succ (incH m w)}
  have hWH : IsOpen WH := by
    have e : WH = ⋂ i : Fin (m+1), {w | c i.succ < Q.coord i.succ (incH m w)} := by
      ext w
      simp [WH]
    rw [e]
    exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const
      ((coord_cont Q i.succ).comp (incH m).continuous)
  let W : Opens M := ⟨χ.source ∩ χ ⁻¹' WH, χ.continuousOn.isOpen_inter_preimage χ.open_source hWH⟩
  have hzW : z.1 ∈ W := by
    refine ⟨hz, fun i => ?_⟩
    have e : incH m (χ z.1) = ((0 : ℝ), y₀) := by
      rw [hχz]
      rfl
    rw [e, coordb, hPy, hcs]
    exact hmean
  have hcoordpos : ∀ w : Half m, 0 ≤ Q.coord 0 (incH m w) := by
    intro w
    rw [coord0]
    exact div_nonneg w.1.2 hh.le
  have hWK : (W : Set M) ⊆ K := by
    intro x hx
    refine ⟨χ x, fun i => ?_, χ.left_inv hx.1⟩
    refine Fin.cases (hcoordpos _) (fun j => ?_) i
    exact (hx.2 j).le
  -- the generating simplices
  have hσpos : ∀ u : Pt (m+1), 0 ≤ (affE Q u).1 :=
    fun u => hS0pos _ (simplex_coord_nonneg Q u)
  let σH : C(Pt (m+1), Half m) :=
    ⟨fun u => (⟨(affE Q u).1, hσpos u⟩, (affE Q u).2),
      ((continuous_fst.comp (affE Q).continuous).subtype_mk _).prod_mk
        (continuous_snd.comp (affE Q).continuous)⟩
  have hσH : ∀ u, incH m (σH u) = affE Q u := fun _ => rfl
  have hσO : ∀ u, σH u ∈ O := fun u => hS0O _ (simplex_coord_nonneg Q u)
  let σM : C(Pt (m+1), M) := ⟨fun u => χ.symm (σH u),
    χ.continuousOn_symm.comp_continuous σH.continuous fun u => (hσO u).1⟩
  have hfaceS : ∀ (y : EuclideanSpace ℝ (Fin m)), (∀ i, 0 ≤ P.coord i y) → ((0 : ℝ), y) ∈ S0 := by
    intro y hy i
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [coord0]
      exact div_nonneg le_rfl hh.le
    · rw [coordb]
      exact hy j
  have hαS : ∀ u : Pt m, ((0 : ℝ), affE P u) ∈ S0 :=
    fun u => hfaceS _ (simplex_coord_nonneg P u)
  have hαO : ∀ u : Pt m, ((zero, affE P u) : Half m) ∈ O := fun u => hS0O _ (hαS u)
  have hαB : ∀ u : Pt m, χ.symm (zero, affE P u) ∈ B := by
    intro u
    refine (hχ _ (χ.map_target (hαO u).1)).mpr ?_
    rw [χ.right_inv (hαO u).1]
  let αM : C(Pt m, ↥B) := ⟨fun u => ⟨χ.symm (zero, affE P u), hαB u⟩,
    (χ.continuousOn_symm.comp_continuous (continuous_const.prod_mk (affE P).continuous)
      fun u => (hαO u).1).subtype_mk _⟩
  have hface0 : σM.comp (coface m 0) = (jB B).comp αM := by
    refine ContinuousMap.ext fun u => ?_
    show χ.symm (σH (coface m 0 u)) = χ.symm (zero, affE P u)
    congr 1
    refine (incH_emb m).injective ?_
    rw [hσH]
    have e := ContinuousMap.congr_fun (affE_comp_coface (q := m) (⇑Q) 0) u
    refine e.trans ?_
    show affE (fun j => q ((0 : Fin (m+2)).succAbove j)) u = ((0 : ℝ), affE P u)
    simp only [Fin.succAbove_zero, hqs, affE_apply]
    refine Prod.ext ?_ ?_
    · simp only [Prod.fst_sum, Prod.smul_fst, smul_zero, Finset.sum_const_zero]
    · simp only [Prod.snd_sum, Prod.smul_snd]
  -- the set where the relative cycle is not supported
  let T : Set (Amb m) := S0 ∩ ⋃ i : Fin (m+1), {x | Q.coord i.succ x = 0}
  have hTc : IsCompact T := hS0c.inter_right
    (isClosed_iUnion_of_finite fun i => isClosed_eq (coord_cont Q i.succ) continuous_const)
  let Th : Set (Half m) := incH m ⁻¹' T
  have hThc : IsCompact Th := by
    refine (incH_emb m).isInducing.isCompact_preimage' hTc fun x hx => ?_
    exact incH_range m x (hS0pos x hx.1)
  let C : Set M := χ.symm '' Th
  have hC : IsCompact C :=
    hThc.image_of_continuousOn (χ.continuousOn_symm.mono fun w hw => (hS0O w hw.1).1)
  let Ng : Opens M := ⟨Cᶜ, hC.isClosed.isOpen_compl⟩
  have hNgc : (Ng : Set M)ᶜ = C := compl_compl C
  have hKNg : K ⊆ (Ng : Set M) := by
    rintro _ ⟨w, hw, rfl⟩ ⟨w', hw', e⟩
    have := congrArg χ e
    rw [χ.right_inv (hS0O w' hw'.1).1, χ.right_inv (hKhO hw).1] at this
    subst this
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hw'.2
    have hi' : Q.coord i.succ (incH m w') = 0 := hi
    have := hw i.succ
    rw [hi', hcs] at this
    exact absurd this (not_le.mpr hκ)
  have hfaceC : ∀ (i : Fin (m+1)) (u : Pt m), σM (coface m i.succ u) ∈ C := by
    intro i u
    refine ⟨σH (coface m i.succ u), ⟨simplex_coord_nonneg Q _, ?_⟩, rfl⟩
    refine Set.mem_iUnion.mpr ⟨i, ?_⟩
    show Q.coord i.succ (affE Q (coface m i.succ u)) = 0
    have e := ContinuousMap.congr_fun (affE_comp_coface (q := m) (⇑Q) i.succ) u
    change affE Q (coface m i.succ u) = _ at e
    rw [e]
    exact face_coord Q i.succ u
  let a : singularChain R ↥B m := (-1 : R) • single R αM 1
  let b : singularChain R M (m+1) := single R σM 1
  have hrelα : Rel R (Subtype.val ⁻¹' C : Set ↥B) m (single R αM 1) := by
    cases m with
    | zero => exact rel_zero _ _
    | succ k =>
      rw [rel_succ, bd_single]
      refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (single_mem_supp R ?_ 1)
      rintro _ ⟨u, rfl⟩
      refine ⟨(zero, affE P (coface k j u)), ?_, rfl⟩
      refine ⟨hαS _, Set.mem_iUnion.mpr ⟨j, ?_⟩⟩
      show Q.coord j.succ ((0 : ℝ), affE P (coface k j u)) = 0
      rw [coordb]
      have e := ContinuousMap.congr_fun (affE_comp_coface (q := k) (⇑P) j) u
      change affE P (coface k j u) = _ at e
      rw [e]
      exact face_coord P j u
  have data : Data (m+1) (Ng : Set M) a b := by
    constructor
    · rw [hNgc]
      exact rel_smul _ hrelα
    · rw [hNgc]
      have e : (show singularChain R M m from dd (m+1) b) + push R m (jB B) a =
          ∑ i : Fin (m+1), ((-1 : R) ^ ((i.succ : Fin (m+2)) : ℕ)) •
            single R (σM.comp (coface m i.succ)) 1 := by
        show bd R m (single R σM 1) + push R m (jB B) ((-1 : R) • single R αM 1) = _
        rw [bd_single, map_smul, push_single, Fin.sum_univ_succ, hface0]
        simp only [Fin.val_zero, pow_zero, one_smul, neg_one_smul]
        abel
      change (show singularChain R M m from dd (m+1) b) + push R m (jB B) a ∈ supp R C m
      rw [e]
      refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (single_mem_supp R ?_ 1)
      rintro _ ⟨u, rfl⟩
      exact hfaceC i u
  -- an interior point of `W`
  have hne : ∃ y : M, y ∈ W ∧ y ∉ B := by
    let w : Fin (m+2) → ℝ := Fin.cons (1/4) (fun _ => (3/4) * ((m+1 : ℕ) : ℝ)⁻¹)
    have hw : ∑ i, w i = 1 := by
      rw [Fin.sum_univ_succ]
      show 1/4 + ∑ _i : Fin (m+1), (3/4) * ((m+1 : ℕ) : ℝ)⁻¹ = 1
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp
      ring
    let x : Amb m := ∑ j, w j • q j
    have hx : ∀ i, Q.coord i x = w i := hQval w hw
    have hwpos : ∀ i, 0 ≤ w i := by
      intro i
      refine Fin.cases ?_ (fun _ => ?_) i
      · show (0 : ℝ) ≤ 1/4
        norm_num
      · show (0 : ℝ) ≤ (3/4) * ((m+1 : ℕ) : ℝ)⁻¹
        positivity
    have hxS : x ∈ S0 := fun i => by rw [hx]; exact hwpos i
    have hx1 : 0 < x.1 := by
      have e := hx 0
      rw [coord0, div_eq_iff hh.ne'] at e
      rw [e]
      show 0 < (1/4 : ℝ) * h
      positivity
    obtain ⟨v, hv⟩ := incH_range m x hx1.le
    have hvt : v ∈ χ.target := (hS0O v (hv ▸ hxS)).1
    have hchi : χ (χ.symm v) = v := χ.right_inv hvt
    refine ⟨χ.symm v, ⟨χ.map_target hvt, ?_⟩, ?_⟩
    · show χ (χ.symm v) ∈ WH
      rw [hchi]
      intro i
      rw [hv, hx, hcs]
      show κ < (3/4) * ((m+1 : ℕ) : ℝ)⁻¹
      have e : κ = (1/2) * ((m+1 : ℕ) : ℝ)⁻¹ := by
        show ((2 * (m+1) : ℕ) : ℝ)⁻¹ = _
        rw [Nat.cast_mul, mul_inv]
        norm_num
      rw [e]
      exact mul_lt_mul_of_pos_right (by norm_num) (inv_pos.mpr (Nat.cast_pos.mpr (by omega)))
    · intro hB'
      have h0 := (hχ _ (χ.map_target hvt)).mp hB'
      rw [hchi] at h0
      have h1 : v.1.1 = x.1 := congrArg Prod.fst hv
      exact hx1.ne' (h1.symm.trans h0)
  -- sections on `W`
  have good : Good (R := R) (B := B) (m+1) W := by
    let V := openPart (m+1) Q c
    have hV : IsOpen V := openPart_open (m+1) Q c
    have hVS : V ⊆ S0 := fun x hx i => (hcnn i).trans (hx i).le
    have hVpos : ∀ x ∈ V, 0 < x.1 := by
      intro x hx
      have := hx 0
      rw [hc0, coord0] at this
      exact (div_pos_iff_of_pos_right hh).mp this
    obtain ⟨g, hg, hge⟩ := openPart_half V hV hVpos
    have hgt : ∀ v : ↥V, g v ∈ χ.target := fun v => (hS0O _ (by rw [hge]; exact hVS v.2)).1
    have hψ : IsOpenEmbedding (fun v : ↥V => χ.symm (g v)) := openEmbedding_symm χ g hg hgt
    let ψ : C(↥V, M) := ⟨_, hψ.continuous⟩
    have hψB : ∀ v, ψ v ∉ B := by
      intro v hv
      have h0 := (hχ _ (χ.map_target (hgt v))).mp hv
      rw [χ.right_inv (hgt v)] at h0
      have h1 : (g v).1.1 = v.1.1 := congrArg Prod.fst (hge v)
      exact (hVpos _ v.2).ne' (h1.symm.trans h0)
    refine good_of_simplex (m+1) hB Q c hcnn ψ hψ hψB W fun x hxB => ?_
    constructor
    · intro hx
      have hx1 : 0 < (incH m (χ x)).1 := by
        have h0 : (χ x).1.1 ≠ 0 := fun e => hxB ((hχ _ hx.1).mpr e)
        exact lt_of_le_of_ne (χ x).1.2 h0.symm
      have hmemV : incH m (χ x) ∈ V := by
        intro i
        refine Fin.cases ?_ (fun j => hx.2 j) i
        rw [hc0, coord0]
        exact div_pos hx1 hh
      refine ⟨⟨_, hmemV⟩, ?_⟩
      have e : g ⟨_, hmemV⟩ = χ x := (incH_emb m).injective (hge _)
      show χ.symm (g ⟨_, hmemV⟩) = x
      rw [e, χ.left_inv hx.1]
    · rintro ⟨v, rfl⟩
      refine ⟨χ.map_target (hgt v), ?_⟩
      show χ (χ.symm (g v)) ∈ WH
      rw [χ.right_inv (hgt v)]
      intro i
      rw [hge]
      exact v.2 i.succ
  -- generators on compact sets
  have freeB : ∀ (Z : Set (EuclideanSpace ℝ (Fin m))) (K' : Set ↥B) (cz : Fin (m+1) → ℝ),
      (∀ i, 0 < cz i) → ∑ i, cz i ≤ 1 → Z = {y | ∀ i, cz i ≤ P.coord i y} → IsCompact K' →
      (∀ w : ↥B, w ∈ K' ↔ w.1 ∈ χ.source ∧ (χ w.1).2 ∈ Z) →
      Rel R K'ᶜ m a ∧ Function.Bijective (fun r : R => r • cl R K'ᶜ m a) := by
    intro Z K' cz hcz hcz1 hZ hK' hKZ
    have hZc : IsCompact Z := by
      rw [hZ]
      exact shrunk_compact P cz fun i => (hcz i).le
    have hZt : Z ⊆ bdPart χ := by
      intro y hy
      rw [hZ] at hy
      exact (hS0O (zero, y) (hfaceS y fun i => (hcz i).le.trans (hy i))).1
    obtain ⟨θ, hθ⟩ := bd_bij R χ hB hχ Z hZc hZt K' hK' hKZ m
    have gen := simplex_gen P R cz hcz hcz1 Zᶜ (by rw [hZ])
    have key := hθ (affE P) (fun u => (hαO u).1) αM (fun _ => rfl) gen.1
    have free : Function.Bijective (fun r : R => r • cl R K'ᶜ m (single R αM 1)) := by
      rw [← key.2]
      exact (free_iff _ θ.bijective _).mpr gen.2
    refine ⟨rel_smul _ key.1, ?_⟩
    have e : (fun r : R => r • cl R K'ᶜ m a) =
        (fun r : R => r • cl R K'ᶜ m (single R αM 1)) ∘ (Equiv.neg R) := by
      funext r
      show r • cl R K'ᶜ m ((-1 : R) • single R αM 1) = (-r) • cl R K'ᶜ m (single R αM 1)
      rw [cl_smul _ key.1, smul_smul, mul_neg_one]
    rw [e]
    exact free.comp (Equiv.neg R).bijective
  have genB : ∀ w : ↥B, w.1 ∈ W →
      Function.Bijective (fun r : R => r • cl R ({w}ᶜ : Set ↥B) ((m+1)-1) a) := by
    intro w hw
    let y := (χ w.1).2
    have h0 : (χ w.1).1 = zero := Subtype.ext ((hχ _ hw.1).mp w.2)
    have hinc : incH m (χ w.1) = ((0 : ℝ), y) := Prod.ext (congrArg Subtype.val h0) rfl
    have hpos : ∀ i, 0 < P.coord i y := by
      intro i
      have := hw.2 i
      rw [hinc, coordb, hcs] at this
      exact hκ.trans this
    refine (freeB {y} {w} (fun i => P.coord i y) hpos (P.sum_coord_apply_eq_one y).le ?_
      isCompact_singleton ?_).2
    · ext y'
      constructor
      · rintro rfl i
        exact le_rfl
      · intro hy'
        refine Set.mem_singleton_iff.mpr (P.ext_elem fun i => ?_)
        have h := (Finset.sum_eq_sum_iff_of_le (s := Finset.univ) fun i _ => hy' i).mp
          (by rw [P.sum_coord_apply_eq_one, P.sum_coord_apply_eq_one])
        exact (h i (Finset.mem_univ i)).symm
    · intro w'
      constructor
      · rintro rfl
        exact ⟨hw.1, rfl⟩
      · rintro ⟨hs, he⟩
        have h0' : (χ w'.1).1 = zero := Subtype.ext ((hχ _ hs).mp w'.2)
        have e : χ w'.1 = χ w.1 := Prod.ext (h0'.trans h0.symm) he
        exact Set.mem_singleton_iff.mpr (Subtype.ext (χ.injOn hs hw.1 e))
  have genI : ∀ y : M, y ∈ W → y ∉ B →
      Function.Bijective (fun r : R => r • cl R ({y}ᶜ : Set M) (m+1) b) := by
    intro y hy hyB
    let v := χ y
    have hv1 : 0 < v.1.1 :=
      lt_of_le_of_ne v.1.2 (fun e => hyB ((hχ _ hy.1).mpr e.symm))
    have hcoords : ∀ i, 0 < Q.coord i (incH m v) := by
      intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · rw [coord0]
        exact div_pos hv1 hh
      · have := hy.2 j
        rw [hcs] at this
        exact hκ.trans this
    have hvO : v ∈ O := hS0O v fun i => (hcoords i).le
    have gen := simplex_gen_point Q R (incH m v) hcoords
    have hmaps : Set.MapsTo (incH m) ({v}ᶜ : Set (Half m)) ({incH m v}ᶜ : Set (Amb m)) :=
      fun w hw e => hw ((incH_emb m).injective e)
    have hrel : Rel R ({v}ᶜ : Set (Half m)) (m+1) (single R σH 1) := by
      rw [rel_succ]
      have := (rel_succ _ _ _).mp gen.1
      have e : push R (m+1) (incH m) (single R σH 1) = single R (affE Q) 1 := by
        rw [push_single]
        congr 1
      rw [← e, push_bd] at this
      refine supp_comap R (incH m) (incH_emb m).injective
        (A := ({v}ᶜ : Set (Half m))) (B := ({incH m v}ᶜ : Set (Amb m))) (fun w hw h => ?_) this
      refine (show incH m w ∉ ({incH m v} : Set (Amb m)) from hw) ?_
      rw [Set.mem_singleton_iff.mp h]
      rfl
    have freeH : Function.Bijective (fun r : R => r • cl R ({v}ᶜ : Set (Half m)) (m+1) (single R σH 1)) := by
      have e : push R (m+1) (incH m) (single R σH 1) = single R (affE Q) 1 := by
        rw [push_single]
        congr 1
      refine (free_push (incH m) _ _ hmaps (m+1) (incH_point_bij R m v hv1 (m+1) hmaps) _ hrel).mp ?_
      rw [e]
      exact gen.2
    obtain ⟨θ, hθ⟩ := chart_bij R χ {v} isCompact_singleton
      (Set.singleton_subset_iff.mpr hvO.1) (m+1)
    have himg : χ.symm '' {v} = {y} := by
      rw [Set.image_singleton, χ.left_inv hy.1]
    have key := hθ σH (fun u => (hσO u).1) σM (fun _ => rfl) hrel
    have free : Function.Bijective
        (fun r : R => r • cl R (χ.symm '' {v})ᶜ (m+1) (single R σM 1)) := by
      rw [← key.2]
      exact (free_iff _ θ.bijective _).mpr freeH
    rw [himg] at free
    exact free
  have main : ∀ (N : Set M) (a' : singularChain R ↥B m) (b' : singularChain R M (m+1)),
      Data (m+1) N a' b' → K ⊆ N → ∃ r : R,
        (∀ y : M, y ∈ K → y ∉ B →
          cl R ({y}ᶜ : Set M) (m+1) b' = r • cl R ({y}ᶜ : Set M) (m+1) b) ∧
        (∀ w : ↥B, w.1 ∈ K →
          cl R ({w}ᶜ : Set ↥B) m a' = r • cl R ({w}ᶜ : Set ↥B) m a) := by
    intro N a' b' d hKN'
    let K' : Set ↥B := Subtype.val ⁻¹' K
    have hK' : IsCompact K' := hB.isClosedEmbedding_subtypeVal.isCompact_preimage hK
    let Z : Set (EuclideanSpace ℝ (Fin m)) := {y | ∀ i : Fin (m+1), κ ≤ P.coord i y}
    have hsum : ∑ _i : Fin (m+1), κ ≤ 1 := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      calc ((m+1 : ℕ) : ℝ) * κ ≤ ((m+1 : ℕ) : ℝ) * ((m+1 : ℕ) : ℝ)⁻¹ :=
            mul_le_mul_of_nonneg_left hmean.le (Nat.cast_nonneg _)
        _ = 1 := mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (by omega))
    have hKZ : ∀ w : ↥B, w ∈ K' ↔ w.1 ∈ χ.source ∧ (χ w.1).2 ∈ Z := by
      intro w
      constructor
      · rintro ⟨v, hv, e⟩
        have hvt := (hKhO hv).1
        have hs : w.1 ∈ χ.source := e ▸ χ.map_target hvt
        have hχw : χ w.1 = v := by rw [← e, χ.right_inv hvt]
        have h0 : (χ w.1).1 = zero := Subtype.ext ((hχ _ hs).mp w.2)
        have hinc : incH m v = ((0 : ℝ), (χ w.1).2) := by
          rw [← hχw]
          exact Prod.ext (congrArg Subtype.val h0) rfl
        refine ⟨hs, fun i => ?_⟩
        have := hv i.succ
        rw [hinc, coordb, hcs] at this
        exact this
      · rintro ⟨hs, hZw⟩
        have h0 : (χ w.1).1 = zero := Subtype.ext ((hχ _ hs).mp w.2)
        have hinc : incH m (χ w.1) = ((0 : ℝ), (χ w.1).2) :=
          Prod.ext (congrArg Subtype.val h0) rfl
        refine ⟨χ w.1, fun i => ?_, χ.left_inv hs⟩
        rw [hinc]
        refine Fin.cases ?_ (fun j => ?_) i
        · rw [hc0, coord0]
          exact div_nonneg le_rfl hh.le
        · rw [coordb, hcs]
          exact hZw j
    have hFB := freeB Z K' (fun _ => κ) (fun _ => hκ) hsum rfl hK' hKZ
    have hrel' : Rel R K'ᶜ m a' :=
      rel_mono (Set.preimage_mono (Set.compl_subset_compl.mpr hKN')) d.1
    obtain ⟨r, hr⟩ := hFB.2.surjective (cl R K'ᶜ m a')
    have hr' : r • cl R K'ᶜ m a = cl R K'ᶜ m a' := hr
    have hsub : a' - r • a = a' + (-r) • a := by
      rw [neg_smul, sub_eq_add_neg]
    have hrel2 : Rel R K'ᶜ m (a' - r • a) := by
      rw [hsub]
      exact rel_add hrel' (rel_smul _ hFB.1)
    have hcl0 : cl R K'ᶜ m (a' - r • a) = 0 := by
      rw [hsub, cl_add hrel' (rel_smul _ hFB.1), cl_smul _ hFB.1, neg_smul, hr', add_neg_cancel]
    obtain ⟨w, hw⟩ := (cl_eq_zero_iff hrel2).mp hcl0
    let β : singularChain R M (m+1) := b' - r • b + push R (m+1) (jB B) w
    have hjK : Set.MapsTo (jB B) K'ᶜ Kᶜ := fun _ hx => hx
    have hβ : Rel R Kᶜ (m+1) β := by
      rw [rel_succ]
      have h1 : bd R m b' + push R m (jB B) a' ∈ supp R Kᶜ m :=
        supp_mono (Set.compl_subset_compl.mpr hKN') _ d.2
      have h2 : bd R m b + push R m (jB B) a ∈ supp R Kᶜ m :=
        supp_mono (Set.compl_subset_compl.mpr hKNg) _ data.2
      have h3 : push R m (jB B) (a' - r • a - bd R m w) ∈ supp R Kᶜ m := push_supp (jB B) hjK hw
      have e : bd R m β = (bd R m b' + push R m (jB B) a')
          - r • (bd R m b + push R m (jB B) a) - push R m (jB B) (a' - r • a - bd R m w) := by
        show bd R m (b' - r • b + push R (m+1) (jB B) w) = _
        have ha : a = (-1 : R) • single R αM 1 := rfl
        simp only [ha, map_add, map_sub, map_smul, push_bd]
        module
      rw [e]
      exact Submodule.sub_mem _ (Submodule.sub_mem _ h1 (Submodule.smul_mem _ _ h2)) h3
    have hβ0 : cl R Kᶜ (m+1) β = 0 := by
      obtain ⟨θ, _⟩ := chart_bij R χ Kh hKhc (fun w hw => (hKhO hw).1) (m+1)
      obtain ⟨x, hx⟩ := θ.surjective (cl R Kᶜ (m+1) β)
      have hx0 : x = 0 := half_zero R Q c h hh rfl hc0 (fun _ => hκ) coord0 Kh rfl x
      rw [hx0, map_zero] at hx
      exact hx.symm
    obtain ⟨p, hp⟩ := (cl_eq_zero_iff hβ).mp hβ0
    refine ⟨r, fun y hyK hyB => ?_, fun w' hw' => ?_⟩
    · have hyN : y ∈ N := hKN' hyK
      have r1 : Rel R ({y}ᶜ : Set M) (m+1) b' := data_relI d y hyN hyB
      have r2 : Rel R ({y}ᶜ : Set M) (m+1) b := data_relI data y (hKNg hyK) hyB
      have hsub' : b' - r • b = b' + (-r) • b := by
        rw [neg_smul, sub_eq_add_neg]
      have r3 : Rel R ({y}ᶜ : Set M) (m+1) (b' - r • b) := by
        rw [hsub']
        exact rel_add r1 (rel_smul _ r2)
      have z0 : cl R ({y}ᶜ : Set M) (m+1) (b' - r • b) = 0 := by
        refine (cl_eq_zero_iff r3).mpr ⟨p, ?_⟩
        have e : b' - r • b - bd R (m+1) p =
            (β - bd R (m+1) p) - push R (m+1) (jB B) w := by
          show _ = (b' - r • b + push R (m+1) (jB B) w - bd R (m+1) p) - _
          abel
        rw [e]
        refine Submodule.sub_mem _ (supp_mono ?_ _ hp) (push_jB_supp _ ?_ _ w)
        · exact Set.compl_subset_compl.mpr (Set.singleton_subset_iff.mpr hyK)
        · intro x hx hxy
          exact hyB (Set.mem_singleton_iff.mp hxy ▸ hx)
      rw [hsub', cl_add r1 (rel_smul _ r2), cl_smul _ r2, neg_smul, ← sub_eq_add_neg,
        sub_eq_zero] at z0
      exact z0
    · have r1 : Rel R ({w'}ᶜ : Set ↥B) m a' := data_relB d w' (hKN' hw')
      have r2 : Rel R ({w'}ᶜ : Set ↥B) m a := data_relB data w' (hKNg hw')
      have r3 : Rel R ({w'}ᶜ : Set ↥B) m (a' - r • a) := by
        rw [hsub]
        exact rel_add r1 (rel_smul _ r2)
      have z0 : cl R ({w'}ᶜ : Set ↥B) m (a' - r • a) = 0 := by
        refine (cl_eq_zero_iff r3).mpr ⟨w, supp_mono ?_ _ hw⟩
        exact Set.compl_subset_compl.mpr (Set.singleton_subset_iff.mpr hw')
      rw [hsub, cl_add r1 (rel_smul _ r2), cl_smul _ r2, neg_smul, ← sub_eq_add_neg,
        sub_eq_zero] at z0
      exact z0
  exact ⟨⟨K, W, Ng, a, b, hK, hzW, hWK, hKN, hKNg, data, hne, good, genI, genB, main⟩⟩

end ImplicitAtlas.Full.GA.Impl.ReliefStalk
end

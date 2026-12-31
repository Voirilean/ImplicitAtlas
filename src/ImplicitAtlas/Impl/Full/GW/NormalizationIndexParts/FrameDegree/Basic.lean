import ImplicitAtlas.Specs.Full.GW.NormalizationIndexSplit
import ImplicitAtlas.Impl.Full.GW.FirstChernPairing.Basic
import ImplicitAtlas.Impl.Full.GW.NormalizationIndexParts.FrameDegree.Winding
import ImplicitAtlas.Impl.Full.GW.NormalizationIndexParts.FrameDegree.CycleDecomp

/-!
# Pardon B.5.2: Total divisor degree equals the first Chern pairing

Given a compact normalized bundle `B` on the normalization `Γ.N` of a nodal curve `Γ`,
identified with the pullback tangent bundle `(u ∘ Γ.ν)* TX`, and a split divisor frame
`(d, τ)` with `SplitFrames Γ B d τ`, we prove that
`(totalDegree d : ℝ) = Chern.onChain F (pushChain ⟨u ∘ Γ.ν, hf⟩ 2 z)`
for every fundamental 2-cycle `z` on `Γ.N`.

The proof combines:
1. `fundamental_cycle_decomp`: decomposes `z` into explicit small positive triangles `σ p`
   around the finite divisor support `P`, plus a 3-boundary `∂τ` and a 2-chain `α` supported
   in `Pᶜ`.
2. Global continuous frame `W` on `Pᶜ` and local regular frames `E p` on neighborhoods `U p`
   of each `p ∈ P`, built from `SplitFrames` and `PullbackIdentification`, with
   `J.detRatio (W y) (E p y) = (chartAt ℂ p.1 y - chartAt ℂ p.1 p.1) ^ (mult p)` on `U p \ {p}`.
3. `obstruction_eq`, `total_boundary`, and `tri_winding_sum`: the boundary vanishes, the `α`
   contribution cancels the boundary of the `σ p` under the global logarithm cochain on `Pᶜ`,
   and each `p ∈ P` contributes its total divisor multiplicity `∑ j, d K j p`.
-/

noncomputable section

open scoped Classical Manifold ContDiff Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Chern
open ImplicitAtlas.Full.GW.NodalIndex
open ImplicitAtlas.Full.AN.SingHom
open ImplicitAtlas.Impl.Full.GW.FirstChernPairing.Basic
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.Components
open ImplicitAtlas.Impl.Full.GW.NormalizationIndexParts.FrameDegree

namespace ImplicitAtlas.Impl.Full.GW.NormalizationIndexParts.FrameDegree.Basic

private theorem boundaryPos_1_2 {Y : Type} [TopologicalSpace Y] (c : Chain 3 Y) :
    boundaryPos 1 (boundaryPos 2 c) = 0 := by
  induction c using Finsupp.induction_linear with
  | h0 => simp
  | hadd a b ha hb => simp only [map_add, ha, hb, add_zero]
  | hsingle τ m =>
    rw [boundaryPos_single, map_sum]
    simp only [boundaryPos_single, ContinuousMap.comp_assoc]
    change (∑ x : Fin 4, ∑ y : Fin 3,
      Finsupp.single (τ.comp ((faceMap 2 x).comp (faceMap 1 y)))
        ((-1 : ℤ) ^ (y : ℕ) * ((-1 : ℤ) ^ (x : ℕ) * m))) = 0
    simp only [Fin.sum_univ_four, Fin.sum_univ_three,
      face10, face20, face30, face21, face31, face32,
      Fin.val_zero, Fin.val_one, Fin.val_two, show ((3 : Fin 4) : ℕ) = 3 from rfl,
      pow_zero, pow_one, show (-1 : ℤ) ^ 2 = 1 by norm_num,
      show (-1 : ℤ) ^ 3 = -1 by norm_num, one_mul, neg_one_mul, neg_neg, Finsupp.single_neg]
    abel

private theorem finset_prod_zpow {α : Type} (s : Finset α) (w : ℂ) (hw : w ≠ 0) (f : α → ℤ) :
    (∏ i ∈ s, w ^ (f i)) = w ^ (∑ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, zpow_add₀ hw]

set_option maxHeartbeats 800000 in
theorem proved : ImplicitAtlas.Full.GW.NodalIndex.FrameDegree := by
  intro V X _ _ _ _ M J Γ u _ A ι _ _ _ B hhol hpull F hf z hz hfund d τ hsplit
  haveI : IsManifold 𝓘(ℝ, V) ∞ X := M.symp.manifold
  haveI : FiniteDimensional ℝ V := M.symp.finite
  haveI : CompactSpace X := M.compact
  haveI : T2Space X := M.hausdorff
  haveI : CompactSpace Γ.N := Γ.surface.compact
  haveI : Finite (ConnectedComponents Γ.N) := finite_connectedComponents ℂ
  letI : Fintype (ConnectedComponents Γ.N) := Fintype.ofFinite _
  let f : C(Γ.N, X) := ⟨u ∘ Γ.ν, hf⟩
  -- Step 1: Finite exceptional set `P` and decomposition of `totalDegree d`
  let PK : ∀ K : ConnectedComponents Γ.N, Finset (Piece ℂ K) := fun K =>
    Finset.univ.biUnion fun j : Fin F.n => (d K j).support
  let P : Finset Γ.N :=
    Finset.univ.biUnion fun K : ConnectedComponents Γ.N => (PK K).image Subtype.val
  let mult : Γ.N → ℤ := fun q => ∑ j : Fin F.n, d (q : ConnectedComponents Γ.N) j ⟨q, rfl⟩
  have hd_cast : ∀ {K₁ K₂ : ConnectedComponents Γ.N} (hK : K₁ = K₂)
      (x₁ : Piece ℂ K₁) (x₂ : Piece ℂ K₂) (hx : x₁.1 = x₂.1) (j : Fin F.n),
      d K₁ j x₁ = d K₂ j x₂ := by
    rintro K₁ _ rfl x₁ x₂ hx j
    congr 1
    exact Subtype.ext hx
  have hmem_P : ∀ q : Γ.N, q ∈ P ↔ ∃ j : Fin F.n, d (q : ConnectedComponents Γ.N) j ⟨q, rfl⟩ ≠ 0 := by
    intro q
    simp only [P, PK, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image,
      Finsupp.mem_support_iff]
    constructor
    · rintro ⟨K, x, ⟨j, hj⟩, rfl⟩
      exact ⟨j, by rwa [hd_cast x.2 ⟨x.1, rfl⟩ x rfl j]⟩
    · rintro ⟨j, hj⟩
      exact ⟨(q : ConnectedComponents Γ.N), ⟨q, rfl⟩, ⟨j, hj⟩, rfl⟩
  have hdeg_eq : totalDegree d = ∑ p : P, mult p.1 := by
    unfold totalDegree
    rw [finsum_eq_sum_of_fintype]
    have hK_sum : ∀ K : ConnectedComponents Γ.N,
        (∑ j : Fin F.n, (d K j).sum fun _ m => m) =
          ∑ x ∈ PK K, ∑ j : Fin F.n, d K j x := by
      intro K
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finsupp.sum]
      refine Finset.sum_subset (fun x hx => ?_) (fun x _ hx => Finsupp.not_mem_support_iff.mp hx)
      exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hx⟩
    simp_rw [hK_sum]
    have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (ConnectedComponents Γ.N))
        (fun K => (PK K).image Subtype.val) := by
      intro K₁ _ K₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro q hq₁ hq₂
      obtain ⟨x₁, _, rfl⟩ := Finset.mem_image.mp hq₁
      obtain ⟨x₂, _, hx₂⟩ := Finset.mem_image.mp hq₂
      have h1 : (x₁.1 : ConnectedComponents Γ.N) = K₁ := x₁.2
      have h2 : (x₁.1 : ConnectedComponents Γ.N) = K₂ := hx₂ ▸ x₂.2
      exact hne (h1.symm.trans h2)
    have hsumP : ∑ p : P, mult p.1 = ∑ q ∈ P, mult q := Finset.sum_coe_sort P mult
    rw [hsumP, Finset.sum_biUnion hdisj]
    refine Finset.sum_congr rfl fun K _ => ?_
    rw [Finset.sum_image (fun x _ y _ h => Subtype.ext h)]
    refine Finset.sum_congr rfl fun x _ => ?_
    dsimp only [mult]
    refine Finset.sum_congr rfl fun j _ => hd_cast x.2.symm x ⟨x.1, rfl⟩ rfl j
  -- Step 2: Unpack `PullbackIdentification` and `SplitFrames`
  obtain ⟨eB, heB_cont, heB_trans, heB_J⟩ := hpull
  have hvat_eB : ∀ (a : A) (q₀ : Γ.N) (hq₀ : q₀ ∈ (B.S.chart a).source) (v : Γ.N → (ι → ℝ)),
      ContinuousAt v q₀ → VAt f (fun q => eB a q (v q)) q₀ := by
    intro a q₀ hq₀ v hv
    have hexp : (fun q => (eB a q (v q) : V)) =
        fun q => ∑ k : ι, v q k • (eB a q (Pi.single k (1 : ℝ) : ι → ℝ) : V) := by
      funext q
      have hvq : v q = ∑ k : ι, v q k • (Pi.single k (1 : ℝ) : ι → ℝ) := by
        ext j; simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hvq, map_sum]
      simp only [map_smul]
    rw [hexp]
    refine vat_sum Finset.univ _ hf.continuousAt fun k _ => ?_
    refine VAt.smul ((continuous_apply k).continuousAt.comp hv) ?_
    exact (heB_cont a (Pi.single k (1 : ℝ) : ι → ℝ)).continuousAt ((hhol a).1.mem_nhds hq₀)
  -- Extract local split-frame data at every point `q : Γ.N`
  have hsplit_pt : ∀ q : Γ.N,
      ∃ (a : A) (U : Set (Piece ℂ (q : ConnectedComponents Γ.N)))
        (e : Piece ℂ (q : ConnectedComponents Γ.N) → ((Fin F.n → ℂ) ≃ₗ[ℝ] (ι → ℝ))),
        IsOpen U ∧ (⟨q, rfl⟩ : Piece ℂ (q : ConnectedComponents Γ.N)) ∈ U ∧
        U ⊆ (chartAt ℂ (⟨q, rfl⟩ : Piece ℂ (q : ConnectedComponents Γ.N))).source ∧
        (∀ y ∈ U, y.1 ∈ (B.S.chart a).source) ∧
        (∀ v, ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ι → ℝ) ∞ (fun y => e y v) U) ∧
        (∀ y ∈ U, ∀ v, e y (Complex.I • v) = Matrix.mulVec (B.J.J a (B.S.chart a y.1)) (e y v)) ∧
        (∀ y ∈ U, y ≠ ⟨q, rfl⟩ → ∀ j, d (q : ConnectedComponents Γ.N) j y = 0) ∧
        (∀ y ∈ U, (y ≠ ⟨q, rfl⟩ ∨ ∀ j, d (q : ConnectedComponents Γ.N) j ⟨q, rfl⟩ = 0) →
          ∀ b, y.1 ∈ (B.S.chart b).source → ∀ v,
            τ b y.1 v = Matrix.mulVec (B.T.trans a b y.1)
              (e y (fun j => (chartAt ℂ (⟨q, rfl⟩ : Piece ℂ (q : ConnectedComponents Γ.N)) y -
                chartAt ℂ (⟨q, rfl⟩ : Piece ℂ (q : ConnectedComponents Γ.N)) ⟨q, rfl⟩) ^
                (d (q : ConnectedComponents Γ.N) j ⟨q, rfl⟩) * v j))) :=
    fun q => hsplit (q : ConnectedComponents Γ.N) ⟨q, rfl⟩
  choose a_loc U_loc e_loc hU_open hU_mem hU_chart hU_Bchart hU_smooth hU_J hU_zero hU_tau
    using hsplit_pt
  -- Open neighborhoods `U_open q ⊆ Γ.N`
  let U_open : Γ.N → Set Γ.N := fun q => Subtype.val '' U_loc q
  have hUo_open : ∀ q : Γ.N, IsOpen (U_open q) := fun q =>
    (compSet_isOpen ℂ (q : ConnectedComponents Γ.N)).isOpenMap_subtype_val _ (hU_open q)
  have hUo_mem : ∀ q : Γ.N, q ∈ U_open q := fun q => ⟨⟨q, rfl⟩, hU_mem q, rfl⟩
  have hUo_comp : ∀ {q y : Γ.N}, y ∈ U_open q → (y : ConnectedComponents Γ.N) = (q : ConnectedComponents Γ.N) := by
    rintro q y ⟨x, _, rfl⟩
    exact x.2
  have hUo_mem_loc : ∀ {q y : Γ.N} (hy : y ∈ U_open q),
      (⟨y, hUo_comp hy⟩ : Piece ℂ (q : ConnectedComponents Γ.N)) ∈ U_loc q := by
    rintro q y ⟨x, hx, rfl⟩
    exact hx
  have hUo_Bchart : ∀ {q y : Γ.N}, y ∈ U_open q → y ∈ (B.S.chart (a_loc q)).source := by
    rintro q y ⟨x, hx, rfl⟩
    exact hU_Bchart q x hx
  have hpiece_chart_apply : ∀ (q : Γ.N) (x : Piece ℂ (q : ConnectedComponents Γ.N)),
      chartAt ℂ (⟨q, rfl⟩ : Piece ℂ (q : ConnectedComponents Γ.N)) x = chartAt ℂ q x.1 := fun _ _ => rfl
  -- Step 3: Local regular frame `E_frame q` on `U_open q` and global frame `W` on `Pᶜ`
  let E_lin : ∀ (q y : Γ.N), y ∈ U_open q → ((Fin F.n → ℂ) ≃ₗ[ℝ] V) := fun q y hy =>
    (e_loc q ⟨y, hUo_comp hy⟩).trans (eB (a_loc q) y).toLinearEquiv
  have hE_I : ∀ (q y : Γ.N) (hy : y ∈ U_open q) (v : Fin F.n → ℂ),
      E_lin q y hy (Complex.I • v) = jm J (f y) (E_lin q y hy v) := by
    intro q y hy v
    change eB (a_loc q) y (e_loc q ⟨y, hUo_comp hy⟩ (Complex.I • v)) =
      J.ac.endo (u (Γ.ν y)) (eB (a_loc q) y (e_loc q ⟨y, hUo_comp hy⟩ v))
    rw [hU_J q ⟨y, hUo_comp hy⟩ (hUo_mem_loc hy) v, heB_J (a_loc q) y (hUo_Bchart hy)]
  let E_frame : ∀ (q y : Γ.N), y ∈ U_open q → J.Frame F.n (f y) := fun q y hy =>
    mkFrame J (f y) (E_lin q y hy) (hE_I q y hy)
  have hE_vat : ∀ (q q₀ : Γ.N) (hq₀ : q₀ ∈ U_open q) (v : Fin F.n → ℂ)
      (G : ∀ y : Γ.N, J.Frame F.n (f y))
      (hG : ∀ y, (hy : y ∈ U_open q) → G y = E_frame q y hy),
      VAt f (fun y => fev J (G y) v) q₀ := by
    intro q q₀ hq₀ v G hG
    let v_ext : Γ.N → (ι → ℝ) := fun y =>
      if h : (y : ConnectedComponents Γ.N) = (q : ConnectedComponents Γ.N) then
        e_loc q ⟨y, h⟩ v
      else 0
    have hv_cont : ContinuousAt v_ext q₀ := by
      have hcont_on : ContinuousOn (fun x : Piece ℂ (q : ConnectedComponents Γ.N) => e_loc q x v)
          (U_loc q) := (hU_smooth q v).continuousOn
      have hcont_at : ContinuousAt (fun x : Piece ℂ (q : ConnectedComponents Γ.N) => e_loc q x v)
          ⟨q₀, hUo_comp hq₀⟩ := hcont_on.continuousAt ((hU_open q).mem_nhds (hUo_mem_loc hq₀))
      rw [ContinuousAt]
      intro s hs
      have hs' : s ∈ 𝓝 (e_loc q ⟨q₀, hUo_comp hq₀⟩ v) := by
        simpa only [v_ext, dif_pos (hUo_comp hq₀)] using hs
      have hpre := hcont_at.preimage_mem_nhds hs'
      rw [nhds_subtype_eq_comap, Filter.mem_comap] at hpre
      obtain ⟨w, hw, hws⟩ := hpre
      show v_ext ⁻¹' s ∈ 𝓝 q₀
      refine Filter.mem_of_superset (Filter.inter_mem hw ((hUo_open q).mem_nhds hq₀)) ?_
      rintro y ⟨hyw, hyU⟩
      change v_ext y ∈ s
      simp only [v_ext, dif_pos (hUo_comp hyU)]
      exact hws (show (⟨y, hUo_comp hyU⟩ : Piece ℂ (q : ConnectedComponents Γ.N)).1 ∈ w from hyw)
    have hvat0 := hvat_eB (a_loc q) q₀ (hUo_Bchart hq₀) v_ext hv_cont
    refine hvat0.congr ?_
    filter_upwards [(hUo_open q).mem_nhds hq₀] with y hy
    rw [hG y hy]
    change eB (a_loc q) y (v_ext y) = eB (a_loc q) y (e_loc q ⟨y, hUo_comp hy⟩ v)
    simp only [v_ext, dif_pos (hUo_comp hy)]
  -- Global frame `W` defined at every `y : Γ.N` (meaningful on `Pᶜ`)
  let W : ∀ y : Γ.N, J.Frame F.n (f y) := fun y => E_frame y y (hUo_mem y)
  -- Key relation: for `y ∈ U_open q` and `y ∉ P`, `W y` relates to `E_frame q y` by the diagonal factor
  have hW_rel : ∀ (q y : Γ.N) (hy : y ∈ U_open q) (hyP : y ∉ P) (v : Fin F.n → ℂ),
      fev J (W y) v = fev J (E_frame q y hy)
        (fun j => (chartAt ℂ q y - chartAt ℂ q q) ^ (d (q : ConnectedComponents Γ.N) j ⟨q, rfl⟩) * v j) := by
    intro q y hy hyP v
    have hy_zero : ∀ j : Fin F.n, d (y : ConnectedComponents Γ.N) j ⟨y, rfl⟩ = 0 := by
      intro j
      by_contra hne
      exact hyP ((hmem_P y).mpr ⟨j, hne⟩)
    -- Express `fev J (W y) v` via `τ (a_loc y) y v`
    have hWy : fev J (W y) v = eB (a_loc y) y (τ (a_loc y) y v) := by
      have htau_y := hU_tau y ⟨y, rfl⟩ (hU_mem y) (Or.inr hy_zero) (a_loc y) (hUo_Bchart (hUo_mem y)) v
      simp only [hy_zero, zpow_zero, one_mul] at htau_y
      rw [htau_y, heB_trans (a_loc y) (a_loc y) y (hUo_Bchart (hUo_mem y)) (hUo_Bchart (hUo_mem y))]
      rfl
    -- Express `τ (a_loc y) y v` via `e_loc q`
    have hor : (⟨y, hUo_comp hy⟩ : Piece ℂ (q : ConnectedComponents Γ.N)) ≠ ⟨q, rfl⟩ ∨
        ∀ j : Fin F.n, d (q : ConnectedComponents Γ.N) j ⟨q, rfl⟩ = 0 := by
      by_cases hyq : y = q
      · subst hyq; exact Or.inr hy_zero
      · exact Or.inl (fun h => hyq (congrArg Subtype.val h))
    have htau_q := hU_tau q ⟨y, hUo_comp hy⟩ (hUo_mem_loc hy) hor (a_loc y) (hUo_Bchart (hUo_mem y)) v
    rw [hWy, htau_q, heB_trans (a_loc q) (a_loc y) y (hUo_Bchart hy) (hUo_Bchart (hUo_mem y))]
    rfl
  -- Continuity of `W` at every `q ∉ P`
  have hW_vat : ∀ (q : Γ.N) (hqP : q ∉ P) (v : Fin F.n → ℂ),
      VAt f (fun y => fev J (W y) v) q := by
    intro q hqP v
    have hq_zero : ∀ j : Fin F.n, d (q : ConnectedComponents Γ.N) j ⟨q, rfl⟩ = 0 := by
      intro j
      by_contra hne
      exact hqP ((hmem_P q).mpr ⟨j, hne⟩)
    let G : ∀ y : Γ.N, J.Frame F.n (f y) := fun y =>
      if hy : y ∈ U_open q then E_frame q y hy else W y
    have hG_vat : VAt f (fun y => fev J (G y) v) q :=
      hE_vat q q (hUo_mem q) v G (fun y hy => dif_pos hy)
    refine hG_vat.congr ?_
    have hP_closed : IsClosed (P : Set Γ.N) := P.finite_toSet.isClosed
    have hnhds : U_open q ∩ (P : Set Γ.N)ᶜ ∈ 𝓝 q :=
      Filter.inter_mem ((hUo_open q).mem_nhds (hUo_mem q)) (hP_closed.isOpen_compl.mem_nhds hqP)
    filter_upwards [hnhds] with y ⟨hyU, hyP⟩
    simp only [G, dif_pos hyU]
    rw [hW_rel q y hyU hyP v]
    simp only [hq_zero, zpow_zero, one_mul]
  -- Determinant ratio `J.detRatio (W y) (E_frame q y hy)` for `y ∈ U_open q \ {q}`
  have hdet_local : ∀ (q y : Γ.N) (hy : y ∈ U_open q) (hyq : y ≠ q),
      J.detRatio (W y) (E_frame q y hy) = (chartAt ℂ q y - chartAt ℂ q q) ^ (mult q) := by
    intro q y hy hyq
    have hyP : y ∉ P := by
      rw [hmem_P]
      rintro ⟨j, hj⟩
      have hne_piece : (⟨y, hUo_comp hy⟩ : Piece ℂ (q : ConnectedComponents Γ.N)) ≠ ⟨q, rfl⟩ :=
        fun h => hyq (congrArg Subtype.val h)
      have h0 := hU_zero q ⟨y, hUo_comp hy⟩ (hUo_mem_loc hy) hne_piece j
      exact hj ((hd_cast (hUo_comp hy) ⟨y, rfl⟩ ⟨y, hUo_comp hy⟩ rfl j).trans h0)
    set w : ℂ := chartAt ℂ q y - chartAt ℂ q q with hw_def
    have hw_ne : w ≠ 0 := by
      intro h0
      have heq : chartAt ℂ (⟨q, rfl⟩ : Piece ℂ (q : ConnectedComponents Γ.N)) ⟨y, hUo_comp hy⟩ =
          chartAt ℂ (⟨q, rfl⟩ : Piece ℂ (q : ConnectedComponents Γ.N)) ⟨q, rfl⟩ :=
        sub_eq_zero.mp h0
      have hy_src := hU_chart q (hUo_mem_loc hy)
      have hq_src := hU_chart q (hU_mem q)
      exact hyq (congrArg Subtype.val ((chartAt ℂ (⟨q, rfl⟩ : Piece ℂ (q : ConnectedComponents Γ.N))).injOn hy_src hq_src heq))
    rw [detRatio_eq_det]
    have hmat : (Matrix.of fun i j : Fin F.n =>
        frameInv J (E_frame q y hy) (J.frameEval (W y) (Pi.single j (1 : ℂ) : Fin F.n → ℂ)) i) =
        Matrix.diagonal (fun j : Fin F.n => w ^ (d (q : ConnectedComponents Γ.N) j ⟨q, rfl⟩)) := by
      ext i j
      simp only [Matrix.of_apply, Matrix.diagonal_apply]
      have h1 : J.frameEval (W y) (Pi.single j (1 : ℂ) : Fin F.n → ℂ) =
          J.frameEval (E_frame q y hy)
            (fun k => w ^ (d (q : ConnectedComponents Γ.N) k ⟨q, rfl⟩) *
              ((Pi.single j (1 : ℂ) : Fin F.n → ℂ) k)) :=
        hW_rel q y hy hyP (Pi.single j (1 : ℂ) : Fin F.n → ℂ)
      rw [h1, frameInv_eval]
      by_cases hij : i = j
      · subst hij; simp
      · simp [Pi.single_eq_of_ne hij, hij]
    rw [hmat, Matrix.det_diagonal]
    exact finset_prod_zpow Finset.univ w hw_ne _
  -- Step 4: Decompose the fundamental 2-cycle `z` around `P`
  obtain ⟨r, hr, σ, τ_ch, α, hσ_U, hσ_eq, hσ_tar, hσ_ne, hα_rel, hz_decomp⟩ :=
    fundamental_cycle_decomp Γ.surface P (fun p => U_open p.1)
      (fun p => hUo_open p.1) (fun p => hUo_mem p.1) z hz hfund
  -- Step 5: Global logarithm 1-cochain `Λ` on edges in `Pᶜ`
  have hlog_W : ∀ e : Simplex 1 Γ.N, Set.range e ⊆ (P : Set Γ.N)ᶜ →
      ∃ L : C(Delta 1, ℂ), ∀ t, Complex.exp (L t) =
        J.detRatio (F.edge (f.comp e) t) (W (e t)) := by
    intro e he
    refine exists_log _ ?_ fun t => detRatio_ne_zero J _ _
    refine continuous_detRatio J (f.comp e) (F.edge (f.comp e)) (fun t => W (e t))
      (fun a t => edge_vat J F (f.comp e) a t) (fun a t => ?_)
    exact VAt.comp (g := f) (v := fun y => fev J (W y) a) (φ := e)
      (hW_vat (e t) (he ⟨t, rfl⟩) a) e.continuous.continuousAt
  let lam_fn : Simplex 1 Γ.N → ℝ := fun e =>
    if h : Set.range e ⊆ (P : Set Γ.N)ᶜ then
      (wd (hlog_W e h).choose).im / (2 * Real.pi)
    else 0
  let Λ : Chain 1 Γ.N →ₗ[ℤ] ℝ := Finsupp.lift ℝ ℤ (Simplex 1 Γ.N) lam_fn
  have hΛ_single : ∀ (e : Simplex 1 Γ.N) (m : ℤ),
      Λ (Finsupp.single e m) = (m : ℝ) * lam_fn e := by
    intro e m
    show Finsupp.sum (Finsupp.single e m) _ = (m : ℝ) * lam_fn e
    rw [Finsupp.sum_single_index (by simp)]
    change m • lam_fn e = (m : ℝ) * lam_fn e
    rw [zsmul_eq_mul]
  -- On any 2-simplex `ρ` in `Pᶜ`, `obstruction F (f.comp ρ) = Λ (boundaryPos 1 (Finsupp.single ρ 1))`
  have hα_eval : total J F (pushChain f 2 α) = Λ (boundaryPos 1 α) := by
    rw [← Finsupp.sum_single α, Finsupp.sum, map_sum, map_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun ρ hρ => ?_
    have hρP : Set.range ρ ⊆ (P : Set Γ.N)ᶜ := (Finsupp.mem_supported ℤ α).mp hα_rel hρ
    rw [pushChain_single, total_single, boundaryPos_single, map_sum]
    have hfaceP : ∀ i : Fin 3, Set.range (ρ.comp (faceMap 1 i)) ⊆ (P : Set Γ.N)ᶜ := by
      rintro i _ ⟨t, rfl⟩; exact hρP ⟨faceMap 1 i t, rfl⟩
    have hobs : Chern.obstruction F (f.comp ρ) =
        ∑ i : Fin 3, (-1 : ℝ) ^ i.val * lam_fn (ρ.comp (faceMap 1 i)) := by
      have h1 := obstruction_eq J F (f.comp ρ) (fun q => W (ρ q))
        (fun a q => VAt.comp (g := f) (v := fun y => fev J (W y) a) (φ := ρ)
          (hW_vat (ρ q) (hρP ⟨q, rfl⟩) a) ρ.continuous.continuousAt)
        (fun i => (hlog_W (ρ.comp (faceMap 1 i)) (hfaceP i)).choose)
        (fun i t => (hlog_W (ρ.comp (faceMap 1 i)) (hfaceP i)).choose_spec t)
      rw [h1, Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp only [lam_fn]
      split_ifs with h
      · rw [mul_div_assoc]
      · exact absurd (hfaceP i) h
    rw [hobs, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hΛ_single]
    push_cast
    ring
  -- Step 6: Local winding calculation at each `p : P`
  have hlocal_wind : ∀ p : P,
      Chern.obstruction F (f.comp (σ p)) - Λ (boundaryPos 1 (Finsupp.single (σ p) 1)) = (mult p.1 : ℝ) := by
    intro p
    have hσ_mem : ∀ q, σ p q ∈ U_open p.1 := fun q => hσ_U p ⟨q, rfl⟩
    let Ep : ∀ q : Delta 2, J.Frame F.n (f (σ p q)) := fun q => E_frame p.1 (σ p q) (hσ_mem q)
    have hEp_vat : ∀ a q, VAt (f.comp (σ p)) (fun q' => fev J (Ep q') a) q := by
      intro a q
      let G : ∀ y : Γ.N, J.Frame F.n (f y) := fun y =>
        if hy : y ∈ U_open p.1 then E_frame p.1 y hy else W y
      have hG_vat := hE_vat p.1 (σ p q) (hσ_mem q) a G (fun y hy => dif_pos hy)
      have hcomp := VAt.comp (g := f) (v := fun y => fev J (G y) a) (φ := σ p)
        hG_vat (σ p).continuous.continuousAt
      refine hcomp.congr (Filter.Eventually.of_forall fun q' => ?_)
      simp only [G, dif_pos (hσ_mem q'), Ep]
    have hlog_Ep : ∀ i : Fin 3, ∃ M : C(Delta 1, ℂ), ∀ t, Complex.exp (M t) =
        J.detRatio (F.edge ((f.comp (σ p)).comp (faceMap 1 i)) t) (Ep (faceMap 1 i t)) := by
      intro i
      refine exists_log _ ?_ fun t => detRatio_ne_zero J _ _
      refine continuous_detRatio J (fun t => f (σ p (faceMap 1 i t)))
        (fun t => F.edge ((f.comp (σ p)).comp (faceMap 1 i)) t)
        (fun t => Ep (faceMap 1 i t))
        (fun a t => edge_vat J F ((f.comp (σ p)).comp (faceMap 1 i)) a t)
        (fun a t => VAt.comp (g := f.comp (σ p)) (v := fun q => fev J (Ep q) a) (φ := faceMap 1 i)
          (hEp_vat a _) (faceMap 1 i).continuous.continuousAt)
    choose μ hμ using hlog_Ep
    have hobs_p := obstruction_eq J F (f.comp (σ p)) Ep hEp_vat μ hμ
    -- Edges of `σ p` lie in `Pᶜ`
    have hedge_P : ∀ i : Fin 3, Set.range ((σ p).comp (faceMap 1 i)) ⊆ (P : Set Γ.N)ᶜ := by
      rintro i _ ⟨t, rfl⟩
      have hyU : σ p (faceMap 1 i t) ∈ U_open p.1 := hσ_mem (faceMap 1 i t)
      have hyne : σ p (faceMap 1 i t) ≠ p.1 := hσ_ne p i t
      rw [Set.mem_compl_iff, Finset.mem_coe, hmem_P]
      rintro ⟨j, hj⟩
      have hne_piece : (⟨σ p (faceMap 1 i t), hUo_comp hyU⟩ : Piece ℂ (p.1 : ConnectedComponents Γ.N)) ≠
          ⟨p.1, rfl⟩ := fun h => hyne (congrArg Subtype.val h)
      have h0 := hU_zero p.1 ⟨σ p (faceMap 1 i t), hUo_comp hyU⟩ (hUo_mem_loc hyU) hne_piece j
      exact hj ((hd_cast (hUo_comp hyU) ⟨_, rfl⟩ ⟨_, hUo_comp hyU⟩ rfl j).trans h0)
    let L : Fin 3 → C(Delta 1, ℂ) := fun i =>
      μ i - (hlog_W ((σ p).comp (faceMap 1 i)) (hedge_P i)).choose
    have hL_exp : ∀ (i : Fin 3) (t : Delta 1), Complex.exp (L i t) =
        (AN.triangleMap (triA (chartAt ℂ p.1 p.1) (r p))
          (triB (chartAt ℂ p.1 p.1) (r p))
          (triC (chartAt ℂ p.1 p.1) (r p)) (faceMap 1 i t) - chartAt ℂ p.1 p.1) ^ (mult p.1) := by
      intro i t
      dsimp only [L]
      rw [ContinuousMap.sub_apply, Complex.exp_sub, hμ i t,
        (hlog_W ((σ p).comp (faceMap 1 i)) (hedge_P i)).choose_spec t]
      have hmul : J.detRatio (F.edge (f.comp ((σ p).comp (faceMap 1 i))) t)
            (W ((σ p).comp (faceMap 1 i) t)) *
          J.detRatio (W ((σ p).comp (faceMap 1 i) t)) (Ep (faceMap 1 i t)) =
          J.detRatio (F.edge ((f.comp (σ p)).comp (faceMap 1 i)) t) (Ep (faceMap 1 i t)) :=
        detRatio_mul J _ _ _
      have hne : J.detRatio (F.edge (f.comp ((σ p).comp (faceMap 1 i))) t)
            (W ((σ p).comp (faceMap 1 i) t)) ≠ 0 :=
        detRatio_ne_zero J _ _
      rw [← hmul]
      refine (mul_div_cancel_left₀ _ hne).trans ?_
      dsimp only [ContinuousMap.comp_apply, Ep]
      rw [hdet_local p.1 (σ p (faceMap 1 i t)) (hσ_mem _) (hσ_ne p i t)]
      congr 2
      rw [hσ_eq p (faceMap 1 i t), (chartAt ℂ p.1).right_inv (hσ_tar p (faceMap 1 i t))]
    have hwind := tri_winding_sum (chartAt ℂ p.1 p.1) (hr p) (mult p.1) L hL_exp
    rw [hobs_p, boundaryPos_single, map_sum]
    have hΛ_bd : ∑ i : Fin 3, Λ (Finsupp.single ((σ p).comp (faceMap 1 i)) (((-1 : ℤ) ^ (i : ℕ)) * 1)) =
        (∑ i : Fin 3, (-1 : ℝ) ^ i.val *
          (wd (hlog_W ((σ p).comp (faceMap 1 i)) (hedge_P i)).choose).im) / (2 * Real.pi) := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hΛ_single]
      dsimp only [lam_fn]
      split_ifs with h
      · push_cast
        ring
      · exact absurd (hedge_P i) h
    rw [hΛ_bd, ← sub_div, ← Finset.sum_sub_distrib]
    have hterm : ∀ i : Fin 3,
        (-1 : ℝ) ^ i.val * (wd (μ i)).im -
          (-1 : ℝ) ^ i.val * (wd (hlog_W ((σ p).comp (faceMap 1 i)) (hedge_P i)).choose).im =
        (-1 : ℝ) ^ i.val * (wd (L i)).im := by
      intro i
      have hwd_sub : (wd (L i)).im =
          (wd (μ i)).im - (wd (hlog_W ((σ p).comp (faceMap 1 i)) (hedge_P i)).choose).im := by
        simp only [L, wd, ContinuousMap.sub_apply, Complex.sub_im]
        ring
      rw [hwd_sub]
      ring
    rw [Finset.sum_congr rfl fun i _ => hterm i]
    exact hwind
  -- Step 7: Combine everything
  have hbd_z : boundaryPos 1 z = 0 := relChains_empty 1 (boundary 2 z) hz
  have hbd_sum : Λ (boundaryPos 1 α) = -∑ p : P, Λ (boundaryPos 1 (Finsupp.single (σ p) 1)) := by
    have h1 := congrArg (Λ.comp (boundaryPos 1)) hz_decomp
    simp only [LinearMap.comp_apply, hbd_z, map_zero, map_add, map_sum] at h1
    have hτ0 : Λ (boundaryPos 1 (boundary 3 (τ_ch : Chain 3 Γ.N))) = 0 :=
      (congrArg Λ (boundaryPos_1_2 (τ_ch : Chain 3 Γ.N))).trans (map_zero Λ)
    change 0 = (∑ x : P, Λ (boundaryPos 1 (Finsupp.single (σ x) 1))) +
      Λ (boundaryPos 1 (boundary 3 (τ_ch : Chain 3 Γ.N))) + Λ (boundaryPos 1 α) at h1
    rw [hτ0, add_zero] at h1
    linarith
  have hbd_τ : total J F (pushChain f 2 (boundary 3 (τ_ch : Chain 3 Γ.N))) = 0 := by
    rw [← boundary_pushChain f 3 (τ_ch : Chain 3 Γ.N)]
    exact total_boundary J F (pushChain f 3 (τ_ch : Chain 3 Γ.N))
  have hmain : total J F (pushChain f 2 z) =
      (∑ p : P, Chern.obstruction F (f.comp (σ p))) + 0 + Λ (boundaryPos 1 α) := by
    have h1 := congrArg (fun c => total J F (pushChain f 2 c)) hz_decomp
    simp only [map_add, map_sum] at h1
    refine h1.trans (congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ hbd_τ) hα_eval)
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [pushChain_single, total_single]
    simp
  rw [hdeg_eq, Int.cast_sum, ← total_eq]
  change ∑ x : P, (mult x.1 : ℝ) = total J F (pushChain f 2 z)
  rw [hmain, add_zero, hbd_sum, ← sub_eq_add_neg, ← Finset.sum_sub_distrib]
  exact (Finset.sum_congr rfl fun p _ => hlocal_wind p).symm

end ImplicitAtlas.Impl.Full.GW.NormalizationIndexParts.FrameDegree.Basic
end

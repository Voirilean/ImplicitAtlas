import ImplicitAtlas.Impl.Full.DM.RiemannPeriods.Lifts
import VirtualFundamentalClass.Specs.SingularHomology
import VirtualFundamentalClass.Impl.Homology.SubdivisionChainMap

/-! Singular `1`-chains: the period functional of a Čech cocycle and finite dimensionality of
`H₁` of a compact surface (Forster §10, §15; Hatcher §2.1, §2.A). -/

open Set Filter CategoryTheory
open scoped Topology unitInterval NNReal
open VFC VFC.BarySubdiv

noncomputable section

namespace ImplicitAtlas.Full.DM.Impl.RiemannPeriods

/-- The coordinate on the standard `1`-simplex. -/
def toI : C(DeltaQ 1, I) where
  toFun u := ⟨((u.val (1 : Fin 2) : ℝ≥0) : ℝ), ⟨NNReal.coe_nonneg _, by
    have h : ∑ i : Fin 2, (u.val i : ℝ≥0) = 1 := u.property
    rw [Fin.sum_univ_two] at h
    have h1 : (u.val (1 : Fin 2) : ℝ≥0) ≤ 1 := h ▸ le_add_self
    exact_mod_cast h1⟩⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    exact NNReal.continuous_coe.comp ((continuous_apply (1 : Fin 2)).comp continuous_subtype_val)

/-- The singular `1`-simplex parametrisation of the unit interval. -/
def fromI : C(I, DeltaQ 1) where
  toFun t := ⟨![Real.toNNReal (1 - (t : ℝ)), Real.toNNReal t], by
    change ∑ i : Fin 2, (![Real.toNNReal (1 - (t : ℝ)), Real.toNNReal t] : Fin 2 → ℝ≥0) i = 1
    rw [Fin.sum_univ_two]
    show Real.toNNReal (1 - (t : ℝ)) + Real.toNNReal t = 1
    rw [← Real.toNNReal_add (by linarith [t.2.2]) t.2.1]
    simp⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
    change Fin 2 at i
    fin_cases i
    · exact continuous_real_toNNReal.comp (continuous_const.sub continuous_subtype_val)
    · exact continuous_real_toNNReal.comp continuous_subtype_val

theorem toI_fromI (t : I) : toI (fromI t) = t :=
  Subtype.ext (Real.coe_toNNReal (t : ℝ) t.2.1)

theorem fromI_toI (u : DeltaQ 1) : fromI (toI u) = u := by
  have h : ∑ i : Fin 2, (u.val i : ℝ≥0) = 1 := u.property
  rw [Fin.sum_univ_two] at h
  refine Subtype.ext (funext fun i => ?_)
  change Fin 2 at i
  fin_cases i
  · show Real.toNNReal (1 - ((u.val (1 : Fin 2) : ℝ≥0) : ℝ)) = u.val (0 : Fin 2)
    have h' : ((u.val (0 : Fin 2) : ℝ≥0) : ℝ) + ((u.val (1 : Fin 2) : ℝ≥0) : ℝ) = 1 := by
      exact_mod_cast h
    rw [show (1 : ℝ) - ((u.val (1 : Fin 2) : ℝ≥0) : ℝ) = ((u.val (0 : Fin 2) : ℝ≥0) : ℝ) by
      linarith, Real.toNNReal_coe]
  · exact Real.toNNReal_coe

theorem fromI_zero : fromI 0 = vertexPt (n := 1) (0 : Fin 2) := by
  refine Subtype.ext (funext fun i => ?_)
  change Fin 2 at i
  fin_cases i <;> simp [fromI, vertexPt]

theorem fromI_one : fromI 1 = vertexPt (n := 1) (1 : Fin 2) := by
  refine Subtype.ext (funext fun i => ?_)
  change Fin 2 at i
  fin_cases i <;> simp [fromI, vertexPt]

theorem coface_vertex (q : ℕ) (i : Fin (q + 2)) (k : Fin (q + 1)) :
    cofaceTop q i (vertexPt k) = vertexPt (i.succAbove k) := by
  refine Subtype.ext (funext fun j => ?_)
  change Fin (q + 2) at j
  rw [cofaceTop_val]
  show (∑ l : Fin (q + 1), if i.succAbove l = j then (if l = k then (1 : ℝ≥0) else 0) else 0)
    = if j = i.succAbove k then 1 else 0
  rw [Finset.sum_eq_single k]
  · simp [eq_comm]
  · intro l _ hl
    simp [hl]
  · simp

theorem affSimp_id : affSimp (n := 1) (fun j : Fin 2 => vertexPt j) = ContinuousMap.id _ := by
  refine ContinuousMap.ext fun u => Subtype.ext (funext fun i => ?_)
  change Fin 2 at i
  rw [affSimp_val]
  show ∑ j : Fin 2, (u.val j : ℝ≥0) * (if i = j then (1 : ℝ≥0) else 0) = u.val i
  simp

theorem affSimp_const {n k : ℕ} (a : DeltaQ n) :
    affSimp (fun _ : Fin (k + 1) => a) = ContinuousMap.const _ a := by
  refine ContinuousMap.ext fun u => Subtype.ext (funext fun i => ?_)
  rw [affSimp_val]
  have h : ∑ j : Fin (k + 1), (u.val j : ℝ≥0) = 1 := u.property
  show ∑ j : Fin (k + 1), (u.val j : ℝ≥0) * a.val i = a.val i
  rw [← Finset.sum_mul, h, one_mul]

theorem pair_vertex : (![fromI 0, fromI 1] : Fin 2 → DeltaQ 1) = fun j => vertexPt j := by
  funext j
  fin_cases j
  · exact fromI_zero
  · exact fromI_one

theorem toI_affSimp (a b : I) (u : DeltaQ 1) :
    (toI (affSimp ![fromI a, fromI b] u) : ℝ) = (1 - (toI u : ℝ)) * a + (toI u : ℝ) * b := by
  have h : ∑ i : Fin 2, (u.val i : ℝ≥0) = 1 := u.property
  rw [Fin.sum_univ_two] at h
  have h' : ((u.val (0 : Fin 2) : ℝ≥0) : ℝ) + ((u.val (1 : Fin 2) : ℝ≥0) : ℝ) = 1 := by
    exact_mod_cast h
  have e : ((affSimp ![fromI a, fromI b] u).val (1 : Fin 2) : ℝ≥0)
      = u.val (0 : Fin 2) * Real.toNNReal a + u.val (1 : Fin 2) * Real.toNNReal b := by
    rw [affSimp_val, Fin.sum_univ_two]
    rfl
  show (((affSimp ![fromI a, fromI b] u).val (1 : Fin 2) : ℝ≥0) : ℝ)
    = (1 - ((u.val (1 : Fin 2) : ℝ≥0) : ℝ)) * a + ((u.val (1 : Fin 2) : ℝ≥0) : ℝ) * b
  rw [e, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_mul, Real.coe_toNNReal _ a.2.1,
    Real.coe_toNNReal _ b.2.1,
    show (1 : ℝ) - ((u.val (1 : Fin 2) : ℝ≥0) : ℝ) = ((u.val (0 : Fin 2) : ℝ≥0) : ℝ) by
      linarith]

/-- Contraction of the standard `2`-simplex to its first vertex. -/
def contract : C(I × DeltaQ 2, DeltaQ 2) where
  toFun p := ⟨fun j => Real.toNNReal (1 - (p.1 : ℝ)) * (vertexPt (n := 2) 0).val j
      + Real.toNNReal p.1 * p.2.val j, by
    change ∑ j : Fin 3, (Real.toNNReal (1 - (p.1 : ℝ)) * ((vertexPt (n := 2) 0).val j : ℝ≥0)
      + Real.toNNReal p.1 * (p.2.val j : ℝ≥0)) = 1
    have h0 : ∑ j : Fin 3, ((vertexPt (n := 2) 0).val j : ℝ≥0) = 1 :=
      (vertexPt (n := 2) 0).property
    have h1 : ∑ j : Fin 3, (p.2.val j : ℝ≥0) = 1 := p.2.property
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, h0, h1, mul_one, mul_one,
      ← Real.toNNReal_add (by linarith [p.1.2.2]) p.1.2.1]
    simp⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_pi fun j => ?_) _
    exact ((continuous_real_toNNReal.comp (continuous_const.sub
      (continuous_subtype_val.comp continuous_fst))).mul continuous_const).add
      ((continuous_real_toNNReal.comp (continuous_subtype_val.comp continuous_fst)).mul
        ((continuous_apply j).comp (continuous_subtype_val.comp continuous_snd)))

theorem contract_zero (u : DeltaQ 2) : contract (0, u) = vertexPt 0 := by
  refine Subtype.ext (funext fun j => ?_)
  show Real.toNNReal (1 - ((0 : I) : ℝ)) * (vertexPt (n := 2) 0).val j
    + Real.toNNReal ((0 : I) : ℝ) * u.val j = (vertexPt (n := 2) 0).val j
  simp

theorem contract_one (u : DeltaQ 2) : contract (1, u) = u := by
  refine Subtype.ext (funext fun j => ?_)
  show Real.toNNReal (1 - ((1 : I) : ℝ)) * (vertexPt (n := 2) 0).val j
    + Real.toNNReal ((1 : I) : ℝ) * u.val j = u.val j
  simp

variable {M : Type} [TopologicalSpace M]

/-- The boundaries among singular `1`-chains. -/
def B1 : Submodule ℚ ((CQ M).X 1) := LinearMap.range ((CQ M).d 2 1).hom

/-- A singular `1`-simplex as a chain. -/
def one (σ₁ : C(DeltaQ 1, M)) : (CQ M).X 1 := simplexChain σ₁ 1

/-- A path as a singular `1`-chain. -/
def ch (γ : C(I, M)) : (CQ M).X 1 := one (γ.comp toI)

/-- A point as a singular `0`-chain. -/
def pt (x : M) : (CQ M).X 0 := simplexChain (ContinuousMap.const _ x) 1

theorem one_eq_ch (σ₁ : C(DeltaQ 1, M)) : one σ₁ = ch (σ₁.comp fromI) := by
  unfold ch
  congr 1
  refine ContinuousMap.ext fun u => ?_
  show σ₁ u = σ₁ (fromI (toI u))
  rw [fromI_toI]

theorem d_one (σ₁ : C(DeltaQ 1, M)) :
    (CQ M).d 1 0 (one σ₁) = pt (σ₁ (fromI 1)) - pt (σ₁ (fromI 0)) := by
  have h0 : σ₁.comp (cofaceTop 0 0) = ContinuousMap.const _ (σ₁ (fromI 1)) := by
    refine ContinuousMap.ext fun u => ?_
    have hu : u = vertexPt (n := 0) (0 : Fin 1) := by
      refine Subtype.ext (funext fun j => ?_)
      have h : ∑ i : Fin 1, (u.val i : ℝ≥0) = 1 := u.property
      rw [Fin.sum_univ_one] at h
      change Fin 1 at j
      rw [Fin.fin_one_eq_zero j]
      simpa [vertexPt] using h
    show σ₁ (cofaceTop 0 0 u) = σ₁ (fromI 1)
    rw [hu, coface_vertex, fromI_one]
    rfl
  have h1 : σ₁.comp (cofaceTop 0 1) = ContinuousMap.const _ (σ₁ (fromI 0)) := by
    refine ContinuousMap.ext fun u => ?_
    have hu : u = vertexPt (n := 0) (0 : Fin 1) := by
      refine Subtype.ext (funext fun j => ?_)
      have h : ∑ i : Fin 1, (u.val i : ℝ≥0) = 1 := u.property
      rw [Fin.sum_univ_one] at h
      change Fin 1 at j
      rw [Fin.fin_one_eq_zero j]
      simpa [vertexPt] using h
    show σ₁ (cofaceTop 0 1 u) = σ₁ (fromI 0)
    rw [hu, coface_vertex, fromI_zero]
    rfl
  unfold one
  rw [d_simplex, Fin.sum_univ_two, h0, h1]
  simp [pt, sub_eq_add_neg]

theorem d_ch (γ : C(I, M)) : (CQ M).d 1 0 (ch γ) = pt (γ 1) - pt (γ 0) := by
  unfold ch
  rw [d_one]
  simp only [ContinuousMap.comp_apply, toI_fromI]

theorem bd2_mem (τ : C(DeltaQ 2, M)) :
    one (τ.comp (cofaceTop 1 0)) - one (τ.comp (cofaceTop 1 1)) + one (τ.comp (cofaceTop 1 2))
      ∈ (B1 : Submodule ℚ ((CQ M).X 1)) := by
  refine ⟨simplexChain τ 1, ?_⟩
  change (CQ M).d 2 1 (simplexChain τ 1) = _
  rw [d_simplex, Fin.sum_univ_three]
  simp [one, sub_eq_add_neg]

theorem const_mem (x : M) :
    one (ContinuousMap.const _ x) ∈ (B1 : Submodule ℚ ((CQ M).X 1)) := by
  have := bd2_mem (ContinuousMap.const (DeltaQ 2) x)
  simpa [ContinuousMap.const_comp] using this

/-- The part of a path between two parameters, as a chain. -/
def seg (γ : C(I, M)) (a b : I) : (CQ M).X 1 :=
  one ((γ.comp toI).comp (affSimp ![fromI a, fromI b]))

theorem seg_add (γ : C(I, M)) (a b c : I) :
    seg γ a b + seg γ b c - seg γ a c ∈ (B1 : Submodule ℚ ((CQ M).X 1)) := by
  have h := bd2_mem ((γ.comp toI).comp (affSimp ![fromI a, fromI b, fromI c]))
  have f : ∀ i : Fin 3,
      ((γ.comp toI).comp (affSimp ![fromI a, fromI b, fromI c])).comp (cofaceTop 1 i)
        = (γ.comp toI).comp
          (affSimp (fun j => ![fromI a, fromI b, fromI c] (i.succAbove j))) := fun i => by
    rw [ContinuousMap.comp_assoc, affSimp_comp_cofaceTop]
  rw [f, f, f] at h
  have e0 : (fun j => ![fromI a, fromI b, fromI c] ((0 : Fin 3).succAbove j))
      = ![fromI b, fromI c] := by
    funext j; fin_cases j <;> rfl
  have e1 : (fun j => ![fromI a, fromI b, fromI c] ((1 : Fin 3).succAbove j))
      = ![fromI a, fromI c] := by
    funext j; fin_cases j <;> rfl
  have e2 : (fun j => ![fromI a, fromI b, fromI c] ((2 : Fin 3).succAbove j))
      = ![fromI a, fromI b] := by
    funext j; fin_cases j <;> rfl
  rw [e0, e1, e2] at h
  unfold seg
  convert h using 1
  abel

theorem seg_zero_one (γ : C(I, M)) : seg γ 0 1 = ch γ := by
  unfold seg ch
  rw [pair_vertex, affSimp_id, ContinuousMap.comp_id]

theorem seg_self_mem (γ : C(I, M)) (a : I) : seg γ a a ∈ (B1 : Submodule ℚ ((CQ M).X 1)) := by
  have h : (![fromI a, fromI a] : Fin 2 → DeltaQ 1) = fun _ => fromI a := by
    funext j; fin_cases j <;> rfl
  unfold seg
  rw [h, affSimp_const, ContinuousMap.comp_const]
  exact const_mem _

theorem sum_seg (γ : C(I, M)) (t : ℕ → I) (n : ℕ) :
    (∑ k ∈ Finset.range n, seg γ (t k) (t (k + 1))) - seg γ (t 0) (t n)
      ∈ (B1 : Submodule ℚ ((CQ M).X 1)) := by
  induction n with
  | zero => simpa using Submodule.neg_mem _ (seg_self_mem γ (t 0))
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have := Submodule.add_mem _ ih (seg_add γ (t 0) (t n) (t (n + 1)))
    convert this using 1
    abel

theorem homotopy_mem (H : C(I × I, M)) (x y : M) (hx : ∀ s, H (s, 0) = x)
    (hy : ∀ s, H (s, 1) = y) (α β : C(I, M)) (hα : ∀ t, H (0, t) = α t)
    (hβ : ∀ t, H (1, t) = β t) : ch α - ch β ∈ (B1 : Submodule ℚ ((CQ M).X 1)) := by
  let tri (v w : Fin 3 → DeltaQ 1) : C(DeltaQ 2, M) :=
    H.comp ((toI.comp (affSimp v)).prodMk (toI.comp (affSimp w)))
  let side (v w : Fin 2 → DeltaQ 1) : C(DeltaQ 1, M) :=
    H.comp ((toI.comp (affSimp v)).prodMk (toI.comp (affSimp w)))
  have face (v w : Fin 3 → DeltaQ 1) (i : Fin 3) : (tri v w).comp (cofaceTop 1 i)
      = side (fun j => v (i.succAbove j)) (fun j => w (i.succAbove j)) := by
    refine ContinuousMap.ext fun u => ?_
    have h1 := congrArg (fun f : C(DeltaQ 1, DeltaQ 1) => f u) (affSimp_comp_cofaceTop v i)
    have h2 := congrArg (fun f : C(DeltaQ 1, DeltaQ 1) => f u) (affSimp_comp_cofaceTop w i)
    simp only [ContinuousMap.comp_apply] at h1 h2
    show H (toI (affSimp v (cofaceTop 1 i u)), toI (affSimp w (cofaceTop 1 i u))) = _
    rw [h1, h2]
    rfl
  let z : DeltaQ 1 := fromI 0
  let o : DeltaQ 1 := fromI 1
  have zo : toI.comp (affSimp ![z, o]) = toI := by
    show toI.comp (affSimp ![fromI 0, fromI 1]) = toI
    rw [pair_vertex, affSimp_id, ContinuousMap.comp_id]
  have cst (a : I) : toI.comp (affSimp ![fromI a, fromI a]) = ContinuousMap.const _ a := by
    have h : (![fromI a, fromI a] : Fin 2 → DeltaQ 1) = fun _ => fromI a := by
      funext j; fin_cases j <;> rfl
    rw [h, affSimp_const, ContinuousMap.comp_const, toI_fromI]
  have zz : toI.comp (affSimp ![z, z]) = ContinuousMap.const _ 0 := cst 0
  have oo : toI.comp (affSimp ![o, o]) = ContinuousMap.const _ 1 := cst 1
  have h1 := bd2_mem (tri ![z, z, o] ![z, o, o])
  have h2 := bd2_mem (tri ![z, o, o] ![z, z, o])
  have a0 : (fun j => ![z, z, o] ((0 : Fin 3).succAbove j)) = ![z, o] := by
    funext j; fin_cases j <;> rfl
  have a1 : (fun j => ![z, z, o] ((1 : Fin 3).succAbove j)) = ![z, o] := by
    funext j; fin_cases j <;> rfl
  have a2 : (fun j => ![z, z, o] ((2 : Fin 3).succAbove j)) = ![z, z] := by
    funext j; fin_cases j <;> rfl
  have b0 : (fun j => ![z, o, o] ((0 : Fin 3).succAbove j)) = ![o, o] := by
    funext j; fin_cases j <;> rfl
  have b1 : (fun j => ![z, o, o] ((1 : Fin 3).succAbove j)) = ![z, o] := by
    funext j; fin_cases j <;> rfl
  have b2 : (fun j => ![z, o, o] ((2 : Fin 3).succAbove j)) = ![z, o] := by
    funext j; fin_cases j <;> rfl
  rw [face, face, face, a0, a1, a2, b0, b1, b2] at h1
  rw [face, face, face, a0, a1, a2, b0, b1, b2] at h2
  have s1 : side ![z, o] ![o, o] = ContinuousMap.const _ y := by
    refine ContinuousMap.ext fun u => ?_
    show H ((toI.comp (affSimp ![z, o])) u, (toI.comp (affSimp ![o, o])) u) = y
    rw [zo, oo]
    exact hy _
  have s2 : side ![z, z] ![z, o] = α.comp toI := by
    refine ContinuousMap.ext fun u => ?_
    show H ((toI.comp (affSimp ![z, z])) u, (toI.comp (affSimp ![z, o])) u) = α (toI u)
    rw [zz, zo]
    exact hα _
  have s3 : side ![o, o] ![z, o] = β.comp toI := by
    refine ContinuousMap.ext fun u => ?_
    show H ((toI.comp (affSimp ![o, o])) u, (toI.comp (affSimp ![z, o])) u) = β (toI u)
    rw [zo, oo]
    exact hβ _
  have s4 : side ![z, o] ![z, z] = ContinuousMap.const _ x := by
    refine ContinuousMap.ext fun u => ?_
    show H ((toI.comp (affSimp ![z, o])) u, (toI.comp (affSimp ![z, z])) u) = x
    rw [zo, zz]
    exact hx _
  rw [s1, s2] at h1
  rw [s3, s4] at h2
  have := Submodule.add_mem _ (Submodule.sub_mem _ (Submodule.sub_mem _ h1 h2)
    (const_mem y)) (const_mem x)
  unfold ch
  convert this using 1
  abel

/-- A subset which is a disc in some chart. -/
def IsDisc (W : Set M) : Prop := ∃ φ : PartialHomeomorph M ℂ, ∃ c : ℂ, ∃ r : ℝ,
  Metric.ball c r ⊆ φ.target ∧ W = φ.source ∩ φ ⁻¹' Metric.ball c r

theorem disc_path {W : Set M} (hW : IsDisc W) {p q : M} (hp : p ∈ W) (hq : q ∈ W) :
    ∃ γ : Path p q, ∀ t, γ t ∈ W := by
  obtain ⟨φ, c, r, hsub, rfl⟩ := hW
  let m (t : I) : ℂ := (1 - (t : ℝ)) • φ p + (t : ℝ) • φ q
  have hm : ∀ t, m t ∈ Metric.ball c r := fun t =>
    (convex_ball c r) hp.2 hq.2 (by linarith [t.2.2]) t.2.1 (by ring)
  have cm : Continuous m :=
    ((continuous_const.sub continuous_subtype_val).smul continuous_const).add
      (continuous_subtype_val.smul continuous_const)
  refine ⟨⟨⟨fun t => φ.symm (m t),
    φ.continuousOn_symm.comp_continuous cm fun t => hsub (hm t)⟩, ?_, ?_⟩, fun t => ?_⟩
  · show φ.symm (m 0) = p
    have h : m 0 = φ p := by simp [m]
    rw [h]
    exact φ.left_inv hp.1
  · show φ.symm (m 1) = q
    have h : m 1 = φ q := by simp [m]
    rw [h]
    exact φ.left_inv hq.1
  · show φ.symm (m t) ∈ φ.source ∩ φ ⁻¹' Metric.ball c r
    refine ⟨φ.map_target (hsub (hm t)), ?_⟩
    show φ (φ.symm (m t)) ∈ Metric.ball c r
    rw [φ.right_inv (hsub (hm t))]
    exact hm t

theorem disc_homotopy {W : Set M} (hW : IsDisc W) (α β : C(I, M)) (hα : ∀ t, α t ∈ W)
    (hβ : ∀ t, β t ∈ W) (h0 : α 0 = β 0) (h1 : α 1 = β 1) :
    ch α - ch β ∈ (B1 : Submodule ℚ ((CQ M).X 1)) := by
  obtain ⟨φ, c, r, hsub, rfl⟩ := hW
  let m (p : I × I) : ℂ := (1 - (p.1 : ℝ)) • φ (α p.2) + (p.1 : ℝ) • φ (β p.2)
  have hm : ∀ p, m p ∈ Metric.ball c r := fun p =>
    (convex_ball c r) (hα p.2).2 (hβ p.2).2 (by linarith [p.1.2.2]) p.1.2.1 (by ring)
  have ca : Continuous (fun t => φ (α t)) :=
    φ.continuousOn.comp_continuous α.continuous fun t => (hα t).1
  have cb : Continuous (fun t => φ (β t)) :=
    φ.continuousOn.comp_continuous β.continuous fun t => (hβ t).1
  have cm : Continuous m :=
    ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
      (ca.comp continuous_snd)).add
      ((continuous_subtype_val.comp continuous_fst).smul (cb.comp continuous_snd))
  let H : C(I × I, M) := ⟨fun p => φ.symm (m p),
    φ.continuousOn_symm.comp_continuous cm fun p => hsub (hm p)⟩
  have mix : ∀ (s : I) (v : ℂ), (1 - (s : ℝ)) • v + (s : ℝ) • v = v := fun s v => by
    rw [← add_smul, sub_add_cancel, one_smul]
  refine homotopy_mem H (α 0) (α 1) (fun s => ?_) (fun s => ?_) α β (fun t => ?_) (fun t => ?_)
  · show φ.symm (m (s, 0)) = α 0
    have h : m (s, 0) = φ (α 0) := by
      show (1 - (s : ℝ)) • φ (α 0) + (s : ℝ) • φ (β 0) = φ (α 0)
      rw [← h0]
      exact mix s _
    rw [h]
    exact φ.left_inv (hα 0).1
  · show φ.symm (m (s, 1)) = α 1
    have h : m (s, 1) = φ (α 1) := by
      show (1 - (s : ℝ)) • φ (α 1) + (s : ℝ) • φ (β 1) = φ (α 1)
      rw [← h1]
      exact mix s _
    rw [h]
    exact φ.left_inv (hα 1).1
  · show φ.symm (m (0, t)) = α t
    have h : m (0, t) = φ (α t) := by simp [m]
    rw [h]
    exact φ.left_inv (hα t).1
  · show φ.symm (m (1, t)) = β t
    have h : m (1, t) = φ (β t) := by simp [m]
    rw [h]
    exact φ.left_inv (hβ t).1

theorem disc_triangle {W : Set M} (hW : IsDisc W) {x y z : M} (a : Path x y) (b : Path y z)
    (c : Path x z) (ha : ∀ t, a t ∈ W) (hb : ∀ t, b t ∈ W) (hc : ∀ t, c t ∈ W) :
    ch a.toContinuousMap + ch b.toContinuousMap - ch c.toContinuousMap
      ∈ (B1 : Submodule ℚ ((CQ M).X 1)) := by
  have hab : ∀ t, (a.trans b) t ∈ W := fun t => by
    rw [Path.trans_apply]
    split_ifs
    exacts [ha _, hb _]
  have h1 := disc_homotopy hW (a.trans b).toContinuousMap c.toContinuousMap hab hc
    (show (a.trans b) 0 = c 0 by rw [Path.source, Path.source])
    (show (a.trans b) 1 = c 1 by rw [Path.target, Path.target])
  let m : I := ⟨1 / 2, by norm_num, by norm_num⟩
  have h2 := seg_add (a.trans b).toContinuousMap 0 m 1
  rw [seg_zero_one] at h2
  have sa : seg (a.trans b).toContinuousMap 0 m = ch a.toContinuousMap := by
    unfold seg ch
    congr 1
    refine ContinuousMap.ext fun u => ?_
    refine trans_left a b _ (toI u) ?_
    rw [toI_affSimp]
    show (1 - (toI u : ℝ)) * 0 + (toI u : ℝ) * (1 / 2) = (toI u : ℝ) / 2
    ring
  have sb : seg (a.trans b).toContinuousMap m 1 = ch b.toContinuousMap := by
    unfold seg ch
    congr 1
    refine ContinuousMap.ext fun u => ?_
    refine trans_right a b _ (toI u) ?_
    rw [toI_affSimp]
    show (1 - (toI u : ℝ)) * (1 / 2) + (toI u : ℝ) * 1 = ((toI u : ℝ) + 1) / 2
    ring
  rw [sa, sb] at h2
  have := Submodule.add_mem _ h2 h1
  convert this using 1
  abel

/-- Every singular `1`-cycle of a compact surface is homologous to a combination of finitely many
fixed chains. -/
theorem exists_finite_span [CompactSpace M] [T2Space M] [ChartedSpace ℂ M] :
    ∃ E : Submodule ℚ ((CQ M).X 1), Module.Finite ℚ E ∧
      ∀ z : (CQ M).X 1, (CQ M).d 1 0 z = 0 → z ∈ E ⊔ B1 := by
  haveI : LocPathConnectedSpace M := ChartedSpace.locPathConnectedSpace ℂ M
  haveI : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact ℂ M
  letI : MetricSpace M := TopologicalSpace.metrizableSpaceMetric M
  have disc : ∀ x : M, ∃ W : Set M, IsDisc W ∧ IsOpen W ∧ x ∈ W := by
    intro x
    let φ := chartAt ℂ x
    have hx : x ∈ φ.source := mem_chart_source ℂ x
    obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.1 φ.open_target (φ x) (φ.map_source hx)
    exact ⟨φ.source ∩ φ ⁻¹' Metric.ball (φ x) r, ⟨φ, φ x, r, hsub, rfl⟩,
      φ.isOpen_inter_preimage Metric.isOpen_ball, hx, Metric.mem_ball_self hr⟩
  choose W hWd hWo hWx using disc
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover W hWo
    (fun x _ => mem_iUnion.2 ⟨x, hWx x⟩)
  obtain ⟨δ, δpos, hδ⟩ := lebesgue_number_lemma_of_metric (isCompact_univ (X := M))
    (c := fun w : s => W w) (fun w => hWo w) (fun x hx => by
      obtain ⟨w, hw, h⟩ := mem_iUnion₂.1 (hs hx)
      exact mem_iUnion.2 ⟨⟨w, hw⟩, h⟩)
  have small : ∀ x : M, ∃ V : Set M, V ∈ 𝓝 x ∧ IsPathConnected V ∧ V ⊆ Metric.ball x (δ / 8) := by
    intro x
    obtain ⟨V, ⟨hV, hpc⟩, hsub⟩ := (path_connected_basis x).mem_iff.1
      (Metric.ball_mem_nhds x (show 0 < δ / 8 by linarith))
    exact ⟨V, hV, hpc, hsub⟩
  choose V hVn hVpc hVb using small
  obtain ⟨η, ηpos, hη⟩ := lebesgue_number_lemma_of_metric (isCompact_univ (X := M))
    (c := fun x => interior (V x)) (fun _ => isOpen_interior)
    (fun x _ => mem_iUnion.2 ⟨x, mem_interior_iff_mem_nhds.2 (hVn x)⟩)
  obtain ⟨net, _, netfin, hnet⟩ := Metric.finite_approx_of_totallyBounded
    (isCompact_univ (X := M)).totallyBounded η ηpos
  have conn : ∀ x : M, ∃ p ∈ net, ∃ κ : Path p x, ∀ t, dist (κ t) x < δ / 2 := by
    intro x
    obtain ⟨p, hp, hxp⟩ := mem_iUnion₂.1 (hnet (mem_univ x))
    obtain ⟨v, hv⟩ := hη x (mem_univ x)
    have h1 : x ∈ V v := interior_subset (hv (Metric.mem_ball_self ηpos))
    have h2 : p ∈ V v := interior_subset (hv (Metric.mem_ball'.2 hxp))
    have j := (hVpc v).joinedIn p h2 x h1
    refine ⟨p, hp, j.somePath, fun t => ?_⟩
    have a := Metric.mem_ball.1 (hVb v (j.somePath_mem t))
    have b := Metric.mem_ball.1 (hVb v h1)
    have := dist_triangle_right (j.somePath t) x v
    linarith
  choose n hn κ hκ using conn
  have edges : ∀ q : s × net × net, ∃ e : C(I, M),
      ∀ (hp : (q.2.1 : M) ∈ W q.1) (hq : (q.2.2 : M) ∈ W q.1),
        (∀ t, e t ∈ W q.1) ∧ e 0 = q.2.1 ∧ e 1 = q.2.2 := by
    intro q
    by_cases h : (q.2.1 : M) ∈ W q.1 ∧ (q.2.2 : M) ∈ W q.1
    · obtain ⟨γ, hγ⟩ := disc_path (hWd q.1) h.1 h.2
      exact ⟨γ.toContinuousMap, fun _ _ => ⟨hγ, γ.source, γ.target⟩⟩
    · exact ⟨ContinuousMap.const _ (q.2.1 : M), fun hp hq => (h ⟨hp, hq⟩).elim⟩
  choose e he using edges
  haveI : Finite net := netfin.to_subtype
  let E : Submodule ℚ ((CQ M).X 1) := Submodule.span ℚ (range fun q => ch (e q))
  refine ⟨E, Module.Finite.span_of_finite ℚ (finite_range _), ?_⟩
  let κc (x : M) : (CQ M).X 1 := ch (κ x).toContinuousMap
  have path : ∀ γ : C(I, M), ch γ - (κc (γ 1) - κc (γ 0)) ∈ E ⊔ B1 := by
    intro γ
    obtain ⟨t, t0, tm, ⟨N, tN⟩, hj⟩ := exists_monotone_Icc_subset_open_cover_unitInterval
      (c := fun x : M => γ ⁻¹' Metric.ball x (δ / 8))
      (fun _ => Metric.isOpen_ball.preimage γ.continuous)
      (fun z _ => mem_iUnion.2 ⟨γ z, Metric.mem_ball_self (show 0 < δ / 8 by linarith)⟩)
    have piece : ∀ k, seg γ (t k) (t (k + 1)) - (κc (γ (t (k + 1))) - κc (γ (t k))) ∈ E ⊔ B1 := by
      intro k
      obtain ⟨z, hz⟩ := hj k
      let σ₁ : C(DeltaQ 1, M) := (γ.comp toI).comp (affSimp ![fromI (t k), fromI (t (k + 1))])
      have mem : ∀ u : DeltaQ 1,
          toI (affSimp ![fromI (t k), fromI (t (k + 1))] u) ∈ Icc (t k) (t (k + 1)) := by
        intro u
        have h := toI_affSimp (t k) (t (k + 1)) u
        have hab : (t k : ℝ) ≤ (t (k + 1) : ℝ) := tm k.le_succ
        have h0 := (toI u).2.1
        have h1 := (toI u).2.2
        constructor
        · show (t k : ℝ) ≤ (toI (affSimp ![fromI (t k), fromI (t (k + 1))] u) : ℝ)
          rw [h]
          nlinarith
        · show (toI (affSimp ![fromI (t k), fromI (t (k + 1))] u) : ℝ) ≤ (t (k + 1) : ℝ)
          rw [h]
          nlinarith
      have v0 : σ₁ (fromI 0) = γ (t k) := by
        show γ (toI (affSimp ![fromI (t k), fromI (t (k + 1))] (fromI 0))) = γ (t k)
        rw [fromI_zero, affSimp_vertexPt]
        show γ (toI (fromI (t k))) = γ (t k)
        rw [toI_fromI]
      have v1 : σ₁ (fromI 1) = γ (t (k + 1)) := by
        show γ (toI (affSimp ![fromI (t k), fromI (t (k + 1))] (fromI 1))) = γ (t (k + 1))
        rw [fromI_one, affSimp_vertexPt]
        show γ (toI (fromI (t (k + 1)))) = γ (t (k + 1))
        rw [toI_fromI]
      let P : Path (γ (t k)) (γ (t (k + 1))) := ⟨σ₁.comp fromI, v0, v1⟩
      have near : ∀ r, dist (P r) (γ (t k)) < δ / 4 := by
        intro r
        have a := Metric.mem_ball.1 (hz (mem (fromI r)))
        have b := Metric.mem_ball.1 (hz (left_mem_Icc.2 (tm k.le_succ)))
        have c := dist_triangle_right (P r) (γ (t k)) z
        have a' : dist (P r) z < δ / 8 := a
        linarith
      obtain ⟨w, hw⟩ := hδ (γ (t k)) (mem_univ _)
      have inW : ∀ v : M, dist v (γ (t k)) < δ → v ∈ W w := fun v hv =>
        hw (Metric.mem_ball.2 hv)
      have PW : ∀ r, P r ∈ W w := fun r => inW _ (lt_trans (near r) (by linarith))
      have xW : ∀ r, κ (γ (t k)) r ∈ W w := fun r =>
        inW _ (lt_trans (hκ _ r) (by linarith))
      have yW : ∀ r, κ (γ (t (k + 1))) r ∈ W w := fun r => by
        refine inW _ ?_
        have a := hκ (γ (t (k + 1))) r
        have b := near 1
        rw [P.target] at b
        have c := dist_triangle (κ (γ (t (k + 1))) r) (γ (t (k + 1))) (γ (t k))
        linarith
      have nxW : n (γ (t k)) ∈ W w := by
        have := xW 0
        rwa [Path.source] at this
      have nyW : n (γ (t (k + 1))) ∈ W w := by
        have := yW 0
        rwa [Path.source] at this
      have yW' : γ (t (k + 1)) ∈ W w := by
        have := PW 1
        rwa [P.target] at this
      let q : s × net × net := (w, ⟨_, hn (γ (t k))⟩, ⟨_, hn (γ (t (k + 1)))⟩)
      obtain ⟨eW, e0, e1⟩ := he q nxW nyW
      let Q : Path (n (γ (t k))) (n (γ (t (k + 1)))) := ⟨e q, e0, e1⟩
      obtain ⟨D, hD⟩ := disc_path (hWd w) nxW yW'
      have t1 := disc_triangle (hWd w) (κ (γ (t k))) P D xW PW hD
      have t2 := disc_triangle (hWd w) Q (κ (γ (t (k + 1)))) D eW yW hD
      have hseg : seg γ (t k) (t (k + 1)) = ch P.toContinuousMap := one_eq_ch σ₁
      have hQ : ch Q.toContinuousMap ∈ E := Submodule.subset_span ⟨q, rfl⟩
      have := Submodule.add_mem _ (Submodule.mem_sup_left (T := B1) hQ)
        (Submodule.mem_sup_right (S := E) (Submodule.sub_mem _ t1 t2))
      rw [hseg]
      show ch P.toContinuousMap - (ch (κ (γ (t (k + 1)))).toContinuousMap
        - ch (κ (γ (t k))).toContinuousMap) ∈ E ⊔ B1
      convert this using 1
      abel
    have total := Submodule.sum_mem (E ⊔ B1) (t := Finset.range N) fun k _ => piece k
    rw [Finset.sum_sub_distrib, Finset.sum_range_sub (fun k => κc (γ (t k)))] at total
    have sub := Submodule.mem_sup_right (S := E) (sum_seg γ t N)
    rw [t0, tN N le_rfl, seg_zero_one] at sub
    rw [t0, tN N le_rfl] at total
    have := Submodule.sub_mem _ total sub
    convert this using 1
    abel
  let H0 : (CQ M).X 0 →ₗ[ℚ] (CQ M).X 1 :=
    (Finsupp.linearCombination ℚ (fun p : C(DeltaQ 0, M) => κc (p (vertexPt 0))) :
      (C(DeltaQ 0, M) →₀ ℚ) →ₗ[ℚ] (CQ M).X 1)
  have H0pt : ∀ x : M, H0 (pt x) = κc x := fun x => by
    show Finsupp.linearCombination ℚ (fun p : C(DeltaQ 0, M) => κc (p (vertexPt 0)))
      (Finsupp.single (ContinuousMap.const _ x) 1) = κc x
    rw [Finsupp.linearCombination_single, one_smul]
    rfl
  have all : ∀ z : (CQ M).X 1, z - H0 ((CQ M).d 1 0 z) ∈ E ⊔ B1 := by
    intro z
    refine chain_induction 1 (P := fun z => z - H0 ((CQ M).d 1 0 z) ∈ E ⊔ B1) ?_ ?_ ?_ z
    · simp
    · intro a b ha hb
      have := Submodule.add_mem _ ha hb
      rw [map_add, map_add]
      convert this using 1
      abel
    · intro σ₁ a
      have h : simplexChain σ₁ a = a • one σ₁ := simplexChain_eq_smul σ₁ a
      rw [h, map_smul, map_smul, ← smul_sub]
      refine Submodule.smul_mem _ a ?_
      rw [d_one, map_sub, H0pt, H0pt, one_eq_ch]
      exact path (σ₁.comp fromI)
  intro z hz
  have := all z
  rwa [hz, map_zero, sub_zero] at this

theorem homologyπ_surjective :
    Function.Surjective ((CQ M).homologyπ 1).hom :=
  (ModuleCat.epi_iff_surjective _).1 inferInstance

theorem iCycles_injective : Function.Injective ((CQ M).iCycles 1).hom :=
  (ModuleCat.mono_iff_injective _).1 inferInstance

theorem boundary_of_homologyπ_zero (c : (CQ M).cycles 1) (h : (CQ M).homologyπ 1 c = 0) :
    ∃ w : (CQ M).X 2, (CQ M).toCycles 2 1 w = c := by
  have hex : (ShortComplex.mk ((CQ M).toCycles 2 1) ((CQ M).homologyπ 1)
      ((CQ M).toCycles_comp_homologyπ 2 1)).Exact :=
    ShortComplex.exact_of_g_is_cokernel _ ((CQ M).homologyIsCokernel 2 1 (by simp))
  exact (ShortComplex.moduleCat_exact_iff _).1 hex c h

theorem iCycles_toCycles (w : (CQ M).X 2) :
    (CQ M).iCycles 1 ((CQ M).toCycles 2 1 w) = (CQ M).d 2 1 w :=
  ConcreteCategory.congr_hom ((CQ M).toCycles_i 2 1) w

theorem homologyπ_toCycles (w : (CQ M).X 2) :
    (CQ M).homologyπ 1 ((CQ M).toCycles 2 1 w) = 0 :=
  ConcreteCategory.congr_hom ((CQ M).toCycles_comp_homologyπ 2 1) w

theorem d_iCycles (c : (CQ M).cycles 1) : (CQ M).d 1 0 ((CQ M).iCycles 1 c) = 0 :=
  ConcreteCategory.congr_hom ((CQ M).iCycles_d 1 0) c

theorem finite_H1 [CompactSpace M] [T2Space M] [ChartedSpace ℂ M] :
    Module.Finite ℚ ((CQ M).homology 1) := by
  obtain ⟨E, hE, hred⟩ := exists_finite_span (M := M)
  let i := ((CQ M).iCycles 1).hom
  let π := ((CQ M).homologyπ 1).hom
  let S : Submodule ℚ ((CQ M).cycles 1) := E.comap i
  have : Module.Finite ℚ S :=
    Module.Finite.of_injective (LinearMap.restrict i (p := S) (q := E) fun _ h => h)
      (fun a b h => Subtype.ext (iCycles_injective (congrArg Subtype.val h)))
  refine Module.Finite.of_surjective (π.comp S.subtype) fun y => ?_
  obtain ⟨c, hc⟩ := homologyπ_surjective (M := M) y
  obtain ⟨e, he, b, ⟨w, hw⟩, hsum⟩ := Submodule.mem_sup.1 (hred _ (d_iCycles c))
  have hi : i (c - (CQ M).toCycles 2 1 w) = e := by
    have h1 : i ((CQ M).toCycles 2 1 w) = b := (iCycles_toCycles w).trans hw
    rw [map_sub, h1]
    exact sub_eq_of_eq_add hsum.symm
  refine ⟨⟨c - (CQ M).toCycles 2 1 w, show i _ ∈ E by rw [hi]; exact he⟩, ?_⟩
  show π (c - (CQ M).toCycles 2 1 w) = y
  have h2 : π ((CQ M).toCycles 2 1 w) = 0 := homologyπ_toCycles w
  rw [map_sub, h2, sub_zero]
  exact hc

/-- The period functional of a cocycle on singular `1`-chains. -/
def period (K : Cocycle M) : (CQ M).X 1 →ₗ[ℚ] ℝ :=
  (Finsupp.linearCombination ℚ (fun σ₁ : C(DeltaQ 1, M) => K.integral (σ₁.comp fromI)) :
    (C(DeltaQ 1, M) →₀ ℚ) →ₗ[ℚ] ℝ)

theorem period_one (K : Cocycle M) (σ₁ : C(DeltaQ 1, M)) :
    period K (one σ₁) = K.integral (σ₁.comp fromI) := by
  show Finsupp.linearCombination ℚ (fun σ₁ : C(DeltaQ 1, M) => K.integral (σ₁.comp fromI))
    (Finsupp.single σ₁ 1) = _
  rw [Finsupp.linearCombination_single, one_smul]

theorem period_ch (K : Cocycle M) (γ : C(I, M)) : period K (ch γ) = K.integral γ := by
  unfold ch
  rw [period_one]
  congr 1
  refine ContinuousMap.ext fun t => ?_
  show γ (toI (fromI t)) = γ t
  rw [toI_fromI]

theorem period_d (K : Cocycle M) (w : (CQ M).X 2) : period K ((CQ M).d 2 1 w) = 0 := by
  refine chain_induction 2 (P := fun w => period K ((CQ M).d 2 1 w) = 0) ?_ ?_ ?_ w
  · simp
  · intro a b ha hb
    rw [map_add, map_add, ha, hb, add_zero]
  · intro τ a
    have h : simplexChain τ a = a • simplexChain τ 1 := simplexChain_eq_smul τ a
    rw [h, map_smul, map_smul]
    refine smul_eq_zero_of_right a ?_
    obtain ⟨F, hF⟩ := K.exists_lift_of_contraction τ contract (vertexPt 0)
      contract_zero contract_one
    have face : ∀ i : Fin 3, K.integral ((τ.comp (cofaceTop 1 i)).comp fromI)
        = F (vertexPt (i.succAbove (1 : Fin 2))) - F (vertexPt (i.succAbove (0 : Fin 2))) := by
      intro i
      have hc := hF.comp ((cofaceTop 1 i).comp fromI)
      have e : (τ : DeltaQ 2 → M) ∘ ((cofaceTop 1 i).comp fromI)
          = ((τ.comp (cofaceTop 1 i)).comp fromI : C(I, M)) := rfl
      rw [e] at hc
      rw [K.integral_eq hc]
      simp only [Function.comp_apply, ContinuousMap.comp_apply, fromI_zero, fromI_one,
        coface_vertex]
    rw [d_simplex, Fin.sum_univ_three, map_add, map_add, map_smul, map_smul, map_smul]
    change (-1 : ℚ) ^ ((0 : Fin 3) : ℕ) • period K (one (τ.comp (cofaceTop 1 0)))
      + (-1 : ℚ) ^ ((1 : Fin 3) : ℕ) • period K (one (τ.comp (cofaceTop 1 1)))
      + (-1 : ℚ) ^ ((2 : Fin 3) : ℕ) • period K (one (τ.comp (cofaceTop 1 2))) = 0
    rw [period_one, period_one, period_one, face, face, face]
    have a0 : (0 : Fin 3).succAbove (0 : Fin 2) = 1 := rfl
    have a1 : (0 : Fin 3).succAbove (1 : Fin 2) = 2 := rfl
    have b0 : (1 : Fin 3).succAbove (0 : Fin 2) = 0 := rfl
    have b1 : (1 : Fin 3).succAbove (1 : Fin 2) = 2 := rfl
    have c0 : (2 : Fin 3).succAbove (0 : Fin 2) = 0 := rfl
    have c1 : (2 : Fin 3).succAbove (1 : Fin 2) = 1 := rfl
    have p0 : (-1 : ℚ) ^ ((0 : Fin 3) : ℕ) = 1 := by simp
    have p1 : (-1 : ℚ) ^ ((1 : Fin 3) : ℕ) = -1 := by simp
    have p2 : (-1 : ℚ) ^ ((2 : Fin 3) : ℕ) = 1 := by norm_num [Fin.val_two]
    rw [a0, a1, b0, b1, c0, c1, p0, p1, p2, one_smul, neg_smul, one_smul, one_smul]
    ring

end ImplicitAtlas.Full.DM.Impl.RiemannPeriods

import Mathlib
import ImplicitAtlas.Specs.Full.AN.Floer.CylinderTree
import VirtualFundamentalClass.Specs.SingularHomology
import VirtualFundamentalClass.Specs.VirtualFundamentalClass
import VirtualFundamentalClass.Impl.Homology.HomotopicCycleBoundary

/-!
# The first rational singular homology of the Riemann sphere vanishes

A space covered by two open copies of `ℂ` with path connected intersection has `H₁ = 0`.
Subdivide a singular 1-simplex until every piece lies in one copy, close each piece up with
chosen paths from a base point, and fill the resulting loop inside the contractible copy.
-/

open CategoryTheory TopCat AlgebraicTopology Set VFC
open scoped NNReal Topology

noncomputable section
namespace ImplicitAtlas.Full.DM.Impl.HolomorphicFlowOrbit

namespace H1Sphere

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- The simplicial module of singular chains. -/
def sing (X : Type) [TopologicalSpace X] : SimplicialObject (ModuleCat.{0} ℚ) :=
  (TopCat.toSSet.obj (TopCat.of X)) ⋙ ModuleCat.free ℚ

/-- The `i`-th face of a singular simplex. -/
def fc {k : ℕ} (i : Fin (k+2)) (σ : C(DeltaQ (k+1), X)) : C(DeltaQ k, X) :=
  (TopCat.toSSet.obj (TopCat.of X)).δ i σ

/-- The differential on 1-chains. -/
def d1 (X : Type) [TopologicalSpace X] :
    (C(DeltaQ 1, X) →₀ ℚ) →ₗ[ℚ] (C(DeltaQ 0, X) →₀ ℚ) :=
  ((CQ X).d 1 0).hom

/-- The differential on 2-chains. -/
def d2 (X : Type) [TopologicalSpace X] :
    (C(DeltaQ 2, X) →₀ ℚ) →ₗ[ℚ] (C(DeltaQ 1, X) →₀ ℚ) :=
  ((CQ X).d 2 1).hom

/-- 1-boundaries. -/
def bd (X : Type) [TopologicalSpace X] : Submodule ℚ (C(DeltaQ 1, X) →₀ ℚ) :=
  LinearMap.range (d2 X)

theorem d1_single (σ : C(DeltaQ 1, X)) (c : ℚ) :
    d1 X (Finsupp.single σ c) =
      Finsupp.single (fc 0 σ) c - Finsupp.single (fc 1 σ) c := by
  have hd : (CQ X).d 1 0 = (sing X).δ 0 - (sing X).δ 1 := by
    rw [show (CQ X).d 1 0 = ∑ i : Fin 2, (-1 : ℤ)^(i : ℕ) • (sing X).δ i from
      AlternatingFaceMapComplex.obj_d_eq (sing X) 0, Fin.sum_univ_two]
    simp [sub_eq_add_neg]
  have e : ∀ i : Fin 2, ((sing X).δ i).hom (Finsupp.single σ c) = Finsupp.single (fc i σ) c :=
    fun i => Finsupp.mapDomain_single
  show ((CQ X).d 1 0).hom _ = _
  rw [hd]
  exact congrArg₂ (· - ·) (e 0) (e 1)

theorem d2_single (σ : C(DeltaQ 2, X)) (c : ℚ) :
    d2 X (Finsupp.single σ c) = Finsupp.single (fc 0 σ) c - Finsupp.single (fc 1 σ) c +
      Finsupp.single (fc 2 σ) c := by
  have hd : (CQ X).d 2 1 = (sing X).δ 0 - (sing X).δ 1 + (sing X).δ 2 := by
    rw [show (CQ X).d 2 1 = ∑ i : Fin 3, (-1 : ℤ)^(i : ℕ) • (sing X).δ i from
      AlternatingFaceMapComplex.obj_d_eq (sing X) 1, Fin.sum_univ_three]
    simp [sub_eq_add_neg, Fin.val_two]
  have e : ∀ i : Fin 3, ((sing X).δ i).hom (Finsupp.single σ c) = Finsupp.single (fc i σ) c :=
    fun i => Finsupp.mapDomain_single
  show ((CQ X).d 2 1).hom _ = _
  rw [hd]
  exact congrArg₂ (· + ·) (congrArg₂ (· - ·) (e 0) (e 1)) (e 2)

/-- Pushforward of chains. -/
def push (f : C(X, Y)) (k : ℕ) : (C(DeltaQ k, X) →₀ ℚ) →ₗ[ℚ] (C(DeltaQ k, Y) →₀ ℚ) :=
  Finsupp.lmapDomain ℚ ℚ (fun σ => f.comp σ)

theorem push_bd (f : C(Y, X)) {w : C(DeltaQ 1, Y) →₀ ℚ} (hw : w ∈ bd Y) :
    push f 1 w ∈ bd X := by
  obtain ⟨b, rfl⟩ := hw
  exact ⟨push f 2 b, ConcreteCategory.congr_hom
    ((chainsQ.map (X := TopCat.of Y) (Y := TopCat.of X) f).comm 2 1) b⟩

theorem face_sum {k : ℕ} (i : Fin (k+2)) (u : DeltaQ k) (a : Fin (k+2) → ℝ) :
    ∑ j : Fin (k+2), ((SimplexCategory.toTop.map (SimplexCategory.δ i) u).val j : ℝ) * a j =
      ∑ j : Fin (k+1), (u.val j : ℝ) * a (i.succAbove j) := by
  have h : ∀ j : Fin (k+2), (SimplexCategory.toTop.map (SimplexCategory.δ i) u).val j =
      ∑ l : Fin (k+1), if i.succAbove l = j then u.val l else 0 := by
    intro j
    rw [← Finset.sum_filter]
    refine (SimplexCategory.coe_toTopMap (SimplexCategory.δ i) u j).trans ?_
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext l
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rfl
  simp only [h, NNReal.coe_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Finset.sum_eq_single (i.succAbove l)]
  · simp
  · intro j _ hj
    simp [Ne.symm hj]
  · simp

/-- The affine simplex along a path with prescribed vertex parameters. -/
def aff (γ : C(ℝ, X)) {k : ℕ} (a : Fin (k+1) → ℝ) : C(DeltaQ k, X) :=
  ⟨fun u => γ (∑ i : Fin (k+1), (u.val i : ℝ) * a i),
    γ.continuous.comp (continuous_finset_sum _ fun i _ =>
      (NNReal.continuous_coe.comp ((continuous_apply i).comp continuous_subtype_val)).mul
        continuous_const)⟩

theorem fc_aff (γ : C(ℝ, X)) {k : ℕ} (i : Fin (k+2)) (a : Fin (k+2) → ℝ) :
    fc i (aff γ a) = aff γ (a ∘ i.succAbove) :=
  ContinuousMap.ext fun u => congrArg γ (face_sum i u a)

theorem aff_zero (γ : C(ℝ, X)) (a : Fin 1 → ℝ) :
    aff γ a = ContinuousMap.const (DeltaQ 0) (γ (a 0)) := by
  refine ContinuousMap.ext fun u => congrArg γ ?_
  have h : ∑ i : Fin 1, u.val i = 1 := u.property
  rw [Fin.sum_univ_one] at h
  rw [Fin.sum_univ_one, h, NNReal.coe_one, one_mul]

/-- The 1-chain carried by a path between two parameters. -/
def seg (γ : C(ℝ, X)) (a b : ℝ) : C(DeltaQ 1, X) →₀ ℚ := Finsupp.single (aff γ ![a, b]) 1

/-- The 0-chain of a point. -/
def pt (x : X) : C(DeltaQ 0, X) →₀ ℚ := Finsupp.single (ContinuousMap.const (DeltaQ 0) x) 1

theorem d1_seg (γ : C(ℝ, X)) (a b : ℝ) : d1 X (seg γ a b) = pt (γ b) - pt (γ a) := by
  rw [seg, d1_single, fc_aff, fc_aff, aff_zero, aff_zero]
  rfl

theorem push_seg (f : C(X, Y)) (γ : C(ℝ, X)) (a b : ℝ) :
    push f 1 (seg γ a b) = seg (f.comp γ) a b :=
  Finsupp.mapDomain_single

theorem const_mem (x : X) :
    (Finsupp.single (ContinuousMap.const (DeltaQ 1) x) 1 : C(DeltaQ 1, X) →₀ ℚ) ∈ bd X := by
  refine ⟨Finsupp.single (ContinuousMap.const (DeltaQ 2) x) 1, ?_⟩
  rw [d2_single]
  have h : ∀ i : Fin 3, fc i (ContinuousMap.const (DeltaQ 2) x) =
      ContinuousMap.const (DeltaQ 1) x := fun i => ContinuousMap.ext fun _ => rfl
  rw [h, h, h, sub_self, zero_add]

theorem seg_const (γ : C(ℝ, X)) (a : ℝ) : seg γ a a ∈ bd X := by
  have e : aff γ ![a, a] = ContinuousMap.const (DeltaQ 1) (γ a) := by
    refine ContinuousMap.ext fun u => congrArg γ ?_
    have h : ∑ i : Fin 2, u.val i = 1 := u.property
    rw [Fin.sum_univ_two] at h
    have h' : (u.val (0 : Fin 2) : ℝ) + u.val (1 : Fin 2) = 1 := by exact_mod_cast h
    rw [Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    rw [← add_mul, h', one_mul]
  unfold seg
  rw [e]
  exact const_mem _

theorem seg_split (γ : C(ℝ, X)) (a m b : ℝ) :
    seg γ a b - (seg γ a m + seg γ m b) ∈ bd X := by
  refine ⟨-Finsupp.single (aff γ ![a, m, b]) 1, ?_⟩
  have h0 : ![a, m, b] ∘ (0 : Fin 3).succAbove = ![m, b] := by
    funext j; fin_cases j <;> rfl
  have h1 : ![a, m, b] ∘ (1 : Fin 3).succAbove = ![a, b] := by
    funext j; fin_cases j <;> rfl
  have h2 : ![a, m, b] ∘ (2 : Fin 3).succAbove = ![a, m] := by
    funext j; fin_cases j <;> rfl
  rw [map_neg, d2_single, fc_aff, fc_aff, fc_aff, h0, h1, h2]
  unfold seg
  abel

/-- Loops of three paths in `ℂ` bound, hence so do their images. -/
theorem loop_bounds (φ : C(ℂ, X)) (α β δ : C(ℝ, ℂ)) (h0 : α 0 = δ 0) (h1 : α 1 = β 0)
    (h2 : β 1 = δ 1) :
    seg (φ.comp α) 0 1 + seg (φ.comp β) 0 1 - seg (φ.comp δ) 0 1 ∈ bd X := by
  obtain ⟨z, hz⟩ : ∃ z : C(DeltaQ 1, ℂ) →₀ ℚ, z = seg α 0 1 + seg β 0 1 - seg δ 0 1 :=
    ⟨_, rfl⟩
  have cyc : d1 ℂ z = 0 := by
    rw [hz, map_sub, map_add, d1_seg, d1_seg, d1_seg, h0, h1, h2]
    abel
  have H : ContinuousMap.Homotopic (ContinuousMap.const ℂ (0 : ℂ)) (ContinuousMap.id ℂ) := by
    refine ⟨{
      toFun := fun p => (p.1.val : ℝ) • p.2
      continuous_toFun := (continuous_subtype_val.comp continuous_fst).smul continuous_snd
      map_zero_left := fun x => ?_
      map_one_left := fun x => ?_ }⟩
    · exact zero_smul ℝ x
    · exact one_smul ℝ x
  obtain ⟨b, hb⟩ := homotopic_cycle_boundary _ _ H 1 z (fun k hk => by
    obtain rfl : k = 0 := by omega
    exact cyc)
  have e1 : push (ContinuousMap.id ℂ) 1 z = z := Finsupp.mapDomain_id
  have e2 : push (ContinuousMap.const ℂ (0 : ℂ)) 1 z =
      Finsupp.single (ContinuousMap.const (DeltaQ 1) (0 : ℂ)) 1 := by
    have h : ∀ γ : C(ℝ, ℂ), seg ((ContinuousMap.const ℂ (0 : ℂ)).comp γ) 0 1 =
        Finsupp.single (ContinuousMap.const (DeltaQ 1) (0 : ℂ)) 1 := fun γ => rfl
    rw [hz, map_sub, map_add, push_seg, push_seg, push_seg, h, h, h, add_sub_cancel_right]
  have hb' : push (ContinuousMap.id ℂ) 1 z =
      push (ContinuousMap.const ℂ (0 : ℂ)) 1 z + d2 ℂ b := hb
  have zb : z ∈ bd ℂ := by
    rw [e1, e2] at hb'
    rw [hb']
    exact add_mem (const_mem _) ⟨b, rfl⟩
  have := push_bd φ zb
  rwa [hz, map_sub, map_add, push_seg, push_seg, push_seg] at this

theorem exists_lift {φ : C(ℂ, X)} (hφ : Topology.IsEmbedding φ) (γ : C(ℝ, X))
    (h : ∀ t, γ t ∈ range φ) : ∃ α : C(ℝ, ℂ), φ.comp α = γ := by
  choose α hα using h
  have e : φ ∘ α = γ := funext hα
  have hc : Continuous α := hφ.continuous_iff.2 (by rw [e]; exact γ.continuous)
  exact ⟨⟨α, hc⟩, ContinuousMap.ext hα⟩

/-- A piece of a path inside one copy of `ℂ` is homologous to the difference of the chosen
paths to its endpoints. -/
theorem good_piece {φ : C(ℂ, X)} (hφ : Topology.IsEmbedding φ) (γ p q : C(ℝ, X)) {a b : ℝ}
    (hab : a ≤ b) (h : ∀ t ∈ Icc a b, γ t ∈ range φ) (hp : ∀ t, p t ∈ range φ)
    (hq : ∀ t, q t ∈ range φ) (h0 : p 0 = q 0) (h1 : p 1 = γ a) (h2 : q 1 = γ b) :
    seg γ a b - (seg q 0 1 - seg p 0 1) ∈ bd X := by
  let c : C(ℝ, ℝ) := ⟨fun t => (1 - max 0 (min 1 t)) * a + max 0 (min 1 t) * b,
    ((continuous_const.sub (continuous_const.max (continuous_const.min continuous_id))).mul
      continuous_const).add
      ((continuous_const.max (continuous_const.min continuous_id)).mul continuous_const)⟩
  have hc : ∀ t, c t ∈ Icc a b := by
    intro t
    have m0 : (0:ℝ) ≤ max 0 (min 1 t) := le_max_left _ _
    have m1 : max 0 (min 1 t) ≤ 1 := max_le zero_le_one (min_le_left _ _)
    show (1 - max 0 (min 1 t)) * a + max 0 (min 1 t) * b ∈ Icc a b
    constructor <;> nlinarith
  obtain ⟨α, hα⟩ := exists_lift hφ p hp
  obtain ⟨β, hβ⟩ := exists_lift hφ (γ.comp c) (fun t => h _ (hc t))
  obtain ⟨δ, hδ⟩ := exists_lift hφ q hq
  have ea : ∀ t, φ (α t) = p t := fun t => DFunLike.congr_fun hα t
  have eb : ∀ t, φ (β t) = γ (c t) := fun t => DFunLike.congr_fun hβ t
  have ed : ∀ t, φ (δ t) = q t := fun t => DFunLike.congr_fun hδ t
  have c0 : c 0 = a := by
    show (1 - max 0 (min 1 (0:ℝ))) * a + max 0 (min 1 (0:ℝ)) * b = a
    norm_num
  have c1 : c 1 = b := by
    show (1 - max 0 (min 1 (1:ℝ))) * a + max 0 (min 1 (1:ℝ)) * b = b
    norm_num
  have L := loop_bounds φ α β δ (hφ.injective (by rw [ea, ed, h0]))
    (hφ.injective (by rw [ea, eb, c0, h1])) (hφ.injective (by rw [eb, ed, c1, h2]))
  rw [hα, hβ, hδ] at L
  have er : seg (γ.comp c) 0 1 = seg γ a b := by
    have e : aff (γ.comp c) ![(0:ℝ), 1] = aff γ ![a, b] := by
      refine ContinuousMap.ext fun u => ?_
      have hu : ∑ i : Fin 2, u.val i = 1 := u.property
      rw [Fin.sum_univ_two] at hu
      have hu' : (u.val (0 : Fin 2) : ℝ) + u.val (1 : Fin 2) = 1 := by exact_mod_cast hu
      have s : ∑ i : Fin 2, (u.val i : ℝ) * ![(0:ℝ), 1] i = u.val (1 : Fin 2) := by
        rw [Fin.sum_univ_two]
        simp
      have t : ∑ i : Fin 2, (u.val i : ℝ) * ![a, b] i =
          u.val (0 : Fin 2) * a + u.val (1 : Fin 2) * b := by
        rw [Fin.sum_univ_two]
        simp
      show γ (c (∑ i : Fin 2, (u.val i : ℝ) * ![(0:ℝ), 1] i)) =
        γ (∑ i : Fin 2, (u.val i : ℝ) * ![a, b] i)
      rw [s, t]
      congr 1
      show (1 - max 0 (min 1 (u.val (1 : Fin 2) : ℝ))) * a +
        max 0 (min 1 (u.val (1 : Fin 2) : ℝ)) * b = _
      rw [min_eq_right (by linarith [(u.val (0 : Fin 2)).coe_nonneg]),
        max_eq_right (u.val (1 : Fin 2)).coe_nonneg,
        show (u.val (0 : Fin 2) : ℝ) = 1 - u.val (1 : Fin 2) by linarith]
    unfold seg
    rw [e]
  rw [er] at L
  have alg : seg γ a b - (seg q 0 1 - seg p 0 1) = seg p 0 1 + seg γ a b - seg q 0 1 := by
    abel
  rw [alg]
  exact L

theorem exists_param (σ : C(DeltaQ 1, X)) : ∃ γ : C(ℝ, X), aff γ ![0, 1] = σ := by
  let c : ℝ → ℝ := fun t => max 0 (min 1 t)
  have c0 : ∀ t, 0 ≤ c t := fun t => le_max_left _ _
  have c1 : ∀ t, c t ≤ 1 := fun t => max_le zero_le_one (min_le_left _ _)
  have hc : Continuous c := continuous_const.max (continuous_const.min continuous_id)
  have hs : ∀ t, ∑ i : Fin 2, (![Real.toNNReal (1 - c t), Real.toNNReal (c t)]) i = 1 := by
    intro t
    rw [Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    rw [← Real.toNNReal_add (sub_nonneg.2 (c1 t)) (c0 t), sub_add_cancel, Real.toNNReal_one]
  have hcont : ∀ i : Fin 2,
      Continuous fun t => (![Real.toNNReal (1 - c t), Real.toNNReal (c t)]) i := by
    intro i
    fin_cases i
    · exact continuous_real_toNNReal.comp (continuous_const.sub hc)
    · exact continuous_real_toNNReal.comp hc
  let p : C(ℝ, DeltaQ 1) :=
    ⟨fun t => ⟨![Real.toNNReal (1 - c t), Real.toNNReal (c t)], hs t⟩,
      Continuous.subtype_mk (continuous_pi hcont) _⟩
  refine ⟨σ.comp p, ContinuousMap.ext fun u => ?_⟩
  show σ (p (∑ i : Fin 2, (u.val i : ℝ) * ![(0:ℝ), 1] i)) = σ u
  congr 1
  have hu : ∑ i : Fin 2, u.val i = 1 := u.property
  rw [Fin.sum_univ_two] at hu
  have hu' : (u.val (0 : Fin 2) : ℝ) + u.val (1 : Fin 2) = 1 := by exact_mod_cast hu
  have s : ∑ i : Fin 2, (u.val i : ℝ) * ![(0:ℝ), 1] i = u.val (1 : Fin 2) := by
    rw [Fin.sum_univ_two]
    simp
  have cs : c (u.val (1 : Fin 2) : ℝ) = u.val (1 : Fin 2) := by
    show max 0 (min 1 (u.val (1 : Fin 2) : ℝ)) = _
    rw [min_eq_right (by linarith [(u.val (0 : Fin 2)).coe_nonneg]),
      max_eq_right (u.val (1 : Fin 2)).coe_nonneg]
  rw [s]
  have key : ∀ i : Fin 2, (p (u.val (1 : Fin 2) : ℝ)).val i = u.val i := by
    intro i
    show (![Real.toNNReal (1 - c (u.val (1 : Fin 2) : ℝ)),
      Real.toNNReal (c (u.val (1 : Fin 2) : ℝ))]) i = u.val i
    rw [cs]
    fin_cases i
    · show Real.toNNReal (1 - (u.val (1 : Fin 2) : ℝ)) = u.val (0 : Fin 2)
      rw [show (1:ℝ) - u.val (1 : Fin 2) = u.val (0 : Fin 2) by linarith, Real.toNNReal_coe]
    · exact Real.toNNReal_coe
  exact Subtype.ext (funext key)

theorem exists_paths {U V : Set X} (hU : IsPathConnected U) (hV : IsPathConnected V)
    (hUV : IsPathConnected (U ∩ V)) (hcov : ∀ x, x ∈ U ∨ x ∈ V) :
    ∃ (x0 : X) (P : X → C(ℝ, X)), ∀ x, P x 0 = x0 ∧ P x 1 = x ∧
      (x ∈ U → ∀ t, P x t ∈ U) ∧ (x ∈ V → ∀ t, P x t ∈ V) := by
  obtain ⟨x0, hx0, -⟩ := id hUV
  have key : ∀ x, ∃ p : Path x0 x, (x ∈ U → ∀ t, p t ∈ U) ∧ (x ∈ V → ∀ t, p t ∈ V) := by
    intro x
    by_cases hxU : x ∈ U
    · by_cases hxV : x ∈ V
      · have h := hUV.joinedIn x0 hx0 x ⟨hxU, hxV⟩
        exact ⟨h.somePath, fun _ t => (h.somePath_mem t).1, fun _ t => (h.somePath_mem t).2⟩
      · have h := hU.joinedIn x0 hx0.1 x hxU
        exact ⟨h.somePath, fun _ t => h.somePath_mem t, fun hv => absurd hv hxV⟩
    · have hxV := (hcov x).resolve_left hxU
      have h := hV.joinedIn x0 hx0.2 x hxV
      exact ⟨h.somePath, fun hu => absurd hu hxU, fun _ t => h.somePath_mem t⟩
  choose p hp using key
  exact ⟨x0, fun x => ⟨(p x).extend, (p x).continuous_extend⟩, fun x =>
    ⟨(p x).extend_zero, (p x).extend_one, fun h t => (hp x).1 h _, fun h t => (hp x).2 h _⟩⟩

/-- A space covered by two open copies of `ℂ` with path connected overlap has no
first homology. -/
theorem cycle_bounds (φ ψ : C(ℂ, X)) (hφ : Topology.IsOpenEmbedding φ)
    (hψ : Topology.IsOpenEmbedding ψ) (hcov : ∀ x, x ∈ range φ ∨ x ∈ range ψ)
    (hinter : IsPathConnected (range φ ∩ range ψ)) (z : C(DeltaQ 1, X) →₀ ℚ)
    (hz : d1 X z = 0) : z ∈ bd X := by
  obtain ⟨x0, P, hP⟩ := exists_paths (isPathConnected_range φ.continuous)
    (isPathConnected_range ψ.continuous) hinter hcov
  have path_mod : ∀ γ : C(ℝ, X),
      seg γ 0 1 - (seg (P (γ 1)) 0 1 - seg (P (γ 0)) 0 1) ∈ bd X := by
    intro γ
    obtain ⟨δ, δ0, hδ⟩ := lebesgue_number_lemma_of_metric (s := Icc (0:ℝ) 1)
      (c := fun i : Bool => cond i (γ ⁻¹' range φ) (γ ⁻¹' range ψ)) isCompact_Icc
      (fun i => by
        cases i
        · exact hψ.isOpen_range.preimage γ.continuous
        · exact hφ.isOpen_range.preimage γ.continuous)
      (fun t _ => by
        rcases hcov (γ t) with h | h
        · exact mem_iUnion.2 ⟨true, h⟩
        · exact mem_iUnion.2 ⟨false, h⟩)
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt δ0
    have N0 : (0:ℝ) < (n:ℝ) + 1 := by positivity
    let t : ℕ → ℝ := fun k => (k:ℝ) / ((n:ℝ) + 1)
    have main : ∀ k : ℕ, k ≤ n+1 →
        seg γ 0 (t k) - (seg (P (γ (t k))) 0 1 - seg (P (γ 0)) 0 1) ∈ bd X := by
      intro k
      induction k with
      | zero =>
        intro _
        have t0 : t 0 = 0 := by simp [t]
        rw [t0, sub_self, sub_zero]
        exact seg_const γ 0
      | succ k ih =>
        intro hk
        have ih := ih (by omega)
        have d : t (k+1) - t k = 1 / ((n:ℝ) + 1) := by
          simp only [t]
          push_cast
          ring
        have ab : t k ≤ t (k+1) := by
          have : (0:ℝ) < 1 / ((n:ℝ) + 1) := by positivity
          linarith
        have ha : t k ∈ Icc (0:ℝ) 1 := by
          refine ⟨by positivity, ?_⟩
          rw [div_le_one N0]
          have : k ≤ n+1 := by omega
          exact_mod_cast this
        have sub : Icc (t k) (t (k+1)) ⊆ Metric.ball (t k) δ := by
          intro s hs
          rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (by linarith [hs.1])]
          linarith [hs.2]
        have start : t k ∈ Icc (t k) (t (k+1)) := ⟨le_rfl, ab⟩
        have fin : t (k+1) ∈ Icc (t k) (t (k+1)) := ⟨ab, le_rfl⟩
        have step : seg γ (t k) (t (k+1)) -
            (seg (P (γ (t (k+1)))) 0 1 - seg (P (γ (t k))) 0 1) ∈ bd X := by
          have h0 : P (γ (t k)) 0 = P (γ (t (k+1))) 0 := by
            rw [(hP _).1, (hP _).1]
          obtain ⟨i, hi⟩ := hδ (t k) ha
          cases i
          · have m : ∀ s ∈ Icc (t k) (t (k+1)), γ s ∈ range ψ := fun s hs => hi (sub hs)
            exact good_piece hψ.isEmbedding γ _ _ ab m ((hP _).2.2.2 (m _ start))
              ((hP _).2.2.2 (m _ fin)) h0 (hP _).2.1 (hP _).2.1
          · have m : ∀ s ∈ Icc (t k) (t (k+1)), γ s ∈ range φ := fun s hs => hi (sub hs)
            exact good_piece hφ.isEmbedding γ _ _ ab m ((hP _).2.2.1 (m _ start))
              ((hP _).2.2.1 (m _ fin)) h0 (hP _).2.1 (hP _).2.1
        have all := add_mem (add_mem (seg_split γ 0 (t k) (t (k+1))) ih) step
        have alg : seg γ 0 (t (k+1)) - (seg (P (γ (t (k+1)))) 0 1 - seg (P (γ 0)) 0 1) =
            (seg γ 0 (t (k+1)) - (seg γ 0 (t k) + seg γ (t k) (t (k+1)))) +
              (seg γ 0 (t k) - (seg (P (γ (t k))) 0 1 - seg (P (γ 0)) 0 1)) +
              (seg γ (t k) (t (k+1)) -
                (seg (P (γ (t (k+1)))) 0 1 - seg (P (γ (t k))) 0 1)) := by
          abel
        rw [alg]
        exact all
    have h := main (n+1) le_rfl
    have tn : t (n+1) = 1 := by
      show ((n+1 : ℕ) : ℝ) / ((n:ℝ) + 1) = 1
      push_cast
      exact div_self N0.ne'
    rwa [tn] at h
  let vtx : DeltaQ 0 := ⟨fun _ => 1, by
    show ∑ _i : Fin 1, (1 : ℝ≥0) = 1
    simp⟩
  let L : (C(DeltaQ 0, X) →₀ ℚ) →ₗ[ℚ] (C(DeltaQ 1, X) →₀ ℚ) :=
    Finsupp.lmapDomain ℚ ℚ (fun τ => aff (P (τ vtx)) ![0, 1])
  have key : ∀ w : C(DeltaQ 1, X) →₀ ℚ, w - L (d1 X w) ∈ bd X := by
    intro w
    induction w using Finsupp.induction_linear with
    | h0 => simp
    | hadd f g hf hg =>
      rw [map_add, map_add, add_sub_add_comm]
      exact add_mem hf hg
    | hsingle σ c =>
      obtain ⟨γ, hγ⟩ := exists_param σ
      have e : (Finsupp.single σ c : C(DeltaQ 1, X) →₀ ℚ) = c • seg γ 0 1 := by
        rw [seg, hγ, Finsupp.smul_single_one]
      have l : ∀ y : X, L (pt y) = seg (P y) 0 1 := fun y => Finsupp.mapDomain_single
      rw [e, map_smul, map_smul, ← smul_sub, d1_seg, map_sub, l, l]
      exact Submodule.smul_mem _ _ (path_mod γ)
  have h := key z
  rwa [hz, map_zero, sub_zero] at h

theorem finrank_H1_two_charts (φ ψ : C(ℂ, X)) (hφ : Topology.IsOpenEmbedding φ)
    (hψ : Topology.IsOpenEmbedding ψ) (hcov : ∀ x, x ∈ range φ ∨ x ∈ range ψ)
    (hinter : IsPathConnected (range φ ∩ range ψ)) :
    Module.finrank ℚ (VFC.HQ 1 X) = 0 := by
  have ex : (CQ X).ExactAt 1 := by
    rw [HomologicalComplex.exactAt_iff' (CQ X) 2 1 0
      ((ComplexShape.down ℕ).prev_eq' (i := 2) (j := 1) rfl)
      ((ComplexShape.down ℕ).next_eq' (i := 1) (j := 0) rfl),
      ShortComplex.moduleCat_exact_iff]
    intro x hx
    exact cycle_bounds φ ψ hφ hψ hcov hinter x hx
  have hz : Limits.IsZero ((CQ X).homology 1) := ex.isZero_homology
  have : Subsingleton (VFC.HQ 1 X) := by
    refine ⟨fun a b => ?_⟩
    have h : 𝟙 ((CQ X).homology 1) = 0 := hz.eq_of_src _ _
    exact (ConcreteCategory.congr_hom h a).trans (ConcreteCategory.congr_hom h b).symm
  exact Module.finrank_zero_of_subsingleton

end H1Sphere

open AN.RiemannSphere in
/-- **The first rational singular homology of the Riemann sphere vanishes.** -/
theorem finrank_H1_onePoint (X : Type) [TopologicalSpace X] (e : X ≃ₜ OnePoint ℂ) :
    Module.finrank ℚ (VFC.HQ 1 X) = 0 := by
  let φ : C(ℂ, X) := ⟨fun z => e.symm (z : OnePoint ℂ),
    e.symm.continuous.comp OnePoint.continuous_coe⟩
  let ψ : C(ℂ, X) := ⟨fun z => e.symm (invHomeo (z : OnePoint ℂ)),
    e.symm.continuous.comp (invHomeo.continuous.comp OnePoint.continuous_coe)⟩
  have hφ : Topology.IsOpenEmbedding φ :=
    e.symm.isOpenEmbedding.comp OnePoint.isOpenEmbedding_coe
  have hψ : Topology.IsOpenEmbedding ψ :=
    e.symm.isOpenEmbedding.comp (invHomeo.isOpenEmbedding.comp OnePoint.isOpenEmbedding_coe)
  have inv0 : invHomeo ((0 : ℂ) : OnePoint ℂ) = OnePoint.infty := by
    show inv (OnePoint.some 0) = OnePoint.infty
    rw [inv_coe, if_pos rfl]
  have invz : ∀ z : ℂ, z ≠ 0 → invHomeo ((z : ℂ) : OnePoint ℂ) = ((z⁻¹ : ℂ) : OnePoint ℂ) := by
    intro z hz
    show inv (OnePoint.some z) = _
    rw [inv_coe, if_neg hz]
  have hcov : ∀ x : X, x ∈ range φ ∨ x ∈ range ψ := by
    intro x
    obtain ⟨y, rfl⟩ := e.symm.surjective x
    induction y using OnePoint.rec with
    | infty => exact Or.inr ⟨0, congrArg e.symm inv0⟩
    | coe z => exact Or.inl ⟨z, rfl⟩
  have hinter : range φ ∩ range ψ = φ '' {(0:ℂ)}ᶜ := by
    apply Set.Subset.antisymm
    · rintro x ⟨⟨a, rfl⟩, b, hb⟩
      refine ⟨a, fun ha => ?_, rfl⟩
      rw [mem_singleton_iff] at ha
      subst ha
      have h : invHomeo (b : OnePoint ℂ) = ((0:ℂ) : OnePoint ℂ) := e.symm.injective hb
      by_cases hb0 : b = 0
      · rw [hb0, inv0] at h
        exact OnePoint.infty_ne_coe _ h
      · rw [invz b hb0] at h
        exact inv_ne_zero hb0 (OnePoint.coe_injective h)
    · rintro x ⟨a, ha, rfl⟩
      have ha0 : a ≠ 0 := ha
      refine ⟨⟨a, rfl⟩, a⁻¹, congrArg e.symm ?_⟩
      rw [invz _ (inv_ne_zero ha0), _root_.inv_inv]
  refine H1Sphere.finrank_H1_two_charts φ ψ hφ hψ hcov ?_
  rw [hinter]
  exact (isPathConnected_compl_singleton_of_one_lt_rank
    (by rw [Complex.rank_real_complex]; norm_num) (0:ℂ)).image φ.continuous

end ImplicitAtlas.Full.DM.Impl.HolomorphicFlowOrbit

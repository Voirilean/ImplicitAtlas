import ImplicitAtlas.Impl.Full.EQ.MFOpposite.Halves
import ImplicitAtlas.Impl.Full.EQ.MFOpposite.Flags

noncomputable section
open Set Filter Topology Metric Classical
namespace ImplicitAtlas.Full.EQ.MFSquare.OppositeProof
open MFWellPosed.Product MFWellPosed.Face
open MFWellPosed.Sign (coneMap D)

variable {S : Setup} {c' : BallChart S.M'.carrier}

def axis (G : S.FGerm c') (d : Bool) : Euc (S.n + 1) :=
  Pi.single G.j (δ d * δ G.b)

theorem axis_ne (G : S.FGerm c') (d : Bool) : axis G d G.j ≠ 0 := by
  cases d <;> cases h : G.b <;> norm_num [axis, δ, h]

/-- Extend a lower facet parametrization affinely in one signed normal direction. -/
def collar (G : S.FGerm c') (d : Bool) (y : Euc S.n) :
    Euc (S.n + 1) →ᵃ[ℝ] Euc (S.n + 1) where
  toFun x := coneMap (axis G d) G.L.linear x + G.L y
  linear := coneMap (axis G d) G.L.linear
  map_vadd' p v := by simp only [vadd_eq_add, map_add, add_assoc]

theorem collar_zero (G : S.FGerm c') (d : Bool) (y : Euc S.n) :
    collar G d y 0 = G.L y := by
  change coneMap _ _ 0 + _ = _
  rw [map_zero, zero_add]

theorem collar_wall (G : S.FGerm c') (d : Bool) (y : Euc S.n) (x : Euc (S.n + 1))
    (hx : x 0 = 0) : collar G d y x = G.L (y + dropL 0 x) := by
  change x 0 • axis G d + G.L.linear (fun i => x i.succ) + G.L y = _
  have h : dropL 0 x = fun i => x i.succ := by
    funext i
    rw [dropL_apply, Fin.succAbove_zero]
  rw [hx, zero_smul, zero_add, affine_add, h]
  exact add_comm _ _

theorem collar_inj (G : S.FGerm c') (d : Bool) (y : Euc S.n) :
    Function.Injective (collar G d y).linear := by
  intro x x' he
  change x 0 • axis G d + G.L.linear (fun i => x i.succ) =
    x' 0 • axis G d + G.L.linear (fun i => x' i.succ) at he
  have hh := congrFun he G.j
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, G.facet_linear, add_zero] at hh
  have hx : x 0 = x' 0 := mul_right_cancel₀ (axis_ne G d) hh
  rw [hx] at he
  have ht := G.linear_injective (add_left_cancel he)
  exact funext fun i => Fin.cases hx (fun j => congrFun ht j) i

theorem collar_det (G : S.FGerm c') (d : Bool) (y : Euc S.n) :
    signOf (LinearMap.det (collar G d y).linear) =
      signOf (δ d) * (facetSign G.j G.b * signOf (LinearMap.det (dropL G.j ∘ₗ G.L.linear))) := by
  change signOf (LinearMap.det (coneMap (axis G d) G.L.linear)) = _
  unfold coneMap
  rw [det_cone_facet G.j _ _ G.facet_linear, axis, Pi.single_eq_same]
  have e : (-1 : ℝ) ^ (G.j : ℕ) * (δ d * δ G.b) =
      δ d * ((-1 : ℝ) ^ (G.j : ℕ) * δ G.b) := by ring
  have hd : δ d ≠ 0 := by cases d <;> norm_num [δ]
  have hf : (-1 : ℝ) ^ (G.j : ℕ) * δ G.b ≠ 0 := facet_coeff_ne G.j G.b
  rw [e, mul_assoc, signOf_mul hd (mul_ne_zero hf G.drop_det_ne),
    signOf_mul hf G.drop_det_ne, facetSign_eq]
  rfl

theorem collar_near (G : S.FGerm c') (d : Bool) {y : Euc S.n} (hy : y ∈ G.W) :
    ∀ᶠ x in 𝓝 (0 : Euc (S.n + 1)), x ∈ half d →
      collar G d y x ∈ cube _ ∧ (x ∈ strictHalf d → collar G d y x ∈ openCube _) := by
  have h : ∀ᶠ x in 𝓝 (0 : Euc (S.n + 1)), ∀ i, i ≠ G.j →
      collar G d y x i ∈ Ioo (0 : ℝ) 1 := by
    rw [eventually_all]
    intro i
    by_cases hi : i = G.j
    · exact Eventually.of_forall fun _ hn => (hn hi).elim
    · have H := ((continuous_apply i).comp (collar G d y).continuous_of_finiteDimensional)
      have h0 : collar G d y 0 i ∈ Ioo (0 : ℝ) 1 := by
        rw [collar_zero]
        exact G.relint hy hi
      have hh : ∀ᶠ x in 𝓝 (0 : Euc (S.n + 1)), collar G d y x i ∈ Ioo (0 : ℝ) 1 :=
        H.continuousAt (isOpen_Ioo.mem_nhds h0)
      exact hh.mono fun _ hx _ => hx
  have h' : ∀ᶠ x in 𝓝 (0 : Euc (S.n + 1)), -1 < x 0 * δ d :=
    ((continuous_apply 0).mul continuous_const).continuousAt
      (Ioi_mem_nhds (show -1 < (0 : Euc (S.n + 1)) 0 * δ d by norm_num))
  filter_upwards [h,h'] with x hx hx' hd
  have hj : collar G d y x G.j = x 0 * δ d * δ G.b + (if G.b then 1 else 0) := by
    change (x 0 • axis G d + G.L.linear (fun i => x i.succ) + G.L y) G.j = _
    rw [Pi.add_apply, Pi.add_apply, G.facet_linear, add_zero, Pi.smul_apply, smul_eq_mul,
      axis, Pi.single_eq_same, G.facet y hy, mul_assoc]
  change x 0 * δ d ≤ 0 at hd
  have hzero : collar G d y x G.j ∈ Icc (0 : ℝ) 1 := by
    rw [hj]
    cases G.b <;> norm_num [δ] at * <;> constructor <;> linarith
  constructor
  · rw [cube_eq_pi]
    intro i _
    by_cases hi : i = G.j
    · exact hi.symm ▸ hzero
    · exact Ioo_subset_Icc_self (hx i hi)
  · intro hs i _
    by_cases hi : i = G.j
    · change x 0 * δ d < 0 at hs
      rw [hi,hj]
      cases G.b <;> norm_num [δ] at * <;> constructor <;> linarith
    · exact hx i hi

end ImplicitAtlas.Full.EQ.MFSquare.OppositeProof
end

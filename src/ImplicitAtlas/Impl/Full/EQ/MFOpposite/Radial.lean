import ImplicitAtlas.Impl.Full.EQ.MFOpposite.Collar

noncomputable section
open Set Filter Topology Metric Classical
namespace ImplicitAtlas.Full.EQ.MFSquare.OppositeProof
open MFWellPosed.Product MFWellPosed.Face
open MFWellPosed.Sign (coneMap D)

variable {n : ℕ}

/-- Sup norm on the boundary of a cube. This also treats points on several facets. -/
theorem boundary_norm {z : Euc n} (h1 : z ∈ cube n) (h2 : z ∉ openCube n) :
    ‖z - middle n‖ = 1 / 2 := by
  refine le_antisymm ((pi_norm_le_iff_of_nonneg (by norm_num)).2 fun i => ?_) ?_
  · have h3 := h1.1 i
    have h4 := h1.2 i
    simp only [Pi.zero_apply, Pi.one_apply] at h3 h4
    rw [Real.norm_eq_abs, abs_le, Pi.sub_apply]
    simp only [middle]
    exact ⟨by linarith, by linarith⟩
  · simp only [openCube, mem_univ_pi, not_forall] at h2
    obtain ⟨i, hi⟩ := h2
    refine le_trans ?_ (norm_le_pi_norm (z - middle n) i)
    have h3 := h1.1 i
    have h4 := h1.2 i
    simp only [Pi.zero_apply, Pi.one_apply] at h3 h4
    simp only [mem_Ioo, not_and_or, not_lt] at hi
    rw [Real.norm_eq_abs, Pi.sub_apply]
    simp only [middle]
    rcases hi with hi | hi
    · have : z i = 0 := le_antisymm hi h3
      rw [this, le_abs]
      norm_num
    · have : z i = 1 := le_antisymm h4 hi
      rw [this, le_abs]
      norm_num

theorem upper_geometry (S : Setup) (hn : S.n = n) (c : BallChart S.M.carrier)
    (c' : BallChart S.M'.carrier) {O : Set (Euc n)}
    (hsub : O ⊆ cube n)
    (hc : ∀ z ∈ O, c.dom ∈ 𝓝[S.M.carrier] (S.φ (ci c' ((S.kM' c').trans hn) z))) :
    IsPLMap (Subtype.val : O → Euc n) (fun x => upper S hn c c' x.1) ∧
    InjOn (upper S hn c c') O ∧
    ∀ z ∈ O, ‖upper S hn c c' z - middle (n + 1)‖ = 1 / 2 := by
  subst n
  have hdom : ∀ z ∈ O, S.φ (ci c' (S.kM' c') z) ∈ c.dom := fun z hz =>
    mem_of_mem_nhdsWithin (S.φ_mem (S.ci_mem_carrier c' (hsub hz))) (hc z hz)
  exact ⟨S.pl_face c c' hsub hdom, S.face_injOn c c' hsub hdom, fun z hz =>
    boundary_norm (cc_mem_cube _ _ (hdom z hz)) (S.face_not_open c c' (hsub hz) (hc z hz))⟩

/-- The radial determinant is multiplied by the Jacobian of the parameter change. -/
theorem radial_comp (L : Euc n →ᵃ[ℝ] Euc (n + 1)) (T : Euc n →ᵃ[ℝ] Euc n)
    (x : Euc n) (p : Euc (n + 1)) :
    D p (L.comp T) x = D p L (T x) * LinearMap.det T.linear := by
  let B := coneMap (Fin.cons 1 (0 : Euc n) : Euc (n + 1)) ((consOne n).linear.comp T.linear)
  have hB : LinearMap.det B = LinearMap.det T.linear := det_cone 0 T.linear
  have h0 : ∀ v, B v 0 = v 0 := by
    intro v
    change (v 0 • (Fin.cons 1 (0 : Euc n) : Euc (n + 1)) +
      (Fin.cons 0 (T.linear (fun i => v i.succ)) : Euc (n + 1)) : Euc (n + 1)) 0 = _
    simp
  have ht : ∀ v, (fun i : Fin n => B v i.succ) = T.linear (fun i => v i.succ) := by
    intro v
    funext i
    change (v 0 • (Fin.cons 1 (0 : Euc n) : Euc (n + 1)) +
      (Fin.cons 0 (T.linear (fun i => v i.succ)) : Euc (n + 1)) : Euc (n + 1)) i.succ = _
    simp
  have h : coneMap (L.comp T x - p) (L.comp T).linear =
      (coneMap (L (T x) - p) L.linear).comp B := by
    refine LinearMap.ext fun v => ?_
    rw [LinearMap.comp_apply, MFWellPosed.Sign.coneMap_apply, MFWellPosed.Sign.coneMap_apply,
      h0, ht]
    rfl
  unfold D
  rw [h, LinearMap.det_comp, hB]

/-- A witness on which the value of the conical sign can be read. -/
def HasPiece (U : Set (Euc n)) (f : Euc n → Euc (n + 1)) (o a : ℤˣ) : Prop :=
  ∃ (W : Set (Euc n)) (L : Euc n →ᵃ[ℝ] Euc (n + 1)), IsOpen W ∧ W ⊆ U ∧ EqOn f L W ∧
    ∃ x ∈ W, o * signOf (D (middle _) L x) = a

theorem upper_reparam (S : Setup) (hn : S.n = n) (c : BallChart S.M.carrier)
    (c' : BallChart S.M'.carrier)
    {ε : Orientation S.M.carrier} {ε' : Orientation S.M'.carrier}
    (ho : IsFaceOrientation S.incl ε ε') (T : Euc n →ᵃ[ℝ] Euc n)
    (hT : Function.Injective T.linear)
    {U : Set (Euc n)} (hU : IsOpen U) (hne : U.Nonempty)
    (hsub : ∀ x ∈ U, T x ∈ openCube n)
    (hc : ∀ x ∈ U, c.dom ∈ 𝓝[S.M.carrier] (S.φ (ci c' ((S.kM' c').trans hn) (T x)))) :
    HasPiece U (upper S hn c c' ∘ T) (ε.sign c) (ε'.sign c' * signOf (LinearMap.det T.linear)) := by
  have hO : IsOpen (T '' U) := by
    have h := isOpen_affE_image (affE T hT) hU
    have he : ⇑(affE T hT) = ⇑T := funext (affE_apply T hT)
    rwa [he] at h
  obtain ⟨W,hW,hWne,hWO,L,hL,hsg⟩ := upper_piece S hn c c' ho hO (hne.image T)
    (by rintro _ ⟨x,hx,rfl⟩; exact hsub x hx)
    (by rintro _ ⟨x,hx,rfl⟩; exact hc x hx)
  obtain ⟨z,hz⟩ := hWne
  obtain ⟨x,hx,rfl⟩ := hWO hz
  refine ⟨U ∩ T ⁻¹' W, L.comp T, hU.inter (hW.preimage T.continuous_of_finiteDimensional),
    inter_subset_left, fun y hy => hL hy.2, x, ⟨hx,hz⟩, ?_⟩
  obtain ⟨hD,he⟩ := hsg (T x) hz
  have hd : LinearMap.det T.linear ≠ 0 := (LinearEquiv.isUnit_det' (LinearEquiv.ofInjectiveEndo _ hT)).ne_zero
  rw [radial_comp, signOf_mul hD hd, he, mul_assoc]

end ImplicitAtlas.Full.EQ.MFSquare.OppositeProof
end

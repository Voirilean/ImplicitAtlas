import ImplicitAtlas.Impl.Full.EQ.MFWellPosed.Face.Basic
import ImplicitAtlas.Specs.Full.EQ.MFSquareIncidence

noncomputable section
open Set Filter Topology Metric Classical
namespace ImplicitAtlas.Full.EQ.MFSquare.OppositeProof
open MFWellPosed.Product MFWellPosed.Face
open MFWellPosed.Sign (coneMap D)

/-- Evaluation of an induced orientation on *any* affine facet germ.
The chart used by the germ need not contain a neighbourhood at every point. -/
theorem germ_sign (S : Setup) (c' : BallChart S.M'.carrier)
    {ε : Orientation S.M.carrier} {ε' : Orientation S.M'.carrier}
    (hε' : IsFaceOrientation S.incl ε ε') (G : S.FGerm c') :
    ε'.sign c' = G.val ε := by
  have hk' := S.kM' c'
  obtain ⟨x₀, hx₀, hx₀nhd⟩ := c'.exists_nhd
  obtain ⟨Ω, hΩ, hx₀Ω, hΩsub⟩ := mem_nhdsWithin.1 hx₀nhd
  have hx₀dom : x₀ ∈ c'.dom := hΩsub ⟨hx₀Ω, hx₀⟩
  obtain ⟨O, hO, hOne, hOc, hOΩ⟩ := exists_open_ci c' hk' hx₀dom hΩ hx₀Ω
  obtain ⟨H, hH⟩ := S.exists_germ' c' hO hOne hOc
  rw [← S.val_const c' ε H G]
  have hk := S.kM H.c
  have h : H.c.k = c'.k + 1 := by rw [hk, hk']
  set j : Fin H.c.k := Fin.cast hk.symm H.j with hj
  have hjj : Fin.cast hk j = H.j := Fin.ext rfl
  set gE := dropL H.j ∘ₗ H.L.linear with hgE
  set g : Euc c'.k →ₗ[ℝ] Euc c'.k :=
    (castE hk'.symm).toLinearMap ∘ₗ gE ∘ₗ (castE hk').toLinearMap with hg
  set U : Set S.M'.space := S.M'.emb ⁻¹' Ω ∩
    (fun x => cc c' hk' (S.M'.emb x)) ⁻¹' H.W with hU
  have hemb : Continuous S.M'.emb := (emb_isEmbedding S.hM').continuous
  have hdomΩ : ∀ x, S.M'.emb x ∈ Ω → S.M'.emb x ∈ c'.dom := fun x hx =>
    hΩsub ⟨hx, mem_range_self x⟩
  have hUo : IsOpen U := by
    refine ContinuousOn.isOpen_inter_preimage ?_ (hΩ.preimage hemb) H.isOpen
    exact (continuousOn_cc c' hk').comp hemb.continuousOn hdomΩ
  obtain ⟨w, hw⟩ := H.nonempty
  obtain ⟨z, hz⟩ := S.ci_mem_carrier c' (H.sub_cube hw)
  have hzU : z ∈ U := by
    refine ⟨?_, ?_⟩
    · change S.M'.emb z ∈ Ω
      rw [hz]
      exact hOΩ w (hH hw)
    · change cc c' hk' (S.M'.emb z) ∈ H.W
      rw [hz, cc_ci c' _ (H.sub_cube hw)]
      exact hw
  have facts : ∀ x ∈ U, S.M'.emb x ∈ c'.dom ∧ S.M.emb (S.incl x) ∈ H.c.dom ∧
      cc H.c hk (S.M.emb (S.incl x)) = H.L (cc c' hk' (S.M'.emb x)) := by
    intro x hx
    set y := cc c' hk' (S.M'.emb x) with hy
    have hyW : y ∈ H.W := hx.2
    have hci : ci c' hk' y = S.M'.emb x := ci_cc c' _ (hdomΩ x hx.1)
    have h1 := H.mem y hyW
    have h2 := H.eq y hyW
    unfold Setup.face at h2
    rw [hci, S.φ_emb] at h1 h2
    exact ⟨hdomΩ x hx.1, h1, h2⟩
  have hfac : ∀ x ∈ U, S.M'.emb x ∈ c'.dom ∧ S.M.emb (S.incl x) ∈ H.c.dom ∧
      H.c.map (S.M.emb (S.incl x)) j = if H.b then 1 else 0 := by
    intro x hx
    obtain ⟨h1, h2, h3⟩ := facts x hx
    refine ⟨h1, h2, ?_⟩
    have h4 := congrFun h3 H.j
    rw [H.facet (cc c' hk' (S.M'.emb x)) hx.2] at h4
    exact h4
  have hgerm : IsLinearGerm g (fun x => c'.map (S.M'.emb x))
      (fun x => dropCoord h j (H.c.map (S.M.emb (S.incl x)))) U z := by
    intro x hx
    apply (castE hk').injective
    have e1 : castE hk' (c'.map (S.M'.emb x) - c'.map (S.M'.emb z)) =
        cc c' hk' (S.M'.emb x) - cc c' hk' (S.M'.emb z) := rfl
    have e2 : ∀ x ∈ U, castE hk' (dropCoord h j (H.c.map (S.M.emb (S.incl x)))) =
        dropL H.j (H.L (cc c' hk' (S.M'.emb x))) := by
      intro x hx
      rw [← hjj, ← (facts x hx).2.2]
      exact castVec_dropCoord h hk' hk j _
    have e3 : castE hk' (g (c'.map (S.M'.emb x) - c'.map (S.M'.emb z))) =
        gE (castE hk' (c'.map (S.M'.emb x) - c'.map (S.M'.emb z))) := by
      change castE hk' (castE hk'.symm (gE (castE hk' _))) = _
      rfl
    rw [e3, e1, map_sub (castE hk'), e2 x hx, e2 z hzU]
    change dropL H.j (H.L.linear (_ - _)) = _
    rw [← affine_sub, map_sub]
  have key := hε' H.c c' h j H.b z U g hzU (hUo.mem_nhds hzU) hfac hgerm
  have hdg : LinearMap.det g = LinearMap.det gE := LinearMap.det_conj gE (castE hk'.symm)
  rw [key, hdg]
  rfl

def middle (k : ℕ) : Euc k := fun _ => 1 / 2

/-- Upper inclusion, with the dimensions expressed relative to the common face. -/
def upper (S : Setup) {n : ℕ} (hn : S.n = n) (c : BallChart S.M.carrier)
    (c' : BallChart S.M'.carrier) (z : Euc n) : Euc (n + 1) :=
  cc c ((S.kM c).trans (congrArg Nat.succ hn))
    (S.φ (ci c' ((S.kM' c').trans hn) z))

/-- Measure an upper face by the radial cone sign on a subpiece of any prescribed open set. -/
theorem upper_piece (S : Setup) {n : ℕ} (hn : S.n = n) (c : BallChart S.M.carrier)
    (c' : BallChart S.M'.carrier)
    {ε : Orientation S.M.carrier} {ε' : Orientation S.M'.carrier}
    (ho : IsFaceOrientation S.incl ε ε') {O : Set (Euc n)} (hO : IsOpen O)
    (hne : O.Nonempty) (hsub : O ⊆ openCube n)
    (hc : ∀ z ∈ O, c.dom ∈ 𝓝[S.M.carrier] (S.φ (ci c' ((S.kM' c').trans hn) z))) :
    ∃ W : Set (Euc n), IsOpen W ∧ W.Nonempty ∧ W ⊆ O ∧
      ∃ L : Euc n →ᵃ[ℝ] Euc (n + 1), EqOn (upper S hn c c') L W ∧
        ∀ w ∈ W, D (middle _) L w ≠ 0 ∧
          ε'.sign c' = ε.sign c * signOf (D (middle _) L w) := by
  subst n
  have hOc := hsub.trans (openCube_subset_cube _)
  have hdom : ∀ y ∈ O, S.φ (ci c' (S.kM' c') y) ∈ c.dom := fun y hy =>
    mem_of_mem_nhdsWithin (S.φ_mem (S.ci_mem_carrier c' (hOc hy))) (hc y hy)
  obtain ⟨W, hW, hWne, hWO, L, hL⟩ :=
    exists_affine_piece (S.pl_face c c' hOc hdom) hO hne Subset.rfl
  obtain ⟨W', h1, h2, h3, j, b, h4⟩ := exists_facet hW hWne L (fun y hy => by
    rw [← hL hy]
    exact ⟨cc_mem_cube _ _ (hdom y (hWO hy)),
      S.face_not_open c c' (hOc (hWO hy)) (hc y (hWO hy))⟩)
  let G : S.FGerm c' := ⟨c, j, b, W', h1, h2, h3.trans (hWO.trans hsub), L,
    fun y hy => hdom y (hWO (h3 hy)), fun y hy => hL (h3 hy), h4⟩
  refine ⟨W', h1, h2, h3.trans hWO, L, fun y hy => hL (h3 hy), fun w hw => ?_⟩
  change D (middle _) G.L w ≠ 0 ∧ ε'.sign c' = ε.sign G.c * signOf (D (middle _) G.L w)
  have hj : (G.L w - middle (S.n + 1) : Euc (S.n + 1)) G.j = (if G.b then 1 else -1) * (1 / 2) := by
    rw [Pi.sub_apply, G.facet w hw]
    cases G.b <;> norm_num [middle]
  have h2 : signOf ((-1 : ℝ) ^ (G.j : ℕ) * (if G.b then 1 else -1) * (1 / 2)) =
      facetSign G.j G.b := by
    rw [facetSign_eq]
    refine signOf_eq_of_mul_pos ?_
    have h3 := mul_self_pos.2 (facet_coeff_ne G.j G.b)
    nlinarith
  have hne' := mul_ne_zero (facet_coeff_ne G.j G.b) (show (1 / 2 : ℝ) ≠ 0 by norm_num)
  unfold D coneMap
  rw [det_cone_facet G.j _ _ G.facet_linear, hj, ← mul_assoc, signOf_mul hne' G.drop_det_ne, h2]
  refine ⟨mul_ne_zero hne' G.drop_det_ne, ?_⟩
  rw [germ_sign S c' ho G, Setup.FGerm.val, mul_assoc]

end ImplicitAtlas.Full.EQ.MFSquare.OppositeProof
end

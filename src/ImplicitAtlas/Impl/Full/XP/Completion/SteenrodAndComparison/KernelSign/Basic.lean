import ImplicitAtlas.Specs.Full.SA.SteenrodAndComparisonStatement

/-!
# The kernel-first sign convention

Pardon, arXiv:1309.2370v6, §5.3 (5.3.1) and Prop. 5.3.4.

The sign of a regular chart does not depend on the choice of the fibre basis and its lifts, and
the two orientation classes of the fibre and of the base are matched by one element of the
orientation system.
-/

open CategoryTheory TopologicalSpace Opposite Bundle
open scoped Manifold ContDiff Topology TensorProduct
open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.SA

noncomputable section
namespace ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.KernelSign

section Frames
variable {T : Type} [AddCommGroup T] [Module ℝ T] {m : ℕ}

theorem frameSign_eq_of_orientation_eq {w w' : Basis (Fin m) ℝ T}
    (h : w.orientation = w'.orientation) (o : Orientation ℝ T (Fin m)) :
    VFC.frameSign w o = VFC.frameSign w' o := by
  unfold VFC.frameSign
  rw [h]

theorem frameSign_eq_neg [Nonempty (Fin m)] {w w' : Basis (Fin m) ℝ T}
    (h : w.orientation ≠ w'.orientation) (o : Orientation ℝ T (Fin m)) :
    VFC.frameSign w o = -VFC.frameSign w' o := by
  have hw : w.orientation = -w'.orientation :=
    (w'.orientation_eq_or_eq_neg w.orientation).resolve_left h
  have hne : w'.orientation ≠ -w'.orientation := Module.Ray.ne_neg_self _
  unfold VFC.frameSign
  rcases w'.orientation_eq_or_eq_neg o with rfl | rfl
  · rw [if_pos rfl, if_neg h]
  · rw [if_pos hw, if_neg hne, neg_neg]

end Frames

/-- The kernel-first product of frame signs does not depend on the fibre basis, its lifts and the
resulting basis of the tangent space. -/
theorem sign_independent {d r n : ℕ} (L : VFC.Rn n →L[ℝ] VFC.Rn r)
    (A : VFC.Rn d →L[ℝ] VFC.Rn n)
    (hA : LinearMap.range A.toLinearMap = LinearMap.ker L.toLinearMap)
    (o : Orientation ℝ (VFC.Rn n) (Fin n)) (e : Orientation ℝ (VFC.Rn r) (Fin r))
    (h : d + r = n) (b b' : Basis (Fin r) ℝ (VFC.Rn r)) (v v' : Fin r → VFC.Rn n)
    (w w' : Basis (Fin n) ℝ (VFC.Rn n))
    (hv : ∀ j, L (v j) = b j) (hv' : ∀ j, L (v' j) = b' j)
    (hw : ∀ i : Fin (d + r), w (Fin.cast h i) =
      Fin.append (fun j : Fin d => A (EuclideanSpace.single j 1)) v i)
    (hw' : ∀ i : Fin (d + r), w' (Fin.cast h i) =
      Fin.append (fun j : Fin d => A (EuclideanSpace.single j 1)) v' i) :
    VFC.frameSign w o * VFC.frameSign b e = VFC.frameSign w' o * VFC.frameSign b' e := by
  classical
  let σ : Fin d ⊕ Fin r ≃ Fin n := finSumFinEquiv.trans (finCongr h)
  let W : Basis (Fin d ⊕ Fin r) ℝ (VFC.Rn n) := w.reindex σ.symm
  let W' : Basis (Fin d ⊕ Fin r) ℝ (VFC.Rn n) := w'.reindex σ.symm
  have hW : ∀ i, W i = w (σ i) := fun i => by simp [W, Basis.reindex_apply]
  have hW' : ∀ i, W' i = w' (σ i) := fun i => by simp [W', Basis.reindex_apply]
  have hl : ∀ k, W (Sum.inl k) = A (EuclideanSpace.single k 1) := fun k => by
    rw [hW]
    change w (Fin.cast h (finSumFinEquiv (Sum.inl k))) = _
    rw [hw, finSumFinEquiv_apply_left, Fin.append_left]
  have hl' : ∀ k, W' (Sum.inl k) = A (EuclideanSpace.single k 1) := fun k => by
    rw [hW']
    change w' (Fin.cast h (finSumFinEquiv (Sum.inl k))) = _
    rw [hw', finSumFinEquiv_apply_left, Fin.append_left]
  have hr : ∀ j, W (Sum.inr j) = v j := fun j => by
    rw [hW]
    change w (Fin.cast h (finSumFinEquiv (Sum.inr j))) = _
    rw [hw, finSumFinEquiv_apply_right, Fin.append_right]
  have hr' : ∀ j, W' (Sum.inr j) = v' j := fun j => by
    rw [hW']
    change w' (Fin.cast h (finSumFinEquiv (Sum.inr j))) = _
    rw [hw', finSumFinEquiv_apply_right, Fin.append_right]
  let M : Matrix (Fin r) (Fin r) ℝ := b'.toMatrix b
  have hcoord : ∀ j : Fin r, ∃ c : Fin d → ℝ,
      v j = ∑ k, c k • W' (Sum.inl k) + ∑ i, M i j • W' (Sum.inr i) := by
    intro j
    have hb : ∑ i, M i j • b' i = b j := b'.sum_repr (b j)
    have hu : v j - ∑ i, M i j • v' i ∈ LinearMap.ker L.toLinearMap := by
      rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, map_sub, map_sum]
      simp only [map_smul, hv, hv']
      rw [hb, sub_self]
    rw [← hA] at hu
    obtain ⟨c, hc⟩ := hu
    refine ⟨fun k => c k, ?_⟩
    have hc' : c = ∑ k, c k • EuclideanSpace.single k (1 : ℝ) := by
      conv_lhs => rw [← (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr c]
      simp [EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr]
    have hAc : A c = ∑ k, c k • A (EuclideanSpace.single k 1) := by
      conv_lhs => rw [hc']
      rw [map_sum]
      simp only [map_smul]
    have hc2 : A c = v j - ∑ i, M i j • v' i := hc
    simp only [hl', hr']
    rw [← hAc, hc2, sub_add_cancel]
  have hmat : W'.toMatrix W = Matrix.fromBlocks 1
      (Matrix.of fun k j => W'.repr (v j) (Sum.inl k)) 0 M := by
    ext i j
    rcases j with k | j
    · have h1 : W (Sum.inl k) = W' (Sum.inl k) := by rw [hl, hl']
      rcases i with i | i
      · rw [Basis.toMatrix_apply, h1, Basis.repr_self, Matrix.fromBlocks_apply₁₁,
          Matrix.one_apply, Finsupp.single_apply]
        simp only [Sum.inl.injEq, eq_comm]
      · rw [Basis.toMatrix_apply, h1, Basis.repr_self, Matrix.fromBlocks_apply₂₁,
          Finsupp.single_eq_of_ne Sum.inl_ne_inr, Matrix.zero_apply]
    · rcases i with i | i
      · rw [Basis.toMatrix_apply, hr, Matrix.fromBlocks_apply₁₂, Matrix.of_apply]
      · obtain ⟨c, hc⟩ := hcoord j
        rw [Basis.toMatrix_apply, hr, Matrix.fromBlocks_apply₂₂]
        have h2 : W'.repr (v j) =
            ∑ k, c k • Finsupp.single (Sum.inl k) 1
              + ∑ i, M i j • Finsupp.single (Sum.inr i) 1 := by
          conv_lhs => rw [hc]
          rw [map_add, map_sum, map_sum]
          simp only [map_smul, Basis.repr_self]
        rw [h2, Finsupp.add_apply, Finsupp.finset_sum_apply, Finsupp.finset_sum_apply]
        simp [Finsupp.single_apply]
  have hdet : w'.det w = b'.det b := by
    have h1 : W'.det W = w'.det w := by
      have h2 : (W ∘ σ.symm) = w := by
        funext i
        rw [Function.comp_apply, hW, Equiv.apply_symm_apply]
      calc W'.det W = w'.det (W ∘ σ.symm) := Basis.det_reindex w' W σ.symm
        _ = w'.det w := by rw [h2]
    rw [← h1, Basis.det_apply, hmat, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, one_mul,
      Basis.det_apply]
  have hiff : w.orientation = w'.orientation ↔ b.orientation = b'.orientation := by
    rw [eq_comm, Basis.orientation_eq_iff_det_pos, eq_comm (a := b.orientation),
      Basis.orientation_eq_iff_det_pos, hdet]
  by_cases hb : b.orientation = b'.orientation
  · rw [frameSign_eq_of_orientation_eq (hiff.mpr hb), frameSign_eq_of_orientation_eq hb]
  · have hne : Nonempty (Fin r) := by
      by_contra hc
      have : IsEmpty (Fin r) := not_nonempty_iff.mp hc
      exact hb (congrArg Basis.orientation (Basis.eq_of_apply_eq fun i => isEmptyElim i))
    have hne' : Nonempty (Fin n) := hne.map fun j => σ (Sum.inr j)
    rw [frameSign_eq_neg (fun hc => hb (hiff.mp hc)), frameSign_eq_neg hb, neg_mul_neg]

unseal ImplicitAtlas.Full.SA.vectorOrientation in
theorem orientationMap_apply_symm (R : Type) [CommRing R] (r : ℕ) {V W : Type} [AddCommGroup V]
    [Module ℝ V] [TopologicalSpace V] [AddCommGroup W] [Module ℝ W] [TopologicalSpace W]
    (L : V ≃L[ℝ] W) (y : vectorOrientation R r W) :
    orientationMap R r L (orientationMap R r L.symm y) = y := by
  have key : ∀ (f : C(W, W)) (hf : Set.MapsTo f ({0} : Set W)ᶜ ({0} : Set W)ᶜ),
      f = ContinuousMap.id W → HA.pairMap R ({0} : Set W)ᶜ ({0} : Set W)ᶜ f hf = 𝟙 _ := by
    intro f hf h
    subst h
    exact HA.pairMap_id R _ _
  have h : orientationMap R r L.symm ≫ orientationMap R r L = 𝟙 _ := by
    unfold orientationMap
    rw [← HomologicalComplex.homologyMap_comp, HA.pairMap_comp]
    erw [key _ _ (ContinuousMap.ext fun x => L.apply_symm_apply x)]
    exact HomologicalComplex.homologyMap_id _ _
  exact congrArg (fun g => g.hom y) h

theorem proved : KernelSignSummary := by
  intro R _ B _ _ n r _ _ E _ _ _ _ _ _ _ oB oE ι _ s _ A d l O θ e _ _ _ x φ a hz hd b v w hv hw
  obtain ⟨-, -, -, -, hrange, h', b', v', w', hv', hw', ha⟩ := hz
  have hsign :
      a = VFC.frameSign w (oB x.val) * VFC.frameSign b (VFC.fibreOrientation oE x.val) := by
    rw [ha]
    exact sign_independent _ _ hrange _ _ hd b' b v' v w' w hv' hv hw' hw
  let LE := (trivializationAt (VFC.Rn r) E x.val).continuousLinearEquivAt ℝ x.val
    (FiberBundle.mem_baseSet_trivializationAt (VFC.Rn r) E x.val)
  let LT := (trivializationAt (VFC.Rn n) (TangentFibre n B) x.val).continuousLinearEquivAt ℝ x.val
    (FiberBundle.mem_baseSet_trivializationAt (VFC.Rn n) (TangentFibre n B) x.val)
  let ε : vectorOrientation R r (E x.val) :=
    orientationMap R r LE.symm (orientationClass R r (VFC.fibreOrientation oE x.val))
  let τ : vectorOrientation R n (TangentFibre n B x.val) :=
    orientationMap R n LT.symm (orientationClass R n (oB x.val))
  let G : R ≃ₗ[R] modelOrientation R r :=
    LinearEquiv.ofBijective (LinearMap.toSpanSingleton R _ (standardGenerator R r))
      (standardGenerator_bijective R r)
  obtain ⟨u, hu, huu⟩ : ∃ u : R, orientationClass R r (VFC.fibreOrientation oE x.val) = G u ∧
      u * u = 1 := by
    unfold orientationClass
    split_ifs
    · exact ⟨1, rfl, one_mul 1⟩
    · exact ⟨-1, rfl, by rw [neg_mul_neg, one_mul]⟩
  let f : vectorOrientation R r (E x.val) →ₗ[R] vectorOrientation R n (TangentFibre n B x.val) :=
    LinearMap.toSpanSingleton R _ τ ∘ₗ (u • G.symm.toLinearMap) ∘ₗ (orientationMap R r LE).hom
  have hE : orientationMap R r LE ε = orientationClass R r (VFC.fibreOrientation oE x.val) :=
    orientationMap_apply_symm R r LE _
  have hf : f ε = τ := by
    change (u • G.symm (orientationMap R r LE ε)) • τ = τ
    rw [hE, hu, G.symm_apply_apply, smul_eq_mul, huu, one_smul]
  refine ⟨(θ x).symm f, ε, hE, ?_, hsign⟩
  rw [LinearEquiv.apply_symm_apply, hf]
  exact orientationMap_apply_symm R n LT _

end ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.KernelSign
end

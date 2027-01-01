import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Stab.RegularValue

/-!
# The preimage of a transverse incidence divisor is finite

Every point of `(u ∘ ν) ⁻¹' D.carrier` is isolated: in the adapted chart of `D` the map
`q ↦ p (c (u (ν (φ⁻¹ q))))` from `ℂ` to `ℝ × ℝ` has a surjective, hence invertible, derivative.
The normalization is compact, so the preimage is finite.
-/

noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter TopologicalSpace
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.DM
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Stab

namespace ImplicitAtlas.Impl.Full.GW.DomainStabilization

variable {V X : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [TopologicalSpace X] [ChartedSpace V X] {g n : ℕ}

private lemma mfderiv_point_eq {N : Type} [TopologicalSpace N] [ChartedSpace ℂ N]
    (f : N → X) {y y' : N} (h : y = y') (t : ℂ) :
    (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, V) f y t : V) = mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, V) f y' t := by
  subst h; rfl

/-- Away from the special points, `curveDerivative` is the derivative of `u ∘ ν` at the
unique point of the normalization. -/
private lemma curveDerivative_apply_of_not_special (A : MarkedCurve g n) (u : A.curve.C → X)
    (w : A.curve.N) (hw : A.curve.ν w ∉ specialPoints A) (t : ℂ) :
    (curveDerivative (V := V) A u (A.curve.ν w) t : V) =
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, V) (u ∘ A.curve.ν) w t := by
  have hb : branchAt A (A.curve.ν w) = w := branchAt_unique A _ hw w rfl
  have h : HEq (curveDerivative (V := V) A u (A.curve.ν w))
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, V) (u ∘ A.curve.ν) (branchAt A (A.curve.ν w))).toLinearMap := by
    unfold curveDerivative
    dsimp only
    exact HEq.rfl
  exact (LinearMap.congr_fun (eq_of_heq h) t).trans (mfderiv_point_eq _ hb t)

/-- A transverse incidence divisor meets a curve in finitely many points. -/
theorem finite_preimage_of_transverse [T2Space X] [IsManifold 𝓘(ℝ, V) ∞ X]
    (D : IncidenceDivisor V X) (A : MarkedCurve g n) (u : A.curve.C → X)
    (htr : TransverseToDivisor D A u) : (u ⁻¹' D.carrier).Finite := by
  classical
  letI : IsManifold 𝓘(ℝ, ℂ) ∞ A.curve.N := A.curve.surface.smooth
  let f : A.curve.N → X := u ∘ A.curve.ν
  have hf : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, V) ∞ f := htr.1
  let S : Set A.curve.N := f ⁻¹' D.carrier
  have hS_comp : IsCompact S := (D.compact.isClosed.preimage hf.continuous).isCompact
  have hiso : ∀ w : S, ∃ O : Set A.curve.N, IsOpen O ∧ w.1 ∈ O ∧ ∀ z ∈ O, z ∈ S → z = w.1 := by
    rintro ⟨w, hw⟩
    obtain ⟨hnspec, hsurj⟩ := htr.2.2 (A.curve.ν w) hw
    have hnb : f w ∉ D.bdry := by
      intro hb
      have hb' : A.curve.ν w ∈ u ⁻¹' D.bdry := hb
      rw [htr.2.1] at hb'
      exact hb'
    obtain ⟨c, hc, hxc, p, _, hnorm, htan, hcases⟩ := D.localModel (f w) hw
    have hin : ∀ y ∈ c.source, y ∈ D.carrier → p (c y) = 0 := by
      rcases hcases with ⟨_, h⟩ | ⟨hb, _⟩
      · exact fun y hy hyD => (h y hy).1.mp hyD
      · exact (hnb hb).elim
    let Q : V →L[ℝ] ℝ × ℝ := p.comp (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) c (f w))
    have hQ1 : Function.Surjective Q := hnorm
    have hQsurj : Function.Surjective (Q.comp (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, V) f w)) := by
      intro b
      obtain ⟨v, hv⟩ := hQ1 b
      obtain ⟨t, ht⟩ := hsurj (Submodule.Quotient.mk v)
      let Lc : ℂ →ₗ[ℝ] V := curveDerivative (V := V) A u (A.curve.ν w)
      let T : Submodule ℝ V := D.tangent (u (A.curve.ν w))
      have hmem : Lc t - v ∈ T := (Submodule.Quotient.eq _).mp ht
      have hT : T = LinearMap.ker Q.toLinearMap := htan
      rw [hT] at hmem
      have h0 : Q (Lc t - v) = 0 := hmem
      rw [map_sub, sub_eq_zero] at h0
      have hLc : Lc t = mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, V) f w t :=
        curveDerivative_apply_of_not_special A u w hnspec t
      refine ⟨t, ?_⟩
      change Q (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, V) f w t) = b
      rw [← hLc]
      exact h0.trans hv
    let φ := chartAt ℂ w
    have hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℂ) ∞ A.curve.N :=
      IsManifold.subset_maximalAtlas (chart_mem_atlas ℂ w)
    have hwφ : w ∈ φ.source := mem_chart_source ℂ w
    let T : Set ℂ := φ.target ∩ φ.symm ⁻¹' (f ⁻¹' c.source)
    have hT : IsOpen T :=
      φ.continuousOn_symm.isOpen_inter_preimage φ.open_target (c.open_source.preimage hf.continuous)
    have hφT : φ w ∈ T :=
      ⟨φ.map_source hwφ, by show f (φ.symm (φ w)) ∈ c.source; rw [φ.left_inv hwφ]; exact hxc⟩
    let G : ℂ → V := fun q => c (f (φ.symm q))
    have hG : ContDiffOn ℝ ∞ G T := contDiffOn_chart_comp hf hφ hc
    let h : ℂ → ℝ × ℝ := fun q => p (G q)
    have hh : ContDiffOn ℝ ∞ h T := p.contDiff.contDiffOn.comp hG fun _ _ => Set.mem_univ _
    have hd : HasFDerivAt h (p.comp (fderiv ℝ G (φ w))) (φ w) :=
      p.hasFDerivAt.comp (φ w)
        ((hG.contDiffAt (hT.mem_nhds hφT)).differentiableAt (by simp)).hasFDerivAt
    have hdsurj : Function.Surjective (p.comp (fderiv ℝ G (φ w))) := by
      have hchain : fderiv ℝ G (φ w) =
          (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) c (f w)).comp
            ((mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, V) f w).comp
              (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ.symm (φ w))) :=
        fderiv_chart_comp_eq hf hφ hc hwφ hxc
      intro b
      obtain ⟨t, ht⟩ := hQsurj b
      obtain ⟨s, hs⟩ := (mfderiv_chart_symm_bijective hφ (φ.map_source hwφ)).2 t
      refine ⟨s, ?_⟩
      rw [hchain]
      change p (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) c (f w) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, V) f w
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ.symm (φ w) s))) = b
      rw [hs]
      exact ht
    have hinj : Function.Injective (p.comp (fderiv ℝ G (φ w))).toLinearMap :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (by simp [Complex.finrank_real_complex])).mpr hdsurj
    let e : ℂ ≃L[ℝ] ℝ × ℝ :=
      (LinearEquiv.ofBijective (p.comp (fderiv ℝ G (φ w))).toLinearMap
        ⟨hinj, hdsurj⟩).toContinuousLinearEquiv
    have he : (e : ℂ →L[ℝ] ℝ × ℝ) = p.comp (fderiv ℝ G (φ w)) :=
      ContinuousLinearMap.ext fun _ => rfl
    have hs : HasStrictFDerivAt h (e : ℂ →L[ℝ] ℝ × ℝ) (φ w) := by
      have hstr := (hh.contDiffAt (hT.mem_nhds hφT)).hasStrictFDerivAt (by simp)
      rwa [hd.fderiv, ← he] at hstr
    let ψ := hs.toPartialHomeomorph h
    refine ⟨(φ.source ∩ φ ⁻¹' ψ.source) ∩ f ⁻¹' c.source,
      (φ.continuousOn.isOpen_inter_preimage φ.open_source ψ.open_source).inter
        (c.open_source.preimage hf.continuous),
      ⟨⟨hwφ, hs.mem_toPartialHomeomorph_source⟩, hxc⟩, ?_⟩
    rintro z ⟨⟨hzφ, hzψ⟩, hzc⟩ hzS
    have h1 : h (φ z) = h (φ w) := by
      show p (c (f (φ.symm (φ z)))) = p (c (f (φ.symm (φ w))))
      rw [φ.left_inv hzφ, φ.left_inv hwφ, hin (f z) hzc hzS, hin (f w) hxc hw]
    have h2 : ψ (φ z) = ψ (φ w) := by
      rw [hs.toPartialHomeomorph_coe]
      exact h1
    exact φ.injOn hzφ hwφ (ψ.injOn hzψ hs.mem_toPartialHomeomorph_source h2)
  choose O hOo hOm hOu using hiso
  obtain ⟨t, ht⟩ := hS_comp.elim_finite_subcover O hOo
    (fun z hz => mem_iUnion.mpr ⟨⟨z, hz⟩, hOm ⟨z, hz⟩⟩)
  have hS : S.Finite := by
    refine (t.finite_toSet.image Subtype.val).subset fun z hz => ?_
    obtain ⟨w', hw't, hzw⟩ := mem_iUnion₂.mp (ht hz)
    exact ⟨w', hw't, (hOu w' z hzw hz).symm⟩
  refine (hS.image A.curve.ν).subset fun z hz => ?_
  obtain ⟨w, rfl⟩ := A.curve.ν_surjective z
  exact ⟨w, hz, rfl⟩

end ImplicitAtlas.Impl.Full.GW.DomainStabilization

import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.Continuation.SimplexExt
import ImplicitAtlas.Impl.Full.XP.Completion.MorseComparison.Basic
import ImplicitAtlas.Specs.Full.HF.ContinuationFamilies

/-!
# Continuation Hamiltonian families `H•(M)`

Proves for any closed symplectic manifold `M`:
1. Existence of a `DiskChain` (explicit cone over `rim`) and a regular Hamiltonian
   (via `MC.MorseComparison`).
2. Closure of `IsHFamily M` under `pullback f` (`FamiliesClosed` Hamiltonian half).
3. The simplicial set `H•(M)` is a contractible Kan complex (`FamiliesAreContractibleKan`
   Hamiltonian part).
-/

noncomputable section

open scoped Classical Manifold ContDiff Topology BigOperators
open Set Filter

namespace ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.Continuation

open ImplicitAtlas.Full ImplicitAtlas.Full.HF

section DiskChainExistence

/-- The explicit cone `Δ² → CappingDisk` from the origin to the positively oriented boundary `rim`. -/
def coneRimVal (p : stdSimplex ℝ (Fin 3)) : ℂ :=
  let r : ℝ := p.val 1 + p.val 2
  if r = 0 then 0 else (r : ℂ) * ((Circle.exp (2 * Real.pi * (p.val 2 / r)) : Circle) : ℂ)

theorem coneRimVal_norm (p : stdSimplex ℝ (Fin 3)) : ‖coneRimVal p‖ = p.val 1 + p.val 2 := by
  unfold coneRimVal
  dsimp only
  split_ifs with hr
  · simp [hr]
  · have hr_nonneg : 0 ≤ p.val 1 + p.val 2 := add_nonneg (p.property.1 1) (p.property.1 2)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr_nonneg, Circle.coe_exp,
      Complex.norm_exp_ofReal_mul_I, mul_one]

theorem coneRimVal_mem (p : stdSimplex ℝ (Fin 3)) : ‖coneRimVal p‖ ≤ 1 := by
  rw [coneRimVal_norm]
  have hsum : p.val 0 + p.val 1 + p.val 2 = 1 := by
    have h := p.property.2
    rw [Fin.sum_univ_three] at h
    linarith
  linarith [p.property.1 0]

theorem continuous_coneRimVal : Continuous coneRimVal := by
  rw [continuous_iff_continuousAt]
  intro p
  by_cases hr : p.val 1 + p.val 2 = 0
  · rw [Metric.continuousAt_iff]
    intro ε hε
    have hcont_r : Continuous (fun q : stdSimplex ℝ (Fin 3) => q.val 1 + q.val 2) :=
      ((continuous_apply 1).comp continuous_subtype_val).add
        ((continuous_apply 2).comp continuous_subtype_val)
    obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp (hcont_r.continuousAt (x := p)) ε hε
    refine ⟨δ, hδ, fun q hq => ?_⟩
    have hdist := hball hq
    rw [hr, Real.dist_eq, sub_zero, abs_of_nonneg (add_nonneg (q.property.1 1) (q.property.1 2))] at hdist
    have hp0 : coneRimVal p = 0 := by unfold coneRimVal; simp [hr]
    rw [dist_eq_norm, hp0, sub_zero, coneRimVal_norm]
    exact hdist
  · have hcont_r : Continuous (fun q : stdSimplex ℝ (Fin 3) => q.val 1 + q.val 2) :=
      ((continuous_apply 1).comp continuous_subtype_val).add
        ((continuous_apply 2).comp continuous_subtype_val)
    have hcont_2 : Continuous (fun q : stdSimplex ℝ (Fin 3) => q.val 2) :=
      (continuous_apply 2).comp continuous_subtype_val
    have hne_nhd : ∀ᶠ q in 𝓝 p, q.val 1 + q.val 2 ≠ 0 :=
      (hcont_r.continuousAt).preimage_mem_nhds (isOpen_ne.mem_nhds hr)
    let f : stdSimplex ℝ (Fin 3) → ℂ := fun q =>
      ((q.val 1 + q.val 2 : ℝ) : ℂ) *
        ((Circle.exp (2 * Real.pi * (q.val 2 / (q.val 1 + q.val 2))) : Circle) : ℂ)
    have hf : ContinuousAt f p := by
      refine (Complex.continuous_ofReal.continuousAt.comp hcont_r.continuousAt).mul ?_
      have hdiv : ContinuousAt (fun q : stdSimplex ℝ (Fin 3) => q.val 2 / (q.val 1 + q.val 2)) p :=
        hcont_2.continuousAt.div hcont_r.continuousAt hr
      exact continuous_subtype_val.continuousAt.comp
        (Circle.exp.continuous.continuousAt.comp (continuousAt_const.mul hdiv))
    refine hf.congr ?_
    filter_upwards [hne_nhd] with q hq
    unfold coneRimVal f
    simp [hq]

def coneRim : AN.SingHom.Simplex 2 CappingDisk where
  toFun p := ⟨coneRimVal p, coneRimVal_mem p⟩
  continuous_toFun := continuous_coneRimVal.subtype_mk _

theorem coneRim_face0 : coneRim.comp (AN.SingHom.faceMap 1 0) = rim := by
  ext q
  change coneRimVal (AN.SingHom.faceMap 1 0 q) = (rim q).val
  have h1 : (AN.SingHom.faceMap 1 0 q).val 1 = q.val 0 := rfl
  have h2 : (AN.SingHom.faceMap 1 0 q).val 2 = q.val 1 := rfl
  have hsum : q.val 0 + q.val 1 = 1 := by
    have h := q.property.2
    rw [Fin.sum_univ_two] at h
    exact h
  unfold coneRimVal
  rw [h1, h2, hsum]
  simp [rim, boundaryPoint, circleModel]

theorem coneRim_face1_eq_face2 :
    coneRim.comp (AN.SingHom.faceMap 1 1) = coneRim.comp (AN.SingHom.faceMap 1 2) := by
  ext q
  change coneRimVal (AN.SingHom.faceMap 1 1 q) = coneRimVal (AN.SingHom.faceMap 1 2 q)
  have h11 : (AN.SingHom.faceMap 1 1 q).val 1 = 0 := rfl
  have h12 : (AN.SingHom.faceMap 1 1 q).val 2 = q.val 1 := rfl
  have h21 : (AN.SingHom.faceMap 1 2 q).val 1 = q.val 1 := rfl
  have h22 : (AN.SingHom.faceMap 1 2 q).val 2 = 0 := rfl
  unfold coneRimVal
  rw [h11, h12, h21, h22, zero_add, add_zero]
  by_cases hq : q.val 1 = 0
  · simp [hq]
  · rw [if_neg hq, if_neg hq, div_self hq, zero_div, mul_one, mul_zero,
      Circle.coe_exp, Circle.coe_exp]
    push_cast
    rw [Complex.exp_two_pi_mul_I, zero_mul, Complex.exp_zero]

/-- Explicit inhabitant of `HF.DiskChain`. -/
def standardDiskChain : DiskChain where
  chain := Finsupp.single coneRim 1
  oriented := by
    show AN.SingHom.boundaryPos 1 (Finsupp.single coneRim 1) = Finsupp.single rim 1
    rw [AN.SingHom.boundaryPos_single, Fin.sum_univ_three]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one, mul_one,
      coneRim_face0, coneRim_face1_eq_face2]
    have h2 : (-1 : ℤ) ^ 2 = 1 := by norm_num
    rw [h2, add_assoc]
    have hcancel : Finsupp.single (coneRim.comp (AN.SingHom.faceMap 1 2)) (-1 : ℤ) +
        Finsupp.single (coneRim.comp (AN.SingHom.faceMap 1 2)) (1 : ℤ) = 0 := by
      rw [← Finsupp.single_add, neg_add_cancel, Finsupp.single_zero]
    rw [hcancel, add_zero]

end DiskChainExistence

section HamiltonianFamilies

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X]

omit [FiniteDimensional ℝ E] in
theorem hamiltonian_ext {M : GW.ClosedSymplectic E X} {H₁ H₂ : Hamiltonian M}
    (h : H₁.value = H₂.value) : H₁ = H₂ := by
  cases H₁; cases H₂; cases h; rfl

omit [FiniteDimensional ℝ E] in
/-- Every closed symplectic manifold admits a regular Hamiltonian (via `MC.MorseComparison`). -/
theorem exists_regular_hamiltonian (M : GW.ClosedSymplectic E X) :
    ∃ H : Hamiltonian M, ∀ F : Flow H, Regular F := by
  have hMC := ImplicitAtlas.Impl.Full.XP.Completion.MorseComparison.proved E X M
  obtain ⟨J₀, H₀, F₀, hms⟩ := hMC.1.1
  obtain ⟨δ, hδ, ⟨_, hex, _⟩, hreg⟩ := hMC.2.2.2.2.1 J₀ H₀ F₀ hms
  obtain ⟨H, _, hHval, _⟩ := hex (δ / 2) (half_pos hδ)
  exact ⟨H, fun Φ => (hreg (δ / 2) ⟨half_pos hδ, half_lt_self hδ⟩ H hHval standardDiskChain Φ).1⟩

theorem pullback_constantNearVertices {n m : ℕ} {α : Type}
    (f : Fin (m + 1) → Fin (n + 1)) (F : (Fin n → ℝ) → α)
    (hF : ConstantNearVertices F) :
    ConstantNearVertices (pullback f F) := by
  intro i
  obtain ⟨δ, hδ, hball⟩ := hF (f i)
  have hcont := (continuous_simplexMap f).continuousAt (x := vertexPt i)
  obtain ⟨ε, hε, hεball⟩ := Metric.continuousAt_iff.mp hcont δ hδ
  refine ⟨ε, hε, fun x hx y hy hnx hny => ?_⟩
  unfold pullback
  apply hball (simplexMap f x) (simplexMap_mem_floerSimplex f hx)
    (simplexMap f y) (simplexMap_mem_floerSimplex f hy)
  · rw [← simplexMap_vertexPt f i, ← dist_eq_norm]
    exact hεball (by rwa [dist_eq_norm])
  · rw [← simplexMap_vertexPt f i, ← dist_eq_norm]
    exact hεball (by rwa [dist_eq_norm])

omit [FiniteDimensional ℝ E] in
/-- Pullback preserves `IsHFamily M`. -/
theorem pullback_isHFamily {M : GW.ClosedSymplectic E X} {n m : ℕ}
    (f : Fin (m + 1) → Fin (n + 1)) (H : HFamily M n) (hH : IsHFamily M H) :
    IsHFamily M (pullback f H) := by
  haveI := M.symp.manifold
  refine ⟨?_, pullback_constantNearVertices f H hH.2.1, ?_⟩
  · unfold HFamilySmooth pullback
    have hmap : ContMDiff (𝓘(ℝ, Fin m → ℝ).prod (𝓘(ℝ, E).prod 𝓘(ℝ, ℝ)))
        (𝓘(ℝ, Fin n → ℝ).prod (𝓘(ℝ, E).prod 𝓘(ℝ, ℝ))) ∞
        (fun q : (Fin m → ℝ) × X × ℝ => (simplexMap f q.1, q.2)) :=
      ((contDiff_simplexMap f).contMDiff.comp contMDiff_fst).prod_mk contMDiff_snd
    exact hH.1.comp hmap
  · intro i F
    have heq : pullback f H (vertexPt i) = H (vertexPt (f i)) :=
      congrArg H (simplexMap_vertexPt f i)
    revert F
    rw [heq]
    exact hH.2.2 (f i)

/-- The simplicial set `H•(M)` of Definition 10.1.3. -/
def HSimpBase (M : GW.ClosedSymplectic E X) : FA.SimpBase where
  cell n := HCell M n
  map c f _ := ⟨pullback f c.val, pullback_isHFamily f c.val c.property⟩
  map_id c := by
    apply Subtype.ext
    funext x
    dsimp only
    unfold pullback
    rw [simplexMap_id]
  map_comp c f g _ _ := by
    apply Subtype.ext
    funext x
    dsimp only
    unfold pullback
    rw [simplexMap_comp]

omit [FiniteDimensional ℝ E] in
theorem HSimpBase_bullet (M : GW.ClosedSymplectic E X) :
    BulletStructure (HSimpBase M) (HCell M) (HFamily M) Subtype.val pullback :=
  ⟨fun _ => rfl, fun _ _ _ => rfl⟩

omit [FiniteDimensional ℝ E] in
private lemma contMDiff_slice {n : ℕ} {M : GW.ClosedSymplectic E X}
    (f : (Fin n → ℝ) → X → AN.FloerTime → ℝ)
    (hf : letI := M.symp.manifold; ContMDiff (𝓘(ℝ, Fin n → ℝ).prod (𝓘(ℝ, E).prod 𝓘(ℝ, ℝ)))
      𝓘(ℝ, ℝ) ∞ (fun q : (Fin n → ℝ) × X × ℝ => f q.1 q.2.1 (q.2.2 : AN.FloerTime)))
    (y : Fin n → ℝ) :
    letI := M.symp.manifold
    ContMDiff (𝓘(ℝ, E).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
      (fun p : X × ℝ => f y p.1 (p.2 : AN.FloerTime)) := by
  haveI := M.symp.manifold
  exact hf.comp (contMDiff_const.prod_mk contMDiff_id)

omit [FiniteDimensional ℝ E] in
/-- `H•(M)` is a contractible Kan complex. -/
theorem HSimpBase_contractibleKan (M : GW.ClosedSymplectic E X) :
    ContractibleKan (HSimpBase M).toSemiBase := by
  haveI := M.symp.manifold
  refine ⟨?_, ?_, ?_⟩
  · -- 0-simplex existence
    obtain ⟨H₀, hreg⟩ := exists_regular_hamiltonian M
    refine ⟨⟨fun _ => H₀, ?_, ?_, ?_⟩⟩
    · unfold HFamilySmooth
      exact H₀.smooth.comp contMDiff_snd
    · intro i
      exact ⟨1, zero_lt_one, fun _ _ _ _ _ _ => rfl⟩
    · intro i F
      exact hreg F
  · -- 1-simplex filler between `σ₀` (face skipping 0, at vertex 1) and `σ₁` (face skipping 1, at vertex 0)
    intro σ₀ σ₁
    let H₀ : Hamiltonian M := σ₀.val (vertexPt (0 : Fin 1))
    let H₁ : Hamiltonian M := σ₁.val (vertexPt (0 : Fin 1))
    let valFn : (Fin 1 → ℝ) → X → AN.FloerTime → ℝ := edgeExt H₀.value H₁.value
    have hjoint : ContMDiff (𝓘(ℝ, Fin 1 → ℝ).prod (𝓘(ℝ, E).prod 𝓘(ℝ, ℝ))) 𝓘(ℝ, ℝ) ∞
        (fun q : (Fin 1 → ℝ) × X × ℝ => valFn q.1 q.2.1 (q.2.2 : AN.FloerTime)) := by
      have hstep : ContMDiff (𝓘(ℝ, Fin 1 → ℝ).prod (𝓘(ℝ, E).prod 𝓘(ℝ, ℝ))) 𝓘(ℝ, ℝ) ∞
          (fun q : (Fin 1 → ℝ) × X × ℝ => edgeStep (q.1 0)) :=
        (contDiff_edgeStep.comp (contDiff_apply ℝ ℝ (0 : Fin 1))).contMDiff.comp contMDiff_fst
      have hH0 : ContMDiff (𝓘(ℝ, Fin 1 → ℝ).prod (𝓘(ℝ, E).prod 𝓘(ℝ, ℝ))) 𝓘(ℝ, ℝ) ∞
          (fun q : (Fin 1 → ℝ) × X × ℝ => H₀.value q.2.1 (q.2.2 : AN.FloerTime)) :=
        H₀.smooth.comp contMDiff_snd
      have hH1 : ContMDiff (𝓘(ℝ, Fin 1 → ℝ).prod (𝓘(ℝ, E).prod 𝓘(ℝ, ℝ))) 𝓘(ℝ, ℝ) ∞
          (fun q : (Fin 1 → ℝ) × X × ℝ => H₁.value q.2.1 (q.2.2 : AN.FloerTime)) :=
        H₁.smooth.comp contMDiff_snd
      exact ((contMDiff_const.sub hstep).mul hH1).add (hstep.mul hH0)
    let τ_fam : HFamily M 1 := fun y =>
      ⟨valFn y, hjoint.comp (contMDiff_const.prod_mk contMDiff_id)⟩
    have hτ_const : ConstantNearVertices τ_fam := by
      intro i
      obtain ⟨ε, hε, hball⟩ := edgeExt_constantNearVertices H₀.value H₁.value i
      exact ⟨ε, hε, fun x hx y hy hnx hny => hamiltonian_ext (hball x hx y hy hnx hny)⟩
    have hτ_face0 : pullback (skip (N := 1) 0) τ_fam = σ₀.val := by
      funext x
      apply hamiltonian_ext
      have hx0 : x = vertexPt (0 : Fin 1) := funext fun j => Fin.elim0 j
      rw [hx0]
      exact edgeExt_skip_zero H₀.value H₁.value (vertexPt (0 : Fin 1))
    have hτ_face1 : pullback (skip (N := 1) 1) τ_fam = σ₁.val := by
      funext x
      apply hamiltonian_ext
      have hx0 : x = vertexPt (0 : Fin 1) := funext fun j => Fin.elim0 j
      rw [hx0]
      exact edgeExt_skip_one H₀.value H₁.value (vertexPt (0 : Fin 1))
    have hτ_reg : RegularAtVertices M τ_fam := by
      intro i F
      fin_cases i
      · have hpt : τ_fam (vertexPt (0 : Fin 2)) = σ₁.val (vertexPt (0 : Fin 1)) := by
          have hs : simplexMap (skip (N := 1) 1) (vertexPt (0 : Fin 1)) = vertexPt (0 : Fin 2) := by
            rw [simplexMap_vertexPt]; rfl
          rw [← hs]
          exact congrFun hτ_face1 (vertexPt (0 : Fin 1))
        revert F
        change ∀ F : Flow (τ_fam (vertexPt (0 : Fin 2))), Regular F
        rw [hpt]
        exact σ₁.property.2.2 0
      · have hpt : τ_fam (vertexPt (1 : Fin 2)) = σ₀.val (vertexPt (0 : Fin 1)) := by
          have hs : simplexMap (skip (N := 1) 0) (vertexPt (0 : Fin 1)) = vertexPt (1 : Fin 2) := by
            rw [simplexMap_vertexPt]; rfl
          rw [← hs]
          exact congrFun hτ_face0 (vertexPt (0 : Fin 1))
        revert F
        change ∀ F : Flow (τ_fam (vertexPt (1 : Fin 2))), Regular F
        rw [hpt]
        exact σ₀.property.2.2 0
    refine ⟨⟨τ_fam, hjoint, hτ_const, hτ_reg⟩, Subtype.ext hτ_face0, Subtype.ext hτ_face1⟩
  · -- (n+2)-simplex filler for any compatible sphere `s`
    intro n s
    let F : Fin (n + 3) → (Fin (n + 1) → ℝ) → (X → AN.FloerTime → ℝ) :=
      fun i x => ((s.face i).val x).value
    have hcompat : ∀ (i j : Fin (n + 3)) (h : i < j) (x : Fin n → ℝ),
        F i (simplexMap (skip (N := n + 1) (j.pred (Fin.ne_zero_of_lt h))) x) =
        F j (simplexMap (skip (N := n + 1) (i.castPred (Fin.ne_last_of_lt h))) x) := by
      intro i j h x
      have hc := congrArg (fun c : HCell M n => (c.val x).value) (s.compat i j h)
      exact hc
    let valFn : (Fin (n + 2) → ℝ) → (X → AN.FloerTime → ℝ) := sphereExt F
    have hjoint : ContMDiff (𝓘(ℝ, Fin (n + 2) → ℝ).prod (𝓘(ℝ, E).prod 𝓘(ℝ, ℝ))) 𝓘(ℝ, ℝ) ∞
        (fun q : (Fin (n + 2) → ℝ) × X × ℝ => valFn q.1 q.2.1 (q.2.2 : AN.FloerTime)) := by
      have heval : (fun q : (Fin (n + 2) → ℝ) × X × ℝ => valFn q.1 q.2.1 (q.2.2 : AN.FloerTime)) =
          fun q => ∑ k : Fin (n + 3), facePartition n k q.1 *
            ∑ I : Finset (Fin (n + 3)),
              if h : k ∉ I ∧ I.Nonempty then
                ((-1 : ℝ) ^ (I.card + 1)) *
                  ((s.face (I.min' h.2)).val (simplexMap (collapseMap n k I h.1 h.2) q.1)).value
                    q.2.1 (q.2.2 : AN.FloerTime)
              else 0 := by
        funext q
        simp only [valFn, sphereExt, localSphereExt, F, Finset.sum_apply, Pi.smul_apply,
          smul_eq_mul]
        apply Finset.sum_congr rfl
        intro k _
        congr 1
        apply Finset.sum_congr rfl
        intro I _
        split_ifs <;> simp
      rw [heval]
      refine ContMDiff.sum fun k _ => ?_
      refine ((contDiff_facePartition n k).contMDiff.comp contMDiff_fst).mul ?_
      refine ContMDiff.sum fun I _ => ?_
      by_cases h : k ∉ I ∧ I.Nonempty
      · simp only [dif_pos h]
        refine contMDiff_const.mul ?_
        have hmap : ContMDiff (𝓘(ℝ, Fin (n + 2) → ℝ).prod (𝓘(ℝ, E).prod 𝓘(ℝ, ℝ)))
            (𝓘(ℝ, Fin (n + 1) → ℝ).prod (𝓘(ℝ, E).prod 𝓘(ℝ, ℝ))) ∞
            (fun q : (Fin (n + 2) → ℝ) × X × ℝ =>
              (simplexMap (collapseMap n k I h.1 h.2) q.1, q.2)) :=
          ((contDiff_simplexMap _).contMDiff.comp contMDiff_fst).prod_mk contMDiff_snd
        exact (s.face (I.min' h.2)).property.1.comp hmap
      · simp only [dif_neg h]
        exact contMDiff_const
    let τ_fam : HFamily M (n + 2) := fun y =>
      ⟨valFn y, contMDiff_slice (M := M) valFn hjoint y⟩
    have hτ_const : ConstantNearVertices τ_fam := by
      have hFconst : ∀ i : Fin (n + 3), ConstantNearVertices (F i) := by
        intro i v
        obtain ⟨ε, hε, hball⟩ := (s.face i).property.2.1 v
        exact ⟨ε, hε, fun x hx y hy hnx hny => congrArg Hamiltonian.value (hball x hx y hy hnx hny)⟩
      intro v
      obtain ⟨ε, hε, hball⟩ := sphereExt_constantNearVertices F hcompat hFconst v
      exact ⟨ε, hε, fun x hx y hy hnx hny => hamiltonian_ext (hball x hx y hy hnx hny)⟩
    have hτ_face : ∀ j : Fin (n + 3), pullback (skip (N := n + 2) j) τ_fam = (s.face j).val := by
      intro j
      funext x
      apply hamiltonian_ext
      exact sphereExt_on_face F hcompat j x
    have hτ_reg : RegularAtVertices M τ_fam := by
      intro v Φ
      let j : Fin (n + 3) := if v = 0 then 1 else 0
      have hvj : v ≠ j := by
        dsimp only [j]
        split_ifs with hv
        · subst hv; exact zero_ne_one
        · exact hv
      let w : Fin (n + 2) := unskip j v hvj
      have hpt : τ_fam (vertexPt v) = (s.face j).val (vertexPt w) := by
        have hs : simplexMap (skip (N := n + 2) j) (vertexPt w) = vertexPt v := by
          rw [simplexMap_vertexPt, skip_unskip]
        rw [← hs]
        exact congrFun (hτ_face j) (vertexPt w)
      revert Φ
      rw [hpt]
      exact (s.face j).property.2.2 w
    refine ⟨⟨τ_fam, hjoint, hτ_const, hτ_reg⟩, fun j => Subtype.ext (hτ_face j)⟩

end HamiltonianFamilies

end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.Continuation
end

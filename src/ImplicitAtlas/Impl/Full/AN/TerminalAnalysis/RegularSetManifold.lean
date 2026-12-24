import ImplicitAtlas.Specs.Full.AN.GluingOrientation

noncomputable section
open Set Topology

namespace ImplicitAtlas.Full.AN.Impl.TerminalAnalysis

private theorem openIncl {A : Type} [TopologicalSpace A] {s t : Set A}
    (hs : IsOpen s) (ht : IsOpen t) (hst : s ⊆ t) :
    IsOpenEmbedding (Set.inclusion hst) := by
  apply Topology.IsOpenEmbedding.of_comp _ ht.isOpenEmbedding_subtypeVal
  exact hs.isOpenEmbedding_subtypeVal

private def normedBallHomeo {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (z : E) {r : ℝ} (hr : 0 < r) : E ≃ₜ ↥(Metric.ball z r) := by
  let T : E ≃ₜ E := (Homeomorph.smulOfNeZero (α := E) r hr.ne').trans (Homeomorph.addRight z)
  have hT : T '' Metric.ball (0 : E) 1 = Metric.ball z r := by
    ext v
    constructor
    · rintro ⟨w, hw, rfl⟩
      rw [Metric.mem_ball, dist_zero_right] at hw
      rw [Metric.mem_ball, dist_eq_norm]
      change ‖r • w + z - z‖ < r
      rw [add_sub_cancel_right, norm_smul, Real.norm_eq_abs, abs_of_pos hr]
      simpa using mul_lt_mul_of_pos_left hw hr
    · intro hv
      rw [Metric.mem_ball, dist_eq_norm] at hv
      refine ⟨r⁻¹ • (v - z), ?_, ?_⟩
      · rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr hr), ← div_eq_inv_mul]
        exact (div_lt_iff₀ hr).2 (by simpa using hv)
      · change r • (r⁻¹ • (v - z)) + z = v
        rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul, sub_add_cancel]
  exact ((Homeomorph.unitBall.trans (T.image _)).trans (Homeomorph.setCongr hT))

private theorem euclidean_of_openChart {M : Type} [TopologicalSpace M]
    {S U : Set M} {x : M} {n m : ℕ}
    (hU : IsOpen U) (hx : x ∈ U) (hUS : U ⊆ S)
    (e : ↥U → (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)))
    (he : IsOpenEmbedding e) : LocallyEuclideanAt S x (n+m) := by
  let E := EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)
  let L : E ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (n+m)) :=
    LinearEquiv.ofFinrankEq E _ (by simp [E, Module.finrank_prod])
  let H := Homeomorph.ofEmbedding e he.isEmbedding
  let z : E := e ⟨x,hx⟩
  have hz : z ∈ Set.range e := ⟨⟨x,hx⟩, rfl⟩
  obtain ⟨r, hr, hbr⟩ := Metric.isOpen_iff.mp he.isOpen_range z hz
  let B := Metric.ball z r
  have hB : IsOpen B := Metric.isOpen_ball
  let j : ↥B → M := Subtype.val ∘ H.symm ∘ Set.inclusion hbr
  have hj : IsOpenEmbedding j :=
    hU.isOpenEmbedding_subtypeVal.comp
      (H.symm.isOpenEmbedding.comp (openIncl hB he.isOpen_range hbr))
  let V := Set.range j
  have hV : IsOpen V := hj.isOpen_range
  have hzB : z ∈ B := Metric.mem_ball_self hr
  have hxV : x ∈ V := by
    refine ⟨⟨z,hzB⟩, ?_⟩
    have hzz : Set.inclusion hbr (⟨z,hzB⟩ : ↥B) = H ⟨x,hx⟩ := Subtype.ext rfl
    change (H.symm (Set.inclusion hbr (⟨z,hzB⟩ : ↥B))).val = x
    rw [hzz, H.symm_apply_apply]
  have hVS : V ⊆ S := by
    rintro _ ⟨y,rfl⟩
    exact hUS (H.symm (Set.inclusion hbr y)).property
  let G := Homeomorph.ofEmbedding j hj.isEmbedding
  exact ⟨V,hV,hxV,hVS,⟨G.symm.trans ((normedBallHomeo z hr).symm.trans
    L.toContinuousLinearEquiv.toHomeomorph)⟩⟩

/-- The two chart domains need not be nested: intersect the actual open domains. -/
theorem productProjectedChart_local {M Z : Type}
    [TopologicalSpace M] [AddCommGroup Z] [Module ℝ Z] [TopologicalSpace Z]
    {Q : Type} [TopologicalSpace Q] {g : Q → M} {q₀ : Q} {x : M}
    {reg : Set M} {a : Q → Z} {b : M → Z} {n m : ℕ}
    (h : ProductProjectedChart g q₀ x reg a b n m) :
    LocallyEuclideanAt reg x (n+m) ∧ TopologicalSubmersionAt b reg x n m := by
  obtain ⟨⟨hg, U, hU, hqU, hImg, hreg, hπ, G, hG⟩,
    W, hW, hqW, P, φ, hP⟩ := h
  let I := U ∩ W
  have hI : IsOpen I := hU.inter hW
  let iU : ↥I → ↥U := Set.inclusion (show I ⊆ U from Set.inter_subset_left)
  let iW : ↥I → ↥W := Set.inclusion (show I ⊆ W from Set.inter_subset_right)
  have hiU : IsOpenEmbedding iU := openIncl hI hU _
  have hiW : IsOpenEmbedding iW := openIncl hI hW _
  let F : ↥I → M := Subtype.val ∘ G ∘ iU
  have hF : IsOpenEmbedding F :=
    hImg.isOpenEmbedding_subtypeVal.comp (G.isOpenEmbedding.comp hiU)
  let V := Set.range F
  have hV : IsOpen V := hF.isOpen_range
  have hF_eq (u : ↥I) : F u = g u.val := hG (iU u)
  have hxV : x ∈ V := ⟨⟨q₀, hqU,hqW⟩, (hF_eq _).trans hg⟩
  have hVreg : V ⊆ reg := by
    rintro _ ⟨u,rfl⟩
    rw [hF_eq]
    exact hreg ⟨u.val,u.property.1,rfl⟩
  let Echart := Homeomorph.ofEmbedding F hF.isEmbedding
  let e : ↥V → (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) :=
    P ∘ iW ∘ Echart.symm
  have he : IsOpenEmbedding e :=
    P.isOpenEmbedding.comp (hiW.comp Echart.symm.isOpenEmbedding)
  have hproj : ∀ t : ↥V, b t = φ (e t).1 := by
    intro t
    let u := Echart.symm t
    have ht : F u = t.val := congrArg Subtype.val (Echart.apply_symm_apply t)
    rw [← ht, hF_eq]
    exact (hπ u.val u.property.1).trans (hP (iW u))
  exact ⟨euclidean_of_openChart hV hxV hVreg e he, ⟨V,hV,hxV,hVreg,e,φ,he,hproj⟩⟩

/-- Pardon B.1.1(i)--(iii), from the B.12.1 local projected charts. -/
theorem regularSetIsManifold : ∀ (M Z : Type) [TopologicalSpace M] [AddCommGroup Z]
    [Module ℝ Z] [TopologicalSpace Z] (reg : Set M) (b : M → Z) (n m : ℕ),
    RegularSetIsManifold reg b n m := by
  intro M Z _ _ _ _ reg b n m h
  have localResult (x : M) (hx : x ∈ reg) :
      LocallyEuclideanAt reg x (n+m) ∧ TopologicalSubmersionAt b reg x n m := by
    obtain ⟨Q,topology,g,q₀,a,hchart⟩ := h x hx
    letI := topology
    exact productProjectedChart_local hchart
  refine ⟨?_, fun x hx => (localResult x hx).1, fun x hx => (localResult x hx).2⟩
  rw [isOpen_iff_mem_nhds]
  intro x hx
  obtain ⟨V,hV,hxV,hVS,_⟩ := (localResult x hx).1
  exact Filter.mem_of_superset (hV.mem_nhds hxV) hVS

end ImplicitAtlas.Full.AN.Impl.TerminalAnalysis

namespace ImplicitAtlas.Full.AN.Impl.TerminalAnalysis

private abbrev E := EuclideanSpace ℝ (Fin 1)

/-- A genuine projected chart on an open set missing one base value.  The two
chart neighborhoods may be different.  This satisfies the new local theorem,
but the former full-product chart conclusion is false at zero. -/
theorem submersion_open_image_regression :
    ∃ (reg : Set (E × E)),
      IsOpen reg ∧ ((0, 0) : E × E) ∈ reg ∧
      LocallyEuclideanOfDimension reg 2 ∧
      (∀ x ∈ reg, TopologicalSubmersionAt (Prod.fst : E × E → E) reg x 1 1) ∧
      ¬ (∃ U : Set (E × E), IsOpen U ∧ ((0, 0) : E × E) ∈ U ∧ U ⊆ reg ∧
        ∃ e : ↥U ≃ₜ (E × E),
          ∃ φ : E ≃ₗ[ℝ] E, ∀ t : ↥U, t.val.1 = φ (e t).1) := by
  let v : E := fun _ : Fin 1 => (1 : ℝ)
  have hv : (0 : E) ≠ v := by
    intro h
    have hh := congrArg (fun w : E => w (0 : Fin 1)) h
    norm_num [v] at hh
  let reg : Set (E × E) := Prod.fst ⁻¹' ({v} : Set E)ᶜ
  have hreg : IsOpen reg := isClosed_singleton.isOpen_compl.preimage continuous_fst
  have hzero : ((0, 0) : E × E) ∈ reg := by
    simpa [reg] using hv
  have charts : ∀ x ∈ reg, ∃ (Q : Type) (topology : TopologicalSpace Q)
      (g : Q → E × E) (q : Q) (a : Q → E),
      @ProductProjectedChart (E × E) E _ _ _ _ Q topology g q x reg a Prod.fst 1 1 := by
    intro x hx
    refine ⟨E × E, inferInstance, id, x, Prod.fst, ?_, ?_⟩
    · have himage : id '' reg = reg := Set.image_id reg
      refine ⟨rfl, reg, hreg, hx, himage.symm ▸ hreg, himage.symm ▸ Set.Subset.rfl,
        fun _ _ => rfl, ?_⟩
      exact ⟨Homeomorph.setCongr himage.symm, fun _ => rfl⟩
    · exact ⟨Set.univ, isOpen_univ, Set.mem_univ _, Homeomorph.Set.univ _,
        LinearEquiv.refl ℝ E, fun _ => rfl⟩
  obtain ⟨_, hlocal, hsub⟩ := regularSetIsManifold (E × E) E reg Prod.fst 1 1 charts
  refine ⟨reg,hreg,hzero,hlocal,hsub,?_⟩
  rintro ⟨U, _, _, hU, e, φ, he⟩
  let t := e.symm (φ.symm v, 0)
  have ht : t.val.1 = v := by
    simpa [t] using he t
  exact (show t.val.1 ≠ v from hU t.property) ht

/-- The base dimension check remains valid: the linear base coordinates were
not weakened in order to fix the source chart. -/
example : ¬ TopologicalSubmersionAt (M := ℝ × ℝ) (Z := ℝ)
    Prod.snd Set.univ (0,0) 2 1 := by
  rintro ⟨U, hU, hx, hS, e, φ, hp⟩
  have h := φ.finrank_eq
  simp at h

end ImplicitAtlas.Full.AN.Impl.TerminalAnalysis

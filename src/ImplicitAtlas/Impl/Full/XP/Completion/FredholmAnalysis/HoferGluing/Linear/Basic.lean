import ImplicitAtlas.Specs.Full.EL.FloerGluingSplit
import ImplicitAtlas.Specs.Full.EL.FloerGluingLinearSplit
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Linear.Stab.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Linear.Surj.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Linear.L2Lower.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Linear.IndexAdd.Basic

/-!
# Reduction of `XT3_FA2_HOFER_GLUE_LINEAR` from its four flat pillars

Assembles `FloerGluingLinear` from:
1. `Stab.proved` (`FloerGluingLinearStab`),
2. `Surj.proved` (`FloerGluingLinearSurj`),
3. `L2Lower.proved` (`FloerGluingLinearL2Lower`),
4. `IndexAdd.proved` (`FloerGluingLinearIndexAdd`).
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Linear

open ImplicitAtlas.Full.EL
open ImplicitAtlas.Full.EL.FamilyDet

private theorem gluedL2Inner_symm {T : FloerTarget} {p q r : FloerEnd T} {k : ℕ} {δ : ℝ}
    {m₁ : FloerModelledDatum T p q k δ} {m₂ : FloerModelledDatum T q r k δ}
    (d : FloerGluingDiagram m₁ m₂) (hL2 : d.L2Sub = ⊤) {n : ℕ}
    (I : AuxInnerProduct n) (u v : Aux n × d.glued.W) :
    gluedL2Inner d hL2 I u v = gluedL2Inner d hL2 I v u := by
  unfold gluedL2Inner
  rw [I.symm, d.inner_symm]

private theorem gluedL2NormSq_nonneg {T : FloerTarget} {p q r : FloerEnd T} {k : ℕ} {δ : ℝ}
    {m₁ : FloerModelledDatum T p q k δ} {m₂ : FloerModelledDatum T q r k δ}
    (d : FloerGluingDiagram m₁ m₂) (hL2 : d.L2Sub = ⊤) {n : ℕ}
    (I : AuxInnerProduct n) (v : Aux n × d.glued.W) :
    0 ≤ gluedL2NormSq d hL2 I v :=
  add_nonneg (I.nonneg v.1) (d.inner_nonneg _)

private theorem gluedL2Inner_sub_left {T : FloerTarget} {p q r : FloerEnd T} {k : ℕ} {δ : ℝ}
    {m₁ : FloerModelledDatum T p q k δ} {m₂ : FloerModelledDatum T q r k δ}
    (d : FloerGluingDiagram m₁ m₂) (hL2 : d.L2Sub = ⊤) {n : ℕ}
    (I : AuxInnerProduct n) (u w v : Aux n × d.glued.W) :
    gluedL2Inner d hL2 I (u - w) v =
      gluedL2Inner d hL2 I u v - gluedL2Inner d hL2 I w v := by
  unfold gluedL2Inner
  have hsub : (⟨(u - w).2, hL2.symm ▸ Submodule.mem_top⟩ : ↥d.L2Sub) =
      ⟨u.2, hL2.symm ▸ Submodule.mem_top⟩ - ⟨w.2, hL2.symm ▸ Submodule.mem_top⟩ :=
    Subtype.ext rfl
  rw [hsub, Prod.fst_sub, map_sub, LinearMap.sub_apply, map_sub, LinearMap.sub_apply]
  ring

private theorem gluedL2Inner_sub_right {T : FloerTarget} {p q r : FloerEnd T} {k : ℕ} {δ : ℝ}
    {m₁ : FloerModelledDatum T p q k δ} {m₂ : FloerModelledDatum T q r k δ}
    (d : FloerGluingDiagram m₁ m₂) (hL2 : d.L2Sub = ⊤) {n : ℕ}
    (I : AuxInnerProduct n) (u v w : Aux n × d.glued.W) :
    gluedL2Inner d hL2 I u (v - w) =
      gluedL2Inner d hL2 I u v - gluedL2Inner d hL2 I u w := by
  rw [gluedL2Inner_symm, gluedL2Inner_sub_left, gluedL2Inner_symm d hL2 I v u,
    gluedL2Inner_symm d hL2 I w u]

private theorem gluedL2NormSq_sub {T : FloerTarget} {p q r : FloerEnd T} {k : ℕ} {δ : ℝ}
    {m₁ : FloerModelledDatum T p q k δ} {m₂ : FloerModelledDatum T q r k δ}
    (d : FloerGluingDiagram m₁ m₂) (hL2 : d.L2Sub = ⊤) {n : ℕ}
    (I : AuxInnerProduct n) (u z : Aux n × d.glued.W) :
    gluedL2NormSq d hL2 I (u - z) =
      gluedL2NormSq d hL2 I u - 2 * gluedL2Inner d hL2 I u z + gluedL2NormSq d hL2 I z := by
  unfold gluedL2NormSq
  rw [gluedL2Inner_sub_left, gluedL2Inner_sub_right, gluedL2Inner_sub_right,
    gluedL2Inner_symm d hL2 I z u]
  ring

private theorem finrank_stabilizedKernel {W Y : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (D : W →L[ℝ] Y) (hD : fredholmCondition D)
    {n : ℕ} (L : Aux n →ₗ[ℝ] Y) (hs : Function.Surjective (stabilizedValue D L)) :
    (Module.finrank ℝ (stabilizedKernel D L) : ℤ) = operatorIndex D + (n : ℤ) := by
  letI : FiniteDimensional ℝ (operatorKernel D) := hD.2.1
  letI : FiniteDimensional ℝ (operatorCokernel D) := hD.2.2
  letI : FiniteDimensional ℝ (stabilizedKernel D L) := stabilized_finite D L hD
  let s := DetFrame.liftOfSurj (projectImage D L) (fun ⟨y, x, hx⟩ => ⟨x, Subtype.ext hx⟩)
  have hker : Module.finrank ℝ (stabilizedKernel D L) =
      Module.finrank ℝ (stabilizationImage D L) + Module.finrank ℝ (operatorKernel D) := by
    letI : Module.Free ℝ (stabilizationImage D L) := Module.Free.of_divisionRing ℝ _
    letI : Module.Free ℝ (operatorKernel D) := Module.Free.of_divisionRing ℝ _
    rw [← (kernelSplit D L s).finrank_eq, Module.finrank_prod]
  have himg : Module.finrank ℝ (stabilizationImage D L) + Module.finrank ℝ (operatorCokernel D) =
      n := by
    simpa [Aux, Module.finrank_fin_fun] using image_dimension D L hD hs
  unfold operatorIndex
  dsimp only [operatorKernel, operatorCokernel] at hker himg
  omega

private noncomputable def projectedPreglueMap {T : FloerTarget} {p q r : FloerEnd T}
    {k : ℕ} {δ : ℝ} {m₁ : FloerModelledDatum T p q k δ} {m₂ : FloerModelledDatum T q r k δ}
    (d : FloerGluingDiagram m₁ m₂) (S : FloerStabilization d) :
    (stabilizedKernel m₁.op S.L₁ × stabilizedKernel m₂.op S.L₂) →ₗ[ℝ]
      stabilizedKernel d.glued.op S.L₃ where
  toFun x := ⟨S.proj (d.preglueKernel S.e S.L₁ S.L₂ x), S.proj_mem x⟩
  map_add' x y := by
    apply Subtype.ext
    change S.proj (d.preglueKernel S.e S.L₁ S.L₂ (x + y)) =
      S.proj (d.preglueKernel S.e S.L₁ S.L₂ x) + S.proj (d.preglueKernel S.e S.L₁ S.L₂ y)
    rw [← map_add]
    congr 1
    apply Prod.ext
    · change S.e.toLinearMap ((x.1.val.1 + y.1.val.1), (x.2.val.1 + y.2.val.1)) =
        S.e.toLinearMap (x.1.val.1, x.2.val.1) + S.e.toLinearMap (y.1.val.1, y.2.val.1)
      rw [← map_add]; rfl
    · change d.preglue ((x.1.val.2 + y.1.val.2), (x.2.val.2 + y.2.val.2)) =
        d.preglue (x.1.val.2, x.2.val.2) + d.preglue (y.1.val.2, y.2.val.2)
      rw [← map_add]; rfl
  map_smul' r x := by
    apply Subtype.ext
    change S.proj (d.preglueKernel S.e S.L₁ S.L₂ (r • x)) =
      r • S.proj (d.preglueKernel S.e S.L₁ S.L₂ x)
    rw [← map_smul]
    congr 1
    apply Prod.ext
    · change S.e.toLinearMap (r • x.1.val.1, r • x.2.val.1) =
        r • S.e.toLinearMap (x.1.val.1, x.2.val.1)
      rw [← map_smul]; rfl
    · change d.preglue (r • x.1.val.2, r • x.2.val.2) =
        r • d.preglue (x.1.val.2, x.2.val.2)
      rw [← map_smul]; rfl

theorem proved : FloerGluingLinear := by
  intro T p q r k δ m₁ m₂ hm A C₁ C₂ I
  obtain ⟨c, L₃_min, hc, hLow⟩ := L2Lower.proved m₁ m₂ hm A C₁ C₂ I
  obtain ⟨L₂_min, hSurjApprox⟩ := Surj.proved m₁ m₂ hm A C₁ C₂ I (c / 2) (half_pos hc)
  obtain ⟨L₁_min, hBuild⟩ := Stab.proved m₁ m₂ hm A C₁ C₂ I
  refine ⟨max L₁_min (max L₂_min L₃_min), fun L d hpre hL2 hL => ?_⟩
  have hL1 : L₁_min ≤ L := le_trans (le_max_left _ _) hL
  have hL2' : L₂_min ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hL
  have hL3' : L₃_min ≤ L := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hL
  obtain ⟨L₃, e, proj, hIsStab, hproj_mem, hproj_ortho⟩ := hBuild L d hpre hL2 hL1
  obtain ⟨hsurj₃, happrox⟩ := hSurjApprox L d hpre hL2 hL2' L₃ e hIsStab
  let S : FloerStabilization d :=
    { n₁ := C₁.n
      n₂ := C₂.n
      L₁ := C₁.L
      L₂ := C₂.L
      L₃ := L₃
      surj₁ := C₁.surj
      surj₂ := C₂.surj
      surj₃ := hsurj₃
      away₁ := C₁.away
      away₂ := C₂.away
      away₃ := hIsStab.1
      e := e
      e_apply := hIsStab.2.1
      Λ_glued := hIsStab.2.2
      innerF := I.inner
      innerF_symm := I.symm
      innerF_nonneg := I.nonneg
      innerF_pos := I.pos
      kernel_le := fun _ _ => hL2.symm ▸ Submodule.mem_top
      proj := proj
      proj_mem := fun x => hproj_mem _
      proj_ortho := fun x z => hproj_ortho (d.preglueKernel e C₁.L C₂.L x) z }
  have hMatch : S.Matches C₁ C₂ I := ⟨rfl, rfl, HEq.rfl, HEq.rfl, HEq.rfl⟩
  let φ := projectedPreglueMap d S
  have hinj : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    have hproj0 : proj (d.preglueKernel e C₁.L C₂.L x) = 0 := congrArg Subtype.val hx
    obtain ⟨z, hz⟩ := happrox x
    have hortho : gluedL2Inner d hL2 I (d.preglueKernel e C₁.L C₂.L x) z.val = 0 := by
      have ho := hproj_ortho (d.preglueKernel e C₁.L C₂.L x) z
      rw [hproj0, sub_zero] at ho
      exact ho
    have hpyth : gluedL2NormSq d hL2 I (d.preglueKernel e C₁.L C₂.L x) ≤
        gluedL2NormSq d hL2 I (d.preglueKernel e C₁.L C₂.L x - z.val) := by
      rw [gluedL2NormSq_sub, hortho]
      have hz_nn := gluedL2NormSq_nonneg d hL2 I z.val
      linarith
    have hlow := hLow L d hpre hL2 hL3' e hIsStab.2.1 x
    have hsq : c * ‖x‖ ^ 2 ≤ (c / 2) * ‖x‖ ^ 2 := le_trans hlow (le_trans hpyth hz)
    have hnx0 : ‖x‖ ^ 2 ≤ 0 := by nlinarith
    have hnx : ‖x‖ = 0 := by
      have := sq_nonneg ‖x‖
      nlinarith
    exact norm_eq_zero.mp hnx
  haveI : FiniteDimensional ℝ (stabilizedKernel m₁.op S.L₁) :=
    stabilized_finite m₁.op S.L₁ m₁.fredholm
  haveI : FiniteDimensional ℝ (stabilizedKernel m₂.op S.L₂) :=
    stabilized_finite m₂.op S.L₂ m₂.fredholm
  haveI : FiniteDimensional ℝ (stabilizedKernel d.glued.op S.L₃) :=
    stabilized_finite d.glued.op S.L₃ d.glued.fredholm
  have hfin : Module.finrank ℝ (stabilizedKernel m₁.op S.L₁ × stabilizedKernel m₂.op S.L₂) =
      Module.finrank ℝ (stabilizedKernel d.glued.op S.L₃) := by
    have h1 := finrank_stabilizedKernel m₁.op m₁.fredholm S.L₁ S.surj₁
    have h2 := finrank_stabilizedKernel m₂.op m₂.fredholm S.L₂ S.surj₂
    have h3 := finrank_stabilizedKernel d.glued.op d.glued.fredholm S.L₃ S.surj₃
    have hind := IndexAdd.proved m₁ m₂ d.glued hm d.gluedClass
    letI : Module.Free ℝ (stabilizedKernel m₁.op S.L₁) := Module.Free.of_divisionRing ℝ _
    letI : Module.Free ℝ (stabilizedKernel m₂.op S.L₂) := Module.Free.of_divisionRing ℝ _
    rw [Module.finrank_prod]
    have hcast : ((Module.finrank ℝ (stabilizedKernel m₁.op S.L₁) +
        Module.finrank ℝ (stabilizedKernel m₂.op S.L₂) : ℕ) : ℤ) =
        (Module.finrank ℝ (stabilizedKernel d.glued.op S.L₃) : ℤ) := by
      push_cast
      change (Module.finrank ℝ (stabilizedKernel m₁.op S.L₁) : ℤ) +
          (Module.finrank ℝ (stabilizedKernel m₂.op S.L₂) : ℤ) =
          (Module.finrank ℝ (stabilizedKernel d.glued.op S.L₃) : ℤ)
      omega
    exact Int.ofNat.inj hcast
  have hbij : Function.Bijective φ :=
    ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mp hinj⟩
  exact ⟨S, LinearEquiv.ofBijective φ hbij, hMatch, fun _ => rfl⟩

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Linear

end

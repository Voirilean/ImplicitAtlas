import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.PathDeform.Family.Kers.Family
noncomputable section
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 100000
namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.PathDeform.Family.Kers

open Set Filter Topology MeasureTheory
open ImplicitAtlas.Full.EL ImplicitAtlas.Full.EL.FamilyDet ImplicitAtlas.Full.AN
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerModels
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.PathIndependence.UnitaryLoop.UnitaryReplacement.SameStage
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Model
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.Coherence
open scoped Manifold

open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap

attribute [local instance] FloerDataFamily.normedWs FloerDataFamily.spaceWs
  FloerDataFamily.normedYs FloerDataFamily.spaceYs
variable {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ : ℝ}
  {m n : FloerModelledDatum T p q k δ} {t : FloerTransport m n}

open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Associativity.TripleLinear
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.DeterminantFamily.Correction
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Index

open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.PathDeform.Family.L3
open ImplicitAtlas.Full.EL.FloerGluingAssoc
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Preglue
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.Neck
  (floerMetric_nonneg' floerMetric_add_sq_le)

open Local

private theorem apply_auxCast_heq {Y : Type} [AddCommGroup Y] [Module ℝ Y] {n m : ℕ}
    (h : n = m) {f : Aux n →ₗ[ℝ] Y} {f' : Aux m →ₗ[ℝ] Y} (hf : HEq f f') (a : Aux n) :
    f a = f' (auxCast h a) := by
  subst m; cases eq_of_heq hf; rfl

private theorem apply_auxInner_heq {n m : ℕ} (h : n = m)
    {I₁ : Aux n →ₗ[ℝ] Aux n →ₗ[ℝ] ℝ} {I₂ : Aux m →ₗ[ℝ] Aux m →ₗ[ℝ] ℝ}
    (hI : HEq I₁ I₂) (a b : Aux n) :
    I₁ a b = I₂ (auxCast h a) (auxCast h b) := by
  subst m; cases eq_of_heq hI; rfl

private theorem auxCast_join {n₁ n₂ m₁ m₂ : ℕ} (h₁ : n₁ = m₁) (h₂ : n₂ = m₂)
    (e : (Aux n₁ × Aux n₂) ≃ₗ[ℝ] Aux (n₁ + n₂))
    (he : ∀ a₁ a₂ i, e.toLinearMap (a₁, a₂) i = Fin.addCases a₁ a₂ i)
    (a₁ : Aux n₁) (a₂ : Aux n₂) :
    auxCast (congrArg₂ (· + ·) h₁ h₂) (e (a₁, a₂)) =
      auxJoinEquiv m₁ m₂ (auxCast h₁ a₁, auxCast h₂ a₂) := by
  subst h₁; subst h₂
  ext i
  exact he a₁ a₂ i
private theorem auxCast_trans {n₁ n₂ n₃ : ℕ} (h₁ : n₁ = n₂) (h₂ : n₂ = n₃) (a : Aux n₁) :
    auxCast h₂ (auxCast h₁ a) = auxCast (h₁.trans h₂) a := by
  subst h₁; subst h₂; rfl

theorem stdAuxInnerProduct_heq {n m : ℕ} (h : n = m) :
    HEq (ImplicitAtlas.Full.EL.stdAuxInnerProduct n).inner (ImplicitAtlas.Full.EL.stdAuxInnerProduct m).inner := by
  subst h; exact HEq.rfl

theorem match_aux {Y Z : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] {a b e : ℕ}
    {A : Aux a →ₗ[ℝ] Y} {B : Aux b →ₗ[ℝ] Y} {V : Aux e →L[ℝ] Z} {E : Y ≃L[ℝ] Z}
    (h : a = b) (h' : b = e) (hAB : HEq A B)
    (hV : ∀ x : Aux b, V (auxCast h' x) = E (B x)) (x : Aux a) :
    V (auxCast (h.trans h') x) = E (A x) := by
  rw [← auxCast_trans h h',hV,apply_auxCast_heq h hAB]

section
variable {W Y : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {a e : ℕ}

def entryEquiv (D : FloerModelledDatum T p q k δ) (M : Aux a →ₗ[ℝ] D.Y)
    (ent : D.W ≃L[ℝ] W) (ex : D.Y ≃L[ℝ] Y)
    (A : W →L[ℝ] Y) (B : Aux e →L[ℝ] Y) (h : a = e)
    (hA : A = conjugated D.op ent ex)
    (hB : ∀ x, B (auxCast h x) = ex (M x)) :
    stabilizedKernel D.op M ≃ₗ[ℝ] stabilizedKernel A B.toLinearMap := by
  let E := (auxCast h).prodCongr ent.toLinearEquiv
  have he (x : Aux a × D.W) :
      stabilizedValue A B.toLinearMap (E x) = ex (stabilizedValue D.op M x) := by
    rw [hA]
    change B (auxCast h x.1) + ex (D.op (ent.symm (ent x.2))) = ex (M x.1 + D.op x.2)
    rw [hB,ent.symm_apply_apply,map_add]
  let f : stabilizedKernel D.op M →ₗ[ℝ] stabilizedKernel A B.toLinearMap :=
    { toFun := fun x => ⟨E x.1,by
        change stabilizedValue A B.toLinearMap (E x.1) = 0
        rw [he,show stabilizedValue D.op M x.1 = 0 from x.2,map_zero]⟩
      map_add' := fun x y => Subtype.ext (map_add E x.1 y.1)
      map_smul' := fun r x => Subtype.ext (_root_.map_smul E r x.1) }
  apply LinearEquiv.ofBijective f
  constructor
  · intro x y hxy
    exact Subtype.ext (E.injective (congrArg Subtype.val hxy))
  · intro y
    refine ⟨⟨E.symm y.1,?_⟩,Subtype.ext (E.apply_symm_apply y.1)⟩
    change stabilizedValue D.op M (E.symm y.1) = 0
    apply ex.injective
    rw [← he,E.apply_symm_apply,map_zero]
    exact y.2

end

theorem endpoint_pair {M : FloerModelledDatum T p q k δ}
    {s : unitInterval}
    (F : FloerDataFamily m n t.W t.Y t.entry t.exit t.entry' t.exit' (fun s => (t.path s).1))
    (ent : M.W ≃L[ℝ] t.W)
    (hr : ∀ w ξ, M.src.rel w ξ → (F.src s).rel (F.Φ s (ent w)) ξ)
    (hm : (F.stage s).map = M.stage.map)
    (hp : (F.stage s).path = M.stage.path)
    (u v : M.W) (ξ ζ : PlaneCoord → T.E) (hu : M.src.rel u ξ) (hv : M.src.rel v ζ) :
    l2InnerVal (datum t F s) (F.Φ s (ent u)) (F.Φ s (ent v)) =
      ∫ y in fundStrip, M.stage.includeData.1.raw.floerMetric (y 1) (floerPoint M.stage.map y)
        (ξ y) (ζ y) := by
  rw [l2InnerVal_eq _ _ _ _ _ (hr _ _ hu) (hr _ _ hv)]
  refine setIntegral_congr_fun measurableSet_fundStrip fun y _ => ?_
  change T.σ.omega (floerPoint (F.stage s).map y) (ξ y)
    (((F.stage s).path.J (y 1)).endo (floerPoint (F.stage s).map y) (ζ y)) =
    T.σ.omega (floerPoint M.stage.map y) (ξ y)
    ((M.stage.path.J (y 1)).endo (floerPoint M.stage.map y) (ζ y))
  rw [hm,hp]

variable {r : FloerEnd T}
variable {m₁ m₁' : FloerModelledDatum T p q k δ}
  {m₂ m₂' : FloerModelledDatum T q r k δ}
  (g : FloerPathDeformGeom m₁ m₁' m₂ m₂')
  (U₁ : UniformCompactStab g.t₁ g.F₁)
  (U₂ : UniformCompactStab g.t₂ g.F₂)

open ImplicitAtlas.Full.EL.FloerGluingAssoc
variable {L : ℝ}
    {d₀ : FloerGluingDiagram m₁ m₂} {d₁ : FloerGluingDiagram m₁' m₂'}
    {t₃ : FloerTransport d₀.glued d₁.glued}
    (F₃ : FloerDataFamily d₀.glued d₁.glued t₃.W t₃.Y t₃.entry t₃.exit t₃.entry' t₃.exit'
      (fun s => (t₃.path s).1))

 
variable (H : FloerPathDeformL3Data g U₁ U₂ L d₀ d₁ t₃ F₃)
    {P : ∀ s, g.F₁.Ws s × g.F₂.Ws s →L[ℝ] F₃.Ws s}
    {G : unitInterval → ((Aux U₁.n × g.t₁.W) × (Aux U₂.n × g.t₂.W) →L[ℝ] Aux (U₁.n+U₂.n) × t₃.W)}

def OrthogonalAt (P : ∀ s, g.F₁.Ws s × g.F₂.Ws s →L[ℝ] F₃.Ws s)
    (G : unitInterval → ((Aux U₁.n × g.t₁.W) × (Aux U₂.n × g.t₂.W) →L[ℝ] Aux (U₁.n+U₂.n) × t₃.W))
    (s : unitInterval) : Prop :=
    ∀ x z, stabilized g.t₁ (fun _ => U₁.L) s x = 0 →
      stabilized g.t₂ (fun _ => U₂.L) s z = 0 →
      ∀ v, stabilized t₃ H.L₃ s v = 0 →
      actualForm F₃ (U₁.n+U₂.n) s (rawGlue g U₁ U₂ F₃ P s (x,z) - G s (x,z)) v = 0

theorem endpoint_identification (s : unitInterval) (hP : IsNarrow g F₃ L P)
    (hG : ∀ a, stabilized t₃ H.L₃ s (G s a) = 0) (ho : OrthogonalAt g U₁ U₂ F₃ H P G s)
    {M : FloerModelledDatum T p q k δ} {N : FloerModelledDatum T q r k δ}
    {d : FloerGluingDiagram M N} {S : FloerStabilization d}
    {κ : (stabilizedKernel M.op S.L₁ × stabilizedKernel N.op S.L₂) ≃ₗ[ℝ]
      stabilizedKernel d.glued.op S.L₃}
    (hd : d.IsPregluing g.A L) (hκ : S.Glued κ)
    (hx : S.n₁ = U₁.n) (hz : S.n₂ = U₂.n)
    (hI : HEq S.innerF (ImplicitAtlas.Full.EL.stdAuxInnerProduct (U₁.n+U₂.n)).inner)
    (e₁ : M.W ≃L[ℝ] g.t₁.W) (e₂ : N.W ≃L[ℝ] g.t₂.W) (e₃ : d.glued.W ≃L[ℝ] t₃.W)
    (f₁ : M.Y ≃L[ℝ] g.t₁.Y) (f₂ : N.Y ≃L[ℝ] g.t₂.Y) (f₃ : d.glued.Y ≃L[ℝ] t₃.Y)
    (a₁ : (g.t₁.path s).1 = conjugated M.op e₁ f₁)
    (a₂ : (g.t₂.path s).1 = conjugated N.op e₂ f₂)
    (a₃ : (t₃.path s).1 = conjugated d.glued.op e₃ f₃)
    (b₁ : ∀ x, U₁.L (auxCast hx x) = f₁ (S.L₁ x))
    (b₂ : ∀ x, U₂.L (auxCast hz x) = f₂ (S.L₂ x))
    (b₃ : ∀ x, H.L₃ s (auxCast (congrArg₂ (· + ·) hx hz) x) = f₃ (S.L₃ x))
    (r₁ : ∀ w ξ, M.src.rel w ξ → (g.F₁.src s).rel (g.F₁.Φ s (e₁ w)) ξ)
    (r₂ : ∀ w ξ, N.src.rel w ξ → (g.F₂.src s).rel (g.F₂.Φ s (e₂ w)) ξ)
    (r₃ : ∀ w ξ, d.glued.src.rel w ξ → (F₃.src s).rel (F₃.Φ s (e₃ w)) ξ)
    (hm : (F₃.stage s).map = d.glued.stage.map)
    (hp : (F₃.stage s).path = d.glued.stage.path)
    (x : stabilizedKernel M.op S.L₁) (z : stabilizedKernel N.op S.L₂) :
    G s ((auxCast hx x.1.1,e₁ x.1.2),(auxCast hz z.1.1,e₂ z.1.2)) =
      (auxCast (congrArg₂ (· + ·) hx hz) (κ (x,z)).1.1,e₃ (κ (x,z)).1.2) := by
  let E₁ := entryEquiv M S.L₁ e₁ f₁ _ _ hx a₁ b₁
  let E₂ := entryEquiv N S.L₂ e₂ f₂ _ _ hz a₂ b₂
  let h := congrArg₂ (· + ·) hx hz
  let E₃ := entryEquiv d.glued S.L₃ e₃ f₃ _ _ h a₃ b₃
  let E := (auxCast h).prodCongr e₃.toLinearEquiv
  let y := ((E₁ x).1,(E₂ z).1)
  let u := d.preglueKernel S.e S.L₁ S.L₂ (x,z)
  let w := (κ (x,z)).1
  have hraw : rawGlue g U₁ U₂ F₃ P s y = E u := by
    refine Prod.ext (auxCast_join hx hz S.e S.e_apply x.1.1 z.1.1).symm ?_
    obtain ⟨ξ,hξ⟩ := M.src.isRealization.exists_rep x.1.2
    obtain ⟨ζ,hζ⟩ := N.src.isRealization.exists_rep z.1.2
    obtain ⟨σ,hσ,hσ'⟩ := d.preglue_rep _ _ _ _ hξ hζ
    change (F₃.Φ s).symm (P s (g.F₁.Φ s (e₁ x.1.2),g.F₂.Φ s (e₂ z.1.2))) =
      e₃ (d.preglue (x.1.2,z.1.2))
    apply (F₃.Φ s).injective
    rw [ContinuousLinearEquiv.apply_symm_apply]
    apply (F₃.src s).rel_injective (hP s _ _ _ _ (r₁ _ _ hξ) (r₂ _ _ hζ))
    apply sourceModel_rel_of_ae _ (r₃ _ _ hσ)
    have heq : (fun y => floerCut (y 1) • ξ (y + d.shift) +
        floerCut (-(y 1)) • ζ (y - d.shift)) = narrow true L ξ + narrow false L ζ := by
      funext y
      have he : y + d.shift = y - axial true L := by
        rw [hd.1]; ext i; fin_cases i <;> simp [axial,orient,sub_eq_add_neg]
      rw [he,hd.1]
      rfl
    rw [← heq]
    exact hσ'
  have hinner (v : stabilizedKernel d.glued.op S.L₃) :
      actualForm F₃ _ s (E u - E w) (E v.1) = 0 := by
    have hw : w = S.proj u := hκ (x,z)
    rw [← map_sub,actualForm_eq]
    change (ImplicitAtlas.Full.EL.stdAuxInnerProduct (U₁.n+U₂.n)).inner (auxCast h (u.1-w.1))
      (auxCast h v.1.1) + l2InnerVal (datum t₃ F₃ s) (F₃.Φ s (e₃ (u.2-w.2)))
        (F₃.Φ s (e₃ v.1.2)) = 0
    rw [← apply_auxInner_heq h hI,hw]
    obtain ⟨ξ,hξ⟩ := d.glued.src.isRealization.exists_rep (u.2 - (S.proj u).2)
    obtain ⟨ζ,hζ⟩ := d.glued.src.isRealization.exists_rep v.1.2
    have hu : u.2 - (S.proj u).2 ∈ d.L2Sub :=
      d.L2Sub.sub_mem (d.range_preglue_le (LinearMap.mem_range.mpr ⟨_,rfl⟩))
        (S.kernel_le _ (S.proj_mem (x,z)))
    rw [endpoint_pair F₃ e₃ r₃ hm hp _ _ _ _ hξ hζ,
      ← (d.inner_l2 _ _ _ _ hu (S.kernel_le _ v.2) hξ hζ).2]
    exact S.proj_ortho (x,z) v
  change G s y = E w
  have hk : stabilized t₃ H.L₃ s (G s y - E w) = 0 := by
    rw [map_sub,hG,show stabilized t₃ H.L₃ s (E w) = 0 from (E₃ (κ (x,z))).2,sub_self]
  obtain ⟨v,hv⟩ := E₃.surjective ⟨G s y - E w,hk⟩
  have hv' : E v.1 = G s y - E w := congrArg Subtype.val hv
  have h₁ := hinner v
  rw [hv'] at h₁
  have h₂ : actualForm F₃ _ s (rawGlue g U₁ U₂ F₃ P s y - G s y) (G s y - E w) = 0 :=
    ho _ _ (E₁ x).2 (E₂ z).2 _ hk
  rw [hraw] at h₂
  apply sub_eq_zero.mp
  apply (actualForm_pos F₃ _ s _).mp
  have he : G s y - E w = (E u - E w) - (E u - G s y) := by abel
  conv_lhs => arg 1; rw [he]
  rw [map_sub, ContinuousLinearMap.sub_apply,h₁,h₂,sub_self]

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.PathDeform.Family.Kers
end

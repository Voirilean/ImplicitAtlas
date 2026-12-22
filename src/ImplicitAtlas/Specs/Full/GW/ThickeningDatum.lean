import ImplicitAtlas.Impl.Full.GW.ThickeningDatum.Geometry

/-!
# Gromov–Witten thickening data
Pardon, Definitions 9.2.1 and 9.2.2, p.96. The ambient DM atlas and
tame target are fixed before choosing any of the six entries.
-/
noncomputable section
open scoped Manifold ContDiff
namespace ImplicitAtlas.Full.GW
open DM

variable {g n r : ℕ}
namespace ThickeningFamily
variable (P : ThickeningFamily g n r)

/-- γ acts on the whole pullback family. Differentiating its square over
the action on M maps the vertical kernel to the vertical kernel. -/
theorem action_deriv (γ : P.Γ) (z : P.C) (v : TangentSpace 𝓘(ℝ, TotalModel g (n+r)) z) :
    let IB := 𝓘(ℝ, BaseModel g (n+r))
    let IC := 𝓘(ℝ, TotalModel g (n+r))
    mfderiv IC IB P.F.proj (γ • z) (mfderiv IC IC (fun c : P.C => γ • c) z v) =
      mfderiv IB IB (fun b : P.M => γ • b) (P.F.proj z) (mfderiv IC IB P.F.proj z v) := by
  let IB := 𝓘(ℝ, BaseModel g (n+r))
  let IC := 𝓘(ℝ, TotalModel g (n+r))
  let a := fun c : P.C => γ • c
  let b := fun m : P.M => γ • m
  have h : P.F.proj ∘ a = b ∘ P.F.proj := funext (P.equivariant γ)
  have hP : MDifferentiable IC IB P.F.proj := P.geom.projection.mdifferentiable (by simp)
  have ha : MDifferentiable IC IC a := (P.actC γ).mdifferentiable (by simp)
  have hb : MDifferentiable IB IB b := (P.actM γ).mdifferentiable (by simp)
  have h₁ := mfderiv_comp z (hP (a z)) (ha z)
  have h₂ := mfderiv_comp z (hb (P.F.proj z)) (hP z)
  have h₃ := congrArg (fun f : P.C → P.M => (mfderiv IC IB f z v : BaseModel g (n+r))) h
  dsimp only at h₃
  rw [h₁,h₂] at h₃
  exact h₃

def actVertical (γ : P.Γ) (z : P.C) (v : P.vertical z) : P.vertical (γ • z) :=
  ⟨mfderiv 𝓘(ℝ, TotalModel g (n+r)) 𝓘(ℝ, TotalModel g (n+r)) (fun c : P.C => γ • c) z v.val,
   by
     change mfderiv 𝓘(ℝ, TotalModel g (n+r)) 𝓘(ℝ, BaseModel g (n+r)) P.F.proj (γ • z)
       (mfderiv _ _ _ _ v.val) = 0
     have hv : mfderiv 𝓘(ℝ, TotalModel g (n+r)) 𝓘(ℝ, BaseModel g (n+r)) P.F.proj z v.val = 0 :=
       v.property
     exact (P.action_deriv γ z v.val).trans (by rw [hv,map_zero])⟩

/-- The smooth locus is invariant because the differential downstairs
has an inverse, given by the derivative of the inverse action. -/
theorem act_regular (γ : P.Γ) (z : P.C) (h : z ∈ P.regular) : γ • z ∈ P.regular := by
  let IB := 𝓘(ℝ, BaseModel g (n+r))
  letI := P.geom.base
  let a := fun b : P.M => γ • b
  let a' := fun b : P.M => γ⁻¹ • b
  have ha : MDifferentiable IB IB a := (P.actM γ).mdifferentiable (by simp)
  have ha' : MDifferentiable IB IB a' := (P.actM γ⁻¹).mdifferentiable (by simp)
  have hs : Function.Surjective (mfderiv IB IB a (P.F.proj z)) := by
    let b := a (P.F.proj z)
    have he : a ∘ a' = id := funext fun x => smul_inv_smul γ x
    have h₁ := mfderiv_comp b (ha (a' b)) (ha' b)
    have hd : Function.Surjective (mfderiv IB IB (a ∘ a') b) := by
      rw [he,mfderiv_id]
      exact Function.surjective_id
    rw [h₁] at hd
    have he' : a' b = P.F.proj z := inv_smul_smul γ _
    have hx : Function.Surjective (mfderiv IB IB a (a' b)) := by
      intro w
      obtain ⟨u,hu⟩ := hd w
      exact ⟨_,hu⟩
    rwa [he'] at hx
  intro w
  obtain ⟨u,hu⟩ := hs w
  obtain ⟨v,hv⟩ := h u
  exact ⟨_, (P.action_deriv γ z v).trans (by rw [hv]; exact hu)⟩

/-- No free moving points are parameters of the perturbation in 9.2.1.
Here 0 counts such parameters, not the number of labels of the fibre. -/
def atRegular (z : P.C) (hz : z ∈ P.regular) :
    {p : (Fin 0 → P.C) × P.C // P.F.InFibreProduct
      𝓘(ℝ, BaseModel g (n+r)) 𝓘(ℝ, TotalModel g (n+r)) p.1 p.2} :=
  ⟨(Fin.elim0,z),hz,fun i => Fin.elim0 i⟩

end ThickeningFamily

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {X : Type} [TopologicalSpace X] [ChartedSpace V X] {W : ClosedSymplectic V X}

/-- Def. 9.2.1(v). The real module is obtained by restriction of scalars.
The scalar tower identifies this action with the one used in (vi). -/
structure ObstructionModule (Γ : Type) [Group Γ] where
  E : Type
  [add : AddCommGroup E]
  [real : Module ℝ E]
  [module : Module (MonoidAlgebra ℝ Γ) E]
  [tower : IsScalarTower ℝ (MonoidAlgebra ℝ Γ) E]
  finite : Module.Finite (MonoidAlgebra ℝ Γ) E

attribute [instance] ObstructionModule.add ObstructionModule.real ObstructionModule.module
  ObstructionModule.tower

namespace ObstructionModule
variable {Γ : Type} [Group Γ] (B : ObstructionModule Γ)

def act (γ : Γ) (e : B.E) : B.E := MonoidAlgebra.of ℝ Γ γ • e

@[simp] theorem act_one (e : B.E) : B.act 1 e = e := by simp only [act,map_one,one_smul]

theorem act_mul (γ δ : Γ) (e : B.E) : B.act (γ * δ) e = B.act γ (B.act δ e) := by
  simp only [act,map_mul,mul_smul]

end ObstructionModule

/-- Def. 9.2.1(vi). The AN field value is real linear in e and a smooth
vertical covector in (z,x). Its anti-linearity uses the actual vertical j
and J on X. Support is disjoint from both singular and marked loci. -/
structure EquivariantPerturbation (P : ThickeningFamily g n r)
    (J : TameJ W) (B : ObstructionModule P.Γ) where
  form : AN.NodalPerturbation P.geom J.ac 0 B.E
  away : ∃ U : Set P.C, IsOpen U ∧ P.regularᶜ ∪ P.markedLocus ⊆ U ∧
    ∀ e z (hz : z ∈ P.regular), z ∈ U → ∀ x, form.value e (P.atRegular z hz) x = 0
  equivariant : ∀ (γ : P.Γ) e z (hz : z ∈ P.regular) x (v : P.vertical z),
    form.value (B.act γ e) (P.atRegular (γ • z) (P.act_regular γ z hz)) x (P.actVertical γ z v) =
      form.value e (P.atRegular z hz) x v

/-- The shared DM atlas is input to the *definition* of one index.
Neither compactness nor the existence of such an atlas is a field of an index. -/
structure ThickeningAtlas where
  charts : CurveCharts
  covers : ∀ g k (h : stableRange g k) x, x ∈ Set.range (charts g k h x).base
  compatible : ∀ g k (h : stableRange g k) x y, (charts g k h x).compatible (charts g k h y)

theorem atlas_of_curveFamilies (h : CurveFamilies) : Nonempty ThickeningAtlas := by
  obtain ⟨_,_,A,hA,_⟩ := h
  exact ⟨⟨A, fun g k r x => ((hA g k r).1.2.2.2.2.2.1 x).1,
    fun g k r => (hA g k r).1.2.2.2.2.2.2.1⟩⟩

/-- Def. 9.2.1, including the lift of Γ and the actual (unquotiented)
fibres in footnotes 31 and 32. -/
structure ThickeningDatum (g n : ℕ) (atlas : ThickeningAtlas)
    (J : TameJ W) where
  D : IncidenceDivisor V X
  r : ℕ
  range_ok : markedRange g n r
  family : ThickeningFamily g n r
  presentation : family.openPresentation (atlas.charts g (n+r) (markedRange_iff.mp range_ok))
  obstruction : ObstructionModule family.Γ
  perturbation : EquivariantPerturbation family J obstruction

namespace ThickeningDatum
variable {atlas : ThickeningAtlas} {J : TameJ W}
  (α : ThickeningDatum g n atlas J)

/-- The six entries, unpacked for use in (9.2.1). -/
abbrev Γ := α.family.Γ
abbrev M := α.family.M
abbrev C := α.family.C
abbrev E := α.obstruction.E
abbrev lam := α.perturbation.form.value

/-- The smooth-map requirement includes node matching by descent. -/
def incident (A : MarkedCurve g n) (u : A.curve.C → X) : Prop :=
  MeetsExactly α.D A u α.r

theorem intersections (A : MarkedCurve g n) (u : A.curve.C → X) (h : α.incident A u) :
    (u ⁻¹' α.D.carrier).ncard = α.r := by
  obtain ⟨e⟩ := ((meetsExactly_iff _ _ _ _).mp h).2
  exact (Nat.card_congr e).trans (by rw [Nat.card_eq_fintype_card,Fintype.card_fin])

/-- The additional points have an ordering only for the purpose of
constructing one representative in the unordered moduli problem. -/
def extra {A : MarkedCurve g n} {u : A.curve.C → X}
    (e : ↥(u ⁻¹' α.D.carrier) ≃ Fin α.r) (i : Fin α.r) : A.curve.C :=
  (e.symm i).val

theorem extra_range {A : MarkedCurve g n} {u : A.curve.C → X}
    (e : ↥(u ⁻¹' α.D.carrier) ≃ Fin α.r) :
    Set.range (α.extra (A := A) (u := u) e) = u ⁻¹' α.D.carrier := by
  ext z
  constructor
  · rintro ⟨i,rfl⟩
    exact (e.symm i).property
  · intro h
    exact ⟨e ⟨z,h⟩, by simp [extra]⟩

theorem extra_legal {A : MarkedCurve g n} {u : A.curve.C → X}
    (h : α.incident A u) (e : ↥(u ⁻¹' α.D.carrier) ≃ Fin α.r) :
    legalMarks A.curve.ν (Fin.append A.mark (α.extra (A := A) (u := u) e)) := by
  let f := α.extra (A := A) (u := u) e
  have hx (i : Fin α.r) : f i ∉ specialPoints A :=
    (h.2.2.1 _ (e.symm i).property).1
  have dis (i : Fin n) (j : Fin α.r) : A.mark i ≠ f j :=
    fun he => hx j (Or.inr ⟨i,he⟩)
  have inj : Function.Injective f := fun _ _ he => e.symm.injective (Subtype.ext he)
  constructor
  · intro i j
    refine Fin.addCases (m := n) (n := α.r) ?_ ?_ i <;> intro k <;>
      refine Fin.addCases (m := n) (n := α.r) ?_ ?_ j <;> intro l <;>
      simp only [Fin.append_left,Fin.append_right]
    · exact fun he => congrArg _ (A.legal.1 he)
    · exact fun he => (dis k l he).elim
    · exact fun he => (dis l k he.symm).elim
    · exact fun he => congrArg _ (inj he)
  · intro i
    refine Fin.addCases (m := n) (n := α.r) ?_ ?_ i <;> intro j
    · rw [Fin.append_left]
      exact A.legal.2 j
    · rw [Fin.append_right]
      exact fun hn => hx j (Or.inl hn)

/-- The input to the fibre identification in 9.2.3(iii). An ordering
is chosen temporarily. There is no stability requirement on A. -/
def withIntersections {A : MarkedCurve g n} {u : A.curve.C → X}
    (h : α.incident A u) (e : ↥(u ⁻¹' α.D.carrier) ≃ Fin α.r) : MarkedCurve g (n+α.r) where
  curve := A.curve
  mark := Fin.append A.mark (α.extra (A := A) (u := u) e)
  legal := α.extra_legal h e
  genus_eq := A.genus_eq

theorem drop_intersections {A : MarkedCurve g n} {u : A.curve.C → X}
    (h : α.incident A u) (e : ↥(u ⁻¹' α.D.carrier) ≃ Fin α.r) :
    dropAux (n := n) (r := α.r) (α.withIntersections h e) = A := by
  have he : (α.withIntersections h e).mark ∘ Fin.castAdd α.r = A.mark := by
    funext i
    simp [withIntersections]
  unfold dropAux
  simp only [he]
  rfl

/-- Pullback of the vertical form to the normalization of the actual
fibre. Evaluation at nodes is zero on both branches by construction. -/
def onBranch (e : α.E) (m : α.M) (z : (α.family.geom.norm m).surface.carrier)
    (x : X) (v : TangentSpace 𝓘(ℝ, ℂ) z) : TangentSpace 𝓘(ℝ, V) x :=
  α.perturbation.form.pullback e m Fin.elim0 (fun i => Fin.elim0 i) z x v

theorem onBranch_antilinear (e : α.E) (m : α.M) (z : (α.family.geom.norm m).surface.carrier)
    (x : X) (v : TangentSpace 𝓘(ℝ, ℂ) z) :
    α.onBranch e m z x ((α.family.geom.norm m).surface.j z v) =
      -J.ac.endo x (α.onBranch e m z x v) :=
  α.perturbation.form.pullback_antilinear e m Fin.elim0 (fun i => Fin.elim0 i) z x v

end ThickeningDatum
end ImplicitAtlas.Full.GW
end

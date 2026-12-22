import ImplicitAtlas.Specs.Full.DM.UniversalChart

/-!
# Basic properties of the universal curve over an étale chart

Supporting lemmas for `ImplicitAtlas.Specs.Full.DM.UniversalChart` (Pardon, Def. 9.2.1 (iv),
footnote 32, (B.1.3), (B.1.9)): the fibre transport `carryFiber` is a group action on the
fibres, marked isomorphisms of the actual curves form a torsor under the automorphism group of the
target (p. 97: a chart identification is "unique up to the action of `Γ_α`"), the lift of the
`Γ_α`-action is multiplicative on the nose, classifying lifts compose with the lift, and the
(0,1)-forms of (B.1.4) are exactly the `-i`-eigenvectors of precomposition with `j`.
-/

open scoped Manifold ContDiff

noncomputable section
namespace ImplicitAtlas.Full.DM

variable {A : Type u} {n : ℕ} {R : MarkedRelation A n}

/-! ### Fibre transport -/

theorem carryFiber_one {C M Γ : Type*} [Group Γ] [MulAction Γ C] [MulAction Γ M]
    (π : C → M) (h : ∀ g : Γ, ∀ z, π (g • z) = g • π z) (s : M) (z : {w : C // π w = s}) :
    (carryFiber π h 1 s z).val = z.val := by
  show (1 : Γ) • z.val = z.val
  exact one_smul _ _

theorem carryFiber_mul {C M Γ : Type*} [Group Γ] [MulAction Γ C] [MulAction Γ M]
    (π : C → M) (h : ∀ g : Γ, ∀ z, π (g • z) = g • π z) (g₁ g₂ : Γ) (s : M)
    (z : {w : C // π w = s}) :
    (carryFiber π h g₁ (g₂ • s) (carryFiber π h g₂ s z)).val =
      (carryFiber π h (g₁ * g₂) s z).val := by
  show g₁ • (g₂ • z.val) = (g₁ * g₂) • z.val
  exact (mul_smul g₁ g₂ z.val).symm

/-! ### Marked isomorphisms and coarse points -/

theorem markedIso_iff_coarsePoint (R : MarkedRelation A n) (a b : stableCurves R) :
    MarkedIso R a b ↔ DMcoarsePoint R a = DMcoarsePoint R b := (DMcoarsePoint_eq R a b).symm

/-- **Torsor of isomorphisms** (p. 97: a chart identification `φ_α` is "unique up to the action of
`Γ_α`"; (2.1.1)–(2.1.2)): any two isomorphisms of marked curves `C_a ≃ C_b` differ by a *unique*
automorphism of the target `C_b`. -/
theorem markedIso_torsor {R : MarkedRelation A n} {a b : A} (f g : R.curve a ≃ R.curve b)
    (hf : f ∈ R.iso a b) (hfm : ∀ i, f (R.mark a i) = R.mark b i)
    (hg : g ∈ R.iso a b) (hgm : ∀ i, g (R.mark a i) = R.mark b i) :
    ∃! σ : automorphismGroup R b, ∀ x, g x = (σ : Equiv.Perm (R.curve b)) (f x) := by
  have hσ : f.symm.trans g ∈ markedAutomorphismSubgroup R b := by
    show f.symm.trans g ∈ R.iso b b ∧ ∀ i, f.symm.trans g (R.mark b i) = R.mark b i
    refine ⟨R.iso_trans _ _ _ _ _ (R.iso_symm _ _ _ hf) hg, fun i => ?_⟩
    show g (f.symm (R.mark b i)) = R.mark b i
    rw [(Equiv.symm_apply_eq f).2 (hfm i).symm, hgm i]
  refine ⟨⟨_, hσ⟩, fun x => ?_, fun τ hτ => ?_⟩
  · show g x = g (f.symm (f x))
    rw [Equiv.symm_apply_apply]
  · ext y
    show (τ : Equiv.Perm (R.curve b)) y = g (f.symm y)
    rw [hτ (f.symm y), Equiv.apply_symm_apply]

/-! ### The lift of the `Γ_α`-action -/

theorem OrbifoldChart.EquivariantLift.transport_one (P : OrbifoldChart R) (L : P.EquivariantLift)
    (m : P.M) (x : R.curve (P.fibre m)) :
    ⟨1 • m, L.map m 1 x⟩ = (⟨m, x⟩ : P.total) := by
  rw [← L.transport m 1 x, one_smul]

theorem OrbifoldChart.EquivariantLift.transport_mul (P : OrbifoldChart R) (L : P.EquivariantLift)
    (m : P.M) (γ δ : P.Γ) (x : R.curve (P.fibre m)) :
    (γ * δ) • (⟨m, x⟩ : P.total) = ⟨γ • δ • m, L.map (δ • m) γ (L.map m δ x)⟩ := by
  rw [mul_smul, L.transport m δ x, L.transport (δ • m) γ (L.map m δ x)]

/-! ### Chart maps, overlaps and transitions -/

theorem OrbifoldChart.eq_orbit_of_markedIso (P : OrbifoldChart R) {m₁ m₂ : P.M}
    (h : MarkedIso R (P.fibre m₁) (P.fibre m₂)) : ∃ γ : P.Γ, γ • m₁ = m₂ := by
  have hc : P.classOf (Quotient.mk _ m₁) = P.classOf (Quotient.mk _ m₂) := by
    rw [P.classOf_eq, P.classOf_eq]
    exact (markedIso_iff_coarsePoint R _ _).1 h
  have hq : m₂ ∈ MulAction.orbit P.Γ m₁ := Quotient.exact (P.classOf_injective hc.symm)
  obtain ⟨γ, hγ⟩ := MulAction.mem_orbit_iff.1 hq
  exact ⟨γ, hγ⟩

/-- Over the overlap the two families are isomorphic as marked curves (Def. 9.2.1 (iv)). -/
theorem OrbifoldChart.transitionMarkedIso (P Q : OrbifoldChart R) (z : P.transitionSet Q) :
    MarkedIso R (P.fibre z.1.1) (Q.fibre z.1.2) := by
  have h : DMcoarsePoint R (P.fibre z.1.1) = DMcoarsePoint R (Q.fibre z.1.2) := by
    rw [← P.classOf_eq, ← Q.classOf_eq]
    exact z.2
  exact (markedIso_iff_coarsePoint R _ _).2 h

/-- Any two chart transitions differ by a unique automorphism of the target fibre (p. 97). -/
theorem ChartTransition.torsor (P Q : OrbifoldChart R) (T T' : ChartTransition P Q)
    (z : P.transitionSet Q) :
    ∃! σ : automorphismGroup R (Q.fibre z.1.2), ∀ x,
      T'.iso z x = (σ : Equiv.Perm (R.curve (Q.fibre z.1.2))) (T.iso z x) :=
  markedIso_torsor _ _ (T.iso_mem z) (T.iso_mark z) (T'.iso_mem z) (T'.iso_mark z)

/-! ### Classifying lifts -/

theorem OrbifoldChart.classifiesAt_iff {A' : Type u} {n' : ℕ} {R' : MarkedRelation A' n'}
    (Q : OrbifoldChart R') (S : Type) (g : Family R' S) (s : S) :
    Q.ClassifiesAt g s ↔ Family.coarse R' g s ∈ Set.range Q.classOf := by
  constructor
  · rintro ⟨q, h⟩
    refine Set.mem_range.2 ⟨Quotient.mk _ q, ?_⟩
    rw [Q.classOf_eq]
    exact ((markedIso_iff_coarsePoint R' _ _).1 (markedIso_symm h)).symm
  · intro h
    obtain ⟨q, hq⟩ := Set.mem_range.1 h
    obtain ⟨q₀, rfl⟩ := Quotient.exists_rep q
    rw [Q.classOf_eq] at hq
    exact ⟨q₀, (markedIso_iff_coarsePoint R' _ _).2 hq⟩

/-- A chart classifies a stable curve at at most one point up to the `Γ`-action (Def. 9.2.1 (iv),
Remark 2.1.6). -/
theorem OrbifoldChart.classifiesAt_unique {A' : Type u} {n' : ℕ} {R' : MarkedRelation A' n'}
    (Q : OrbifoldChart R') (S : Type) (g : Family R' S) (s : S) {q₁ q₂ : Q.M}
    (h₁ : MarkedIso R' (Q.fibre q₁) (g s)) (h₂ : MarkedIso R' (Q.fibre q₂) (g s)) :
    ∃ γ : Q.Γ, γ • q₁ = q₂ :=
  Q.eq_orbit_of_markedIso (markedIso_trans h₁ (markedIso_symm h₂))

theorem ClassifyingLift.classify_coarse {A' : Type u} {n' : ℕ} {R' : MarkedRelation A' n'}
    (Q : OrbifoldChart R') (S : Type) (g : Family R' S) (Φ : ClassifyingLift R' Q S g) (s : S) :
    Q.classOf (Quotient.mk _ (Φ.classify s)) = Family.coarse R' g s := by
  rw [Q.classOf_eq]
  exact ((markedIso_iff_coarsePoint R' _ _).1 ⟨Φ.iso s, Φ.iso_mem s, Φ.iso_mark s⟩).symm

/-- **Lift compatibility** (Def. 9.2.1 (iv)): composing a classifying lift with the lift of
`γ : Q.Γ` gives the classifying lift along `γ • classify`; this is the action of `Γ_α` on the
set of chart identifications. -/
def ClassifyingLift.comap {A' : Type u} {n' : ℕ} {R' : MarkedRelation A' n'}
    (Q : OrbifoldChart R') [L' : Q.EquivariantLift] (S : Type) (g : Family R' S)
    (Φ : ClassifyingLift R' Q S g) (γ : Q.Γ) : ClassifyingLift R' Q S g where
  classify s := γ • Φ.classify s
  iso s := (Φ.iso s).trans (L'.map (Φ.classify s) γ)
  iso_mem s := by
    show (Φ.iso s).trans (L'.map (Φ.classify s) γ) ∈ R'.iso (g s) (Q.fibre (γ • Φ.classify s))
    exact R'.iso_trans _ _ _ _ _ (Φ.iso_mem s) (L'.iso (Φ.classify s) γ)
  iso_mark s i := by
    show L'.map (Φ.classify s) γ (Φ.iso s (R'.mark (g s) i)) = R'.mark (Q.fibre (γ • Φ.classify s)) i
    rw [Φ.iso_mark s i, L'.mark (Φ.classify s) γ i]

/-- Classifying lifts with the same classifying map differ by a unique automorphism of the chart
fibre ((B.1.9): `φ̃_α` is unique near `{x_α^i} × C_s`). -/
theorem ClassifyingLift.unique {A' : Type u} {n' : ℕ} {R' : MarkedRelation A' n'}
    (Q : OrbifoldChart R') (S : Type) (g : Family R' S) (Φ Ψ : ClassifyingLift R' Q S g)
    (h : ∀ s, Φ.classify s = Ψ.classify s) (s : S) :
    ∃! σ : automorphismGroup R' (Q.fibre (Ψ.classify s)), ∀ x : R'.curve (g s),
      Ψ.iso s x = (σ : Equiv.Perm (R'.curve (Q.fibre (Ψ.classify s))))
        (Equiv.cast (congrArg R'.curve (congrArg (fun m => (Q.fibre m : A')) (h s))) (Φ.iso s x)) := by
  have key : ∀ {b : A'} (h' : (Q.fibre (Φ.classify s) : A') = b),
      Equiv.cast (congrArg R'.curve h') ∈ R'.iso (Q.fibre (Φ.classify s)) b ∧ ∀ i,
        Equiv.cast (congrArg R'.curve h') (R'.mark (Q.fibre (Φ.classify s)) i) = R'.mark b i := by
    intro b h'
    cases h'
    exact ⟨R'.iso_id _, fun _ => rfl⟩
  obtain ⟨hmem, hmark⟩ := key (congrArg (fun m => (Q.fibre m : A')) (h s))
  exact markedIso_torsor _ _ (R'.iso_trans _ _ _ _ _ (Φ.iso_mem s) hmem)
    (fun i => by rw [Equiv.trans_apply, Φ.iso_mark s i, hmark i]) (Ψ.iso_mem s) (Ψ.iso_mark s)

/-! ### The (0,1)-forms of the family (B.1.4) -/

section Vertical

variable {P : OrbifoldChart R} [L : P.EquivariantLift]
variable {EM : Type} [NormedAddCommGroup EM] [NormedSpace ℝ EM] {HM : Type} [TopologicalSpace HM]
  {EC : Type} [NormedAddCommGroup EC] [NormedSpace ℝ EC] {HC : Type} [TopologicalSpace HC]
  (IM : ModelWithCorners ℝ EM HM) (IC : ModelWithCorners ℝ EC HC)

theorem PullbackFamily.precompJ_apply (F : PullbackFamily P L) [ChartedSpace HM P.M]
    [ChartedSpace HC F.C] (G : AN.NodalGeometry F.family IM IC) {c : F.C}
    (h : c ∈ F.smoothLocus IM IC) (α : F.verticalCotangentComplex IM IC c)
    (v : F.vertical IM IC c) :
    F.precompJ IM IC G h α v = α (G.j c h v) := rfl

/-- The (0,1)-forms of (B.1.4) are exactly the `-i`-eigenvectors of precomposition with the
vertical complex structure `j`; equivalently they vanish on the `(1,0)`-vectors `v - i j v`
(AN `NodalPerturbation.antilinear`). -/
theorem PullbackFamily.mem_verticalForms01_iff (F : PullbackFamily P L) [ChartedSpace HM P.M]
    [ChartedSpace HC F.C] (G : AN.NodalGeometry F.family IM IC) {c : F.C}
    (h : c ∈ F.smoothLocus IM IC) (α : F.verticalCotangentComplex IM IC c) :
    α ∈ F.verticalForms01 IM IC G h ↔ ∀ v, α (G.j c h v) = -Complex.I * α v := by
  let hJ : F.verticalCotangentComplex IM IC c →ₗ[ℂ] F.verticalCotangentComplex IM IC c :=
    F.precompJ IM IC G h + (Complex.I : ℂ) • LinearMap.id
  have hval : ∀ v : F.vertical IM IC c, (hJ α) v = α (G.j c h v) + Complex.I * α v := by
    intro v
    first
    | rfl
    | (simp only [hJ, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul]
       exact add_right_cancel_iff.2 (F.precompJ_apply IM IC G h α v))
  constructor
  · intro hα v
    have h2 : (hJ α) v = 0 := LinearMap.congr_fun (LinearMap.mem_ker.1 hα) v
    rw [hval v] at h2
    linear_combination h2
  · intro hj
    refine LinearMap.mem_ker.2 (LinearMap.ext fun v => ?_)
    show (hJ α) v = 0
    rw [hval v, hj v]
    ring

end Vertical

/-! ### The coarse universal curve (footnote 32) -/

theorem OrbifoldChart.toCoarsePullback_mk (P : OrbifoldChart R) (m : P.M) (x : R.curve (P.fibre m)) :
    P.toCoarsePullback ⟨m, x⟩ =
      ⟨m, ⟨Quotient.mk _ ⟨P.fibre m, x⟩, P.toUniversal_coarse ⟨m, x⟩⟩⟩ := rfl

/-- The set-level pullback of the coarse universal curve remembers a point of `C_α` only up to the
marked automorphisms of the fibre: two points of `C_{fibre m}` coincide in the coarse pullback iff
a marked automorphism of the *actual curve* carries one to the other.  Hence `C_α` is recovered from
the coarse universal curve only when the marked automorphism groups act trivially on points — one
must not take a set-theoretic pullback on the coarse space (footnote 32). -/
theorem OrbifoldChart.toCoarsePullback_eq_iff (P : OrbifoldChart R) (m : P.M)
    (x x' : R.curve (P.fibre m)) :
    P.toCoarsePullback ⟨m, x⟩ = P.toCoarsePullback ⟨m, x'⟩ ↔
      ∃ f : R.curve (P.fibre m) ≃ R.curve (P.fibre m), f ∈ R.iso (P.fibre m) (P.fibre m) ∧
        (∀ i, f (R.mark (P.fibre m) i) = R.mark (P.fibre m) i) ∧ f x = x' := by
  rw [P.toCoarsePullback_mk, P.toCoarsePullback_mk]
  constructor
  · intro h
    have h := congrArg
      (fun z : Σ m : P.M, {y : Quotient (UniversalCurve.setoid R) //
        UniversalCurve.coarseProjQuot R y = P.classOf (Quotient.mk _ m)} =>
          (z.2 : Quotient (UniversalCurve.setoid R))) h
    obtain ⟨f, hf, hm, hx⟩ := Quotient.exact h
    exact ⟨f, hf, hm, hx⟩
  · rintro ⟨f, hf, hm, hx⟩
    have hs : (⟦⟨P.fibre m, x⟩⟧ : Quotient (UniversalCurve.setoid R)) =
        (⟦⟨P.fibre m, x'⟩⟧ : Quotient (UniversalCurve.setoid R)) :=
      Quotient.sound ⟨f, hf, hm, hx⟩
    exact congrArg (Sigma.mk m) (Subtype.ext hs)

end ImplicitAtlas.Full.DM
end

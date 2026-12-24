import ImplicitAtlas.Impl.Full.DM.ForgetReduction.Basic
import ImplicitAtlas.Impl.Full.DM.UniversalProjection.Comparison
import ImplicitAtlas.Impl.Full.DM.Uniformization.Basic
import ImplicitAtlas.Impl.Full.DM.UniversalProjection.Surjectivity.SphereRigidity.NormalizeInfinity
import ImplicitAtlas.Impl.Full.DM.StableComponents.Basic

/-!
# Recovering the forgotten mark (Pardon, Def. 9.1.1; Knudsen 1983, Prop. 2.1)

A stable `(g, n+1)`-curve is determined up to isomorphism by its stabilization after forgetting
the last mark together with the image of that mark in the stabilization.
-/

noncomputable section
open scoped Manifold ContDiff Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.AN

namespace ImplicitAtlas.Full.DM.Impl.UniversalProjection

open ImplicitAtlas.Full.DM.Impl.UniversalProjection.SphereRigidity
open ImplicitAtlas.Full.DM.Impl.ElementaryContraction
open ImplicitAtlas.Full.DM.Impl.ForgetReduction

/-! ### Three points on a genus-zero surface -/

def sphereScale (c : ℂ) (x : RiemannSphere) : RiemannSphere :=
  OnePoint.rec (C := fun _ => RiemannSphere) OnePoint.infty (fun z => OnePoint.some (c * z)) x

theorem toC_sphereScale (c : ℂ) (x : RiemannSphere) :
    RiemannSphere.toC (sphereScale c x) = c * RiemannSphere.toC x := by
  induction x using OnePoint.rec with
  | infty => exact (mul_zero c).symm
  | coe z => rfl

theorem continuous_sphereScale {c : ℂ} (hc : c ≠ 0) : Continuous (sphereScale c) := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  induction x using OnePoint.rec with
  | infty =>
    refine OnePoint.continuousAt_infty'.2 ?_
    have h : Filter.Tendsto (fun w : ℂ => c * w) (Filter.coclosedCompact ℂ)
        (Filter.coclosedCompact ℂ) := by
      rw [Filter.coclosedCompact_eq_cocompact]
      exact (Homeomorph.mulLeft₀ c hc).map_cocompact.le
    exact OnePoint.tendsto_coe_infty.comp h
  | coe z =>
    refine OnePoint.continuousAt_coe.2 ?_
    exact (OnePoint.continuous_coe.comp (continuous_const.mul continuous_id)).continuousAt

theorem contMDiff_sphereScale {c : ℂ} (hc : c ≠ 0) (n : WithTop ℕ∞) :
    ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) n (sphereScale c) := by
  refine Chartwise.contMDiff_sphere_iff.2 ⟨continuous_sphereScale hc, ?_, ?_, ?_, ?_⟩
  · intro w _
    show ContDiffAt ℂ n (fun w : ℂ => c * w) w
    exact contDiffAt_const.mul contDiffAt_id
  · intro w hw
    have h : c * w ≠ 0 := fun h => hw (by
      show OnePoint.some (c * w) = _
      rw [h])
    simp only [Chartwise.toC_inv]
    show ContDiffAt ℂ n (fun w : ℂ => (c * w)⁻¹) w
    exact (contDiffAt_const.mul contDiffAt_id).inv h
  · intro w hw
    have h0 : w ≠ 0 := by
      intro h
      apply hw
      rw [RiemannSphere.inv_coe, if_pos h]
      rfl
    have e : (fun v : ℂ => RiemannSphere.toC (sphereScale c (RiemannSphere.inv (OnePoint.some v))))
        =ᶠ[𝓝 w] fun v => c * v⁻¹ := by
      filter_upwards [isOpen_compl_singleton.mem_nhds h0] with v hv
      rw [RiemannSphere.inv_coe, if_neg (show v ≠ 0 from hv)]
      rfl
    exact (contDiffAt_const.mul (contDiffAt_inv ℂ h0)).congr_of_eventuallyEq e
  · intro w _
    have e : (fun v : ℂ => RiemannSphere.toC (RiemannSphere.inv
        (sphereScale c (RiemannSphere.inv (OnePoint.some v))))) = fun v => c⁻¹ * v := by
      funext v
      rw [Chartwise.toC_inv, toC_sphereScale, Chartwise.toC_inv, RiemannSphere.toC_coe, mul_inv,
        inv_inv]
    rw [e]
    exact contDiffAt_const.mul contDiffAt_id

def scaleDiffeo (c : ℂ) (hc : c ≠ 0) : RiemannSphere ≃ₘ^ω⟮𝓘(ℂ, ℂ), 𝓘(ℂ, ℂ)⟯ RiemannSphere where
  toFun := sphereScale c
  invFun := sphereScale c⁻¹
  left_inv x := by
    induction x using OnePoint.rec with
    | infty => rfl
    | coe z =>
      show OnePoint.some (c⁻¹ * (c * z)) = OnePoint.some z
      rw [inv_mul_cancel_left₀ hc]
  right_inv x := by
    induction x using OnePoint.rec with
    | infty => rfl
    | coe z =>
      show OnePoint.some (c * (c⁻¹ * z)) = OnePoint.some z
      rw [mul_inv_cancel_left₀ hc]
  contMDiff_toFun := contMDiff_sphereScale hc ω
  contMDiff_invFun := contMDiff_sphereScale (inv_ne_zero hc) ω

theorem sphere_normalize (a b d : RiemannSphere) (hab : a ≠ b) (had : a ≠ d) (hbd : b ≠ d) :
    ∃ ψ : RiemannSphere ≃ₘ^ω⟮𝓘(ℂ, ℂ), 𝓘(ℂ, ℂ)⟯ RiemannSphere,
      ψ a = OnePoint.some 0 ∧ ψ b = OnePoint.infty ∧ ψ d = OnePoint.some 1 := by
  obtain ⟨ψ, hψ⟩ := sphere_move_to_infty b
  obtain ⟨α, hα⟩ := OnePoint.ne_infty_iff_exists.1
    (show ψ a ≠ OnePoint.infty from fun h => hab (ψ.toEquiv.injective (h.trans hψ.symm)))
  obtain ⟨δ, hδ⟩ := OnePoint.ne_infty_iff_exists.1
    (show ψ d ≠ OnePoint.infty from fun h => hbd (ψ.toEquiv.injective (hψ.trans h.symm)))
  have h0 : δ - α ≠ 0 := by
    intro h
    apply had
    apply ψ.toEquiv.injective
    show ψ a = ψ d
    rw [← hα, ← hδ, sub_eq_zero.1 h]
  refine ⟨(ψ.trans (translateDiffeo α)).trans (scaleDiffeo _ (inv_ne_zero h0)), ?_, ?_, ?_⟩
  · show sphereScale (δ - α)⁻¹ (translateDiffeo α (ψ a)) = _
    rw [← hα, translateDiffeo_self]
    show OnePoint.some ((δ - α)⁻¹ * 0) = _
    rw [mul_zero]
  · show sphereScale (δ - α)⁻¹ (translateDiffeo α (ψ b)) = _
    rw [hψ]
    rfl
  · show sphereScale (δ - α)⁻¹ (translateDiffeo α (ψ d)) = _
    rw [← hδ, translateDiffeo_coe]
    show OnePoint.some ((δ - α)⁻¹ * (δ - α)) = _
    rw [inv_mul_cancel₀ h0]

theorem three_points {M M' : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ConnectedSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ, ℂ) ω M] [TopologicalSpace M']
    [T2Space M'] [CompactSpace M'] [ConnectedSpace M'] [ChartedSpace ℂ M']
    [IsManifold 𝓘(ℂ, ℂ) ω M'] (hM : Module.finrank ℚ (VFC.HQ 1 M) / 2 = 0)
    (hM' : Module.finrank ℚ (VFC.HQ 1 M') / 2 = 0) (a b d : M) (hab : a ≠ b) (had : a ≠ d)
    (hbd : b ≠ d) (a' b' d' : M') (hab' : a' ≠ b') (had' : a' ≠ d') (hbd' : b' ≠ d') :
    ∃ φ : M ≃ₘ^ω⟮𝓘(ℂ, ℂ), 𝓘(ℂ, ℂ)⟯ M', φ a = a' ∧ φ b = b' ∧ φ d = d' := by
  obtain ⟨u⟩ := Uniformization.genusZeroUniformization M hM
  obtain ⟨u'⟩ := Uniformization.genusZeroUniformization M' hM'
  have inj := u.toEquiv.injective
  have inj' := u'.toEquiv.injective
  obtain ⟨ψ, h1, h2, h3⟩ := sphere_normalize (u a) (u b) (u d) (fun h => hab (inj h))
    (fun h => had (inj h)) (fun h => hbd (inj h))
  obtain ⟨ψ', h1', h2', h3'⟩ := sphere_normalize (u' a') (u' b') (u' d') (fun h => hab' (inj' h))
    (fun h => had' (inj' h)) (fun h => hbd' (inj' h))
  have key : ∀ (x : M) (x' : M'), ψ (u x) = ψ' (u' x') →
      (u.trans ψ).trans (u'.trans ψ').symm x = x' := by
    intro x x' h
    show (u'.trans ψ').symm (ψ (u x)) = x'
    rw [h]
    exact (u'.trans ψ').symm_apply_apply x'
  exact ⟨(u.trans ψ).trans (u'.trans ψ').symm, key _ _ (h1.trans h1'.symm),
    key _ _ (h2.trans h2'.symm), key _ _ (h3.trans h3'.symm)⟩

/-! ### Isomorphisms preserve nodes; marks are smooth points -/

theorem mark_smooth {g m : ℕ} (A : MarkedCurve g m) (i : Fin m) {a b : A.curve.N}
    (ha : A.curve.ν a = A.mark i) (hb : A.curve.ν b = A.mark i) : a = b := by
  by_contra h
  exact A.legal.2 i ⟨a, b, h, ha, hb⟩

theorem iso_node {g m : ℕ} {A B : MarkedCurve g m} (e : MarkedCurve.Iso A B) {y : A.curve.C}
    (h : y ∈ A.curve.nodes) : e.hom y ∈ B.curve.nodes := by
  obtain ⟨a, b, hne, ha, hb⟩ := h
  exact ⟨e.lift a, e.lift b, fun h => hne (e.lift.toEquiv.injective h),
    by rw [← e.hom_ν, ha], by rw [← e.hom_ν, hb]⟩

theorem iso_special {g m : ℕ} {A B : MarkedCurve g m} (e : MarkedCurve.Iso A B) {y : A.curve.C}
    (h : y ∈ A.curve.nodes ∨ ∃ i, y = A.mark i) :
    e.hom y ∈ B.curve.nodes ∨ ∃ i, e.hom y = B.mark i := by
  rcases h with h | ⟨i, rfl⟩
  · exact Or.inl (iso_node e h)
  · exact Or.inr ⟨i, e.hom_mark i⟩

/-! ### The bubble carrying the forgotten mark -/

/-- The data of the collapsed component when forgetting the last mark destabilizes. -/
structure Bubble {g n : ℕ} (A : MarkedCurve g (n+1)) (T : MarkedCurve g n)
    (p : A.curve.C → T.curve.C) where
  x0 : A.curve.N
  x0_mark : A.curve.ν x0 = A.mark (Fin.last n)
  genus : Module.finrank ℚ (VFC.HQ 1 ↥(connectedComponent x0)) / 2 = 0
  z : Fin 2 → A.curve.N
  z_mem : ∀ k, z k ∈ connectedComponent x0
  z_ne : ∀ k, z k ≠ x0
  z_inj : z 0 ≠ z 1
  z_special : ∀ k, (∃ w, z k ≠ w ∧ A.curve.ν (z k) = A.curve.ν w) ∨
    ∃ i : Fin n, A.curve.ν (z k) = A.mark i.castSucc
  branch : ∀ a ∈ connectedComponent x0, ∀ b, a ≠ b → A.curve.ν a = A.curve.ν b →
    b ∉ connectedComponent x0 ∧ ∃ k, a = z k
  mark_mem : ∀ a ∈ connectedComponent x0, ∀ i : Fin n, A.curve.ν a = A.mark i.castSucc →
    ∃ k, a = z k
  p_mark : ∀ i : Fin n, p (A.mark i.castSucc) = T.mark i
  fib : ∀ x y, p x = p y ↔ x = y ∨ (x ∈ A.curve.ν '' connectedComponent x0 ∧
    y ∈ A.curve.ν '' connectedComponent x0)
  f : A.curve.N → T.curve.N
  j : T.curve.N → A.curve.N
  f_smooth : ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω f (connectedComponent x0)ᶜ
  j_smooth : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω j
  fj : ∀ y, j y ∉ connectedComponent x0 ∧ f (j y) = y
  jf : ∀ x ∉ connectedComponent x0, j (f x) = x ∧ T.curve.ν (f x) = p (A.curve.ν x)

namespace Bubble

variable {g n : ℕ} {A : MarkedCurve g (n+1)} {T : MarkedCurve g n} {p : A.curve.C → T.curve.C}
  (D : Bubble A T p)

/-- The image of the forgotten mark. -/
def pt : T.curve.C := p (A.curve.ν D.x0)

theorem p_mem {a : A.curve.N} (ha : a ∈ connectedComponent D.x0) : p (A.curve.ν a) = D.pt :=
  (D.fib _ _).2 (Or.inr ⟨⟨a, ha, rfl⟩, ⟨D.x0, mem_connectedComponent, rfl⟩⟩)

theorem mem_of_p {c : A.curve.C} (h : p c = D.pt) : c ∈ A.curve.ν '' connectedComponent D.x0 := by
  rcases (D.fib _ _).1 h with h | h
  · exact ⟨D.x0, mem_connectedComponent, h.symm⟩
  · exact h.1

theorem ν_j (y : T.curve.N) : p (A.curve.ν (D.j y)) = T.curve.ν y := by
  rw [← (D.jf _ (D.fj y).1).2, (D.fj y).2]

theorem j_injective : Function.Injective D.j := fun a b h => by
  rw [← (D.fj a).2, ← (D.fj b).2, h]

theorem f_injective {a b : A.curve.N} (ha : a ∉ connectedComponent D.x0)
    (hb : b ∉ connectedComponent D.x0) (h : D.f a = D.f b) : a = b := by
  rw [← (D.jf a ha).1, ← (D.jf b hb).1, h]

/-- The image of the forgotten mark is a node or a mark. -/
theorem pt_special : D.pt ∈ T.curve.nodes ∨ ∃ i, D.pt = T.mark i := by
  have mark_case : ∀ k (i : Fin n), A.curve.ν (D.z k) = A.mark i.castSucc → D.pt = T.mark i := by
    intro k i h
    rw [← D.p_mem (D.z_mem k), h, D.p_mark]
  have branch_case : ∀ k w, D.z k ≠ w → A.curve.ν (D.z k) = A.curve.ν w →
      w ∉ connectedComponent D.x0 ∧ T.curve.ν (D.f w) = D.pt := by
    intro k w hne h
    have hw := (D.branch _ (D.z_mem k) w hne h).1
    exact ⟨hw, by rw [(D.jf w hw).2, ← h, D.p_mem (D.z_mem k)]⟩
  rcases D.z_special 0 with ⟨w0, h0, e0⟩ | ⟨i, hi⟩
  · rcases D.z_special 1 with ⟨w1, h1, e1⟩ | ⟨i, hi⟩
    · left
      obtain ⟨hw0, t0⟩ := branch_case 0 w0 h0 e0
      obtain ⟨hw1, t1⟩ := branch_case 1 w1 h1 e1
      refine ⟨D.f w0, D.f w1, fun h => D.z_inj ?_, t0, t1⟩
      have hw : w0 = w1 := D.f_injective hw0 hw1 h
      subst hw
      exact A.curve.fibre_le_two w0 (D.z 0) (D.z 1) e0.symm e1.symm |>.resolve_left
        (fun h => h0 h.symm) |>.resolve_left (fun h => h1 h.symm)
    · exact Or.inr ⟨i, mark_case 1 i hi⟩
  · exact Or.inr ⟨i, mark_case 0 i hi⟩

end Bubble

theorem unstable_last {g n : ℕ} (A : StableMarked g (n+1))
    (hA : ∀ L : ConnectedComponents A.val.curve.N, ¬ unstableRational A.val L)
    {T : MarkedCurve g n} (hT : IsStable (markedRelation g n) T)
    {c : (dropAux A.val).curve.C → T.curve.C} (h : Contraction (dropAux A.val) T c)
    (hns : ¬ IsStable (markedRelation g n) (dropAux A.val)) :
    unstableRational (dropAux A.val) (ConnectedComponents.mk (lastLift A)) := by
  cases h with
  | iso e =>
    exact absurd (IsStable.congr _ (markedIso_symm (markedIso_iff_nonemptyIso.mpr ⟨e⟩)) hT) hns
  | step hp _ =>
    obtain ⟨-, -, K, hK, -⟩ := hp
    have hlast : ConnectedComponents.mk (lastLift A) = K := by
      by_contra hne
      have hsub : specialOn A.val K ⊆ specialOn (dropAux A.val) K := by
        intro w hw
        rcases special_dropAux A.val K (lastLift A) (lastLift_ν A) w hw with h | h
        · exact absurd (h ▸ hw.1) hne
        · exact h
      exact hA K ⟨hK.1, hK.2.1.subset hsub, (Set.ncard_le_ncard hsub hK.2.1).trans hK.2.2⟩
    rw [hlast]
    exact hK

theorem exists_bubble
    (H : ∀ (g n : ℕ) (A : MarkedCurve g n), IsStable (markedRelation g n) A →
      ∀ K : ConnectedComponents A.curve.N, ¬ unstableRational A K)
    (g n : ℕ) (hg : stableRange g n) (A : StableMarked g (n+1))
    (s : Stabilization (n := n) (r := 1) A.val)
    (hns : ¬ IsStable (markedRelation g n) (dropAux A.val)) :
    Nonempty (Bubble A.val s.target.val s.contract) := by
  have hA := H g (n+1) A.val A.property
  have hK := unstable_last A hA s.target.property s.contracts hns
  obtain ⟨hfib, f, j, hf, hj, hfj, hjf⟩ :=
    (singleForgetReduction_of_noUnstable H g n hg A s).2 hns
  set x0 := lastLift A with hx0
  set K := ConnectedComponents.mk x0 with hKdef
  have hx0ν : A.val.curve.ν x0 = A.val.mark (Fin.last n) := lastLift_ν A
  have hmem : ∀ a : A.val.curve.N, a ∈ connectedComponent x0 ↔ ConnectedComponents.mk a = K :=
    fun a => ConnectedComponents.coe_eq_coe'.symm
  have hx0S : x0 ∉ specialOn (dropAux A.val) K := by
    rintro ⟨-, ⟨b, hne, h⟩ | ⟨i, hi⟩⟩
    · exact hne (mark_smooth A.val (Fin.last n) hx0ν (h.symm.trans hx0ν))
    · have h' : A.val.mark i.castSucc = A.val.mark (Fin.last n) := hi.trans hx0ν
      exact (Fin.castSucc_lt_last i).ne (A.val.legal.1 h')
  have hsub : specialOn A.val K ⊆ insert x0 (specialOn (dropAux A.val) K) := fun w hw =>
    special_dropAux A.val K x0 hx0ν w hw
  have h3 : 2 < (specialOn A.val K).ncard := by
    by_contra h
    exact hA K ⟨hK.1, (hK.2.1.insert x0).subset hsub, not_lt.1 h⟩
  have h2 : (specialOn (dropAux A.val) K).ncard = 2 := by
    have h1 := (Set.ncard_le_ncard hsub (hK.2.1.insert x0)).trans
      (Set.ncard_insert_le x0 (specialOn (dropAux A.val) K))
    have h4 := hK.2.2
    omega
  obtain ⟨u, v, huv, hS⟩ := Set.ncard_eq_two.1 h2
  have hz : ∀ k : Fin 2, (![u, v] : Fin 2 → _) k ∈ specialOn (dropAux A.val) K := by
    intro k
    rw [hS]
    fin_cases k
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hcover : ∀ a, a ∈ specialOn (dropAux A.val) K → ∃ k : Fin 2, a = ![u, v] k := by
    intro a ha
    rw [hS] at ha
    rcases ha with h | h
    exacts [⟨0, h⟩, ⟨1, h⟩]
  refine ⟨{ x0 := x0, x0_mark := hx0ν, genus := ?_, z := ![u, v], z_mem := ?_, z_ne := ?_,
            z_inj := huv, z_special := ?_, branch := ?_, mark_mem := ?_, p_mark := ?_,
            fib := hfib, f := f, j := j, f_smooth := hf, j_smooth := hj,
            fj := hfj, jf := hjf }⟩
  · have h := hK.1
    unfold NodalCurve.componentGenus at h
    have e : (ConnectedComponents.mk ⁻¹' {K} : Set A.val.curve.N) = connectedComponent x0 :=
      connectedComponents_preimage_singleton
    change Module.finrank ℚ (VFC.HQ 1 ↥(ConnectedComponents.mk ⁻¹' {K} : Set A.val.curve.N)) / 2
      = 0 at h
    rw [e] at h
    exact h
  · exact fun k => (hmem _).2 (hz k).1
  · exact fun k h => hx0S (h ▸ hz k)
  · intro k
    rcases (hz k).2 with ⟨b, hne, h⟩ | ⟨i, hi⟩
    · exact Or.inl ⟨b, hne, h⟩
    · exact Or.inr ⟨i, hi.symm⟩
  · intro a ha b hne h
    refine ⟨fun hb => no_self (dropAux A.val) K hg hK ((hmem a).1 ha) ((hmem b).1 hb) hne h, ?_⟩
    exact hcover a ⟨(hmem a).1 ha, Or.inl ⟨b, hne, h⟩⟩
  · intro a ha i h
    exact hcover a ⟨(hmem a).1 ha, Or.inr ⟨i, h.symm⟩⟩
  · exact fun i => s.contracts.marks i

/-! ### Gluing two bubbles -/

section Glue

variable {g n : ℕ} {A B : MarkedCurve g (n+1)} {T T' : MarkedCurve g n}
  {p : A.curve.C → T.curve.C} {q : B.curve.C → T'.curve.C}

/-- Away from the bubbles the isomorphism of stabilizations respects the node identifications. -/
theorem outer_compat (D : Bubble A T p) (E : Bubble B T' q) (k : MarkedCurve.Iso T T')
    (hk : k.hom D.pt = E.pt) {a b : A.curve.N} (ha : a ∉ connectedComponent D.x0)
    (hb : b ∉ connectedComponent D.x0) (h : A.curve.ν a = A.curve.ν b) :
    B.curve.ν (E.j (k.lift (D.f a))) = B.curve.ν (E.j (k.lift (D.f b))) := by
  by_cases hab : a = b
  · rw [hab]
  have key : ∀ c ∉ connectedComponent D.x0,
      q (B.curve.ν (E.j (k.lift (D.f c)))) = k.hom (p (A.curve.ν c)) := by
    intro c hc
    rw [E.ν_j, ← k.hom_ν, (D.jf c hc).2]
  rcases (E.fib _ _).1 (show q (B.curve.ν (E.j (k.lift (D.f a)))) =
      q (B.curve.ν (E.j (k.lift (D.f b)))) by rw [key a ha, key b hb, h]) with h' | h'
  · exact h'
  exfalso
  obtain ⟨c, hc, hce⟩ := h'.1
  have h1 : k.hom (p (A.curve.ν a)) = k.hom D.pt := by
    rw [hk, ← key a ha, ← hce, E.p_mem hc]
  obtain ⟨d, hd, hde⟩ := D.mem_of_p (k.hom.injective h1)
  rcases A.curve.fibre_le_two a b d h hde.symm with h2 | h2 | h2
  · exact hab h2
  · exact ha (h2 ▸ hd)
  · exact hb (h2 ▸ hd)

theorem glue (D : Bubble A T p) (E : Bubble B T' q) (k : MarkedCurve.Iso T T')
    (hk : k.hom D.pt = E.pt) : Nonempty (MarkedCurve.Iso A B) := by
  classical
  -- matching of the special points
  have hmatch : ∀ m : Fin 2, ∃ m' : Fin 2,
      (∀ i : Fin n, A.curve.ν (D.z m) = A.mark i.castSucc →
        B.curve.ν (E.z m') = B.mark i.castSucc) ∧
      (∀ w, D.z m ≠ w → A.curve.ν (D.z m) = A.curve.ν w →
        B.curve.ν (E.z m') = B.curve.ν (E.j (k.lift (D.f w)))) := by
    intro m
    rcases D.z_special m with ⟨w, hne, e⟩ | ⟨i, hi⟩
    · have hw := (D.branch _ (D.z_mem m) w hne e).1
      have h1 : q (B.curve.ν (E.j (k.lift (D.f w)))) = E.pt := by
        rw [E.ν_j, ← k.hom_ν, (D.jf w hw).2, ← e, D.p_mem (D.z_mem m), hk]
      obtain ⟨z', hz', hz'e⟩ := E.mem_of_p h1
      have hne' : z' ≠ E.j (k.lift (D.f w)) := fun h => (E.fj _).1 (h ▸ hz')
      obtain ⟨-, m', hm'⟩ := E.branch z' hz' _ hne' hz'e
      refine ⟨m', fun i hi => ?_, fun w₂ hne₂ e₂ => ?_⟩
      · exact absurd (mark_smooth A i.castSucc hi (e.symm.trans hi)) hne
      · have : w₂ = w := NodalCurve.Paired.unique ⟨hne₂, e₂⟩ ⟨hne, e⟩
        rw [this, ← hm', hz'e]
    · have h1 : q (B.mark i.castSucc) = E.pt := by
        rw [E.p_mark, ← hk, ← D.p_mem (D.z_mem m), hi, D.p_mark, k.hom_mark]
      obtain ⟨z', hz', hz'e⟩ := E.mem_of_p h1
      obtain ⟨m', hm'⟩ := E.mark_mem z' hz' i hz'e
      refine ⟨m', fun i₂ hi₂ => ?_, fun w hne e => ?_⟩
      · have : i₂ = i := Fin.castSucc_injective _ (A.legal.1 (hi₂.symm.trans hi))
        rw [this, ← hm', hz'e]
      · exact absurd (mark_smooth A i.castSucc hi (e.symm.trans hi)) hne
  choose σ hσm hσb using hmatch
  have hσ : Function.Injective σ := by
    have h01 : σ 0 ≠ σ 1 := by
      intro h
      have hmb : ∀ (m m₂ : Fin 2) (i : Fin n) (w : A.curve.N), σ m = σ m₂ →
          A.curve.ν (D.z m) = A.mark i.castSucc → D.z m₂ ≠ w →
          A.curve.ν (D.z m₂) = A.curve.ν w → False := by
        intro m m₂ i w hs hi hne e
        have hw := (D.branch _ (D.z_mem m₂) w hne e).1
        have h1 := hσm m i hi
        have h2 := hσb m₂ w hne e
        rw [← hs] at h2
        have h3 := mark_smooth B i.castSucc h1 (h2.symm.trans h1)
        exact (E.fj _).1 (h3.symm ▸ E.z_mem (σ m))
      rcases D.z_special 0 with ⟨w0, h0, e0⟩ | ⟨i, hi⟩
      · rcases D.z_special 1 with ⟨w1, h1, e1⟩ | ⟨i, hi⟩
        · have hw0 := (D.branch _ (D.z_mem 0) w0 h0 e0).1
          have hw1 := (D.branch _ (D.z_mem 1) w1 h1 e1).1
          have t0 := hσb 0 w0 h0 e0
          have t1 := hσb 1 w1 h1 e1
          rw [← h] at t1
          have hne : ∀ y, E.z (σ 0) ≠ E.j y := fun y hy => (E.fj y).1 (hy ▸ E.z_mem _)
          have hu : E.j (k.lift (D.f w0)) = E.j (k.lift (D.f w1)) :=
            NodalCurve.Paired.unique ⟨hne _, t0⟩ ⟨hne _, t1⟩
          have hw : w0 = w1 :=
            D.f_injective hw0 hw1 (k.lift.toEquiv.injective (E.j_injective hu))
          subst hw
          exact D.z_inj (A.curve.fibre_le_two w0 (D.z 0) (D.z 1) e0.symm e1.symm
            |>.resolve_left (fun h => h0 h.symm) |>.resolve_left (fun h => h1 h.symm))
        · exact hmb 1 0 i w0 h.symm hi h0 e0
      · rcases D.z_special 1 with ⟨w1, h1, e1⟩ | ⟨i₂, hi₂⟩
        · exact hmb 0 1 i w1 h hi h1 e1
        · have t0 := hσm 0 i hi
          have t1 := hσm 1 i₂ hi₂
          rw [← h] at t1
          have : i = i₂ := Fin.castSucc_injective _ (B.legal.1 (t0.symm.trans t1))
          subst this
          exact D.z_inj (mark_smooth A i.castSucc hi hi₂)
    intro a b hab
    fin_cases a <;> fin_cases b
    · rfl
    · exact absurd hab h01
    · exact absurd hab.symm h01
    · rfl
  have hσs : Function.Surjective σ := Finite.injective_iff_surjective.1 hσ
  -- the biholomorphism of the bubbles
  have hlcA : LocallyConnectedSpace A.curve.N := ChartedSpace.locallyConnectedSpace ℂ A.curve.N
  have hlcB : LocallyConnectedSpace B.curve.N := ChartedSpace.locallyConnectedSpace ℂ B.curve.N
  let UA : TopologicalSpace.Opens A.curve.N := ⟨connectedComponent D.x0, isOpen_connectedComponent⟩
  let UB : TopologicalSpace.Opens B.curve.N := ⟨connectedComponent E.x0, isOpen_connectedComponent⟩
  have : CompactSpace UA :=
    isCompact_iff_compactSpace.1 (isClosed_connectedComponent (x := D.x0)).isCompact
  have : CompactSpace UB :=
    isCompact_iff_compactSpace.1 (isClosed_connectedComponent (x := E.x0)).isCompact
  have : ConnectedSpace UA :=
    isConnected_iff_connectedSpace.1 (isConnected_connectedComponent (x := D.x0))
  have : ConnectedSpace UB :=
    isConnected_iff_connectedSpace.1 (isConnected_connectedComponent (x := E.x0))
  let a0 : UA := ⟨D.x0, mem_connectedComponent⟩
  let b0 : UB := ⟨E.x0, mem_connectedComponent⟩
  let az : Fin 2 → UA := fun m => ⟨D.z m, D.z_mem m⟩
  let bz : Fin 2 → UB := fun m => ⟨E.z m, E.z_mem m⟩
  have ha0 : ∀ m, a0 ≠ az m := fun m h => D.z_ne m (congrArg Subtype.val h).symm
  have hb0 : ∀ m, b0 ≠ bz m := fun m h => E.z_ne m (congrArg Subtype.val h).symm
  have haz : az 0 ≠ az 1 := fun h => D.z_inj (congrArg Subtype.val h)
  have hbz : bz (σ 0) ≠ bz (σ 1) := by
    intro h
    have h' : E.z (σ 0) = E.z (σ 1) := congrArg Subtype.val h
    have : σ 0 = σ 1 := by
      have inj : Function.Injective E.z := by
        intro x y hxy
        fin_cases x <;> fin_cases y
        · rfl
        · exact absurd hxy E.z_inj
        · exact absurd hxy.symm E.z_inj
        · rfl
      exact inj h'
    exact absurd (hσ this) (by decide)
  obtain ⟨φ, φ0, φ1, φ2⟩ := three_points (M := UA) (M' := UB) D.genus E.genus a0 (az 0) (az 1)
    (ha0 0) (ha0 1) haz b0 (bz (σ 0)) (bz (σ 1)) (hb0 _) (hb0 _) hbz
  have φz : ∀ m, φ (az m) = bz (σ m) := by
    intro m
    fin_cases m
    exacts [φ1, φ2]
  -- the glued maps
  let lam : A.curve.N → B.curve.N := fun a =>
    if h : a ∈ connectedComponent D.x0 then (φ ⟨a, h⟩).val else E.j (k.lift (D.f a))
  let mu : B.curve.N → A.curve.N := fun b =>
    if h : b ∈ connectedComponent E.x0 then (φ.symm ⟨b, h⟩).val else D.j (k.lift.symm (E.f b))
  have lam_in : ∀ a (h : a ∈ connectedComponent D.x0), lam a = (φ ⟨a, h⟩).val :=
    fun a h => dif_pos h
  have lam_out : ∀ a, a ∉ connectedComponent D.x0 → lam a = E.j (k.lift (D.f a)) :=
    fun a h => dif_neg h
  have mu_in : ∀ b (h : b ∈ connectedComponent E.x0), mu b = (φ.symm ⟨b, h⟩).val :=
    fun b h => dif_pos h
  have mu_out : ∀ b, b ∉ connectedComponent E.x0 → mu b = D.j (k.lift.symm (E.f b)) :=
    fun b h => dif_neg h
  have mu_lam : ∀ a, mu (lam a) = a := by
    intro a
    by_cases h : a ∈ connectedComponent D.x0
    · have hm : lam a ∈ connectedComponent E.x0 := by rw [lam_in a h]; exact (φ ⟨a, h⟩).property
      have e : (⟨lam a, hm⟩ : UB) = φ ⟨a, h⟩ := Subtype.ext (lam_in a h)
      rw [mu_in _ hm, e]
      exact congrArg Subtype.val (φ.symm_apply_apply ⟨a, h⟩)
    · have hm : lam a ∉ connectedComponent E.x0 := by rw [lam_out a h]; exact (E.fj _).1
      rw [mu_out _ hm, lam_out a h, (E.fj _).2, Diffeomorph.symm_apply_apply, (D.jf a h).1]
  have lam_mu : ∀ b, lam (mu b) = b := by
    intro b
    by_cases h : b ∈ connectedComponent E.x0
    · have hm : mu b ∈ connectedComponent D.x0 := by
        rw [mu_in b h]; exact (φ.symm ⟨b, h⟩).property
      have e : (⟨mu b, hm⟩ : UA) = φ.symm ⟨b, h⟩ := Subtype.ext (mu_in b h)
      rw [lam_in _ hm, e]
      exact congrArg Subtype.val (φ.apply_symm_apply ⟨b, h⟩)
    · have hm : mu b ∉ connectedComponent D.x0 := by rw [mu_out b h]; exact (D.fj _).1
      rw [lam_out _ hm, mu_out b h, (D.fj _).2, Diffeomorph.apply_symm_apply, (E.jf b h).1]
  -- smoothness
  have lam_smooth : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω lam := by
    intro a
    by_cases h : a ∈ connectedComponent D.x0
    · have h1 : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (fun x : UA => lam x.val) ⟨a, h⟩ := by
        have e : (fun x : UA => lam x.val) = fun x : UA => (φ x).val :=
          funext fun x => lam_in x.val x.property
        rw [e]
        exact (contMDiff_subtype_val.comp φ.contMDiff) _
      exact (contMDiffAt_subtype_iff (U := UA) (f := lam) (x := ⟨a, h⟩)).1 h1
    · have ho : IsOpen (connectedComponent D.x0)ᶜ := isClosed_connectedComponent.isOpen_compl
      have h1 : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (fun x => E.j (k.lift (D.f x))) a :=
        ((E.j_smooth.comp k.lift.contMDiff) _).comp a
          (D.f_smooth.contMDiffAt (ho.mem_nhds h))
      exact h1.congr_of_eventuallyEq
        (Filter.eventually_of_mem (ho.mem_nhds h) fun x hx => lam_out x hx)
  have mu_smooth : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω mu := by
    intro b
    by_cases h : b ∈ connectedComponent E.x0
    · have h1 : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (fun x : UB => mu x.val) ⟨b, h⟩ := by
        have e : (fun x : UB => mu x.val) = fun x : UB => (φ.symm x).val :=
          funext fun x => mu_in x.val x.property
        rw [e]
        exact (contMDiff_subtype_val.comp φ.symm.contMDiff) _
      exact (contMDiffAt_subtype_iff (U := UB) (f := mu) (x := ⟨b, h⟩)).1 h1
    · have ho : IsOpen (connectedComponent E.x0)ᶜ := isClosed_connectedComponent.isOpen_compl
      have h1 : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (fun x => D.j (k.lift.symm (E.f x))) b :=
        ((D.j_smooth.comp k.lift.symm.contMDiff) _).comp b
          (E.f_smooth.contMDiffAt (ho.mem_nhds h))
      exact h1.congr_of_eventuallyEq
        (Filter.eventually_of_mem (ho.mem_nhds h) fun x hx => mu_out x hx)
  have lam_z : ∀ m, lam (D.z m) = E.z (σ m) := by
    intro m
    rw [lam_in _ (D.z_mem m)]
    exact congrArg Subtype.val (φz m)
  have mu_z : ∀ m, mu (E.z (σ m)) = D.z m := fun m => by rw [← lam_z, mu_lam]
  have lam_x0 : lam D.x0 = E.x0 := by
    rw [lam_in _ mem_connectedComponent]
    exact congrArg Subtype.val φ0
  -- compatibility with the node identifications
  have lam_in_out : ∀ a b, a ∈ connectedComponent D.x0 → a ≠ b → A.curve.ν a = A.curve.ν b →
      B.curve.ν (lam a) = B.curve.ν (lam b) := by
    intro a b ha hne h
    obtain ⟨hb, m, rfl⟩ := D.branch a ha b hne h
    rw [lam_z, lam_out b hb]
    exact hσb m b hne h
  have lam_compat : ∀ a b, A.curve.ν a = A.curve.ν b → B.curve.ν (lam a) = B.curve.ν (lam b) := by
    intro a b h
    by_cases hab : a = b
    · rw [hab]
    by_cases ha : a ∈ connectedComponent D.x0
    · exact lam_in_out a b ha hab h
    by_cases hb : b ∈ connectedComponent D.x0
    · exact (lam_in_out b a hb (Ne.symm hab) h.symm).symm
    rw [lam_out a ha, lam_out b hb]
    exact outer_compat D E k hk ha hb h
  have mu_in_out : ∀ a b, a ∈ connectedComponent E.x0 → a ≠ b → B.curve.ν a = B.curve.ν b →
      A.curve.ν (mu a) = A.curve.ν (mu b) := by
    intro a b ha hne h
    obtain ⟨hb, m', rfl⟩ := E.branch a ha b hne h
    obtain ⟨m, rfl⟩ := hσs m'
    rw [mu_z, mu_out b hb]
    rcases D.z_special m with ⟨w, hne', e⟩ | ⟨i, hi⟩
    · have hw := (D.branch _ (D.z_mem m) w hne' e).1
      have t := hσb m w hne' e
      have hj : E.z (σ m) ≠ E.j (k.lift (D.f w)) := fun hy => (E.fj _).1 (hy ▸ E.z_mem _)
      have hb' : b = E.j (k.lift (D.f w)) := NodalCurve.Paired.unique ⟨hne, h⟩ ⟨hj, t⟩
      rw [hb', (E.fj _).2, Diffeomorph.symm_apply_apply, (D.jf w hw).1]
      exact e
    · have t := hσm m i hi
      exact absurd (mark_smooth B i.castSucc t (h.symm.trans t)) hne
  have mu_compat : ∀ a b, B.curve.ν a = B.curve.ν b → A.curve.ν (mu a) = A.curve.ν (mu b) := by
    intro a b h
    by_cases hab : a = b
    · rw [hab]
    by_cases ha : a ∈ connectedComponent E.x0
    · exact mu_in_out a b ha hab h
    by_cases hb : b ∈ connectedComponent E.x0
    · exact (mu_in_out b a hb (Ne.symm hab) h.symm).symm
    rw [mu_out a ha, mu_out b hb]
    have hk' : k.symm.hom E.pt = D.pt := by
      rw [← hk]
      exact k.hom.symm_apply_apply _
    exact outer_compat E D k.symm hk' ha hb h
  let hom : A.curve.C ≃ B.curve.C :=
    { toFun := fun c => B.curve.ν (lam (Function.surjInv A.curve.ν_surjective c))
      invFun := fun d => A.curve.ν (mu (Function.surjInv B.curve.ν_surjective d))
      left_inv := fun c => by
        have h := mu_compat _ _ (Function.surjInv_eq B.curve.ν_surjective
          (B.curve.ν (lam (Function.surjInv A.curve.ν_surjective c))))
        dsimp only
        rw [h, mu_lam, Function.surjInv_eq A.curve.ν_surjective]
      right_inv := fun d => by
        have h := lam_compat _ _ (Function.surjInv_eq A.curve.ν_surjective
          (A.curve.ν (mu (Function.surjInv B.curve.ν_surjective d))))
        dsimp only
        rw [h, lam_mu, Function.surjInv_eq B.curve.ν_surjective] }
  have hom_ν : ∀ a, hom (A.curve.ν a) = B.curve.ν (lam a) := fun a =>
    lam_compat _ _ (Function.surjInv_eq A.curve.ν_surjective (A.curve.ν a))
  let L : A.curve.N ≃ₘ^ω⟮𝓘(ℂ, ℂ), 𝓘(ℂ, ℂ)⟯ B.curve.N :=
    { toEquiv := ⟨lam, mu, mu_lam, lam_mu⟩
      contMDiff_toFun := lam_smooth
      contMDiff_invFun := mu_smooth }
  refine ⟨{ lift := L, hom := hom, hom_ν := hom_ν, hom_mark := fun i => ?_ }⟩
  induction i using Fin.lastCases with
  | last => rw [← D.x0_mark, hom_ν, lam_x0, E.x0_mark]
  | cast i =>
    obtain ⟨a, ha⟩ := A.curve.ν_surjective (A.mark i.castSucc)
    rw [← ha, hom_ν]
    by_cases h : a ∈ connectedComponent D.x0
    · obtain ⟨m, rfl⟩ := D.mark_mem a h i ha
      rw [lam_z]
      exact hσm m i ha
    · rw [lam_out a h]
      have h1 : q (B.curve.ν (E.j (k.lift (D.f a)))) = q (B.mark i.castSucc) := by
        rw [E.ν_j, ← k.hom_ν, (D.jf a h).2, ha, D.p_mark, k.hom_mark, E.p_mark]
      rcases (E.fib _ _).1 h1 with h2 | h2
      · exact h2
      exfalso
      obtain ⟨c, hc, hce⟩ := h2.2
      have h3 : k.hom (T.mark i) = k.hom D.pt := by
        rw [hk, k.hom_mark, ← E.p_mark, ← hce, E.p_mem hc]
      have h4 : p (A.mark i.castSucc) = D.pt := by rw [D.p_mark]; exact k.hom.injective h3
      obtain ⟨d, hd, hde⟩ := D.mem_of_p h4
      exact h (mark_smooth A i.castSucc ha hde ▸ hd)

end Glue

/-! ### Injectivity of the pointed image -/

theorem pointedImageInjective_of
    (H : ∀ (g n : ℕ) (A : MarkedCurve g n), IsStable (markedRelation g n) A →
      ∀ K : ConnectedComponents A.curve.N, ¬ unstableRational A K)
    (g n : ℕ) (hg : stableRange g n) (A B : StableMarked g (n+1))
    (s : Stabilization (n := n) (r := 1) A.val) (t : Stabilization (n := n) (r := 1) B.val)
    (h : Quotient.mk (UniversalCurve.setoid (markedRelation g n)) (lastImage A s) =
      Quotient.mk (UniversalCurve.setoid (markedRelation g n)) (lastImage B t)) :
    DMcoarsePoint _ A = DMcoarsePoint _ B := by
  obtain ⟨φ, hφ, -, hx⟩ := Quotient.exact h
  obtain ⟨k, hk⟩ := iso_mem_iff.1 hφ
  have hx' : k.hom (s.contract (A.val.mark (Fin.last n))) = t.contract (B.val.mark (Fin.last n)) :=
    (DFunLike.congr_fun hk _).trans hx
  suffices Nonempty (MarkedCurve.Iso A.val B.val) from
    (DMcoarsePoint_eq _ A B).2 (markedIso_iff_nonemptyIso.2 this)
  have R := singleForgetReduction_of_noUnstable H
  -- in the stable case the image point is smooth and unmarked
  have smooth : ∀ (C : StableMarked g (n+1)) (u : Stabilization (n := n) (r := 1) C.val),
      IsStable (markedRelation g n) (dropAux C.val) →
      ¬ (u.contract (C.val.mark (Fin.last n)) ∈ u.target.val.curve.nodes ∨
        ∃ i, u.contract (C.val.mark (Fin.last n)) = u.target.val.mark i) := by
    intro C u hC hsp
    obtain ⟨e, he⟩ := (R g n hg C u).1 hC
    rw [← he] at hsp
    have h' := iso_special e.symm hsp
    have hb : e.symm.hom (e.hom (C.val.mark (Fin.last n))) = C.val.mark (Fin.last n) :=
      e.hom.symm_apply_apply _
    rw [hb] at h'
    rcases h' with h' | ⟨i, hi⟩
    · exact C.val.mark_not_mem_nodes (Fin.last n) h'
    · have hi' : C.val.mark (Fin.last n) = C.val.mark i.castSucc := hi
      exact (Fin.castSucc_lt_last i).ne' (C.val.legal.1 hi')
  have special : ∀ (C : StableMarked g (n+1)) (u : Stabilization (n := n) (r := 1) C.val),
      ¬ IsStable (markedRelation g n) (dropAux C.val) →
      u.contract (C.val.mark (Fin.last n)) ∈ u.target.val.curve.nodes ∨
        ∃ i, u.contract (C.val.mark (Fin.last n)) = u.target.val.mark i := by
    intro C u hC
    obtain ⟨D⟩ := exists_bubble H g n hg C u hC
    have e : D.pt = u.contract (C.val.mark (Fin.last n)) := congrArg u.contract D.x0_mark
    rw [← e]
    exact D.pt_special
  by_cases hA : IsStable (markedRelation g n) (dropAux A.val)
  · by_cases hB : IsStable (markedRelation g n) (dropAux B.val)
    · obtain ⟨e1, he1⟩ := (R g n hg A s).1 hA
      obtain ⟨e2, he2⟩ := (R g n hg B t).1 hB
      let d := (e1.trans k).trans e2.symm
      have hlast : d.hom ((dropAux A.val).curve.ν (lastLift A)) = B.val.mark (Fin.last n) := by
        show e2.hom.symm (k.hom (e1.hom (A.val.curve.ν (lastLift A)))) = _
        rw [lastLift_ν, he1, hx', ← he2]
        exact e2.hom.symm_apply_apply _
      refine ⟨{ lift := d.lift, hom := d.hom, hom_ν := d.hom_ν, hom_mark := fun i => ?_ }⟩
      induction i using Fin.lastCases with
      | last =>
        have e : (dropAux A.val).curve.ν (lastLift A) = A.val.mark (Fin.last n) := lastLift_ν A
        rw [e] at hlast
        exact hlast
      | cast i => exact d.hom_mark i
    · exfalso
      apply smooth A s hA
      have h' := iso_special k.symm (special B t hB)
      rw [← hx'] at h'
      have hb : k.symm.hom (k.hom (s.contract (A.val.mark (Fin.last n))))
          = s.contract (A.val.mark (Fin.last n)) := k.hom.symm_apply_apply _
      rwa [hb] at h'
  · by_cases hB : IsStable (markedRelation g n) (dropAux B.val)
    · exfalso
      apply smooth B t hB
      rw [← hx']
      exact iso_special k (special A s hA)
    · obtain ⟨D⟩ := exists_bubble H g n hg A s hA
      obtain ⟨E⟩ := exists_bubble H g n hg B t hB
      have eD : D.pt = s.contract (A.val.mark (Fin.last n)) := congrArg s.contract D.x0_mark
      have eE : E.pt = t.contract (B.val.mark (Fin.last n)) := congrArg t.contract E.x0_mark
      exact glue D E k (by rw [eD, eE]; exact hx')

/-- **Injectivity** of the pointed universal-curve map: a stable `(g, n+1)`-curve is determined
by its stabilization and the image of the last mark. -/
theorem pointedImageInjective (g n : ℕ) (hg : stableRange g n) (A B : StableMarked g (n+1))
    (s : Stabilization (n := n) (r := 1) A.val) (t : Stabilization (n := n) (r := 1) B.val)
    (h : Quotient.mk (UniversalCurve.setoid (markedRelation g n)) (lastImage A s) =
      Quotient.mk (UniversalCurve.setoid (markedRelation g n)) (lastImage B t)) :
    DMcoarsePoint _ A = DMcoarsePoint _ B :=
  pointedImageInjective_of StableComponents.noUnstableRational_of_isStable g n hg A B s t h

end ImplicitAtlas.Full.DM.Impl.UniversalProjection

import Mathlib
import ImplicitAtlas.Specs.Full.DM.CurveFamilyData
import ImplicitAtlas.Specs.Full.DM.ForgetStabilize
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.Universality.Existence.NodeCharts.Matching.Basic

/-!
# Uniform matched node charts for all nodes of a central fibre

Shrinks the matched charts at the finitely many nodes to a common base neighbourhood and radius,
keeping the charts of distinct nodes disjoint and away from the marked points.
-/

noncomputable section
open scoped Manifold ContDiff Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
open Set Filter Metric

namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.Universality.Existence

variable {g n : ℕ}

/-- Restrict a node chart to a smaller base neighbourhood and radius. -/
def LocalNodeChart.restrict {F : CurveFamilyData g n} {b : F.B} {p : F.T}
    (D : LocalNodeChart F b p) (V : Set F.B) (hV : IsOpen V) (hVD : V ⊆ D.V) (hb : b ∈ V)
    (hp : F.F.proj p = b) (r : ℝ) (hr : 0 < r) (hle : r ≤ D.radius) : LocalNodeChart F b p where
  O := D.O ∩ F.F.proj ⁻¹' V ∩ (fun z => (D.X z, D.Y z)) ⁻¹' (ball 0 r ×ˢ ball 0 r)
  V := V
  radius := r
  X := D.X
  Y := D.Y
  τ := D.τ
  Z := D.Z
  radius_pos := hr
  openO := by
    have h1 : IsOpen (D.O ∩ F.F.proj ⁻¹' V) := D.openO.inter (hV.preimage F.F.proj_continuous)
    have h2 : ContinuousOn (fun z => (D.X z, D.Y z)) (D.O ∩ F.F.proj ⁻¹' V) :=
      (D.holX.continuousOn.prod D.holY.continuousOn).mono inter_subset_left
    exact h2.isOpen_inter_preimage h1 (isOpen_ball.prod isOpen_ball)
  openV := hV
  memO := by
    refine ⟨⟨D.memO, ?_⟩, ?_⟩
    · rw [mem_preimage, hp]; exact hb
    · rw [mem_preimage, D.zeroX, D.zeroY]
      exact ⟨mem_ball_self hr, mem_ball_self hr⟩
  memV := hb
  holX := D.holX.mono fun z hz => hz.1.1
  holY := D.holY.mono fun z hz => hz.1.1
  holτ := D.holτ.mono hVD
  zeroX := D.zeroX
  zeroY := D.zeroY
  zeroτ := D.zeroτ
  over z hz := hz.1.2
  radii z hz := ⟨mem_ball_zero_iff.1 hz.2.1, mem_ball_zero_iff.1 hz.2.2⟩
  mult z hz := D.mult z hz.1.1
  inj z hz z' hz' := D.inj z hz.1.1 z' hz'.1.1
  node z hz := D.node z hz.1.1
  inverse a ha x y hx hy hxy := by
    have h := D.inverse a (hVD ha) x y (lt_of_lt_of_le hx hle) (lt_of_lt_of_le hy hle) hxy
    refine ⟨⟨⟨h.1, ?_⟩, ?_⟩, h.2⟩
    · rw [mem_preimage, h.2.1]; exact ha
    · rw [mem_preimage, h.2.2.1, h.2.2.2]
      exact ⟨mem_ball_zero_iff.2 hx, mem_ball_zero_iff.2 hy⟩
  holZ := D.holZ.mono fun p hp =>
    ⟨hVD hp.1, lt_of_lt_of_le hp.2.1 hle, lt_of_lt_of_le hp.2.2.1 hle, hp.2.2.2⟩

theorem finite_matched_node_charts :
    ∀ (g n : ℕ), stableRange g n → ∀ (F : CurveFamilyData g n) (b : F.B)
      (Q : CurveFamilyData g n) (c : Q.B) (e : MarkedCurve.Iso (F.obj b).val (Q.obj c).val)
      (δ : ℕ) (q : Fin δ → (F.obj b).val.curve.C),
      Function.Injective q →
      (∀ j, q j ∈ (F.obj b).val.curve.nodes) →
      (∀ x, x ∈ (F.obj b).val.curve.nodes → ∃ j, q j = x) →
      δ ≤ 3 * g + n - 3 →
      (∀ x : (F.obj b).val.curve.C,
        (F.realise b x).val ∉ F.F.smoothLocus 𝓘(ℝ, BaseModel g n) 𝓘(ℝ, TotalModel g n) ↔
          x ∈ (F.obj b).val.curve.nodes) →
      (∀ (j : Fin δ) (W : Set F.T) (W' : Set Q.T), IsOpen W → IsOpen W' →
        (F.realise b (q j)).val ∈ W → (Q.realise c (e.hom (q j))).val ∈ W' →
        ∃ D : MatchedNodeChart F b Q c e (q j), D.left.O ⊆ W ∧ D.right.O ⊆ W') →
        ∃ (Vn : Set F.B) (Vn' : Set Q.B) (δr : ℝ)
          (O : Fin δ → Set F.T) (O' : Fin δ → Set Q.T)
          (X Y : Fin δ → F.T → ℂ) (X' Y' : Fin δ → Q.T → ℂ)
          (τ : Fin δ → F.B → ℂ) (τ' : Fin δ → Q.B → ℂ)
          (Z : Fin δ → F.B → ℂ → ℂ → F.T),
        (Function.Injective q) ∧
          (∀ j, q j ∈ (F.obj b).val.curve.nodes) ∧
          (∀ x, x ∈ (F.obj b).val.curve.nodes → ∃ j, q j = x) ∧
          (δ ≤ 3 * g + n - 3) ∧
          (IsOpen Vn) ∧
          (b ∈ Vn) ∧
          (0 < δr) ∧
          (∀ j, IsOpen (O j)) ∧
          (∀ j, (F.realise b (q j)).val ∈ O j) ∧
          (∀ j, ContMDiffOn 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, ℂ) ω (X j) (O j)) ∧
          (∀ j, ContMDiffOn 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, ℂ) ω (Y j) (O j)) ∧
          (∀ j, ContMDiffOn 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, ℂ) ω (τ j) Vn) ∧
          (∀ j, X j (F.realise b (q j)).val = 0) ∧
          (∀ j, Y j (F.realise b (q j)).val = 0) ∧
          (∀ j, τ j b = 0) ∧
          (∀ j, ∀ z ∈ O j, F.F.proj z ∈ Vn) ∧
          (∀ j, ∀ z ∈ O j, ‖X j z‖ < δr ∧ ‖Y j z‖ < δr) ∧
          (∀ j, ∀ z ∈ O j, X j z * Y j z = τ j (F.F.proj z)) ∧
          (∀ j, ∀ z ∈ O j, ∀ z' ∈ O j, F.F.proj z = F.F.proj z' →
          X j z = X j z' → Y j z = Y j z' → z = z') ∧
          (∀ j, ∀ z ∈ O j, (z ∉ F.F.smoothLocus 𝓘(ℝ, BaseModel g n) 𝓘(ℝ, TotalModel g n) ↔
          X j z = 0 ∧ Y j z = 0)) ∧
          (∀ j, ∀ a ∈ Vn, ∀ x y : ℂ, ‖x‖ < δr → ‖y‖ < δr → x * y = τ j a →
          ∃ z ∈ O j, F.F.proj z = a ∧ X j z = x ∧ Y j z = y) ∧
          (∀ j, ∀ a ∈ Vn, ∀ x y : ℂ, ‖x‖ < δr → ‖y‖ < δr → x * y = τ j a →
          Z j a x y ∈ O j ∧ F.F.proj (Z j a x y) = a ∧
            X j (Z j a x y) = x ∧ Y j (Z j a x y) = y) ∧
          (∀ j, ContMDiffOn ((𝓘(ℂ, BaseModel g n).prod 𝓘(ℂ, ℂ)).prod 𝓘(ℂ, ℂ))
            𝓘(ℂ, TotalModel g n) ω
            (fun p : (F.B × ℂ) × ℂ => Z j p.1.1 p.1.2 p.2)
            {p | p.1.1 ∈ Vn ∧ ‖p.1.2‖ < δr ∧ ‖p.2‖ < δr ∧ p.1.2 * p.2 = τ j p.1.1}) ∧
          (∀ j j', j ≠ j' → ∀ a ∈ Vn, ∀ z ∈ O j, F.F.proj z = a →
          ∀ z' ∈ O j', F.F.proj z' = a → z ≠ z') ∧
          (IsOpen Vn') ∧
          (c ∈ Vn') ∧
          (∀ j, IsOpen (O' j)) ∧
          (∀ j, (Q.realise c (e.hom (q j))).val ∈ O' j) ∧
          (∀ j, ContMDiffOn 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, ℂ) ω (X' j) (O' j)) ∧
          (∀ j, ContMDiffOn 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, ℂ) ω (Y' j) (O' j)) ∧
          (∀ j, ContMDiffOn 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, ℂ) ω (τ' j) Vn') ∧
          (∀ j, X' j (Q.realise c (e.hom (q j))).val = 0) ∧
          (∀ j, Y' j (Q.realise c (e.hom (q j))).val = 0) ∧
          (∀ j, τ' j c = 0) ∧
          (∀ j, ∀ z ∈ O' j, Q.F.proj z ∈ Vn') ∧
          (∀ j, ∀ z ∈ O' j, ‖X' j z‖ < δr ∧ ‖Y' j z‖ < δr) ∧
          (∀ j, ∀ z ∈ O' j, X' j z * Y' j z = τ' j (Q.F.proj z)) ∧
          (∀ j, ∀ z ∈ O' j, ∀ z' ∈ O' j, Q.F.proj z = Q.F.proj z' →
          X' j z = X' j z' → Y' j z = Y' j z' → z = z') ∧
          (∀ j, ∀ z ∈ O' j, (z ∉ Q.F.smoothLocus 𝓘(ℝ, BaseModel g n) 𝓘(ℝ, TotalModel g n) ↔
          X' j z = 0 ∧ Y' j z = 0)) ∧
          (∀ j, ∀ a ∈ Vn', ∀ x y : ℂ, ‖x‖ < δr → ‖y‖ < δr → x * y = τ' j a →
          ∃ z ∈ O' j, Q.F.proj z = a ∧ X' j z = x ∧ Y' j z = y) ∧
          (∀ j, ∀ x : (F.obj b).val.curve.C,
          ((F.realise b x).val ∈ O j ↔ (Q.realise c (e.hom x)).val ∈ O' j)) ∧
          (∀ j, ∀ x : (F.obj b).val.curve.C, (F.realise b x).val ∈ O j →
          X j (F.realise b x).val = X' j (Q.realise c (e.hom x)).val ∧
          Y j (F.realise b x).val = Y' j (Q.realise c (e.hom x)).val) ∧
          (∀ j j', j ≠ j' → ∀ a ∈ Vn', ∀ z ∈ O' j, Q.F.proj z = a →
          ∀ z' ∈ O' j', Q.F.proj z' = a → z ≠ z') ∧
          (∀ x : (F.obj b).val.curve.C,
            (F.realise b x).val ∉ F.F.smoothLocus 𝓘(ℝ, BaseModel g n) 𝓘(ℝ, TotalModel g n) →
            ∃ j, (F.realise b x).val ∈ O j) ∧
          (∀ j k, F.F.mark k b ∉ O j) ∧
          (∀ j k, Q.F.mark k c ∉ O' j) := by
  intro g n _ F b Q c e δ q hq hqn hqall hδ henum hmatch
  haveI : T2Space F.T := F.geom.total_hausdorff
  haveI : T2Space Q.T := Q.geom.total_hausdorff
  set p : Fin δ → F.T := fun j => (F.realise b (q j)).val with hpdef
  set p' : Fin δ → Q.T := fun j => (Q.realise c (e.hom (q j))).val with hp'def
  have hpinj : Function.Injective p := fun i j h =>
    hq ((F.realise b).injective (Subtype.ext h))
  have hp'inj : Function.Injective p' := fun i j h =>
    hq (e.hom.injective ((Q.realise c).injective (Subtype.ext h)))
  have hpm : ∀ j k, p j ≠ F.F.mark k b := by
    intro j k h
    have h1 : q j = (F.obj b).val.mark k := by
      refine (F.realise b).injective (Subtype.ext ?_)
      rw [F.mark]
      exact h
    exact (F.obj b).val.mark_not_mem_nodes k (h1 ▸ hqn j)
  have hp'm : ∀ j k, p' j ≠ Q.F.mark k c := by
    intro j k h
    have h1 : e.hom (q j) = e.hom ((F.obj b).val.mark k) := by
      rw [e.hom_mark]
      refine (Q.realise c).injective (Subtype.ext ?_)
      rw [Q.mark]
      exact h
    exact (F.obj b).val.mark_not_mem_nodes k (e.hom.injective h1 ▸ hqn j)
  have hsep : ∀ {T : Type} [TopologicalSpace T] [T2Space T] (p m : Fin δ → T)
      (m' : Fin n → T), Function.Injective p → (∀ j k, p j ≠ m' k) →
      ∃ W : Fin δ → Set T, (∀ j, IsOpen (W j) ∧ p j ∈ W j) ∧
        (∀ i j, i ≠ j → Disjoint (W i) (W j)) ∧ (∀ j k, m' k ∉ W j) := by
    intro T _ _ p _ m hp hm
    have hfin : (range p ∪ range m).Finite := (finite_range p).union (finite_range m)
    obtain ⟨U, hU, hd⟩ := hfin.t2_separation
    refine ⟨fun j => U (p j), fun j => ⟨(hU _).2, (hU _).1⟩, fun i j hij => ?_, fun j k h => ?_⟩
    · exact hd (Or.inl (mem_range_self i)) (Or.inl (mem_range_self j)) fun h => hij (hp h)
    · have := hd (Or.inl (mem_range_self j)) (Or.inr (mem_range_self k)) (hm j k)
      exact Set.disjoint_left.1 this h (hU _).1
  obtain ⟨W, hW, hWd, hWm⟩ := hsep p p (fun k => F.F.mark k b) hpinj hpm
  obtain ⟨W', hW', hW'd, hW'm⟩ := hsep p' p' (fun k => Q.F.mark k c) hp'inj hp'm
  have hD : ∀ j, ∃ D : MatchedNodeChart F b Q c e (q j), D.left.O ⊆ W j ∧ D.right.O ⊆ W' j :=
    fun j => hmatch j (W j) (W' j) (hW j).1 (hW' j).1 (hW j).2 (hW' j).2
  choose D hDW hD'W using hD
  set Vn : Set F.B := ⋂ j, (D j).left.V with hVn
  set Vn' : Set Q.B := ⋂ j, (D j).right.V with hVn'
  set f : Option (Fin δ) → ℝ := fun o => o.elim 1 fun j => (D j).left.radius with hf
  set δr : ℝ := Finset.univ.inf' Finset.univ_nonempty f with hδr
  have hδr0 : 0 < δr := by
    rw [hδr, Finset.lt_inf'_iff]
    rintro (_ | j) _
    · exact one_pos
    · exact (D j).left.radius_pos
  have hle : ∀ j, δr ≤ (D j).left.radius := fun j =>
    Finset.inf'_le f (Finset.mem_univ (some j))
  have hle' : ∀ j, δr ≤ (D j).right.radius := fun j => (D j).radius_eq ▸ hle j
  have hVno : IsOpen Vn := isOpen_iInter_of_finite fun j => (D j).left.openV
  have hVn'o : IsOpen Vn' := isOpen_iInter_of_finite fun j => (D j).right.openV
  have hbV : b ∈ Vn := mem_iInter.2 fun j => (D j).left.memV
  have hcV : c ∈ Vn' := mem_iInter.2 fun j => (D j).right.memV
  have hproj : ∀ x, F.F.proj (F.realise b x).val = b := fun x => (F.realise b x).2
  have hproj' : ∀ x, Q.F.proj (Q.realise c x).val = c := fun x => (Q.realise c x).2
  set L : ∀ j, LocalNodeChart F b (p j) := fun j =>
    (D j).left.restrict Vn hVno (iInter_subset _ j) hbV (hproj _) δr hδr0 (hle j) with hL
  set R : ∀ j, LocalNodeChart Q c (p' j) := fun j =>
    (D j).right.restrict Vn' hVn'o (iInter_subset _ j) hcV (hproj' _) δr hδr0 (hle' j) with hR
  have hLW : ∀ j, (L j).O ⊆ W j := fun j z hz => hDW j hz.1.1
  have hRW : ∀ j, (R j).O ⊆ W' j := fun j z hz => hD'W j hz.1.1
  have hcen : ∀ j x, ((F.realise b x).val ∈ (L j).O ↔ (Q.realise c (e.hom x)).val ∈ (R j).O) := by
    intro j x
    constructor
    · intro h
      have h1 : (F.realise b x).val ∈ (D j).left.O := h.1.1
      have h2 := ((D j).mem_iff x).1 h1
      obtain ⟨hX, hY⟩ := (D j).coord x h1
      refine ⟨⟨h2, ?_⟩, ?_⟩
      · rw [mem_preimage, hproj']; exact hcV
      · rw [mem_preimage, ← hX, ← hY]
        exact h.2
    · intro h
      have h1 : (Q.realise c (e.hom x)).val ∈ (D j).right.O := h.1.1
      have h2 := ((D j).mem_iff x).2 h1
      obtain ⟨hX, hY⟩ := (D j).coord x h2
      refine ⟨⟨h2, ?_⟩, ?_⟩
      · rw [mem_preimage, hproj]; exact hbV
      · rw [mem_preimage, hX, hY]
        exact h.2
  refine ⟨Vn, Vn', δr, fun j => (L j).O, fun j => (R j).O, fun j => (L j).X, fun j => (L j).Y,
    fun j => (R j).X, fun j => (R j).Y, fun j => (L j).τ, fun j => (R j).τ, fun j => (L j).Z,
    hq, hqn, hqall, hδ, hVno, hbV, hδr0, fun j => (L j).openO, fun j => (L j).memO,
    fun j => (L j).holX, fun j => (L j).holY, fun j => (L j).holτ, fun j => (L j).zeroX,
    fun j => (L j).zeroY, fun j => (L j).zeroτ, fun j => (L j).over, fun j => (L j).radii,
    fun j => (L j).mult, fun j => (L j).inj, fun j => (L j).node, ?_, fun j => (L j).inverse,
    fun j => (L j).holZ, ?_, hVn'o, hcV, fun j => (R j).openO, fun j => (R j).memO,
    fun j => (R j).holX, fun j => (R j).holY, fun j => (R j).holτ, fun j => (R j).zeroX,
    fun j => (R j).zeroY, fun j => (R j).zeroτ, fun j => (R j).over, fun j => (R j).radii,
    fun j => (R j).mult, fun j => (R j).inj, fun j => (R j).node, ?_, hcen, ?_, ?_, ?_, ?_, ?_⟩
  · intro j a ha x y hx hy hxy
    have h := (L j).inverse a ha x y hx hy hxy
    exact ⟨_, h.1, h.2⟩
  · intro i j hij a _ z hz _ z' hz' _ h
    exact Set.disjoint_left.1 (hWd i j hij) (hLW i hz) (h ▸ hLW j hz')
  · intro j a ha x y hx hy hxy
    have h := (R j).inverse a ha x y hx hy hxy
    exact ⟨_, h.1, h.2⟩
  · intro j x h
    exact (D j).coord x h.1.1
  · intro i j hij a _ z hz _ z' hz' _ h
    exact Set.disjoint_left.1 (hW'd i j hij) (hRW i hz) (h ▸ hRW j hz')
  · intro x hx
    obtain ⟨j, hj⟩ := hqall x ((henum x).1 hx)
    refine ⟨j, ?_⟩
    rw [← hj]
    exact (L j).memO
  · intro j k h
    exact hWm j k (hLW j h)
  · intro j k h
    exact hW'm j k (hRW j h)

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.Universality.Existence

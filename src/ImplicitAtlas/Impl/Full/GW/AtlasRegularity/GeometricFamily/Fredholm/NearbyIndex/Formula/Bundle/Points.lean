import ImplicitAtlas.Impl.Full.GW.NodalIndexTransfer.Basic
import ImplicitAtlas.Specs.Full.GW.TameGeometry
import ImplicitAtlas.Specs.Full.GW.MarkedNodes

/-! The node pairs, marked points and incidence subspaces on the normalization of a
nodal curve, read in frames of a bundle with fibre `V`.
Pardon, arXiv:1309.2370v6, Appendix B.4, (B.5.7)–(B.5.9). -/
noncomputable section
open ImplicitAtlas.Full.EL ImplicitAtlas.Full.GW
namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Formula.Bundle

/-- Node pairs indexed by the number of nodes and meeting every node list each
node exactly once. -/
theorem node_bijective {Γ : NodalCurve} {A : Type} {S : ChartSystem Γ.N A} {n : ℕ}
    (nd : Fin Γ.numNodes → NodePair S (Fin n))
    (h : ∀ i, Γ.ν (nd i).plus = Γ.ν (nd i).minus)
    (hs : ∀ c ∈ Γ.nodes, ∃ i, Γ.ν (nd i).plus = c) :
    Function.Bijective (fun i : Fin Γ.numNodes => (⟨Γ.ν (nd i).plus,
      (nd i).plus, (nd i).minus, (nd i).ne, rfl, (h i).symm⟩ : ↥Γ.nodes)) := by
  have : Finite ↥Γ.nodes := Γ.nodes_finite.to_subtype
  let en : Fin Γ.numNodes ≃ ↥Γ.nodes :=
    (Finite.equivFinOfCardEq (Set.Nat.card_coe_set_eq Γ.nodes)).symm
  have hsur : Function.Surjective (fun i : Fin Γ.numNodes => (⟨Γ.ν (nd i).plus,
      (nd i).plus, (nd i).minus, (nd i).ne, rfl, (h i).symm⟩ : ↥Γ.nodes)) := fun c => by
    obtain ⟨i, hi⟩ := hs c.1 c.2
    exact ⟨i, Subtype.ext hi⟩
  exact ⟨(Finite.injective_iff_surjective_of_equiv en).2 hsur, hsur⟩

theorem exists_incidence {Γ : NodalCurve} {A V : Type} [NormedAddCommGroup V]
    [NormedSpace ℝ V] (S : ChartSystem Γ.N A)
    (e : ∀ (_ : A) (_ : Γ.N), (Fin (Module.finrank ℝ V) → ℝ) ≃L[ℝ] V)
    {ℓ : ℕ} (mk : Fin ℓ → Γ.C) (hmk : legalMarks Γ.ν mk)
    (T' : Fin ℓ → Submodule ℝ V) (hT : ∀ j, Module.finrank ℝ (V ⧸ T' j) = 2) :
    ∃ (p : Fin Γ.numNodes → NodePair S (Fin (Module.finrank ℝ V)))
      (q : Fin ℓ → MarkedPoint S)
      (T : Fin ℓ → Submodule ℝ (Fin (Module.finrank ℝ V) → ℝ)),
      NodalIndex.DistinctIncidence p q T ∧
      (∀ i, Γ.ν (p i).plus = Γ.ν (p i).minus) ∧
      (∀ c ∈ Γ.nodes, ∃ i, Γ.ν (p i).plus = c) ∧
      (∀ i v, e (p i).minusChart (p i).minus ((p i).glue.mulVec v) =
        e (p i).plusChart (p i).plus v) ∧
      (∀ j, Γ.ν (q j).pt = mk j) ∧
      ∀ j v, v ∈ T j ↔ e (q j).chart (q j).pt v ∈ T' j := by
  have : Finite ↥Γ.nodes := Γ.nodes_finite.to_subtype
  let en : Fin Γ.numNodes ≃ ↥Γ.nodes :=
    (Finite.equivFinOfCardEq (Set.Nat.card_coe_set_eq Γ.nodes)).symm
  have hnode : ∀ c : ↥Γ.nodes, ∃ a b : Γ.N, a ≠ b ∧ Γ.ν a = c.1 ∧ Γ.ν b = c.1 :=
    fun c => c.2
  choose a b hab ha hb using hnode
  choose ch hch using S.cover
  choose z hz using fun j => Γ.ν_surjective (mk j)
  let L : ∀ i : Fin Γ.numNodes, (Fin (Module.finrank ℝ V) → ℝ) ≃L[ℝ]
      (Fin (Module.finrank ℝ V) → ℝ) := fun i =>
    (e (ch (a (en i))) (a (en i))).trans (e (ch (b (en i))) (b (en i))).symm
  have hunit : ∀ i, IsUnit (LinearMap.toMatrixAlgEquiv'
      ((L i).toLinearEquiv.toLinearMap)) := fun i =>
    IsUnit.map LinearMap.toMatrixAlgEquiv'
      (LinearMap.GeneralLinearGroup.ofLinearEquiv (L i).toLinearEquiv).isUnit
  have hmul : ∀ i v, (LinearMap.toMatrixAlgEquiv'
      ((L i).toLinearEquiv.toLinearMap)).mulVec v = L i v := by
    intro i v
    show (LinearMap.toMatrix' ((L i).toLinearEquiv.toLinearMap)).mulVec v = L i v
    rw [← Matrix.toLin'_apply, Matrix.toLin'_toMatrix']
    rfl
  let p : Fin Γ.numNodes → NodePair S (Fin (Module.finrank ℝ V)) := fun i =>
    { plus := a (en i)
      minus := b (en i)
      plusChart := ch (a (en i))
      minusChart := ch (b (en i))
      mem_plus := hch _
      mem_minus := hch _
      ne := hab _
      glue := LinearMap.toMatrixAlgEquiv' ((L i).toLinearEquiv.toLinearMap)
      isUnit_glue := hunit i }
  let q : Fin ℓ → MarkedPoint S := fun j =>
    { pt := z j
      chart := ch (z j)
      mem := hch _ }
  let T : Fin ℓ → Submodule ℝ (Fin (Module.finrank ℝ V) → ℝ) := fun j =>
    (T' j).comap ((e (ch (z j)) (z j)).toLinearEquiv.toLinearMap)
  have hinj : ∀ i k, (en i).1 = (en k).1 → i = k := fun i k h =>
    en.injective (Subtype.ext h)
  refine ⟨p, q, T, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, hz, fun _ _ => Iff.rfl⟩
  · intro i k h
    change a (en i) = a (en k) at h
    exact hinj i k (by rw [← ha (en i), ← ha (en k), h])
  · intro i k h
    change b (en i) = b (en k) at h
    exact hinj i k (by rw [← hb (en i), ← hb (en k), h])
  · intro i k h
    change a (en i) = b (en k) at h
    have hik : i = k := hinj i k (by rw [← ha (en i), ← hb (en k), h])
    subst hik
    exact hab _ h
  · intro j k h
    change z j = z k at h
    exact hmk.1 (by rw [← hz j, ← hz k, h])
  · intro i j h
    change a (en i) = z j at h
    have hm : mk j = (en i).1 := by rw [← hz j, ← h, ha]
    obtain ⟨x, y, hxy, hx, hy⟩ := (en i).2
    exact hmk.2 j ⟨x, y, hxy, hx.trans hm.symm, hy.trans hm.symm⟩
  · intro i j h
    change b (en i) = z j at h
    have hm : mk j = (en i).1 := by rw [← hz j, ← h, hb]
    obtain ⟨x, y, hxy, hx, hy⟩ := (en i).2
    exact hmk.2 j ⟨x, y, hxy, hx.trans hm.symm, hy.trans hm.symm⟩
  · intro j
    exact (Submodule.Quotient.equiv (T j) (T' j) (e (ch (z j)) (z j)).toLinearEquiv
      (Submodule.map_comap_eq_of_surjective
        (e (ch (z j)) (z j)).toLinearEquiv.surjective (T' j))).finrank_eq.trans (hT j)
  · intro i
    exact (ha (en i)).trans (hb (en i)).symm
  · intro c hc
    refine ⟨en.symm ⟨c, hc⟩, ?_⟩
    change Γ.ν (a (en (en.symm ⟨c, hc⟩))) = c
    rw [ha, en.apply_symm_apply]
  · intro i v
    change e (ch (b (en i))) (b (en i))
        ((LinearMap.toMatrixAlgEquiv' ((L i).toLinearEquiv.toLinearMap)).mulVec v) =
      e (ch (a (en i))) (a (en i)) v
    rw [hmul]
    exact (e (ch (b (en i))) (b (en i))).apply_symm_apply _


/-- Two distinct branches with the same image form one of the listed node pairs. -/
theorem node_cover {Γ : NodalCurve} {A ι : Type} [Fintype ι] [DecidableEq ι]
    {S : ChartSystem Γ.N A} {n : ℕ} (p : Fin n → NodePair S ι)
    (h : ∀ i, Γ.ν (p i).plus = Γ.ν (p i).minus)
    (hs : ∀ c ∈ Γ.nodes, ∃ i, Γ.ν (p i).plus = c)
    (z₁ z₂ : Γ.N) (hne : z₁ ≠ z₂) (hν : Γ.ν z₁ = Γ.ν z₂) :
    ∃ i, (z₁ = (p i).plus ∧ z₂ = (p i).minus) ∨ (z₁ = (p i).minus ∧ z₂ = (p i).plus) := by
  obtain ⟨i, hi⟩ := hs (Γ.ν z₁) ⟨z₁, z₂, hne, rfl, hν.symm⟩
  have key : ∀ z, Γ.ν (p i).plus = Γ.ν z → z = (p i).plus ∨ z = (p i).minus := by
    intro z hz
    rcases Γ.fibre_le_two (p i).plus (p i).minus z (h i) hz with h' | h' | h'
    · exact absurd h' (p i).ne
    · exact Or.inl h'.symm
    · exact Or.inr h'.symm
  rcases key z₁ hi with h1 | h1 <;> rcases key z₂ (hi.trans hν) with h2 | h2
  · exact absurd (h1.trans h2.symm) hne
  · exact ⟨i, Or.inl ⟨h1, h2⟩⟩
  · exact ⟨i, Or.inr ⟨h1, h2⟩⟩
  · exact absurd (h1.trans h2.symm) hne

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Formula.Bundle

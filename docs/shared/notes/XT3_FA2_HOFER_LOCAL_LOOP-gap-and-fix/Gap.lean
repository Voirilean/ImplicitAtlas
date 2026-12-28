import ImplicitAtlas.Specs.Full.EL.FloerHoferOrientation

/-!
Evidence for card `XT3_FA2_HOFER_LOCAL_LOOP` (checked only, not submitted).

The two hypotheses of the card (`FloerOrientationCoherent`, existence of inverse transports)
say exactly that the set of orientation isomorphisms realized by self-transports of a datum is
closed under composition and under inverses, i.e. is a subgroup of the automorphism group of a
rank one `ℤ`-module.  That group is `{±1}`, so nothing excludes the full subgroup: the
conclusion ("every self-transport induces the identity") is *equivalent*, modulo the two
hypotheses, to path independence of the transport.  This is the analytic content of
[FH93, Theorem 2] (remark after it) / Pardon §C.13.2, pp. 192-193, and it is missing from the
card's hypotheses.
-/

noncomputable section
namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.LoopTriviality

open ImplicitAtlas.Full.EL

/-- The proposed new specification statement ([FH93, Thm 2 and the remark after it;
Pardon §C.13.2, pp. 192–193]: the Fredholm orientation line of the linearized operator is a
trivial bundle over the space of Floer data, so the isomorphism carried by an actual family of
Floer data depends only on its two ends). -/
def FloerTransportPathIndependentProposed (h : FamilyDet.PathLifting) : Prop :=
  ∀ (T : FloerTarget) (p q : FloerEnd T) (k : ℕ) (δ : ℝ)
    (m m' : FloerModelledDatum T p q k δ) (t₁ t₂ : FloerTransport m m'),
    t₁.orientation h = t₂.orientation h

variable {h : FamilyDet.PathLifting}

/-- Hypothesis 1 says: the realized self-transport isomorphisms are closed under composition. -/
theorem realized_comp (hcoh : FloerOrientationCoherent h)
    {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ : ℝ} {m : FloerModelledDatum T p q k δ}
    {f g : m.orientation ≃ₗ[ℤ] m.orientation}
    (hf : ∃ t : FloerTransport m m, t.orientation h = f)
    (hg : ∃ t : FloerTransport m m, t.orientation h = g) :
    ∃ t : FloerTransport m m, t.orientation h = f.trans g := by
  obtain ⟨t₁, rfl⟩ := hf
  obtain ⟨t₂, rfl⟩ := hg
  exact hcoh T p q k δ m m m t₁ t₂

/-- Hypothesis 2 says: the realized self-transport isomorphisms are closed under inverses. -/
theorem realized_symm
    (hinv : ∀ (T : FloerTarget) (p q : FloerEnd T) (k : ℕ) (δ : ℝ)
        (m m' : FloerModelledDatum T p q k δ) (t : FloerTransport m m'),
        ∃ t' : FloerTransport m' m, t'.orientation h = (t.orientation h).symm)
    {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ : ℝ} {m : FloerModelledDatum T p q k δ}
    {f : m.orientation ≃ₗ[ℤ] m.orientation}
    (hf : ∃ t : FloerTransport m m, t.orientation h = f) :
    ∃ t : FloerTransport m m, t.orientation h = f.symm := by
  obtain ⟨t₁, rfl⟩ := hf
  exact hinv T p q k δ m m t₁

/-- Conversely, the conclusion of the card together with its two hypotheses implies path
independence: adding path independence as a third hypothesis adds *exactly* the missing
content and no more. -/
theorem pathIndependent_of_loop (hcoh : FloerOrientationCoherent h)
    (hinv : ∀ (T : FloerTarget) (p q : FloerEnd T) (k : ℕ) (δ : ℝ)
        (m m' : FloerModelledDatum T p q k δ) (t : FloerTransport m m'),
        ∃ t' : FloerTransport m' m, t'.orientation h = (t.orientation h).symm)
    (hloop : ∀ (T : FloerTarget) (p q : FloerEnd T) (k : ℕ) (δ : ℝ)
        (m : FloerModelledDatum T p q k δ) (t : FloerTransport m m),
        t.orientation h = LinearEquiv.refl ℤ m.orientation) :
    FloerTransportPathIndependentProposed h := by
  intro T p q k δ m m' t₁ t₂
  obtain ⟨t₂', ht₂'⟩ := hinv T p q k δ m m' t₂
  obtain ⟨t₃, ht₃⟩ := hcoh T p q k δ m m' m t₁ t₂'
  have h3 : (t₁.orientation h).trans ((t₂.orientation h).symm) =
      LinearEquiv.refl ℤ m.orientation := by
    rw [← ht₂', ← ht₃, hloop T p q k δ m t₃]
  apply LinearEquiv.ext
  intro y
  have h4 := congrArg (fun e : m.orientation ≃ₗ[ℤ] m.orientation => e y) h3
  have h5 : (t₂.orientation h).symm ((t₁.orientation h) y) = y := by simpa using h4
  have h6 := congrArg (t₂.orientation h) h5
  simpa using h6

/-- Every self-transport forces a positive weight: for `δ ≤ 0` the card's conclusion is
vacuous, since `FloerDataFamily` requires a positive lower bound for the weight. -/
theorem transport_weight_pos {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ : ℝ}
    (m : FloerModelledDatum T p q k δ) (t : FloerTransport m m) : 0 < δ := by
  obtain ⟨F⟩ := t.geometric
  have h1 : F.minWeight ≤ F.weight 0 := F.minWeight_le 0
  rw [F.weight_zero] at h1
  exact lt_of_lt_of_le F.minWeight_pos h1

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.LoopTriviality
end

import ImplicitAtlas.Specs.Full.AN.Floer.SubcurvePieces

/-! Pardon, §C.1.3 (pp. 166–167). Main identifications on the normalization. -/
namespace ImplicitAtlas.Full.AN
open FloerMorse GluingParams CylinderVariation
namespace FloerCylinderDeformation

variable {n k : ℕ} {T : FloerCylinderTree k} {p : FloerMorsePath n k}
  (D : FloerCylinderDeformation T p) (α : GluingParams T.nBubble k)

/-- On a punctured main component both ends have been removed. -/
private def regularAt (T : FloerCylinderTree k) (i : Fin k) (u : RiemannSphere) : Prop :=
  u ≠ T.negEnd i ∧ u ≠ T.posEnd i

private theorem regular_retained (i : Fin k) {u : RiemannSphere}
    (hu : u ∈ T.retainedDomain D.bubbleEnd D.N α (T.main i)) :
    regularAt T i u := by
  have h := hu.1.2
  rw [T.main_piece] at h
  have hf := (T.mem_cylinderDomain_iff i _ (T.main_piece i) u).mp h
  exact ⟨fun e => hf.2 (Or.inl (Prod.ext rfl e)),
    fun e => hf.2 (Or.inr (show (T.main i, u) = T.posPoint i from Prod.ext rfl e))⟩

private theorem regular_inj (i : Fin k) {u v : RiemannSphere}
    (hu : regularAt T i u) (hv : regularAt T i v)
    (h : T.cylinder i (T.main i) u = T.cylinder i (T.main i) v) : u = v :=
  congrArg Subtype.val (@(T.cylinder_main_bijective i).1 ⟨u, hu⟩ ⟨v, hv⟩ h)

private theorem translation_inj (a : ℝ) : Function.Injective (mainGlue a) := by
  intro u v h
  have ht := congrArg Prod.fst h
  have hs := congrArg Prod.snd h
  change u.2 - glueLength a = v.2 - glueLength a at hs
  apply Prod.ext
  · exact ht
  · linarith only [hs]

/-- Data needed for matching at a fixed break. At zero we remember the
two actual ends, never their values under a totalized cylinder map. -/
private def across (j : Fin (k - 1)) (u v : RiemannSphere) : Prop :=
  (α.main j = 0 ∧ u = T.posEnd (leftCopy j) ∧ v = T.negEnd (rightCopy j)) ∨
  (regularAt T (leftCopy j) u ∧ regularAt T (rightCopy j) v ∧
   T.cylinder (leftCopy j) (T.main (leftCopy j)) u ∈ mainTruncated (α.main j) D.N ∧
   mainGlue (α.main j) (T.cylinder (leftCopy j) (T.main (leftCopy j)) u) =
     T.cylinder (rightCopy j) (T.main (rightCopy j)) v)

private theorem locate {x y : T.Preimage} (h : D.mainPair α x y) :
    ∃ j : Fin (k - 1), x.1 = T.main (leftCopy j) ∧ y.1 = T.main (rightCopy j) ∧
      D.across α j x.2 y.2 := by
  rcases h with ⟨j, hz, rfl, rfl⟩ | ⟨j, hx, hy, hu, hv, ht, hg⟩
  · exact ⟨j, rfl, rfl, Or.inl ⟨hz, rfl, rfl⟩⟩
  · rw [hx] at hu ht hg
    rw [hy] at hv hg
    exact ⟨j, hx, hy, Or.inr ⟨D.regular_retained α _ hu,
      D.regular_retained α _ hv, ht, hg⟩⟩

private theorem across_iff (j : Fin (k - 1)) {u v u' v' : RiemannSphere}
    (h : D.across α j u v) (h' : D.across α j u' v') : u = u' ↔ v = v' := by
  rcases h with ⟨h₀, rfl, rfl⟩ | ⟨hu, hv, ht, hg⟩ <;>
    rcases h' with ⟨h₀', rfl, rfl⟩ | ⟨hu', hv', ht', hg'⟩
  · exact iff_of_true rfl rfl
  · exact ((ne_of_gt ht'.1) h₀).elim
  · exact ((ne_of_gt ht.1) h₀').elim
  · constructor
    · rintro rfl
      exact regular_inj _ hv hv' (hg.symm.trans hg')
    · rintro rfl
      exact regular_inj _ hu hu' (translation_inj _ (hg.trans hg'.symm))

private def high (i : Fin k) (u : RiemannSphere) : Prop :=
  u = T.posEnd i ∨ (regularAt T i u ∧ D.N ≤ (T.cylinder i (T.main i) u).2)

private def low (i : Fin k) (u : RiemannSphere) : Prop :=
  u = T.negEnd i ∨ (regularAt T i u ∧ (T.cylinder i (T.main i) u).2 ≤ -D.N)

private theorem across_ends (j : Fin (k - 1)) {u v : RiemannSphere}
    (h : D.across α j u v) : D.high (leftCopy j) u ∧ D.low (rightCopy j) v := by
  rcases h with ⟨_, hu, hv⟩ | ⟨hu, hv, ht, hg⟩
  · exact ⟨Or.inl hu, Or.inl hv⟩
  · refine ⟨Or.inr ⟨hu, ht.2.1⟩, Or.inr ⟨hv, ?_⟩⟩
    rw [← hg]
    exact (mainGlue_mem_right ht).2

private theorem separate_ends (i : Fin k) {u : RiemannSphere}
    (h : D.high i u) (l : D.low i u) : False := by
  rcases h with h | ⟨hr, hh⟩ <;> rcases l with l | ⟨lr, ll⟩
  · exact T.negEnd_ne_posEnd i (l.symm.trans h)
  · exact lr.2 h
  · exact hr.1 l
  · linarith only [D.positive, hh, ll]

private theorem no_cross {x y z : T.Preimage}
    (h : D.mainPair α x y) (h' : D.mainPair α z x) : False := by
  obtain ⟨i, hx, _, hi⟩ := D.locate α h
  obtain ⟨j, _, hx', hj⟩ := D.locate α h'
  have he := T.main_injective (hx'.symm.trans hx)
  have hl := (D.across_ends α j hj).2
  rw [he] at hl
  exact D.separate_ends _ (D.across_ends α i hi).1 hl

private theorem away_pair {x y : T.Preimage} (h : D.mainPair α x y) (e : Fin T.nBubble × Fin 2) :
    x ∉ bubbleDisk T D.bubbleEnd e ∧ y ∉ bubbleDisk T D.bubbleEnd e := by
  obtain ⟨j, hx, hy, hj⟩ := D.locate α h
  obtain ⟨hh, hl⟩ := D.across_ends α j hj
  constructor
  · change (x.1, x.2) ∉ _
    rw [hx]
    apply D.away
    rcases hh with hp | ⟨_, hgt⟩
    · exact Or.inr (Or.inl hp)
    · exact Or.inr (Or.inr (hgt.trans (le_abs_self _)))
  · change (y.1, y.2) ∉ _
    rw [hy]
    apply D.away
    rcases hl with hn | ⟨_, hlt⟩
    · exact Or.inl hn
    · exact Or.inr (Or.inr (le_trans (by linarith only [hlt]) (neg_le_abs _)))

/-- The disjointness and uniqueness conclusions need no extra length estimate:
truncation already places any related points on the two respective ends. -/
theorem mainMatching (_hs : D.Small α) : D.MainMatching α := by
  constructor
  · intro x y h e
    exact h.elim (fun hxy => (D.away_pair α hxy e).1) (fun hyx => (D.away_pair α hyx e).2)
  · intro x y z h h'
    rcases h with h | h <;> rcases h' with h' | h'
    · obtain ⟨i, hx, hy, hi⟩ := D.locate α h
      obtain ⟨j, hx', hz, hj⟩ := D.locate α h'
      have he := congrArg Fin.val (T.main_injective (hx.symm.trans hx'))
      have hij : i = j := Fin.ext he
      subst j
      exact Prod.ext (hy.trans hz.symm) ((D.across_iff α i hi hj).mp rfl)
    · exact (D.no_cross α h h').elim
    · exact (D.no_cross α h' h).elim
    · obtain ⟨i, hy, hx, hi⟩ := D.locate α h
      obtain ⟨j, hz, hx', hj⟩ := D.locate α h'
      have he := congrArg Fin.val (T.main_injective (hx.symm.trans hx'))
      have hij : i = j := Fin.ext (Nat.succ.inj he)
      subst j
      exact Prod.ext (hy.trans hz.symm) ((D.across_iff α i hi hj).mpr rfl)

end FloerCylinderDeformation
end ImplicitAtlas.Full.AN

import ImplicitAtlas.Specs.Full.EL.FloerHoferOrientation

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.LoopTriviality

open ImplicitAtlas.Full.EL

/-- **Loop triviality of the Floer transport orientation** (Pardon §C.13.4–5; [FH93]
Theorem 2 and the remark after it). Assuming coherence of the transport groupoid, existence
of inverse transports, and the analytic path independence of the transport (the triviality of
the Fredholm orientation local system supplied by [FH93, Thm. 2]), every self-transport
`t : FloerTransport m m` acts on the orientation line by the identity: composing `t` with an
inverse transport `t'` yields, by coherence, a self-transport `t''` with orientation
`t.orientation * (t.orientation)⁻¹ = 1`, and path independence identifies `t` with `t''`. -/
theorem proved :
    (∀ h : FamilyDet.PathLifting, FloerOrientationCoherent h) →
    (∀ (h : FamilyDet.PathLifting) (T : FloerTarget) (p q : FloerEnd T) (k : ℕ) (δ : ℝ)
        (m m' : FloerModelledDatum T p q k δ) (t : FloerTransport m m'),
        ∃ t' : FloerTransport m' m, t'.orientation h = (t.orientation h).symm) →
    (∀ h : FamilyDet.PathLifting, FloerTransportPathIndependent h) →
    ∀ (h : FamilyDet.PathLifting) (T : FloerTarget) (p q : FloerEnd T) (k : ℕ) (δ : ℝ)
      (m : FloerModelledDatum T p q k δ) (t : FloerTransport m m),
      t.orientation h = LinearEquiv.refl ℤ m.orientation := by
  intro hcoh hinv hpath h T p q k δ m t
  obtain ⟨t', ht'⟩ := hinv h T p q k δ m m t
  obtain ⟨t'', ht''⟩ := hcoh h T p q k δ m m m t t'
  have hrefl : (t.orientation h).trans (t.orientation h).symm =
      LinearEquiv.refl ℤ m.orientation := LinearEquiv.self_trans_symm _
  have h₂ : t''.orientation h = LinearEquiv.refl ℤ m.orientation := by
    rw [ht'', ht', hrefl]
  exact (hpath h T p q k δ m m t t'').trans h₂

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.LoopTriviality
end

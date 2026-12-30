import ImplicitAtlas.Impl.Full.EQ.MFOpposite.Radial

noncomputable section
open Set Filter Topology Metric Classical
namespace ImplicitAtlas.Full.EQ.MFSquare.OppositeProof
open MFWellPosed.Product MFWellPosed.Face
open MFWellPosed.Sign (coneMap D)

variable {n : ℕ} {α : Type}

/-- Data verified on each half-chart. The label belongs to the ambient stratification. -/
def SideOn (V : Set (Euc (n + 1))) (d : Bool) (label : Euc (n + 2) → α) (s : α)
    (f wall : Euc (n + 1) → Euc (n + 2)) (o a : ℤˣ) : Prop :=
  (∀ x ∈ V, x 0 = 0 → f x = wall x) ∧
  (∀ x ∈ V ∩ strictHalf d, label (f x) = s) ∧
  IsPLMap (Subtype.val : (V ∩ half d : Set (Euc (n + 1))) → Euc (n + 1))
    (fun x => f x.1) ∧
  InjOn f (V ∩ half d) ∧
  (∀ x ∈ V ∩ half d, ‖f x - middle _‖ = 1 / 2) ∧
  ∀ U ⊆ V ∩ strictHalf d, IsOpen U → U.Nonempty → HasPiece U f o a

theorem side_restrict {V B : Set (Euc (n + 1))} {d : Bool} {label : Euc (n + 2) → α}
    {s : α} {f wall : Euc (n + 1) → Euc (n + 2)} {o a : ℤˣ}
    (h : SideOn V d label s f wall o a) (hB : B ⊆ V) {g : Euc (n + 1) → Euc (n + 2)}
    (he : EqOn g f (B ∩ half d)) : SideOn B d label s g wall o a := by
  obtain ⟨hw,hl,hpl,hi,hn,hp⟩ := h
  have hsub : B ∩ half d ⊆ V ∩ half d := fun _ hx => ⟨hB hx.1,hx.2⟩
  refine ⟨fun x hx hx0 => ?_, fun x hx => ?_, ?_, ?_, fun x hx => ?_, ?_⟩
  · rw [he (show x ∈ B ∩ half d from ⟨hx, by simp [half, hx0]⟩)]
    exact hw x (hB hx) hx0
  · rw [he (show x ∈ B ∩ half d from ⟨hx.1,strict_sub d hx.2⟩)]
    exact hl x ⟨hB hx.1,hx.2⟩
  · have e : (fun x : ↥(B ∩ half d) => g x.1) = fun x => f x.1 := funext fun x => he x.2
    rw [e]
    exact pl_mono hsub hpl
  · intro x hx y hy hh
    rw [he hx, he hy] at hh
    exact hi (hsub hx) (hsub hy) hh
  · rw [he hx]
    exact hn x (hsub hx)
  · intro U hU hO hne
    obtain ⟨W,L,hW,hWU,hL,z,hz,hz'⟩ := hp U (fun x hx => ⟨hB (hU hx).1,(hU hx).2⟩) hO hne
    exact ⟨W,L,hW,hWU,fun x hx =>
      (he ⟨(hU (hWU hx)).1,strict_sub d (hU (hWU hx)).2⟩).trans (hL hx),z,hz,hz'⟩

theorem cone_constant {U : Set (Euc n)} (hU : IsOpen U) (hUc : IsPreconnected U)
    (f : Euc n → Euc (n + 1)) (hpl : IsPLMap (Subtype.val : U → Euc n) (fun x => f x.1))
    (hi : InjOn f U) (hn : ∀ x ∈ U, ‖f x - middle _‖ = 1 / 2) :
    ∃ s : ℤˣ, ∀ (A : Set (Euc n)), A ⊆ U → ∀ (o a : ℤˣ), HasPiece A f o a → o * s = a := by
  obtain ⟨s,hs⟩ := MFWellPosed.Sign.proved n U hU hUc (middle _) f hpl (fun x hx he => by
    have h := hn x hx
    rw [he,sub_self,norm_zero] at h
    norm_num at h) (by
      intro x hx y hy t t' ht ht' he
      have e := congrArg norm he
      rw [norm_smul, norm_smul, Real.norm_of_nonneg ht.le, Real.norm_of_nonneg ht'.le,
        hn x hx, hn y hy] at e
      have htt : t = t' := by linarith
      rw [← htt] at he
      exact hi hx hy (sub_left_injective (smul_right_injective (Euc (n + 1)) ht.ne' he)))
  refine ⟨s, ?_⟩
  rintro A hA o a ⟨W,L,hW,hWA,hL,x,hx,ha⟩
  rw [← (hs W L hW (hWA.trans hA) hL x hx).2]
  exact ha

theorem glue_equal {V V' : Set (Euc (n + 1))} {label : Euc (n + 2) → α}
    {s r : α} (hne : s ≠ r) {f g wall : Euc (n + 1) → Euc (n + 2)} {o a b : ℤˣ}
    (hV : V ∈ 𝓝 0) (hV' : V' ∈ 𝓝 0)
    (hf : SideOn V true label s f wall o a) (hg : SideOn V' false label r g wall o b) :
    a = b := by
  obtain ⟨t,ht,hB⟩ := Metric.mem_nhds_iff.1 (inter_mem (inter_mem hV hV') (box_nhd n))
  let B := ball (0 : Euc (n + 1)) t
  have h0 : B ∈ 𝓝 0 := ball_mem_nhds _ ht
  let F := fun x => if x ∈ half true then f x else g x
  have hf' : SideOn B true label s F wall o a :=
    side_restrict hf (fun x hx => (hB hx).1.1) (fun x hx => if_pos hx.2)
  have hg' : SideOn B false label r F wall o b := by
    refine side_restrict hg (fun x hx => (hB hx).1.2) ?_
    intro x hx
    by_cases h : x ∈ half true
    · have hw := half_zero h hx.2
      exact (if_pos h).trans ((hf.1 x (hB hx.1).1.1 hw).trans (hg.1 x (hB hx.1).1.2 hw).symm)
    · exact if_neg h
  obtain ⟨-,hl,hp,hi,hn,hw⟩ := hf'
  obtain ⟨-,hl',hp',hi',hn',hw'⟩ := hg'
  have hpl := glue_pl (show B ⊆ Box n from fun x hx => (hB hx).2) F
    (by intro d; cases d; exact hp'; exact hp)
  have hinj : InjOn F B := by
    intro x hx y hy he
    by_cases h : x ∈ half true ∧ y ∈ half true
    · exact hi ⟨hx,h.1⟩ ⟨hy,h.2⟩ he
    by_cases k : x ∈ half false ∧ y ∈ half false
    · exact hi' ⟨hx,k.1⟩ ⟨hy,k.2⟩ he
    exfalso
    apply hne
    simp [half,δ] at h k
    rcases lt_or_ge (x 0) 0 with hx0 | hx0
    · have hy0 : 0 < y 0 := (h hx0.le)
      rw [← hl x ⟨hx,by simp [strictHalf,δ,hx0]⟩, ← hl' y ⟨hy,by simp [strictHalf,δ,hy0]⟩, he]
    · have hy0 : y 0 < 0 := (k hx0)
      have hx' : 0 < x 0 := lt_of_not_ge (fun h' => (not_le_of_gt (h h')) hy0.le)
      rw [← hl y ⟨hy,by simp [strictHalf,δ,hy0]⟩, ← hl' x ⟨hx,by simp [strictHalf,δ,hx']⟩, he]
  have hnorm : ∀ x ∈ B, ‖F x - middle _‖ = 1 / 2 := by
    intro x hx
    rcases half_cover x with h | h
    · exact hn x ⟨hx,h⟩
    · exact hn' x ⟨hx,h⟩
  obtain ⟨z,hz⟩ := cone_constant isOpen_ball (convex_ball _ _).isPreconnected F hpl hinj hnorm
  exact (hz _ inter_subset_left o a
    (hw _ Subset.rfl (isOpen_ball.inter (strict_open _)) (strict_nonempty _ h0))).symm.trans
    (hz _ inter_subset_left o b
    (hw' _ Subset.rfl (isOpen_ball.inter (strict_open _)) (strict_nonempty _ h0)))

end ImplicitAtlas.Full.EQ.MFSquare.OppositeProof
end

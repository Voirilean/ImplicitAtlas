import ImplicitAtlas.Specs.Full.FA.DecompositionOrder

/-! # The common coarsening of a product and a face map (support for FA02DM)
Pardon §7.1, (7.1.1), (7.1.2), Definition 7.1.7: if `u` is coarsened to `v₁` by one product and
to `v₂` by one face map, then `v₁` and `v₂` have a common elementary coarsening `w` (apply the
same face map to `v₁`, and the same product to `v₂`).  Only the combinatorial data of the
decompositions is used. -/

noncomputable section
namespace ImplicitAtlas.Full.FA.ProdFaceDiamond
open ImplicitAtlas.Full.FA ImplicitAtlas.Full.FA.FlowFactors

variable {Z : SemiBase} {P : Generators Z} {t : FlowTriple P} {u v₁ v₂ : FlowFactors t}

/-- A strictly monotone self-map of `Fin m` into `Fin n` with `n = m` is the identity on values. -/
theorem strictMono_val_eq {m n : ℕ} (f : Fin m → Fin n) (hf : StrictMono f) (e : n = m)
    (x : Fin m) : (f x).val = x.val := by
  subst n
  have he : f = id := le_antisymm hf.le_id hf.id_le
  rw [he]; rfl

/-- A face map keeps the breakpoint labels in place. -/
theorem face_ιa_val (c : Coarsens u v₂) (h : c.IsFace) (x : Fin (v₂.m + 1)) :
    (c.ιa x).val = x.val :=
  strictMono_val_eq c.ιa c.ιa_mono (congrArg Nat.succ h.1.symm) x

/-- A product keeps the chain of vertices in place. -/
theorem prod_ιj_val (c : Coarsens u v₁) (h : c.IsProd) (x : Fin (u.ell + 1)) :
    (c.ιj x).val = x.val :=
  strictMono_val_eq c.ιj c.ιj_mono (congrArg Nat.succ h.2) x

/-- A subsequence of breakpoints preserves admissibility. -/
theorem interval_allowed (u : FlowFactors t) (j : Fin (u.m + 1)) :
    ∀ i : Fin (u.m + 1), i < j →
      u.a i < u.a j ∨ P.action _ (u.label i) < P.action _ (u.label j) := by
  induction j using Fin.induction with
  | zero => intro i hi; exact False.elim (not_lt_of_ge (Fin.zero_le i) hi)
  | succ j ih =>
    intro i hi
    rcases (show i ≤ j.castSucc by exact Nat.le_of_lt_succ hi).eq_or_lt with rfl | hij
    · exact u.admissible j
    rcases ih i hij with ha | hp
    · exact Or.inl (ha.trans_le (u.a_mono (Fin.castSucc_le_succ j)))
    rcases u.admissible j with ha | hq
    · exact Or.inl ((u.a_mono hij.le).trans_lt ha)
    · exact Or.inr (hp.trans hq)

section Construction

/-- The breakpoints of `w` as breakpoints of `v₂`: the breakpoints of `v₁` (a subsequence of
those of `u`), transported along `v₂.m = u.m`. -/
def wIa (c₁ : Coarsens u v₁) (c₂ : Coarsens u v₂) (h₂ : c₂.IsFace) :
    Fin (v₁.m + 1) → Fin (v₂.m + 1) :=
  fun k => (c₁.ιa k).cast (congrArg Nat.succ h₂.1.symm)

theorem wIa_val (c₁ : Coarsens u v₁) (c₂ : Coarsens u v₂) (h₂ : c₂.IsFace) (k : Fin (v₁.m + 1)) :
    (wIa c₁ c₂ h₂ k).val = (c₁.ιa k).val := rfl

theorem wIa_mono (c₁ : Coarsens u v₁) (c₂ : Coarsens u v₂) (h₂ : c₂.IsFace) :
    StrictMono (wIa c₁ c₂ h₂) := fun _ _ hk => c₁.ιa_mono hk

theorem wIa_zero (c₁ : Coarsens u v₁) (c₂ : Coarsens u v₂) (h₂ : c₂.IsFace) :
    wIa c₁ c₂ h₂ 0 = 0 :=
  Fin.ext (by rw [wIa_val, c₁.ιa_first]; rfl)

theorem wIa_last (c₁ : Coarsens u v₁) (c₂ : Coarsens u v₂) (h₂ : c₂.IsFace) :
    wIa c₁ c₂ h₂ (Fin.last v₁.m) = Fin.last v₂.m :=
  Fin.ext (by rw [wIa_val, c₁.ιa_last]; simp [h₂.1])

/-- **The common coarsening.**  Its factors are those of `v₂` with the two factors at the deleted
breakpoint of `c₁` merged; equivalently those of `v₁` with the vertex of `c₂` inserted. -/
def prodFaceW (c₁ : Coarsens u v₁) (c₂ : Coarsens u v₂) (h₂ : c₂.IsFace) : FlowFactors t where
  m := v₁.m
  ell := v₂.ell
  j := v₂.j
  j_mono := v₂.j_mono
  j_first := v₂.j_first
  j_last := v₂.j_last
  a := fun k => v₂.a (wIa c₁ c₂ h₂ k)
  a_mono := v₂.a_mono.comp (wIa_mono c₁ c₂ h₂).monotone
  a_first := by
    dsimp only
    rw [wIa_zero, v₂.a_first]
  a_last := by
    dsimp only
    rw [wIa_last, v₂.a_last]
  label := fun k => v₂.label (wIa c₁ c₂ h₂ k)
  label_first :=
    (congrArg (fun k => (⟨_, v₂.label k⟩ : P.total)) (wIa_zero c₁ c₂ h₂)).trans v₂.label_first
  label_last :=
    (congrArg (fun k => (⟨_, v₂.label k⟩ : P.total)) (wIa_last c₁ c₂ h₂)).trans v₂.label_last
  admissible := fun i =>
    interval_allowed v₂ (wIa c₁ c₂ h₂ i.succ) (wIa c₁ c₂ h₂ i.castSucc)
      (wIa_mono c₁ c₂ h₂ (Fin.castSucc_lt_succ i))

/-- `w` is obtained from `v₂` by one product (the same breakpoint as in `c₁`). -/
def prodFaceD₂ (c₁ : Coarsens u v₁) (c₂ : Coarsens u v₂) (h₂ : c₂.IsFace) :
    Coarsens v₂ (prodFaceW c₁ c₂ h₂) where
  ιa := wIa (v₁ := v₁) c₁ c₂ h₂
  ιa_mono := wIa_mono (v₁ := v₁) c₁ c₂ h₂
  ιa_first := wIa_zero (v₁ := v₁) c₁ c₂ h₂
  ιa_last := wIa_last (v₁ := v₁) c₁ c₂ h₂
  ιj := id
  ιj_mono := strictMono_id
  j_comp _ := rfl
  a_comp _ := rfl
  label_comp _ := rfl

theorem prodFaceD₂_isProd (c₁ : Coarsens u v₁) (h₁ : c₁.IsProd) (c₂ : Coarsens u v₂)
    (h₂ : c₂.IsFace) : (prodFaceD₂ c₁ c₂ h₂).IsProd :=
  ⟨h₁.1.trans h₂.1.symm, rfl⟩

/-- `w` is obtained from `v₁` by one face map (the same vertex as in `c₂`). -/
def prodFaceD₁ (c₁ : Coarsens u v₁) (h₁ : c₁.IsProd) (c₂ : Coarsens u v₂) (h₂ : c₂.IsFace) :
    Coarsens v₁ (prodFaceW c₁ c₂ h₂) where
  ιa := id
  ιa_mono := strictMono_id
  ιa_first := rfl
  ιa_last := rfl
  ιj := fun k => c₂.ιj (k.cast (congrArg Nat.succ h₁.2))
  ιj_mono := fun _ _ hk => c₂.ιj_mono hk
  j_comp k := by
    have key : c₁.ιj (k.cast (congrArg Nat.succ h₁.2)) = k :=
      Fin.ext (by rw [prod_ιj_val c₁ h₁]; rfl)
    calc v₂.j (c₂.ιj (k.cast (congrArg Nat.succ h₁.2)))
        = u.j (k.cast (congrArg Nat.succ h₁.2)) := c₂.j_comp _
      _ = v₁.j (c₁.ιj (k.cast (congrArg Nat.succ h₁.2))) := (c₁.j_comp _).symm
      _ = v₁.j k := congrArg v₁.j key
  a_comp k := by
    have e1 : c₂.ιa (wIa c₁ c₂ h₂ k) = c₁.ιa k :=
      Fin.ext (by rw [face_ιa_val c₂ h₂]; rfl)
    have e2 : u.a (c₂.ιa (wIa c₁ c₂ h₂ k)) =
        (v₁.a k).cast (congrArg Nat.succ h₁.2) := by
      rw [e1]
      apply Fin.ext
      show (u.a (c₁.ιa k)).val = (v₁.a k).val
      rw [c₁.a_comp k, prod_ιj_val c₁ h₁]
    show v₂.a (wIa c₁ c₂ h₂ k) = c₂.ιj ((v₁.a k).cast (congrArg Nat.succ h₁.2))
    rw [c₂.a_comp, e2]
  label_comp k := by
    have e1 : c₂.ιa (wIa c₁ c₂ h₂ k) = c₁.ιa k :=
      Fin.ext (by rw [face_ιa_val c₂ h₂]; rfl)
    show (⟨_, v₂.label (wIa c₁ c₂ h₂ k)⟩ : P.total) = ⟨_, v₁.label k⟩
    refine (c₂.label_comp (wIa c₁ c₂ h₂ k)).trans ?_
    refine (congrArg (fun r => (⟨_, u.label r⟩ : P.total)) e1).trans ?_
    exact (c₁.label_comp k).symm

theorem prodFaceD₁_isFace (c₁ : Coarsens u v₁) (h₁ : c₁.IsProd) (c₂ : Coarsens u v₂)
    (h₂ : c₂.IsFace) : (prodFaceD₁ c₁ h₁ c₂ h₂).IsFace :=
  ⟨rfl, h₂.2.trans (congrArg Nat.succ h₁.2.symm)⟩

end Construction
end ImplicitAtlas.Full.FA.ProdFaceDiamond
end

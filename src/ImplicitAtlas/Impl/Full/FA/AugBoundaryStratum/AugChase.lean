import ImplicitAtlas.Impl.Full.FA.AugBoundaryStratum.Augment
import ImplicitAtlas.Impl.Full.FA.AugBoundaryStratum.Chase

/-!
# Every boundary cocycle of the top stratum comes from the cellular model
-/

noncomputable section

open CategoryTheory
open scoped TensorProduct DirectSum Classical

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 200000

namespace ImplicitAtlas.Full.FA.AugBoundaryStratum

open ImplicitAtlas.Full ImplicitAtlas.Full.FA ImplicitAtlas.Full.FA.AugmentedFlow
open ImplicitAtlas.Full.HA ImplicitAtlas.Full.VA ImplicitAtlas.Full.VA.StratumTotal
open ImplicitAtlas.Full.FA.AugmentedCoherence.AugBoundaryClass
open ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.StratumTotal
open ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Cone

variable (c : GeomContext) (t : FlowTriple c.P) (h : c.F.X.Supp t)

local instance (priority := high) decEqProperChase : DecidableEq (Proper c.F.X h) :=
  fun a b => Classical.propDecidable (a = b)

local instance (priority := high) decEqSubChase :
    DecidableEq {u : c.F.X.Strata t // u ≤ c.top t h} :=
  fun a b => Classical.propDecidable (a = b)

variable (lam : ((topAtlas c t h).orientData.line (cs c t h (c.top t h))).carrier ≃ₗ[ℤ] ℤ)
variable (hd : ∀ (n : ℤ) (x : CellTerm (topB c t h) (topG c t h) n),
  cellD (topB c t h) (topG c t h) (n+1) (cellD (topB c t h) (topG c t h) n x) = 0)
variable (Ψ : cellComplex (topB c t h) (topG c t h) hd ⟶
  totalDiagram (firstDiagram (topG c t h)))

variable (hΨ : ∀ (n : ℤ) (a : Proper c.F.X h)
  (x : ((topG c t h).obj a).X (n + (rank a : ℤ))),
  Ψ.f n (DirectSum.lof c.R _
    (fun a => ↥(((topG c t h).obj a).X (n + (topB c t h).rank a))) a x) =
      psiValue (topB c t h) (topG c t h) n a x)

theorem contract_eR (a : c.F.X.Strata t) {M : Type} [AddCommGroup M] [Module c.R M] (w : M) :
    contractLine c.R (frame c t h lam a) (w ⊗ₜ[c.R] eR c t h lam a) = w := by
  have e4 : frame c t h lam a (basis c t h lam a) = 1 := LinearEquiv.apply_symm_apply _ _
  refine (contractLine_tmul c.R (frame c t h lam a) w (basis c t h lam a)).trans ?_
  rw [e4, Int.cast_one, one_smul]

theorem component_gen_top (m : ℤ) (a : Proper c.F.X h) (r : (rlv c t h (c.top t h)).X m) :
    DirectSum.component c.R _ (fun s => stratumSummand (topAtlas c t h)
        (c.data.valid t (c.top t h)) c.R (unT c t h) (fullSupport _) s m) (cs c t h a.1)
      (gen c t h lam (c.top t h) m r) = 0 := by
  change DirectSum.component c.R _ (fun s => stratumSummand (topAtlas c t h)
      (c.data.valid t (c.top t h)) c.R (unT c t h) (fullSupport _) s m) (cs c t h a.1)
    (DirectSum.lof c.R _ (fun s => stratumSummand (topAtlas c t h)
      (c.data.valid t (c.top t h)) c.R (unT c t h) (fullSupport _) s m)
      (cs c t h (c.top t h)) (r ⊗ₜ[c.R] eR c t h lam (c.top t h))) = 0
  rw [DirectSum.component.of, dif_neg]
  exact fun e => a.2 (congrArg Subtype.val e).symm

theorem eq_zero_of_phi_eq_gen (m n : ℤ) (hmn : m + 1 = n)
    (x : CellTerm (topB c t h) (topG c t h) n) (r : (rlv c t h (c.top t h)).X m)
    (e : phi c t h lam m n hmn x = gen c t h lam (c.top t h) m r) : x = 0 := by
  refine DFinsupp.ext fun a => ?_
  have e' := congrArg (DirectSum.component c.R _ (fun s => stratumSummand (topAtlas c t h)
          (c.data.valid t (c.top t h)) c.R (unT c t h) (fullSupport _) s m) (cs c t h a.1)) e
  have e'' := (phi_component c t h lam m n hmn a x).symm.trans
    (e'.trans (component_gen_top c t h lam m a r))
  have e2 : toRel c t h a _ m (cell_degree c t h a hmn) (x a) ⊗ₜ[c.R] eR c t h lam a.1 = 0 := by
    have k := congrArg (fun w => ((sig c t h a n : ℤˣ) : ℤ) • w) e''
    simp only [← Int.cast_smul_eq_zsmul c.R, smul_smul, ← Int.cast_mul, sig_sq, Int.cast_one,
      one_smul, smul_zero] at k
    exact k
  have e3 : toRel c t h a _ m (cell_degree c t h a hmn) (x a) = 0 := by
    have k := congrArg (contractLine c.R (frame c t h lam a.1)) e2
    rw [contract_eR, map_zero] at k
    exact k
  change x a = 0
  rw [← ofRel_toRel c t h a _ m (cell_degree c t h a hmn) (x a), e3, map_zero]

theorem chase_πι (m n : ℤ) (hmn : m + 1 = n) (y : (HA.totalDiagram (dBd c t h)).X n) :
    piM c t h m n hmn (iotaM c t h m n hmn y) = y := by
  subst hmn
  refine (piM_rfl c t h m _).trans ?_
  refine (congrArg ((spl c t h).fwd₁ m) (iotaM_rfl c t h m y)).trans ?_
  have s0 := (spl_eq c t h m y 0).1
  rwa [map_zero, add_zero] at s0

theorem chase_πinc (m n : ℤ) (hmn : m + 1 = n) (r : (HA.totalDiagram (dRl c t h)).X m) :
    piM c t h m n hmn ((incT c t h).f m r) = 0 := by
  subst hmn
  refine (piM_rfl c t h m _).trans ?_
  exact (fwd_inc c t h m r).1

theorem chase_dec (m n : ℤ) (hmn : m + 1 = n) (x : HA.flagSum (dAbs c t h) m) :
    x = iotaM c t h m n hmn (piM c t h m n hmn x) +
      (show HA.flagSum (dAbs c t h) m from (incT c t h).f m ((spl c t h).fwd₂ m x)) := by
  subst hmn
  refine (spl_dec c t h m x).symm.trans ?_
  refine congrArg₂ (· + ·) ?_ (inc_eq c t h m _).symm
  refine Eq.trans ?_ (iotaM_rfl c t h m _).symm
  exact congrArg _ (piM_rfl c t h m x).symm

theorem chase_πd (a b c' : ℤ) (hab : a + 1 = b) (hbc : b + 1 = c') (x : (HA.totalDiagram (dAbs c t h)).X a) :
    piM c t h b c' hbc ((HA.totalDiagram (dAbs c t h)).d a b x) =
      -((HA.totalDiagram (dBd c t h)).d b c' (piM c t h a b hab x)) := by
  subst hab hbc
  refine (piM_rfl c t h (a+1) _).trans ?_
  refine (congrArg (fun z => (spl c t h).fwd₁ (a+1) z) (tot_d c (dAbs c t h) a x)).trans ?_
  refine ((spl c t h).comm₁ a x).trans ?_
  refine congrArg (fun z => -z) ?_
  refine Eq.trans ?_ (tot_d c (dBd c t h) (a+1) _).symm
  exact congrArg _ (piM_rfl c t h a x).symm

theorem chase_dι (a b c' : ℤ) (hab : a + 1 = b) (hbc : b + 1 = c') (y : (HA.totalDiagram (dBd c t h)).X b) :
    (HA.totalDiagram (dAbs c t h)).d a b (iotaM c t h a b hab y) =
      -(iotaM c t h b c' hbc ((HA.totalDiagram (dBd c t h)).d b c' y)) +
        (show HA.flagSum (dAbs c t h) b from (incT c t h).f b ((uT c t h).f b y)) := by
  subst hab hbc
  refine (congrArg (fun z => (HA.totalDiagram (dAbs c t h)).d a (a+1) z)
    (iotaM_rfl c t h a y)).trans ?_
  refine (tot_d c (dAbs c t h) a _).trans ?_
  refine (iota_d c t h a y).trans ?_
  refine congrArg₂ (· + ·) (congrArg (fun z => -z) ?_) (inc_eq c t h _ _).symm
  refine Eq.trans ?_ (iotaM_rfl c t h (a+1) _).symm
  exact congrArg _ (tot_d c (dBd c t h) (a+1) y).symm

theorem chase_dφ (a b c' : ℤ) (hab : a + 1 = b) (hbc : b + 1 = c')
    (x : (cellComplex (topB c t h) (topG c t h) hd).X b) :
    (totT c t h).d a b (phi c t h lam a b hab x) =
      phi c t h lam b c' hbc ((cellComplex (topB c t h) (topG c t h) hd).d b c' x) +
        (show topTerm c t h b from
          (topArrow c t h lam).f b (tM c t h (b-1) b (sub_add_cancel b 1) x)) := by
  subst hab hbc
  have e1 : (cellComplex (topB c t h) (topG c t h) hd).d (a+1) (a+1+1) x =
      cellD (topB c t h) (topG c t h) (a+1) x := by
    unfold cellComplex
    rw [CochainComplex.of_d]
    rfl
  rw [stratumTotal_d, e1]
  change stratumD (topAtlas c t h) (c.data.valid t (c.top t h)) c.R (unT c t h)
    (fullSupport _) a (phi c t h lam a (a+1) rfl x) =
    phi c t h lam (a+1) (a+1+1) rfl (cellD (topB c t h) (topG c t h) (a+1) x) +
      gen c t h lam (c.top t h) (a+1) (tM c t h (a+1-1) (a+1) (sub_add_cancel _ 1) x)
  rw [tM_congr c t h (a+1-1) a (a+1) (by ring) _ rfl]
  exact d_phi c t h lam a x

theorem chase_decT (m n : ℤ) (hmn : m + 1 = n) (s : topTerm c t h m) :
    ∃ x : (cellComplex (topB c t h) (topG c t h) hd).X n,
      ∃ r : (HA.totalDiagram (dRl c t h)).X m,
        s = phi c t h lam m n hmn x +
          (show topTerm c t h m from (topArrow c t h lam).f m r) := by
  refine DirectSum.induction_on s ?_ (fun u z => ?_) (fun s₁ s₂ h₁ h₂ => ?_)
  · exact ⟨0, 0, by rw [map_zero, map_zero, add_zero]⟩
  · obtain ⟨a, rfl⟩ : ∃ a, cs c t h a = u := ⟨u.1, Subtype.ext rfl⟩
    have hz := tmul_eR c t h lam a z
    set w := contractLine c.R (frame c t h lam a) z with hw
    by_cases ha : a = c.top t h
    · subst ha
      refine ⟨0, w, ?_⟩
      rw [map_zero, zero_add]
      exact congrArg _ hz.symm
    · set a' : Proper c.F.X h := ⟨a, ha⟩ with ha'
      refine ⟨DirectSum.lof c.R _
        (fun a => ↥(((topG c t h).obj a).X (n + (topB c t h).rank a))) a'
        (((sig c t h a' n : ℤˣ) : ℤ) •
          ofRel c t h a' _ m (cell_degree c t h a' hmn) w), 0, ?_⟩
      rw [map_zero, add_zero]
      refine Eq.trans ?_ (phi_lof c t h lam m n hmn a' _).symm
      unfold phiAt
      rw [LinearMap.smul_apply, LinearMap.comp_apply, map_zsmul, map_zsmul, smul_smul,
        sig_sq, one_smul, toRel_ofRel]
      exact congrArg _ hz.symm
  · obtain ⟨x₁, r₁, e₁⟩ := h₁
    obtain ⟨x₂, r₂, e₂⟩ := h₂
    refine ⟨x₁ + x₂, r₁ + r₂, ?_⟩
    rw [map_add, map_add, e₁, e₂]
    abel

include hΨ in
theorem chase_haug (m n : ℤ) (hmn : m + 1 = n) (x : (cellComplex (topB c t h) (topG c t h) hd).X n) :
    piM c t h m n hmn ((gT c t h lam).f m (phi c t h lam m n hmn x)) = augM c t h hd Ψ n x := by
  change CellTerm (topB c t h) (topG c t h) n at x
  subst hmn
  refine (piM_rfl c t h m _).trans ?_
  change (spl c t h).fwd₁ m ((gT c t h lam).f m (phi c t h lam m (m+1) rfl x)) =
    augM c t h hd Ψ (m+1) x
  refine DirectSum.induction_on x ?_ (fun a y => ?_) (fun x y hx hy => ?_)
  · simp only [map_zero]
  · exact haug_lof c t h lam hd Ψ hΨ m a y
  · simp only [map_add]
    rw [hx, hy]

/-- The data of the chase for the top stratum. -/
def chase : ChaseData (cellComplex (topB c t h) (topG c t h) hd) (totT c t h)
    (HA.totalDiagram (dAbs c t h)) (HA.totalDiagram (dBd c t h))
    (HA.totalDiagram (dRl c t h)) where
  g := gT c t h lam
  top := topArrow c t h lam
  inc := incT c t h
  u := uT c t h
  π := piM c t h
  ι := iotaM c t h
  ρ := fun m => (spl c t h).fwd₂ m
  φ := fun m n hmn => phi c t h lam m n hmn
  t := fun n => tM c t h (n-1) n (sub_add_cancel n 1)
  aug := augM c t h hd Ψ
  πι := chase_πι c t h
  πinc := chase_πinc c t h
  dec := chase_dec c t h
  ρinc := fun m r => (fwd_inc c t h m r).2
  πd := chase_πd c t h
  dι := chase_dι c t h
  gtop := g_top c t h lam
  dφ := chase_dφ c t h lam hd
  φtop := fun m n hmn x r e => eq_zero_of_phi_eq_gen c t h lam m n hmn x r e
  decT := chase_decT c t h lam hd
  haug := chase_haug c t h lam hd Ψ hΨ
  quasi := fun i =>
    gHom_bijective (topAtlas c t h) (c.data.valid t (c.top t h)) c.R (unT c t h)
      (cs c t h (c.top t h)) (lamT c t h lam) (hAT c t h)
      (fun x => ((topAtlas c t h).baseStrata.level x).2)
      (locallyOrientable_subB c t (c.top t h)) (fullSupport _) i

/-- Every cocycle of the boundary cochains of the top stratum is, up to a coboundary, the
augmentation of a cocycle of the homotopy colimit of the lower strata. -/
theorem exists_augTop (y : (HA.totalDiagram (dBd c t h)).X 1)
    (hy : (HA.totalDiagram (dBd c t h)).d 1 2 y = 0) :
    ∃ x : HA.flagSum (firstDiagram (topG c t h)) 1,
      HA.flagD (firstDiagram (topG c t h)) 1 x = 0 ∧
      ∃ w : (HA.totalDiagram (dBd c t h)).X 0,
        theta0 c t h 1 (augTop (bdDiag (c.coh t)) (c.top t h) (le_topS c t h) 1 x) =
          y + (HA.totalDiagram (dBd c t h)).d 0 1 w := by
  obtain ⟨hd, Ψ, hΨ, _⟩ := ImplicitAtlas.Impl.Full.FA.AugBoundaryAlgebra.Psi.proved c.R
    (Proper c.F.X h) (topB c t h) (topG c t h)
  obtain ⟨lam⟩ := ((topAtlas c t h).orientData.line (cs c t h (c.top t h))).rankOne
  obtain ⟨x, hx, w, hw⟩ := aug_surj (chase c t h lam hd Ψ hΨ) (-1) 0 1 2 (by norm_num)
    (by norm_num) (by norm_num) y hy
  refine ⟨Ψ.f 1 x, ?_, w, ?_⟩
  · have e := ConcreteCategory.congr_hom (Ψ.comm 1 2) x
    change (HA.totalDiagram (firstDiagram (topG c t h))).d 1 2 (Ψ.f 1 x) =
      Ψ.f 2 ((cellComplex (topB c t h) (topG c t h) hd).d 1 2 x) at e
    rw [hx, map_zero] at e
    have e' : (HA.totalDiagram (firstDiagram (topG c t h))).d 1 (1+1) (Ψ.f 1 x) = 0 := e
    rwa [HA.totalDiagram_d] at e'
  · have e : augM c t h hd Ψ 1 x = theta0 c t h 1
        (augTop (bdDiag (c.coh t)) (c.top t h) (le_topS c t h) 1 (Ψ.f 1 x)) := by
      unfold augM
      rw [show (1 : ℤ) - 1 = 0 by ring, zpow_zero, Units.val_one, one_smul]
      rfl
    exact e.symm.trans hw

end ImplicitAtlas.Full.FA.AugBoundaryStratum

end

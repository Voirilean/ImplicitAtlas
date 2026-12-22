import ImplicitAtlas.Specs.BarTotal

open CategoryTheory
open scoped Classical DirectSum
noncomputable section
namespace ImplicitAtlas
variable {S : Type} [PartialOrder S] [Fintype S] (F : HomDiagram S)

theorem verify_d25_X (q : ℤ) :
    (barTotal F).X q = ModuleCat.of ℚ (⨁ p : ℕ, BarColumn F p (q + (p : ℤ))) := rfl
theorem verify_d25_in (p : ℕ) (q : ℤ) :
    barTotalIn F p q = DirectSum.lof ℚ ℕ (fun r => BarColumn F r (q + (r : ℤ))) p := rfl
theorem verify_d25_zero (q : ℤ) (σ : BarFlag S 0)
    (x : (barTerm F σ).X (q + (0 : ℕ))) :
    (barTotal F).d q (q+1) (barTotalIn F 0 q (barIn F 0 _ σ x)) =
      barTotalIn F 0 (q+1) (barIn F 0 _ σ
        ((barTerm F σ).d (q + (0 : ℕ)) (q+1 + (0 : ℕ)) x)) := barTotal_zero F q σ x
theorem verify_d25_succ (q : ℤ) (p : ℕ) (σ : BarFlag S (p+1))
    (x : (barTerm F σ).X (q + ((p+1 : ℕ) : ℤ))) :
    (barTotal F).d q (q+1) (barTotalIn F (p+1) q (barIn F (p+1) _ σ x)) =
      barTotalIn F p (q+1)
        (cast (congrArg (BarColumn F p)
          (show q + ((p+1 : ℕ) : ℤ) = q+1 + (p : ℤ) by omega))
          (barHorizontal F p _ (barIn F (p+1) _ σ x))) +
      ((-1 : ℚ) ^ (p+1)) • barTotalIn F (p+1) (q+1)
        (barIn F (p+1) _ σ ((barTerm F σ).d (q + ((p+1 : ℕ) : ℤ))
          (q+1 + ((p+1 : ℕ) : ℤ)) x)) := barTotal_succ F q p σ x

end ImplicitAtlas
end

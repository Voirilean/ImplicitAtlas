import ImplicitAtlas.Specs.BarHorizontal

open CategoryTheory
noncomputable section
namespace ImplicitAtlas


open scoped Classical DirectSum
variable {S : Type} [PartialOrder S] [Fintype S]

variable (F : HomDiagram S) (p : ℕ) (q : ℤ)


theorem verify_d22_in (σ : BarFlag S p) :
    barIn F p q σ = DirectSum.lof ℚ (BarFlag S p)
      (fun τ => ↥((barTerm F τ).X q)) σ := rfl

theorem verify_d22_barHorizontal_in (σ : BarFlag S (p+1)) (x : (barTerm F σ).X q) :
    barHorizontal F p q (barIn F (p+1) q σ x) =
      ∑ i : Fin (p+2), ((-1 : ℚ) ^ i.val) •
        barIn F p q (barFace σ i) ((barFaceMap F σ i).f q x) := barHorizontal_in F p q σ x

theorem verify_d22_barHorizontal_sq (x : BarColumn F (p+2) q) :
    barHorizontal F p q (barHorizontal F (p+1) q x) = 0 := barHorizontal_sq F p q x


end ImplicitAtlas
end

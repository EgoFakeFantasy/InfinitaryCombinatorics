import InfinitaryCombinatorics.PCF.EarlyFlatOmission

/-!
# A non-low inner endpoint forces an actual earlier original row on the inner law
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν ρ σ : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i t : Point δ} {C S : Set (Point δ)} {K U : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {a d : ℕ}
  {e : ℕ → Point δ} {c : ℕ → Cardinal.{u}} {L : Ideal (ULift.{u} ℕ)}
  {V : ULift.{u} ℕ → Ideal (Point δ)}
  {f : ℕ → Point δ} {b : ℕ → Cardinal.{u}} {m n R : ℕ}
  {x : Point δ → ℕ → Point δ} {q : Point δ → Point δ}
  {v : Point δ → ℕ → Point δ → Cardinal.{u}} {H : Point δ → Point δ → ℕ}
  {h : Point δ → ℕ}
  {M : Point δ → ℕ}
  {g : Point δ → ℕ}
  {P : Ideal (Point δ × ℕ)}
  {y : ℕ → Point δ → Cardinal.{u}} {A : Point δ → ℕ}
  {V' : Ideal (Point δ × ℕ)}
  {Z : Point δ → ℕ → Point δ → Ordinal.{u}}
  {D : Point δ → Cardinal.{u}} {B : Point δ → ℕ → Cardinal.{u}}
  {R' : ℕ} {T : Set (Point δ)}
  {s : ∀ j, Point (D j) → Section (fun l => finStep (k l) (a+n+1))}
  {Y : Point τ → Section D}
  {F : Point τ → Section (fun l => finStep (k l) (a+n+1))}
  {α : Point τ} {z : Section D} {g' : Point δ → Ordinal.{u}} {r l : ℕ}

theorem SimultaneousFirstBlock.earlier_true
    (p : SimultaneousFirstBlock k μ S i t a R e c b)
    (hk : ∀ j, ℵ₀ ≤ k j)
    {u : Point τ → Section (fun j => finStep (k j) (n+1))}
    (hs : RowScale ((Ideal.finiteSet ℕ).pushforward e) u)
    (hv : ν.IsRegular) (hz : Order.cof (Iio α) = ν)
    (hc : ScaleCut ((Ideal.finiteSet ℕ).pushforward e) u α g')
    (hn : ¬ ((Ideal.finiteSet ℕ).pushforward e).Eventually fun j => (g' j).cof < k j) :
    ∃ m ∈ Finset.range n, HasTrueCofinality
      (frame (fun j => finStep (k j) (m+1)) ((Ideal.finiteSet ℕ).pushforward e)) (length ν) := by
  by_contra! ho
  apply hn
  apply p.screen.low_of_omitted hk p.singular (fun _ ha => ha) hv _ hs hz hc
  intro m hm he
  apply ho m (Finset.mem_range.mpr hm)
  rw [← he]
  exact p.screen.actual m

end InfinitaryCombinatorics.PCF

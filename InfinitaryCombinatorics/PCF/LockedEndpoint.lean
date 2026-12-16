import InfinitaryCombinatorics.PCF.LockedOmissions

/-!
# Actual low cofinalities for arbitrary extensions of the flattened Fréchet law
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
  {d' : ℕ → Cardinal.{u}} {L' : ℕ → Point δ → Cardinal.{u}}
  {J : Ideal (Point δ)}

/-- The scale may be given directly over J. We neither decompose J
nor ask it to be an ultrafilter. The same lower threshold works
on the early positive rows as well, whenever the cut exists. -/
theorem LockedReadings.low (z : LockedReadings k i t a R' e f x c d')
    (ha : ∀ l, ℵ₀ ≤ k l) (hr : R' ≤ r)
    (hl : (((Ideal.finiteSet ℕ).pushforward f).fubini (innerCutLaw x)).Le J)
    {F : Point τ → Section (fun l => finStep (k l) (m+1))}
    (p : RowScale J F) (hz : Order.cof (Iio α) = finStep (k i) (r+1))
    (hc : ScaleCut J F α g') :
    J.Eventually fun l => (g' l).cof < k l := by
  by_contra hn
  obtain ⟨U,hu,hle,hg⟩ :=
    (SetIdeal.positive_iff_ultra J {l | ¬ (g' l).cof < k l}).mp hn
  have he : (((Ideal.finiteSet ℕ).pushforward f).fubini (innerCutLaw x)).Le U :=
    fun Y hy => hle _ (hl Y hy)
  have hv := finStep_regular (ha i) r
  obtain ⟨u,_,_⟩ := fundamental hz.symm
  obtain ⟨x₀⟩ := point_nonempty hv
  letI : Nonempty (Iio α) := ⟨u x₀⟩
  have hc' : ScaleCut U F α g' := OrdinalProduct.ExactUpper.mono hc hle
  have p' : RowScale U F := by
    refine ⟨fun _ _ hx => hle _ (p.inc hx),fun y => ?_⟩
    obtain ⟨l,h⟩ := p.cofinal y
    exact ⟨l,hle _ h⟩
  obtain ⟨l,_,ht⟩ := hc'.slot p' hu ha (he _ z.singular) hv hz
    (U.eventually_mono hg fun _ hj => le_of_not_gt hj)
  exact z.forbid ha hr hu.1 he l ht

end InfinitaryCombinatorics.PCF

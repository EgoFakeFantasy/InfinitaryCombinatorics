import InfinitaryCombinatorics.PCF.ReturnRowLength

/-!
# Eliminate the earlier-row alternative on this unextended flattened law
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

/-- Crucially this conclusion holds on W itself, although the
individual D j are only Fréchet laws. No disintegration of arbitrary
ultrafilters above W is used. -/
theorem ReturnedCutSpine.clean (w : ReturnedCutSpine k μ S T i t a R e x q B b)
    (ha : ∀ j, ℵ₀ ≤ k j)
    (hk : K.IsUltrafilterDual) (he : ((Ideal.finiteSet ℕ).pushforward e).Le K)
    (ho : EarlyFlatOmission k i (K.fubini (innerCutLaw x)) a R') (hr : R' ≤ r)
    (hs : ∀ j ∈ range e, RowScale (innerCutLaw x j) (s j))
    (p : SplitCutReadings K (innerCutLaw x) s Y F α z g' (k i) (finStep (k i) (r+1))) :
    (K.fubini (innerCutLaw x)).Eventually fun l => (g' l).cof < k l := by
  by_contra hn
  obtain ⟨m,_,_,ht⟩ := w.earlier_read ha hk (w.split hk.1 he) hs p hn
  have hal : a < m := lt_of_not_ge (fun hma => ho r hr m hma ht)
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le hal.le
  have hb := w.flat_high hk he ht
  exact (finStep_lt_omegaStep (k i) (r+1)).not_ge
    (((lt_finStep_succ _ _).le.trans (w.self.late l).1).trans hb)

end InfinitaryCombinatorics.PCF

import InfinitaryCombinatorics.PCF.LockFlattened

/-!
# All positive-row exclusions persist on arbitrary extensions of the double ideal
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

theorem LockedReadings.forbid (z : LockedReadings k i t a R' e f x c d')
    (ha : ∀ l, ℵ₀ ≤ k l) (hr : R' ≤ r)
    (hu : U.IsProper)
    (hl : (((Ideal.finiteSet ℕ).pushforward f).fubini (innerCutLaw x)).Le U)
    (m : ℕ) :
    ¬HasTrueCofinality (frame (fun l => finStep (k l) (m+1)) U)
      (length (finStep (k i) (r+1))) :=
  fun ht => z.excluded r hr m (unique_tcf _
    (horizontalRow_extension ha z.proper hu hl (z.flat (m+1))) ht)

end InfinitaryCombinatorics.PCF

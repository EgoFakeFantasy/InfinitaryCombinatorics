import InfinitaryCombinatorics.PCF.OrderedRowBounds

/-!
# First-block witnesses with strictly increasing cuts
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

open OrdinalProduct

/-- The actual scale is supplied by the caller. The baseline may
depend on all of its terms. -/
theorem SimultaneousFirstBlock.ordered_slots
    (w : SimultaneousFirstBlock k μ S i t a R e c b)
    (h : CutRowData k μ G C) (n : ℕ)
    {s : Point (c (n+1)) → Section (fun j => finStep (k j) (a+n+1))}
    (p : RowScale ((Ideal.finiteSet ℕ).pushforward e) s)
    (F : Section (fun j => finStep (k j) (a+n+1))) :
    ∃ (z : ℕ → Point (c (n+1))) (d : ℕ → Point δ → Ordinal.{u}),
      StrictMono z ∧ LowCutRows k i R e (fun r l => (d r l).cof) ∧
      (∀ r, Order.cof (Iio (z r)) = finStep (k i) (R+r+1) ∧
        ScaleCut ((Ideal.finiteSet ℕ).pushforward e) s (z r) (d r)) ∧
      ∀ r, ((Ideal.finiteSet ℕ).pushforward e).Eventually fun l =>
        sectionOrd F l < d r l ∧ d r l ≤ ordinalRows s (z r) l ∧ d r l < d (r+1) l := by
  classical
  have hp (r : ℕ) := (w.cuts _ (Ideal.finiteSet_isProper.pushforward e)
    (fun _ h => h) n (R+r) (Nat.le_add_right _ _)).profiles s p
  have ht := true_length_regular (fun j => finStep_regular (h.aleph j) (a+n))
    (Ideal.finiteSet_isProper.pushforward e) (w.actual (n+1))
  obtain ⟨x,hx⟩ := p.cofinal F
  obtain ⟨z,hinc,hxz,hz⟩ := stationary_cut_list ht hp x
  choose d hd using fun r => (hz r).2
  exact ⟨z,d,hinc,⟨fun r j => ((hd r).2.1 j).1,fun r j => ((hd r).2.1 j).2,
    fun r => (hd r).2.2.1,fun r => (hd r).2.2.2⟩,fun r => ⟨(hz r).1,(hd r).1⟩,
    p.cut_steps F hx hinc hxz (fun r => (hd r).1)⟩

end InfinitaryCombinatorics.PCF

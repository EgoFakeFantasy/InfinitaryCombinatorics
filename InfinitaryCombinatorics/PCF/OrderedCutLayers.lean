import InfinitaryCombinatorics.PCF.OrderedRowSweep

/-!
# Ordered inner ladders in a prescribed original product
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

/-- The countably many cuts are on one and the same scale of an
original fixed row. Their ordering certificate is simultaneous below
the stated cap, not an intersection of countably many cofinite sets. -/
structure OrderedCutLayer (k : Point δ → Cardinal.{u}) (S : Set (Point δ)) (i : Point δ)
    (R : ℕ) (e : ℕ → Point δ) (d : ℕ → Point δ → Ordinal.{u}) (H : Point δ → ℕ)
    {τ : Cardinal.{u}} {n : ℕ} (s : Point τ → Section (fun j => finStep (k j) (n+1)))
    (F : Section (fun j => finStep (k j) (n+1))) : Prop where
  data : LowCutLayer k S i R e (fun r l => (d r l).cof) H
  original : RowScale ((Ideal.finiteSet ℕ).pushforward e) s
  bounds : ∃ z : ℕ → Point τ, StrictMono z ∧
    (∀ r, Order.cof (Iio (z r)) = finStep (k i) (R+r+1) ∧
      ScaleCut ((Ideal.finiteSet ℕ).pushforward e) s (z r) (d r)) ∧
    ((Ideal.finiteSet ℕ).pushforward e).Eventually fun l => ∀ r ≤ H l,
      sectionOrd F l < d r l ∧ d r l ≤ ordinalRows s (z r) l ∧ d r l < d (r+1) l

theorem SimultaneousFirstBlock.ordered_layer
    (w : SimultaneousFirstBlock k μ S i t a R e c b)
    (h : CutRowData k μ G C) (n : ℕ)
    {s : Point (c (n+1)) → Section (fun j => finStep (k j) (a+n+1))}
    (p : RowScale ((Ideal.finiteSet ℕ).pushforward e) s)
    (F : Section (fun j => finStep (k j) (a+n+1))) :
    ∃ d H, OrderedCutLayer k S i R e d H s F := by
  obtain ⟨z,d,hz,hr,hc,hs⟩ := w.ordered_slots h n p F
  obtain ⟨H,hH,hpass⟩ := w.screened_rows h hr hs
  exact ⟨d,H,⟨w.increasing,w.sites,w.finalSeg,hr,hH,a+n,c (n+1),s,p,
    fun r => ⟨z r,d r,(hc r).1,(hc r).2,rfl⟩⟩,p,z,hz,hc,hpass⟩

end InfinitaryCombinatorics.PCF

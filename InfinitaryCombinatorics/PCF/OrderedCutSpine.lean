import InfinitaryCombinatorics.PCF.OrderedCutLayers

/-!
# Fixing the stationary skeleton before scale and baseline selection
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

/-- The owner map, inner ladders and their entire row-length schedules
are fixed before choosing any late row, scale or lower bound. -/
structure OrderedCutSpine (k : Point δ → Cardinal.{u}) (μ : Cardinal.{u})
    (S : Set (Point δ)) (i : Point δ) (a R : ℕ) (e : ℕ → Point δ)
    (x : Point δ → ℕ → Point δ) (q : Point δ → Point δ)
    (B : Point δ → ℕ → Cardinal.{u}) : Prop where
  outer : ∀ m, e m < i
  cofinal : ∀ l < i, ((Ideal.finiteSet ℕ).pushforward e).Eventually fun j => l < j
  layers : ∀ j ∈ range e, ∃ t b, SimultaneousFirstBlock k μ S j t a R (x j) (B j) b
  addr : ∀ l, q l ∈ range e
  cells : ∀ j ∈ range e, (innerCutLaw x j).Eventually fun l => q l = j ∧ l ∉ range e

theorem FirstGapLadder.ordered_spine
    (p : FirstGapLadder k μ T i t d e c)
    (hs : ∀ j ∈ T, ∃ u f g b, SimultaneousFirstBlock k μ S j u a R f g b) :
    ∃ x q B, OrderedCutSpine k μ S i a R e x q B := by
  classical
  letI : Nonempty (Point δ) := ⟨e 0⟩
  choose! u x B b hw using hs
  have hz (m) := hw (e m) (p.sites m).1
  obtain ⟨q,hq,hcell⟩ := low_cut_owner (x := x) p.increasing
    (fun m => (Ideal.finiteSet ℕ).eventually_of_forall fun n => ((hz m).sites n).2)
    (fun m => (hz m).finalSeg)
  refine ⟨x,q,B,fun m => (p.sites m).2,p.finalSeg,?_,hq,?_⟩
  · rintro _ ⟨m,rfl⟩
    exact ⟨_,_,hz m⟩
  rintro _ ⟨m,rfl⟩
  exact hcell m

theorem OrderedCutSpine.scales (w : OrderedCutSpine k μ S i a R e x q B)
    (h : CutRowData k μ G C) (n : ℕ) :
    ∃ s : ∀ j, Point (B j (n+1)) → Section (fun l => finStep (k l) (a+n+1)),
      ∀ j ∈ range e, RowScale (innerCutLaw x j) (s j) := by
  have hrow (j) (hj : j ∈ range e) :
      ∃ s : Point (B j (n+1)) → Section (fun l => finStep (k l) (a+n+1)),
        RowScale (innerCutLaw x j) s := by
    obtain ⟨t,b,p⟩ := w.layers j hj
    exact row_scale_exists (fun l => finStep_regular (h.aleph l) (a+n))
      (Ideal.finiteSet_isProper.pushforward (x j)) (p.actual (n+1))
  haveI (j : Point δ) : Nonempty (Point (finStep (k j) (a+n+1))) :=
    point_nonempty (finStep_regular (h.aleph j) (a+n))
  choose! s hs using hrow
  exact ⟨s,hs⟩

end InfinitaryCombinatorics.PCF

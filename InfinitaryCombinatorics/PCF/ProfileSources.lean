import InfinitaryCombinatorics.PCF.ProfileMatrix

/-!
# Countable lists of prescribed scales, target ranks and club restrictions
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ χ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {C E H S T X Y : Set (Point δ)} {J U : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {a m n R : ℕ}
  {i j : Point δ} {e f : ℕ → Point δ} {x : Point δ → ℕ → Point δ}
  {q : Point δ → Point δ} {b c : ℕ → Cardinal.{u}}
  {L : ℕ → Point δ → Cardinal.{u}}
  {P : ℕ × ℕ → Point δ → Prop} {z : ℕ × ℕ → Prop}
  {Z : Set (Point δ)} {N : ℕ}
  {I : Type u} {K : Ideal I} {l : I → Point δ} {t : I → ℕ}
  {v : ℕ → Point δ → Cardinal.{u}} {r : ℕ → ℕ} {h : Point δ → ℕ}
  {A : Point δ × ℕ → Cardinal.{u}} {B : Cardinal.{u} → Set (Point δ × ℕ)}
  {g : ℕ → Point δ → Ordinal.{u}}

/-- Each request may independently specify its scale triple and a
club of allowed cuts. Heights and ranks may repeat in any order. -/
structure ProfileRequest (k : Point δ → Cardinal.{u}) (e : ℕ → Point δ)
    (x : Point δ → ℕ → Point δ) (L : ℕ → Point δ → Cardinal.{u})
    (c : ℕ → Cardinal.{u}) (a R : ℕ) where
  row : ℕ
  rank : ℕ
  high : a ≤ row
  late : R ≤ rank
  inner : ∀ j, Point (L (row+1) j) → Section (fun l => finStep (k l) (row+1))
  outer : Point (c (row+1)) → Section (L (row+1))
  flat : Point (c (row+1)) → Section (fun l => finStep (k l) (row+1))
  innerScale : ∀ j ∈ range e, RowScale (innerCutLaw x j) (inner j)
  outerScale : RowScale ((Ideal.finiteSet ℕ).pushforward e) outer
  flatScale : RowScale (((Ideal.finiteSet ℕ).pushforward e).fubini (innerCutLaw x)) flat
  cuts : Set (Point (c (row+1)))
  club : IsClub cuts

def ProfileRequest.Hit (d : ProfileRequest k e x L c a R) (i : Point δ)
    (q : Point δ → Point δ) (g : Point δ → Ordinal.{u}) : Prop :=
  let J := (Ideal.finiteSet ℕ).pushforward e
  ∃ α ∈ d.cuts, ∃ y : Section (L (d.row+1)),
    SplitCutReadings J (innerCutLaw x) d.inner d.outer d.flat α y g (k i)
      (finStep (k i) (d.rank+1)) ∧
    SplitBoundary J (innerCutLaw x) d.inner y g ∧
    ScaleCut (J.fubini (innerCutLaw x)) (flattenScale q d.inner d.outer) α g ∧
    (J.fubini (innerCutLaw x)).Eventually fun l => (g l).cof < k l

theorem SharedCutWitness.hit (w : SharedCutWitness k G E T X Y i a R e x q L b c z)
    (h : CutRowData k μ G C) (hi : Order.IsSuccLimit i)
    (d : ProfileRequest k e x L c a R) : ∃ g, d.Hit i q g := by
  have hst := w.landing h hi (Ideal.finiteSet_isProper.pushforward e)
    (fun _ h' => h') d.high d.late d.innerScale d.outerScale d.flatScale
  obtain ⟨α,⟨_,g,y,hg,hb,hc,hl⟩,ha⟩ := stationary_meets_club hst d.club
  exact ⟨g,α,ha,y,hg,hb,hc,hl⟩

end InfinitaryCombinatorics.PCF

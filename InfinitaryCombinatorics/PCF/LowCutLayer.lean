import InfinitaryCombinatorics.PCF.LowCutOwner

/-!
# Source layers from genuine scale cuts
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

/-- The zeroth row is the diagonal of the selected EUBs, the
positive rows are their individual profiles. -/
def cutProfile (v : ℕ → Point δ → Cardinal.{u}) (H : Point δ → ℕ)
    (m : ℕ) (l : Point δ) : Cardinal.{u} :=
  match m with
  | 0 => v (H l) l
  | r+1 => v r l

structure LowCutLayer (k : Point δ → Cardinal.{u}) (S : Set (Point δ)) (i : Point δ)
    (R : ℕ) (e : ℕ → Point δ) (v : ℕ → Point δ → Cardinal.{u}) (H : Point δ → ℕ) :
    Prop where
  increasing : StrictMono e
  sites : ∀ m, e m ∈ S ∩ Iio i
  finalSeg : ∀ l < i, ((Ideal.finiteSet ℕ).pushforward e).Eventually fun j => l < j
  rows : LowCutRows k i R e v
  sweep : LowCutSweep k i e v H
  origin : ∃ n τ, ∃ s : Point τ → Section (fun j => finStep (k j) (n+1)),
    RowScale ((Ideal.finiteSet ℕ).pushforward e) s ∧
      ∀ r, ∃ z g, Order.cof (Iio z) = finStep (k i) (R+r+1) ∧
      ScaleCut ((Ideal.finiteSet ℕ).pushforward e) s z g ∧ v r = fun j => (g j).cof

theorem SimultaneousFirstBlock.layer (w : SimultaneousFirstBlock k μ S i t a R e c b)
    (h : CutRowData k μ G C) : ∃ v H, LowCutLayer k S i R e v H := by
  obtain ⟨s,p⟩ := row_scale_exists (fun j => finStep_regular (h.aleph j) (a+0))
    (Ideal.finiteSet_isProper.pushforward e) (w.actual (0+1))
  obtain ⟨v,H,hv,hH,ho⟩ := w.low_diagonal h 0 p
  exact ⟨v,H,w.increasing,w.sites,w.finalSeg,hv,hH,a+0,c (0+1),s,p,ho⟩

theorem LowCutLayer.bound {v : ℕ → Point δ → Cardinal.{u}} {H : Point δ → ℕ}
    (p : LowCutLayer k S i R e v H) (m l) :
    (cutProfile v H m l).IsRegular ∧ cutProfile v H m l < k l := by
  cases m with
  | zero => exact ⟨p.rows.regular (H l) _,p.rows.low (H l) _⟩
  | succ r => exact ⟨p.rows.regular r _,p.rows.low r _⟩

theorem LowCutLayer.read {v : ℕ → Point δ → Cardinal.{u}} {H : Point δ → ℕ}
    (p : LowCutLayer k S i R e v H) (m) :
    HasTrueCofinality (frame (cutProfile v H m) ((Ideal.finiteSet ℕ).pushforward e))
      (length (horizontalRow k (aboveSlot R m i) i)) := by
  cases m with
  | zero => exact p.sweep.on_ladder
  | succ r => exact p.rows.actual r

end InfinitaryCombinatorics.PCF

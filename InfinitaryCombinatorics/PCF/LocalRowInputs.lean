import InfinitaryCombinatorics.PCF.NormalReflectedRow

/-!
# The original local row assumptions
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν κ : Cardinal.{u}} {k b : Point δ → Cardinal.{u}}
  {i j : Point δ} {E Q T S C : Set (Point δ)} {U : Ideal (Point δ)}
  {V : Point δ → Ideal (Point δ)} {G : Cardinal.{u} → Set (Point δ × ℕ)}
  {n m : ℕ} {D : Set (Iio i)} {I : Type u} {K : Ideal I} {e : I → Point δ} {v : I → ℕ}
  {F : Cardinal.{u} → Cardinal.{u}}
/-- Work on a common support, which need not itself be a club.
The output addresses in the pure-row test range over the whole input. -/
structure CutRowData (k : Point δ → Cardinal.{u}) (μ : Cardinal.{u})
    (G : Cardinal.{u} → Set (Point δ × ℕ)) (C : Set (Point δ)) : Prop where
  singular : μ.IsSingular
  uncountable : ℵ₀ < δ
  large : ∀ j, δ < k j
  below : ∀ j, k j < μ
  strict : StrictMono k
  continuous : ContinuousBelow k
  vertical : ∀ j, pseudopower (omegaStep (k j)) = Order.succ (omegaStep (k j))
  rows : ∀ n : ℕ, ∀ ρ < μ, OnSupport (fun j => finStep (k j) (n+1)) C ρ →
    ρ ∈ range (fun j => finStep (k j) (n+1))
  system : JechSystem (rowArray k) G

theorem CutRowData.aleph (h : CutRowData k μ G C) (j : Point δ) :
    ℵ₀ ≤ k j := (h.uncountable.trans (h.large j)).le

theorem CutRowData.size (h : CutRowData k μ G C) (j : Point δ) :
    #(Point δ) < k j := (mk_ord_toType _).trans_lt (h.large j)

theorem ReceiverData.cutRowData {A : Set (Point δ)} {P : ℕ → Set (Point δ)} {r f : ℕ → ℕ}
    (R : ReceiverData k μ C A G P r f) (hm : μ.IsSingular) (hu : ℵ₀ < δ)
    (hk : ∀ j, δ < k j) (hb : ∀ j, k j < μ)
    (hg : StrictMono k) (hc : ContinuousBelow k)
    (hw : ∀ j, pseudopower (omegaStep (k j)) = Order.succ (omegaStep (k j))) :
    CutRowData k μ G C := ⟨hm,hu,hk,hb,hg,hc,hw,R.rows,R.system⟩

end InfinitaryCombinatorics.PCF

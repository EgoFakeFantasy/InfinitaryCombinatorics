import InfinitaryCombinatorics.PCF.LeafLengthTable

/-!
# All row lengths on the two original layers and on the sum
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {C E H S T X Y : Set (Point δ)} {J U K : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {a m n r R : ℕ}
  {i j : Point δ} {e f : ℕ → Point δ} {x : Point δ → ℕ → Point δ}
  {q : Point δ → Point δ} {b c : ℕ → Cardinal.{u}}
  {L : ℕ → Point δ → Cardinal.{u}}
  {P : ℕ × ℕ → Point δ → Prop} {z : ℕ × ℕ → Prop}

/-- The owners e and leaves x are actual ladders, not just addresses
of smaller factors in equivalent products. L, b and c are respectively
the inner, direct and iterated lengths. Test signs on the sum are
recorded before cutting any inner ladder back to a tail. -/
structure DoubleRowSource (k : Point δ → Cardinal.{u}) (T X : Set (Point δ))
    (i : Point δ) (P : ℕ × ℕ → Point δ → Prop)
    (e : ℕ → Point δ) (x : Point δ → ℕ → Point δ) (q : Point δ → Point δ)
    (L : ℕ → Point δ → Cardinal.{u}) (b c : ℕ → Cardinal.{u}) (z : ℕ × ℕ → Prop) :
    Prop where
  increasing : StrictMono e
  outer : ∀ m, e m ∈ T ∩ Iio i
  cofinal : ∀ l < i, ((Ideal.finiteSet ℕ).pushforward e).Eventually fun j => l < j
  inner : ∀ j ∈ range e, StationRowLadder k X j (fun _ _ => True)
    (fun n _ => n) (x j) (fun n => L n j)
  size : ∀ n j, (L n j).IsRegular ∧ δ < L n j
  direct : ∀ n, HasTrueCofinality (frame (horizontalRow k n)
    ((Ideal.finiteSet ℕ).pushforward e)) (length (b n))
  over : ∀ n, HasTrueCofinality (frame (L n)
    ((Ideal.finiteSet ℕ).pushforward e)) (length (c n))
  addr : ∀ l, q l ∈ range e
  cells : ∀ j ∈ range e, (innerCutLaw x j).Eventually fun l => q l = j ∧ l ∉ range e
  sign : ∀ t, (((Ideal.finiteSet ℕ).pushforward e).fubini (innerCutLaw x)).Eventually
    fun l => (P t l ↔ z t)

theorem DoubleRowSource.split (w : DoubleRowSource k T X i P e x q L b c z)
    (hp : K.IsProper) (hl : ((Ideal.finiteSet ℕ).pushforward e).Le K) :
    SplitLaw K (innerCutLaw x) (range e) q :=
  ⟨hp,hl _ ((Ideal.finiteSet ℕ).eventually_of_forall fun m => mem_range_self m),
    fun _ _ => Ideal.finiteSet_isProper.pushforward _,
    fun j hj => (innerCutLaw x j).eventually_mono (w.cells _ hj) fun _ hl' => hl'.1⟩

end InfinitaryCombinatorics.PCF

import InfinitaryCombinatorics.PCF.FullCarrierLaw

/-!
# The original law and every tower composition keep their exact terminal value
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν κ : Cardinal.{u}} {k b : Point δ → Cardinal.{u}}
  {i j : Point δ} {E Q T S C : Set (Point δ)} {U : Ideal (Point δ)}
  {V : Point δ → Ideal (Point δ)} {G : Cardinal.{u} → Set (Point δ × ℕ)}
  {n m : ℕ} {D : Set (Iio i)} {I : Type u} {K : Ideal I} {e : I → Point δ} {v : I → ℕ}
  {F : Cardinal.{u} → Cardinal.{u}}
  {A H : Set (Point δ)} {g : Point δ → Point δ} {w : Point κ → Point δ}
  {d : ℕ} {X Y : Set (Point δ)} {l : Point δ} {r : I → Point δ × ℕ}
  {P R : Finset Cardinal.{u}} {x : Point δ} {z : Point δ → ℕ}
def FullCarrierAt (k b : Point δ → Cardinal.{u}) (T Y : Set (Point δ))
    (z : Point δ → ℕ) (P : Finset Cardinal.{u}) (j : Point δ)
    (V : Point δ → Ideal (Point δ)) : Prop :=
  FullCarrierLaw k Y z P j (b j) (V j) ∧
    ∀ U, CutLaw T j U → FullCarrierLaw k Y z P j (b j) (U.fubini V)

theorem RawRowCarrier.active (p : RawRowCarrier k G Q P x Y z)
    (q : RecurrentPrefixTower k μ G E Q T V b) (h : CutRowData k μ G C)
    (hq : Q ⊆ E) (hj : j ∈ T) (hx : x < j)
    (hp : ∀ n, ∃ γ ∈ P, G (horizontalRow k n j) ⊆ G γ) :
    FullCarrierAt k b T Y z P j V := by
  have a := q.table.active _ (q.active hj)
  refine ⟨p.full h hp (p.later h hq a hx) a.value,fun U hU => ?_⟩
  have hb := q.tail h.aleph h.size h.system hq Subset.rfl hU
  have ht := fubini_tcf (a := horizontalRow k 0) (fun l => rowArray_regular h.aleph (l,0))
    (fun l => (h.size l).trans (base_lt_horizontalRow k 0 l))
    V q.table.ultra q.table.value hU.ultra hb
  exact p.full h hp (p.join h hq q.table (hU.enlarge q.active) hx) ht

end InfinitaryCombinatorics.PCF

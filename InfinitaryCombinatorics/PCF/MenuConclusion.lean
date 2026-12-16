import InfinitaryCombinatorics.PCF.MenuDomain

/-!
# Whole-menu PCF for every subset of requests, including repeated ranks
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
  {r : ℕ → ℕ} {h t : Point δ → ℕ} {g : ℕ → Point δ → Ordinal.{u}}
  {p y y' : Point δ → Cardinal.{u}} {D : Point δ → Ideal (Point δ)}
  {d : ℕ → ProfileRequest k e x L c a R} {M : Set ℕ}
  {η : ℕ → Point δ → Cardinal.{u}} {u : Point δ → ℕ}
  {V : Set (Point δ)} {F : Cardinal.{u} → Set ((Point δ × ℕ) ⊕ (Point δ × ℕ))}

theorem WholeMenu.profiles
    (w : WholeMenu k i a g r e x q Y Z u V t F N) (M : Set ℕ) (hχ : k i < τ) :
    OnSupport (menuData k g) (menuSupport (menuPacket V q t) M) τ ↔
      (∃ m ∈ M, τ = finStep (k i) (r m+1)) ∨
      (τ = Order.succ (omegaStep (k i)) ∧ ∀ n, ∃ m ∈ M, n < r m) :=
  w.signed.spectrum w.atlas.matrix M hχ

theorem WholeMenu.global_disjoint
    (w : WholeMenu k i a g r e x q Y Z u V t F N)
    (hχ : k i < τ) (ht : OnSupport (menuData k g) (menuSupport (menuPacket V q t) M) τ) :
    ¬OnSupport (menuData k g) (menuOriginals V q t a) τ :=
  w.raw_gap hχ (w.atlas.matrix.cover_bound (w.signed.sub w.cover) ht)

theorem WholeMenu.unbounded
    (w : WholeMenu k i a g r e x q Y Z u V t F N)
    (hm : ∀ n, ∃ m ∈ M, n < r m) :
    OnSupport (menuData k g) (menuSupport (menuPacket V q t) M)
      (Order.succ (omegaStep (k i))) :=
  (w.signed.max_iff w.atlas.matrix).mpr hm

end InfinitaryCombinatorics.PCF

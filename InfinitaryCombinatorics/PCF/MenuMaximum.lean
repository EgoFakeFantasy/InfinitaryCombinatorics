import InfinitaryCombinatorics.PCF.MenuSlice

/-!
# The precise additional point of an unbounded family of first-block ranks
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {A : Type u} {χ τ ν : Cardinal.{u}} {u₀ : A → Cardinal.{u}}
  {B : Cardinal.{u} → Set A} {d : ℕ → A} {r : ℕ → ℕ} {M : ℕ → Set A}
  {S : Set ℕ} {P Q : Set A} {N n m : ℕ} {U : Ideal A}

theorem FloorMenu.max_iff (v : FloorMenu χ u₀ B r M)
    (w : FloorMatrix χ u₀ B d) :
    OnSupport u₀ (menuSupport M S) (Order.succ (omegaStep χ)) ↔
      ∀ n, ∃ m ∈ S, n < r m := by
  constructor
  · rintro ⟨U,hu,hh,ht⟩ n
    have hp : U.Eventually (menuSupport M S) :=
      Classical.byContradiction fun h => hh ((hu.small_iff_not_eventually _).mpr h)
    have he := w.prior hu.1 ht (n+1)
      fun _ _ => (finStep_lt_omegaStep _ _).trans (Order.lt_succ _)
    by_contra h
    apply hu.1.not_eventually_of_forall_not _ (U.eventually_and hp he)
    rintro x ⟨hx,hx'⟩
    obtain ⟨m,hm,hm'⟩ := mem_iUnion₂.mp hx
    have hl : r m ≤ n := le_of_not_gt fun hn => h ⟨m,hm,hn⟩
    exact hx' _ (Nat.lt_succ_of_le hl) (v.signed m x hm').1
  intro hb
  have hm (m : ℕ) (h : m ∈ S) : OnSupport u₀ (menuSupport M S) (finStep χ (r m+1)) :=
    (v.hit m).mono fun _ hx => mem_iUnion₂.mpr ⟨m,h,hx⟩
  obtain ⟨m,h,_⟩ := hb 0
  have hn : (menuSupport M S).Nonempty := by
    obtain ⟨U,_,hu,_⟩ := hm m h
    by_contra! he
    apply hu
    rw [he]
    exact U.empty_small
  obtain ⟨τ,hτ,hmax,_⟩ := support_maximum w.regular w.prog hn
  obtain ⟨N,hN⟩ := w.cover
  have ha := w.cover_bound (v.sub hN) hτ
  have he : Order.succ (omegaStep χ) ≤ τ := by
    by_contra! ht
    obtain ⟨n,hq⟩ := w.first_case hτ ((lt_finStep_succ _ _).trans_le (hmax _ (hm m h))) ht
    obtain ⟨s,hs,hr⟩ := hb n
    exact (finStep_strictMono χ (Nat.succ_lt_succ hr)).not_ge ((hmax _ (hm s hs)).trans_eq hq)
  exact ha.antisymm he ▸ hτ

end InfinitaryCombinatorics.PCF

import InfinitaryCombinatorics.PCF.MenuLaw

/-!
# A positive first-block slice identifies an actual requested rank
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {A : Type u} {χ τ ν : Cardinal.{u}} {u₀ : A → Cardinal.{u}}
  {B : Cardinal.{u} → Set A} {d : ℕ → A} {r : ℕ → ℕ} {M : ℕ → Set A}
  {S : Set ℕ} {P Q : Set A} {N n m : ℕ} {U : Ideal A}

def menuSupport (M : ℕ → Set A) (S : Set ℕ) : Set A := ⋃ m ∈ S, M m

structure FloorMenu (χ : Cardinal.{u}) (u₀ : A → Cardinal.{u})
    (B : Cardinal.{u} → Set A) (r : ℕ → ℕ) (M : ℕ → Set A) : Prop where
  signed : ∀ m, ∀ x ∈ M m, FloorPass χ B (r m) x
  hit : ∀ m, OnSupport u₀ (M m) (finStep χ (r m+1))

theorem FloorMenu.sub (v : FloorMenu χ u₀ B r M) (hn : CoversFloor χ B N) :
    menuSupport M S ⊆ MenuHats χ B N := by
  intro x hx
  obtain ⟨m,_,hm⟩ := mem_iUnion₂.mp hx
  exact hn _ (v.signed m x hm).1

theorem FloorMenu.identify (v : FloorMenu χ u₀ B r M)
    (w : FloorMatrix χ u₀ B d)
    (ht : OnSupport u₀ (menuSupport M S) (finStep χ (n+1))) :
    ∃ m ∈ S, r m = n := by
  obtain ⟨U,hu,hh,ht⟩ := ht
  have hp : U.Eventually (menuSupport M S) :=
    Classical.byContradiction fun h => hh ((hu.small_iff_not_eventually _).mpr h)
  have hw := (w.system.readout_iff w.regular w.prog w.prog hu.1 id).mp ht
  have he := w.prior hu.1 ht n fun _ hq => finStep_strictMono _ (Nat.succ_lt_succ hq)
  by_contra h
  apply hu.1.not_eventually_of_forall_not _
    (U.eventually_and hp (U.eventually_and hw.1 he))
  rintro x ⟨hx,h₁,h₂⟩
  obtain ⟨m,hm,hx'⟩ := mem_iUnion₂.mp hx
  have hs := v.signed m x hx'
  rcases lt_trichotomy (r m) n with hl|hl|hl
  · exact h₂ _ hl hs.1
  · exact h ⟨m,hm,hl⟩
  exact hs.2 n hl h₁

end InfinitaryCombinatorics.PCF

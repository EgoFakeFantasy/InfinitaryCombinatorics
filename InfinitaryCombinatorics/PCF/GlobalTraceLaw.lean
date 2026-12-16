import InfinitaryCombinatorics.PCF.CofinalSlotReturn

/-!
# The localized club law supplies the exact countable and cofinal interfaces
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {C E : Set (Point δ)} {V : Ideal (Point δ)} {G : Cardinal.{u} → Set (Point δ × ℕ)}
  {d a n : ℕ} {P : Point δ → Set (Ideal (Point δ))} {K : Ideal (CutFiber P)}
  {x : CutFiber P} {m : CutFiber P → ℕ}
  {D : Set (Point δ)} {p : CutFiber P → ℕ → AddressBook δ}
  {p' : CutFiber (HighContact k E a) → ℕ → AddressBook δ}

  {T S : Set (Point δ)} {j : Point δ} {r b : ℕ} {X : Type u} {L : Ideal X}
  {z : X → Point δ × ℕ} {f : Point δ → ℕ} {ρ : Cardinal.{u}}

theorem global_trace_proper (hd : δ.IsRegular) (hu : ℵ₀ < δ)
    (ht : PcfProject.Stationary T) : ((pointNS hd hu).localize T).IsProper :=
  (Ideal.localize_isProper_iff _ _).mpr
    (fun h' => (nonstationary_iff_not_stationary T).mp h' ht)

theorem CutRowData.trace_cofinal (h : CutRowData k μ G C) (hd : δ.IsRegular)
    (hc : ∀ ξ < μ, ∃ j, ξ < k j) (T : Set (Point δ)) :
    ∀ ξ < μ, ((pointNS hd h.uncountable).localize T).Eventually fun j => ξ < k j := by
  intro ξ hξ
  obtain ⟨j,hj⟩ := hc _ hξ
  exact ⟨_,isClub_Ici j,fun t ht hn => hn.1 (hj.trans_le (h.strict.monotone ht))⟩

theorem global_trace_countable (hd : δ.IsRegular) (hu : ℵ₀ < δ) (T : Set (Point δ))
    (A : ℕ → Point δ → Prop) (hA : ∀ n, ((pointNS hd hu).localize T).Eventually (A n)) :
    ((pointNS hd hu).localize T).Eventually (fun j => ∀ n, A n j) := by
  have hs (n : ℕ) : ∃ D, IsClub D ∧ ClubAvoids {j | ¬ A n j ∧ j ∈ T} D := hA n
  choose D hD hh using hs
  refine ⟨_,cut_countable_club hd hu hD,?_⟩
  intro j hj hn
  exact hn.1 fun n => not_not.mp fun h' => hh n j (mem_iInter.mp hj n) ⟨h',hn.2⟩

end InfinitaryCombinatorics.PCF

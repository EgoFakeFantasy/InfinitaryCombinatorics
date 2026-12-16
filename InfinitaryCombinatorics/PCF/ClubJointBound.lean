import InfinitaryCombinatorics.PCF.ClubSourceRead

/-!
# The same normal stage forces high local scores, before any outer ultrafilter
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k b : Point δ → Cardinal.{u}}
  {C E H S T X Y D Z : Set (Point δ)} {J U V : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {a m n r d : ℕ}
  {i p j : Point δ} {P Q : Point δ → Set (Ideal (Point δ))}
  {𝒜 : Set (Ideal (Point δ))}
  {s : ℕ → Point δ → Cardinal.{u}}
  {W : ℕ → Point δ → Set (Ideal (Point δ))} {f : ℕ → Cardinal.{u}}

theorem ClubScoreTower.high
    (w : ClubScoreTower k E (HighContact k E a) s W)
    (h : CutRowData k μ G C) (hd : δ.IsRegular) (n : ℕ) :
    (pressureIdeal (W (n+1)) hd h.uncountable).Eventually fun i =>
      Order.cof (Iio i) = ℵ₀ ∧ omegaStep (omegaStep (k i)) < s 0 i ∧
      ∀ m < n, a ≤ m → finStep (omegaStep (k i)) (m+1) ≤ s (m+1) i ∧
        s (m+1) i ≤ s 0 i := by
  refine Ideal.eventually_mono _ (pressureIdeal.stress (W (n+1)) hd h.uncountable
    (IsClub.univ : IsClub (univ : Set (Point δ)))) ?_
  rintro i ⟨_,V,hV,_⟩
  have hp := w.nested (Nat.zero_le (n+1)) i hV
  rw [w.zero] at hp
  obtain ⟨_,hc,τ,ht,hh,he⟩ := hp
  have hz := unique_tcf _ ht (w.reads 0 i V (w.nested (Nat.succ_le_succ (Nat.zero_le n)) i hV))
  refine ⟨hc,hh.trans_eq hz,?_⟩
  intro m hm ha
  obtain ⟨ν,hν,hv,hn⟩ := he m ha
  have hm' : m+1+1 ≤ n+1 := Nat.succ_le_succ hm
  have hr := unique_tcf _ hv (w.reads (m+1) i V (w.nested hm' i hV))
  exact ⟨hn.trans_eq hr,hr.symm.trans_le (hν.trans_eq hz)⟩

theorem ClubScoreTower.transfer_bound
    (w : ClubScoreTower k E P s W) (h : CutRowData k μ G C)
    (hd : δ.IsRegular) (hm : μ.IsSingular) (he : ∀ ξ < μ, ∃ i, ξ < k i)
    (hU : U.IsUltrafilterDual) (hj : (w.join hd h.uncountable).Le U) :
    ∃ V f, GlobalScoreLaw k E V f ∧
      (∀ n, HasTrueCofinality (frame (s n) U) (length (f n))) ∧
      μ < f 0 ∧ ∀ n, ∃ m ≤ n, f (n+1) = finStep μ (m+1) := by
  obtain ⟨V,f,v,ht⟩ := w.source h hd hU hj
  exact ⟨V,f,v,ht,v.above h hm he 0,v.finite h hd hm he⟩

end InfinitaryCombinatorics.PCF

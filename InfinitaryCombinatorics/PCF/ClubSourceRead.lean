import InfinitaryCombinatorics.PCF.ClubHeightBound

/-!
# The simultaneous source readings lie strictly above the singular limit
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

theorem GlobalScoreLaw.above (v : GlobalScoreLaw k E V f) (h : CutRowData k μ G C)
    (hm : μ.IsSingular) (he : ∀ ξ < μ, ∃ i, ξ < k i)
    (n : ℕ) : μ < f n := by
  have hr := (h.reading n).regular
  have ht := true_length_regular hr v.ultra.1 (v.actual n)
  refine lt_of_le_of_ne (le_of_not_gt ?_) (fun h' => hm.not_isRegular (h'.symm ▸ ht))
  intro hn
  obtain ⟨j,hj⟩ := he _ hn
  have hs : OnSupport (horizontalRow k n) (Ici j) (f n) :=
    ⟨V,v.ultra,fun hh => (v.ultra.small_iff_not_eventually _).mp hh
      (v.clubs _ (isClub_Ici j)),v.actual n⟩
  obtain ⟨l,hl,hle⟩ := hs.lower hr
  have hx : k l < horizontalRow k n l := by
    cases n with
    | zero => exact (lt_omegaStep _).trans (Order.lt_succ _)
    | succ m => exact lt_finStep_succ _ _
  exact hle.not_gt ((hj.trans_le (h.strict.monotone hl)).trans hx)

theorem GlobalScoreLaw.finite (v : GlobalScoreLaw k E V f) (h : CutRowData k μ G C)
    (hd : δ.IsRegular) (hm : μ.IsSingular) (he : ∀ ξ < μ, ∃ i, ξ < k i)
    (n : ℕ) : ∃ m ≤ n, f (n+1) = finStep μ (m+1) := by
  obtain ⟨m,hr⟩ := mem_finStep_interval (v.above h hm he (n+1)) (v.upper h hd hm he n)
  exact ⟨m.val,Nat.le_of_lt_succ m.isLt,hr⟩

end InfinitaryCombinatorics.PCF

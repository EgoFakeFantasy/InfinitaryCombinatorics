import InfinitaryCombinatorics.PCF.SurvivingAnchor

/-!
# Free heights on a single trace, without choosing another subsequence
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν γ : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i j : Point δ} {C E T R D : Set (Point δ)} {U : Ideal (Point δ)}
  {B : Cardinal.{u} → Set (Point δ × ℕ)} {n d N : ℕ}
  {P : ℕ → Set (Point δ)} {r f : ℕ → ℕ} {V : Point δ → Ideal (Point δ)}
  {b : Point δ → Cardinal.{u}} {s : Point δ → ULift.{u} ℕ → Cardinal.{u}}
  {F : Set Cardinal.{u}} {Z Y : Set ℕ} {L : Ideal (ULift.{u} ℕ)}
  {K : Ideal (Point δ × ℕ)}
def heightFr (Z : Set ℕ) : Ideal (ULift.{u} ℕ) where
  Small A := ∃ d, ∀ n ≥ d, n ∈ Z → ¬ A ⟨n⟩
  empty_small := ⟨0,fun _ _ _ h => h⟩
  subset_small := by
    rintro _ _ ⟨d,hd⟩ hs
    exact ⟨d,fun n hn hz h => hd n hn hz (hs _ h)⟩
  union_small := by
    rintro _ _ ⟨a,ha⟩ ⟨b,hb⟩
    refine ⟨max a b,?_⟩
    rintro n hn hz (h|h)
    · exact ha n (le_of_max_le_left hn) hz h
    exact hb n (le_of_max_le_right hn) hz h

theorem heightFr_proper (h : IsCofinal Z) : (heightFr.{u} Z).IsProper := by
  rintro ⟨d,hd⟩
  obtain ⟨n,hn,he⟩ := h d
  exact hd n he hn trivial

theorem freeHeights_of_extends (h : L.IsUltrafilterDual) (he : (heightFr Z).Le L) :
    FreeHeights L :=
  ⟨h,fun d => he _ ⟨d,fun _ hn _ h' => h' hn⟩⟩

theorem SurvivesBand.proper {a : ULift.{u} ℕ → Cardinal.{u}}
    (h : SurvivesBand k B R i τ F a) (hz : IsCofinal Z) :
    (bandIdeal k B R i τ F Z).IsProper := by
  rintro ⟨d,hd⟩
  obtain ⟨t,ht⟩ := h
  obtain ⟨n,hn,he⟩ := hz (max t d)
  obtain ⟨x,hx,_⟩ := ht n (le_of_max_le_left he)
  exact hd n (le_of_max_le_right he) hn x hx trivial

end InfinitaryCombinatorics.PCF

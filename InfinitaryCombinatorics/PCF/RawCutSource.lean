import InfinitaryCombinatorics.PCF.RawCutStripe

/-!
# Extracting one cofinal set in any prescribed large part of the actual law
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
/-- We do not assert that X belongs to U. The output is cofinal, and
can be placed inside any one preassigned U-large set. -/
theorem CutRowData.raw_stripe (h : CutRowData k μ G C) (hi : ℵ₀ < Order.cof (Iio i))
    (hU : CutLaw S i U) (ht : HasTrueCofinality (frame (horizontalRow k 0) U) (length τ))
    (hh : horizontalRow k 0 i < τ) (hY : U.Eventually Y) :
    ∃ X ⊆ S ∩ Iio i, X ⊆ Y ∧ ∃ d, RawCutStripe k G i X d := by
  obtain ⟨P,hle,hP⟩ := h.cut_test i
  have hm : U.Eventually fun l => ∀ γ ∈ P, (l,0) ∉ G γ := by
    refine finite_site_tests (P₁ := fun γ l => (l,0) ∉ G γ) ?_
    intro γ hγ
    exact (hU.ultra.eventually_or_eventually_not _).resolve_left fun hv =>
      ((hle γ hγ).trans_lt hh).not_ge
        (terminal_le_of_mem h.aleph h.size h.system hU.ultra ht hv)
  have he : U.Eventually fun l => ∃ d, ∀ m ≥ d, l ∈ Y ∧ (∀ γ ∈ P, (l,0) ∉ G γ) ∧
      (l,m+1) ∈ G (horizontalRow k 0 l) ∧ ∀ γ ∈ P, (l,m+1) ∉ G γ := by
    apply U.eventually_mono (U.eventually_and hY hm)
    rintro l ⟨hl,hg⟩
    obtain ⟨a,ha⟩ := missing_screen_tail h.aleph h.vertical h.system hg 0
    obtain ⟨z,hz⟩ := omegaStep_tail (h.aleph l) (rowArray_regular h.aleph)
      (rowArray_progressive h.aleph h.size) (h.vertical l)
      (r := fun n => (l,n+1)) (fun _ => rfl) (h.system.generates _)
    exact ⟨max a z,fun m h' => ⟨hl,hg,hz m ((le_max_right _ _).trans h'),
      (ha m ((le_max_left _ _).trans h')).2⟩⟩
  obtain ⟨X,hs,hx,d,hd⟩ := hU.bound_fibre hU.strict_limit.1 hi.ne' he
  refine ⟨X,hs,fun l hl => (hd d le_rfl l hl).1,d,hx,?_,?_⟩
  · intro l hl n
    obtain ⟨γ,hγ,hsub⟩ := hP n
    exact fun hl' => (hd d le_rfl l hl).2.1 γ hγ (hsub hl')
  intro l hl m hdm
  refine ⟨(hd m hdm l hl).2.2.1,fun n hl' => ?_⟩
  obtain ⟨γ,hγ,hsub⟩ := hP n
  exact (hd m hdm l hl).2.2.2 γ hγ (hsub hl')

end InfinitaryCombinatorics.PCF

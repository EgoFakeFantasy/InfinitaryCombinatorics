import InfinitaryCombinatorics.MAD.PositiveKernelTest
import InfinitaryCombinatorics.MAD.Analytic

/-!
# Analytic families and localization of Katětov maps

Parametrize the entire analytic family and take inverse images before
applying simultaneous avoidance. The original function works on a
positive restriction of the base ideal.
-/

namespace InfinitaryCombinatorics.MADTheory
open Set SetIdeal MeasureTheory

variable {J K : SetIdeal ℕ} {C : ℕ → Set ℕ} {B : ℕ → ℕ → Set ℕ → Prop}
  {A : Set (Set ℕ)} {Z : Set ℕ} {f : ℕ → ℕ}

theorem ADMod.avoid_analytic_pullbacks (ha : ADMod J A)
    (h : BlockPresentation J C B) (hj : Admissible J)
    (hz : Positive (generatedMod J A) Z)
    {E : Set (Set ℕ)} (he : AnalyticSet (adCodes E))
    (hs : ∀ s ∈ E, (generatedMod J A).Small (· ∈ ((f ⁻¹' s) ∩ Z : Set ℕ))) :
    ∃ Y ⊆ Z, Positive (generatedMod J A) Y ∧
      ∀ s ∈ E, J.Small (· ∈ ((f ⁻¹' s) ∩ Y : Set ℕ)) := by
  classical
  obtain ⟨P,_,_,d,cont,eq⟩ := analyticSet_iff_exists_polishSpace_range.mp he
  let D (p : P) := f ⁻¹' {n | d p n = true}
  have op (i : ℕ) : IsOpen {p | i ∈ D p} :=
    (isOpen_discrete ({true} : Set Bool)).preimage
      ((continuous_apply (A := fun _ : ℕ => Bool) (f i)).comp cont)
  have mem (p) : {n | d p n = true} ∈ E :=
    show d p ∈ adCodes E by rw [← eq]; exact mem_range_self p
  obtain ⟨Y,sub,pos,thin⟩ := ha.avoid_open_traces h hj
    (fun F closed => by have : PolishSpace F := closed.polishSpace; infer_instance)
    hz op (fun p => hs _ (mem p))
  refine ⟨Y,sub,pos,fun s m => ?_⟩
  let z (n : ℕ) := decide (n ∈ s)
  have read : {n | z n = true} = s := by ext n; simp [z]
  have hmem : z ∈ adCodes E := by
    change {n | z n = true} ∈ E
    rwa [read]
  rw [← eq] at hmem
  obtain ⟨p,ep⟩ := hmem
  have same : D p = f ⁻¹' s := by unfold D; rw [ep,read]
  rw [inter_comm,← same]
  exact thin p

/-- The map is unchanged, including in the localized statement. -/
theorem ADMod.localize_analytic_map (ha : ADMod J A)
    (h : BlockPresentation J C B) (hj : Admissible J)
    (hz : Positive (generatedMod J A) Z) (an : AnalyticSet K.codes)
    (hf : KatetovMap K ((generatedMod J A).localize (· ∈ Z)) f) :
    ∃ Y ⊆ Z, Positive (generatedMod J A) Y ∧ KatetovMap K (J.localize (· ∈ Y)) f :=
  ha.avoid_analytic_pullbacks (E := {s | K.Small (· ∈ s)}) (f := f) h hj hz an hf

/-- An analytic almost disjoint family fails maximality on every
restriction positive for the generated ideal. -/
theorem ADMod.analytic_orthogonal (ha : ADMod J A)
    (h : BlockPresentation J C B) (hj : Admissible J)
    (hz : Positive (generatedMod J A) Z) (an : AnalyticSet (adCodes A)) :
    ∃ Y ⊆ Z, Positive (generatedMod J A) Y ∧
      ∀ a ∈ A, J.Small (· ∈ (Y ∩ a : Set ℕ)) := by
  obtain ⟨Y,y,p,thin⟩ := ha.avoid_analytic_pullbacks (f := id) h hj hz an
    (fun _ m => (generatedMod J A).subset_small (generatedMod_mem J m) inter_subset_left)
  refine ⟨Y,y,p,fun a m => ?_⟩
  rw [inter_comm]
  exact thin a m

theorem MaximalMod.not_analytic_codes (ha : MaximalMod J A) (hi : A.Infinite)
    (h : BlockPresentation J C B) (hj : Admissible J) :
    ¬ AnalyticSet (adCodes A) := by
  intro an
  have pos : Positive (generatedMod J A) univ := ha.1.generatedMod_proper hi
  obtain ⟨Y,_,py,miss⟩ := ha.1.analytic_orthogonal h hj pos an
  obtain ⟨a,m,hit⟩ := ha.2 Y (fun s => py (le_generatedMod J A _ s))
  exact hit (miss a m)

end InfinitaryCombinatorics.MADTheory

import InfinitaryCombinatorics.Forcing.Boolean.Splitting

/-! The other halves of the estimates for splitting and reaping. -/
noncomputable section
namespace InfinitaryCombinatorics.Forcing.Boolean
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
variable {B : Type} [CompleteBooleanAlgebra B]

open Cardinal

section
variable (M : Structure.{1})

set_predicate Reaping_d / reaping_m (w A) in M :=
  ⟪(∀ x ∈ A, x ⊆ w ∧ large_sat_l(w,x)) ∧
    ∀ s, s ⊆ w → ∃ x ∈ A, ¬ cuts_sat_l(w,x,s)⟫

variable {M} (I : kpair_convention_l.Interpretation M)

set_predicate BelowSplit_d / belowSplit_m (w A) in M using I :=
  ⟪∀ X, Formula.satisfies_cardinalLessOrEqual_iff(X,A) → ¬ splitting_sat_l(w,X)⟫

end

namespace Point
variable (U : Point B) {κ : Cardinal}

theorem below_split
    (h : DominatingValue InfiniteName (fun _ => True) (splits (B := B)) κ)
    {J : Type} (g : J → Name B) (size : #J < κ) :
    BelowSplit_d U.pairs (U.proj naturals) (U.proj (family g)) := by
  intro X small split
  obtain ⟨t,cover⟩ := U.small_cover X g small
  obtain ⟨v,hv,esc⟩ := h.2 J size (fun j => bits (t j)) (fun _ => trivial)
  have large := (large_reads (real v) U).mp (by
    rw [bits_real, infiniteValue_iff.mpr hv]
    exact U.top)
  obtain ⟨s,hs,cuts⟩ := split.2 _ (U.real_subset v) large
  have r := Reads.someOf t (p := fun a => splits (bits (real v)) (bits a))
    (R := fun V a => Cuts_d V.model (V.proj naturals) (V.proj (real v)) a)
    (fun a => cuts_reads _ a)
  have pos := (r U).mpr ⟨s, cover s hs, cuts⟩
  rw [bits_real, iSup_eq_bot.mpr esc] at pos
  exact U.bot pos

theorem reaping_family
    (h : BoundingValue InfiniteName (fun _ => True) (splits (B := B)) κ) :
    ∃ (J : Type) (g : J → Name B), #J ≤ κ ∧
      Reaping_d U.model (U.proj naturals) (U.proj (family g)) := by
  obtain ⟨F,size,valid,esc⟩ := h.1
  let g : F → Name B := fun j => real j.val
  refine ⟨F,g,size,?_,?_⟩
  · let p (x : Name B) := ⨅ a, Name.mem a x ⇨ Name.mem a naturals
    have r := Reads.allOf g (p := fun x => p x ⊓ infiniteValue (bits x))
      (R := fun V x => V.model.MemberSubset x (V.proj naturals) ∧ Large_d V.model (V.proj naturals) x)
      fun x V => (V.inf _ _).trans (and_congr (V.subset _ _).symm (large_reads _ V))
    refine (r U).mp (U.mono U.top (le_iInf fun j => le_of_points fun V _ =>
      (V.inf _ _).mpr ⟨(V.subset _ _).mp (V.real_subset _),?_⟩))
    rw [show bits (g j) = j.val from bits_real _, infiniteValue_iff.mpr (valid _ j.property)]
    exact V.top
  · intro a _
    obtain ⟨s,rfl⟩ := U.onto a
    have r := Reads.someOf g (p := fun x => (splits (bits x) (bits s))ᶜ)
      (R := fun V x => ¬ Cuts_d V.model (V.proj naturals) x (V.proj s))
      (fun x => (cuts_reads x s).neg)
    apply (r U).mp
    apply U.mono U.top
    have e := congrArg (fun b : B => bᶜ) (esc (bits s) trivial)
    simp only [compl_iInf, compl_bot] at e
    rw [← e]
    refine iSup_le fun v => iSup_le fun hv => le_iSup_of_le (⟨v,hv⟩ : F) ?_
    simp [g,bits_real]

end Point
end InfinitaryCombinatorics.Forcing.Boolean

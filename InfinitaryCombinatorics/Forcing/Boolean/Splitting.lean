import InfinitaryCombinatorics.Forcing.Boolean.Subsets
import InfinitaryCombinatorics.Forcing.Boolean.SmallFamilies

/-! Transport the splitting and reaping estimates through the same Boolean
universe. All quantifiers over subsets and families are internal. -/
noncomputable section
namespace InfinitaryCombinatorics.Forcing.Boolean
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
variable {B : Type} [CompleteBooleanAlgebra B]

open Cardinal

section
variable (M : Structure.{1})

set_predicate Splitting_d / splitting_m (w S) in M :=
  ⟪(∀ s ∈ S, s ⊆ w) ∧ ∀ x, x ⊆ w → large_sat_l(w,x) → ∃ s ∈ S, cuts_sat_l(w,x,s)⟫

variable {M} (I : kpair_convention_l.Interpretation M)

/-- The reaping number is strictly larger than the size of D. -/
set_predicate BelowReaping_d / belowReaping_m (w D) in M using I :=
  ⟪∀ X, Formula.satisfies_cardinalLessOrEqual_iff(X,D) →
    (∀ x ∈ X, x ⊆ w ∧ large_sat_l(w,x)) →
    ∃ s, s ⊆ w ∧ ∀ x ∈ X, cuts_sat_l(w,x,s)⟫

set_predicate SplitGap_d / splitGap_m () bound in M using I :=
  ⟪∃ w S, Formula.satisfies_isOmega_iff(w) ∧ splitting_sat_l(w,S) ∧ belowReaping_sat_l(w,S)⟫

end

def splitGap : Sentence := ⟨splitGap_m,splitGap_m_freeClosed⟩

namespace Point
variable (U : Point B) {κ : Cardinal}

theorem splitting_family
    (h : DominatingValue InfiniteName (fun _ => True) (splits (B := B)) κ) :
    ∃ (J : Type) (g : J → Name B), #J ≤ κ ∧
      Splitting_d U.model (U.proj naturals) (U.proj (family g)) := by
  obtain ⟨F,size,_,covers⟩ := h.1
  let g : F → Name B := fun j => real j.val
  refine ⟨F,g,size,?_,?_⟩
  · have r := Reads.allOf g
      (p := fun s => ⨅ t, Name.mem t s ⇨ Name.mem t naturals)
      (R := fun V s => V.model.MemberSubset s (V.proj naturals))
      (fun s V => (V.subset _ _).symm)
    exact (r U).mp (U.mono U.top (le_iInf fun j =>
      le_of_points fun V _ => (V.subset _ _).mp (V.real_subset j.val)))
  · intro a hs hl
    obtain ⟨x,rfl⟩ := U.onto a
    rw [U.complete_eq x hs hl]
    let y := real (completeBits x)
    have r := Reads.someOf g (p := fun s => splits (bits y) (bits s))
      (R := fun V s => Cuts_d V.model (V.proj naturals) (V.proj y) s)
      (fun s => cuts_reads y s)
    apply (r U).mp
    apply U.mono U.top
    rw [← covers _ (complete_infinite x)]
    refine iSup_le fun s => iSup_le fun hs => le_iSup_of_le (⟨s,hs⟩ : F) ?_
    simp [g, y, bits_real]

theorem below_reaping
    (h : BoundingValue InfiniteName (fun _ => True) (splits (B := B)) κ)
    {J : Type} (g : J → Name B) (size : #J < κ) :
    BelowReaping_d U.pairs (U.proj naturals) (U.proj (family g)) := by
  intro X small valid
  obtain ⟨t,cover⟩ := U.small_cover X g small
  obtain ⟨s,_,hs⟩ := h.2 J size (fun j => completeBits (t j)) (fun j => complete_infinite _)
  refine ⟨_, U.real_subset s, ?_⟩
  let q (x : Name B) := (⨅ a, Name.mem a x ⇨ Name.mem a naturals) ⇨
    infiniteValue (bits x) ⇨ splits (bits x) (bits (real s))
  have r := Reads.allOf t (p := q)
    (R := fun V x => V.model.MemberSubset x (V.proj naturals) →
      Large_d V.model (V.proj naturals) x →
      Cuts_d V.model (V.proj naturals) x (V.proj (real s))) (by
        intro x V
        exact (V.imp _ _).trans (imp_congr (V.subset _ _).symm
          (((large_reads x).imp (cuts_reads x (real s))) V)))
  have all : U.holds (⨅ j, q (t j)) := by
    refine U.mono U.top (le_iInf fun j => le_of_points fun V _ => ?_)
    unfold q
    rw [V.imp, V.imp, ← V.subset, large_reads, cuts_reads]
    intro sub inf
    rw [V.complete_eq _ sub inf]
    apply (cuts_reads _ _ V).mp
    rw [bits_real, bits_real, hs j]
    exact V.top
  intro x hx
  exact (r U).mp all x (cover x hx) (valid x hx).1 (valid x hx).2

theoremₛ split_gap {κ' : Cardinal} (lt : κ < κ')
    (s : DominatingValue InfiniteName (fun _ => True) (splits (B := B)) κ)
    (r : BoundingValue InfiniteName (fun _ => True) (splits (B := B)) κ') :
    U.model.SatisfiesSentence splitGap := by
  obtain ⟨J,g,size,hg⟩ := U.splitting_family s
  rw [Structure.satisfiesSentence_iff]
  intro f
  exact (splitGap_sat_l U.pairs U.extensional (⟨Fin.elim0,f⟩ : Env U.model 0)).mpr
    ⟨_,_,U.omega_name,hg,U.below_reaping r g (size.trans_lt lt)⟩

end Point

end InfinitaryCombinatorics.Forcing.Boolean

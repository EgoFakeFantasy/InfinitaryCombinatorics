import Formalizations.MeetingMAD.GrammarIdeal
import Formalizations.MeetingMAD.SquareIdeal
import InfinitaryCombinatorics.MAD.Katetov

namespace Formalizations.MeetingMAD

open Set
open InfinitaryCombinatorics MADTheory

theorem grammarPositive_iff_not_small (g : PrefixGrammar) (height : ℕ → ℕ) (A : Bank BoxTuple) :
    GrammarPositive g height A ↔ ¬GrammarSmall g height A := by
  simp only [GrammarPositive,GrammarSmall]
  push Not
  rfl

theorem grammarSmall_empty (g : PrefixGrammar) (height : ℕ → ℕ) :
    GrammarSmall g height (fun n => ∅) := by
  refine ⟨0,0,fun n _ k _ h => ?_⟩
  obtain ⟨P,hP,hcl⟩ := h.2
  obtain ⟨t,ht⟩ := (PartsSizes.fits_widths (g.sameLength k) hP).exists_tuple
  obtain ⟨leaf,hl,_⟩ := hcl t ht
  exact hl

/-- The native ordinary ideal on the literal finite tagged grammar
carrier. The finite union axiom is a proved consequence of the numerical
reserve criterion. -/
def grammarIdeal (g : PrefixGrammar) (height : ℕ → ℕ) (D : Bank BoxTuple)
    (res : GrammarReserve g) : SetIdeal (Tagged D) where
  Small S := GrammarSmall g height (trace D {x | S x})
  empty_small := by
    apply grammarSmall_mono ⟨0,fun n _ t ht => ?_⟩ (grammarSmall_empty g height)
    exact ht.choose_spec
  subset_small h hsub := grammarSmall_mono ⟨0,fun n _ => trace_mono (fun _ h => hsub _ h) n⟩ h
  union_small := by
    intro A B h h'
    change GrammarSmall g height (trace D ({x | A x} ∪ {x | B x}))
    rw [trace_union]
    exact grammarSmall_union g res height _ _ h h'

theorem grammarIdeal_proper (g : PrefixGrammar) (height : ℕ → ℕ) (D : Bank BoxTuple)
    (res : GrammarReserve g) (hD : GrammarPositive g height D) :
    (grammarIdeal g height D res).IsProper := by
  intro h
  change GrammarSmall g height (trace D Set.univ) at h
  rw [trace_univ] at h
  exact (grammarPositive_iff_not_small _ _ _).1 hD h

theorem grammarIdeal_finite (g : PrefixGrammar) (height : ℕ → ℕ) (D : Bank BoxTuple)
    (res : GrammarReserve g) {A : Set (Tagged D)} (hA : A.Finite) :
    (grammarIdeal g height D res).Small (· ∈ A) := by
  obtain ⟨N,hN⟩ := finite_trace_empty hA
  exact grammarSmall_mono ⟨N,fun n hn => by change trace D A n ⊆ ∅; rw [hN n hn]⟩ (grammarSmall_empty g height)

/-- The square source is itself a literal deterministic prefix grammar. -/
def squareGrammar : PrefixGrammar where
  r k := List.replicate k k
  e k := List.replicate k k
  sameLength _ := rfl
  arityPositive := by
    intro k a ha
    cases k with
    | zero => simp at ha
    | succ k => have h : a = k+1 := List.eq_of_mem_replicate ha; omega
  rmono := by
    intro k h hkh
    apply SignatureLE.of_at_le (by simpa using hkh)
    intro i hi
    have hi' : i < k := by simpa using hi
    have hiH : i < h := hi'.trans_le hkh
    simp [natAt,List.getElem?_eq_getElem hi,List.getElem?_eq_getElem (show i < (List.replicate h h).length by simpa using hiH),hkh]
  emono := by
    intro k h hkh
    apply SignatureLE.of_at_le (by simpa using hkh)
    intro i hi
    have hi' : i < k := by simpa using hi
    have hiH : i < h := hi'.trans_le hkh
    simp [natAt,List.getElem?_eq_getElem hi,List.getElem?_eq_getElem (show i < (List.replicate h h).length by simpa using hiH),hkh]

theorem squareGrammar_reserve : GrammarReserve squareGrammar := by
  intro i
  right
  intro M
  let k := max (i+1) M
  have hi : i < k := lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
  refine ⟨k,?_⟩
  change M ≤ natAt (List.replicate k k) i
  simp only [natAt,List.getElem?_eq_getElem (show i < (List.replicate k k).length by simpa using hi),List.getElem_replicate,Option.getD_some]
  exact le_max_right _ _

theorem widths_replicate (n : ℕ) : widths (List.replicate n n) (List.replicate n n) = List.replicate n (2*n) := by
  have aux : ∀ l k : ℕ, widths (List.replicate l k) (List.replicate l k) = List.replicate l (2*k) := by
    intro l k
    induction l with
    | zero => rfl
    | succ l ih => simp [List.replicate_succ,widths_cons,ih]; omega
  exact aux _ _

theorem squareGrammar_level_iff {n k : ℕ} {A : Set BoxTuple} (hA : A ⊆ SquareDomain n) :
    GrammarLevel squareGrammar id n k A ↔ HasSquare n k A := by
  constructor
  · rintro ⟨hkn,P,hP,hcl⟩
    change PartsSizes (widths (List.replicate k k) (List.replicate k k)) P at hP
    rw [widths_replicate] at hP
    refine ⟨hkn,P,by simpa using hP,fun t ht => ?_⟩
    obtain ⟨leaf,hleaf,hm⟩ := hcl t ht
    have htr : truncTuple k k leaf = t := truncTuple_eq_of_sizes_match ht.1 hm
    exact ⟨leaf,⟨hleaf,hA hleaf⟩,htr⟩
  · rintro ⟨hkn,P,hP,hcl⟩
    refine ⟨hkn,P,?_,fun t ht => ?_⟩
    · change PartsSizes (widths (List.replicate k k) (List.replicate k k)) P
      rw [widths_replicate]; simpa using hP
    obtain ⟨leaf,hleaf,hEq⟩ := hcl t ht
    refine ⟨leaf,hleaf.1,?_⟩
    rw [← hEq]
    exact truncTuple_match (show k ≤ leaf.length by rw [hleaf.2.1]; exact hkn)
      (fun X hX => by have := (hleaf.2.2 X (List.mem_of_mem_take hX)).1; omega)

theorem squareGrammar_ideal_eq : grammarIdeal squareGrammar id SquareDomain squareGrammar_reserve = squareIdeal := by
  ext S
  change GrammarSmall squareGrammar id (trace SquareDomain {x | S x}) ↔
    SquareSmall (trace SquareDomain {x | S x})
  simp only [GrammarSmall,SquareSmall,SquareCap]
  constructor <;> rintro ⟨K,N,hN⟩ <;> refine ⟨K,N,fun n hn k hk h => hN n hn k hk ?_⟩
  · exact (squareGrammar_level_iff (trace_admissible SquareDomain _ n)).2 h
  · exact (squareGrammar_level_iff (trace_admissible SquareDomain _ n)).1 h

end Formalizations.MeetingMAD
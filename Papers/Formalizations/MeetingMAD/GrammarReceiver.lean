import Formalizations.MeetingMAD.GrammarUniform
import Formalizations.MeetingMAD.SmallSquare

namespace Formalizations.MeetingMAD

open Set Cardinal
open InfinitaryCombinatorics Invariants

/-- The explicitly constructed maximum map has genuine finite pullbacks.
Only finitely many source rows can fail to fit the fixed level zero;
all other physical rows map to later physical target rows. -/
theorem squareToGrammar_finite_pullbacks (g : PrefixGrammar) (height : ℕ → ℕ) (D : Bank BoxTuple)
    (res : GrammarReserve g) (hD : GrammarPositive g height D)
    (U : Set (Tagged D)) (hU : U.Finite) : (squareToGrammar g height D res hD ⁻¹' U).Finite := by
  classical
  let f := squareToGrammar g height D res hD
  obtain ⟨B,_,hBd,hBw⟩ := grammar_level_bound g 0
  obtain ⟨M,hM⟩ := (hU.image (fun p : Tagged D => p.val.1)).bddAbove
  apply (finite_tag_prefix squareDomain_finite (max B (M+1))).subset
  intro p hp
  change p.val.1 < max B (M+1)
  by_contra! hn
  have hBn : B ≤ p.val.1 := (le_max_left _ _).trans hn
  have hfit : LevelFit g 0 p.val.1 := ⟨hBd.trans hBn,fun i hi => by have := hBw i hi; omega⟩
  have hne : (fitLevels g p.val.1).Nonempty := ⟨0,fitLevels_mem.mpr ⟨Nat.zero_le _,hfit⟩⟩
  let E := grammarEntryAt g height D res hD p.val.1 hne
  have he : f p = E.point p.val.2 := squareToGrammar_at p hne
  have hrow : (f p).val.1 = E.row := he ▸ (E.actual p.val.2 p.property).1
  have hle : (f p).val.1 ≤ M := hM ⟨f p,hp,rfl⟩
  have hlate := E.late
  rw [hrow] at hle
  omega

/-- Every positive restriction of the proper grammar receives an
actual finite-pullback reduction from the full square. -/
theorem grammar_restriction_square_map (g : PrefixGrammar) (height : ℕ → ℕ) (D : Bank BoxTuple)
    (hfin : ∀ n, (D n).Finite) (res : GrammarReserve g) (R : Set (Tagged D))
    (hR : (grammarIdeal g height D res).Positive R) :
    ∃ f : SquarePoint → Tagged D, (∀ p, f p ∈ R) ∧
      (∀ U : Set (Tagged D), U.Finite → (f ⁻¹' U).Finite) ∧
      ∀ U : Set (Tagged D), (grammarIdeal g height D res).Small (· ∈ U) →
        squareIdeal.Small (· ∈ f ⁻¹' U) := by
  have hDpos : GrammarPositive g height D := by
    apply (grammarPositive_iff_not_small _ _ _).2
    intro hD
    exact hR (grammarSmall_mono ⟨0,fun n _ => trace_admissible D R n⟩ hD)
  obtain ⟨h,hR,hfinh,hh⟩ := grammarIdeal_Kuniform g height D hfin res R hR
  let f := h ∘ squareToGrammar g height D res hDpos
  refine ⟨f,fun p => hR _,fun U hU => ?_,fun U hU => ?_⟩
  · exact squareToGrammar_finite_pullbacks g height D res hDpos _ (hfinh U hU)
  · exact squareToGrammar_reduces g height D res hDpos _ (hh U hU)

/-- The hereditary directed receiver transfers to the original grammar,
not merely to its down-cone consequence about existence of a MAD. -/
theorem actual_grammar_robust_escape (g : PrefixGrammar) (height : ℕ → ℕ) (D : Bank BoxTuple)
    (hfin : ∀ n, (D n).Finite) (res : GrammarReserve g) (R : Set (Tagged D))
    (hR : (grammarIdeal g height D res).Positive R)
    (F : Set (Set (Tagged D))) (hF : ActualDirected F)
    (hsmall : ∀ A ∈ F, (grammarIdeal g height D res).Small (· ∈ A)) :
    ∃ T ⊆ R, (grammarIdeal g height D res).Positive T ∧ ∀ A ∈ F, (T ∩ A).Finite := by
  obtain ⟨f,hf,hff,hfs⟩ := grammar_restriction_square_map g height D hfin res R hR
  let G := (fun A : Set (Tagged D) => f ⁻¹' A) '' F
  have hGsmall : ∀ A ∈ G, squareIdeal.Small (· ∈ A) := by
    rintro _ ⟨A,hA,rfl⟩
    exact hfs A (hsmall A hA)
  have hG : ActualDirected G := by
    intro a ha
    choose b hb he using ha
    obtain ⟨W,hW,hup⟩ := hF b hb
    refine ⟨f ⁻¹' W,⟨W,hW,rfl⟩,fun n => ?_⟩
    rw [← he n]
    exact hff (b n \ W) (hup n)
  obtain ⟨T,_,hp,hd⟩ := actual_square_robust_escape Set.univ squareIdeal_proper G hG hGsmall
  refine ⟨f '' T,by rintro _ ⟨p,_,rfl⟩; exact hf p,?_,fun A hA => ?_⟩
  · intro hbad
    exact hp (squareIdeal.subset_small (hfs _ hbad) (fun p hp => ⟨p,hp,rfl⟩))
  · apply ((hd _ ⟨A,hA,rfl⟩).image f).subset
    rintro _ ⟨⟨p,hp,rfl⟩,hpa⟩
    exact ⟨p,⟨hp,hpa⟩,rfl⟩

theorem actual_grammar_small_family_escape (g : PrefixGrammar) (height : ℕ → ℕ) (D : Bank BoxTuple)
    (hfin : ∀ n, (D n).Finite) (res : GrammarReserve g) (R : Set (Tagged D))
    (hR : (grammarIdeal g height D res).Positive R)
    (F : Set (Set (Tagged D))) (hb : #F < boundingNumber) (hs : #F < R0.splittingNumber)
    (hsmall : ∀ A ∈ F, (grammarIdeal g height D res).Small (· ∈ A)) :
    ∃ T ⊆ R, (grammarIdeal g height D res).Positive T ∧ ∀ A ∈ F, (T ∩ A).Finite := by
  obtain ⟨f,hf,_,hfs⟩ := grammar_restriction_square_map g height D hfin res R hR
  let G := (fun A : Set (Tagged D) => f ⁻¹' A) '' F
  have hGsmall : ∀ A ∈ G, squareIdeal.Small (· ∈ A) := by
    rintro _ ⟨A,hA,rfl⟩
    exact hfs A (hsmall A hA)
  obtain ⟨T,_,hp,hd⟩ := actual_square_small_family_escape Set.univ squareIdeal_proper G
    (mk_image_le.trans_lt hb) (mk_image_le.trans_lt hs) hGsmall
  refine ⟨f '' T,by rintro _ ⟨p,_,rfl⟩; exact hf p,?_,fun A hA => ?_⟩
  · intro hbad
    exact hp (squareIdeal.subset_small (hfs _ hbad) (fun p hp => ⟨p,hp,rfl⟩))
  · apply ((hd _ ⟨A,hA,rfl⟩).image f).subset
    rintro _ ⟨⟨p,hp,rfl⟩,hpa⟩
    exact ⟨p,⟨hp,hpa⟩,rfl⟩

end Formalizations.MeetingMAD
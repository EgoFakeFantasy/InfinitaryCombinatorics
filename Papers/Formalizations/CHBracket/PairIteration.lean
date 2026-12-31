import Formalizations.CHBracket.IterationResult
import Formalizations.CHBracket.PairEquivalences

/-!
# The forcing theorem for actual functions on unordered pairs

Use one domain E for all finite palettes and fix the two uncountable
cardinals by check names. The binary lower bound and the failure of
the countable spectrum hold in the same Boolean-valued model.
-/

noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Object
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open InfinitaryCombinatorics.Forcing InfinitaryCombinatorics.Forcing.Boolean
open Cardinal

namespace Unordered
variable {M : Structure.{1}} (I : kpair_convention_l.Interpretation M)

set_predicate Exact_d / exactPairs_m (k c) in M using I :=
  ⟪∃ w P E, background_sat_l(w,k,c,P) ∧ space_sat_l(E,c) ∧
    (∀ d ∈ w, twoBound_sat_l(d,k,c,E)) ∧
    (∃ d ∈ w, pairPalette_sat_l(d) ∧ spectrum_sat_l(d,k,c)) ∧
    ¬ spectrum_sat_l(w,k,c)⟫

theorem translate (z : M.Models ZFC) {k c : M.Domain}
    (h : AtCardinals_d (canonical (ZFC.models_zf_l z)) k c) :
    Exact_d (canonical (ZFC.models_zf_l z)) k c := by
  have zf := ZFC.models_zf_l z
  obtain ⟨w,P,g,thin,no⟩ := h
  obtain ⟨E,s⟩ := space zf c
  obtain ⟨x,_,hx⟩ := g.1.1.1
  refine ⟨w,P,E,g,s,fun d hd => (bound_iff zf s).mpr (thin d hd),?_,
    mt (spectrum_iff zf hx).mp no⟩
  have fail := continuum_ne_ch (canonical zf) zf ⟨w,k,c,P,g⟩
  obtain ⟨u,l,b,hu,hl,hb,p⟩ := (binary_iff zf).mpr (binary_of_notCH z fail)
  obtain rfl := Structure.IsOmega.eq_l zf.1 hu g.1
  obtain rfl := first_unique _ zf hl g.2.1
  obtain rfl := next_unique _ zf hb g.2.2.1
  exact p

variable {A : Type} [CompleteBooleanAlgebra A] {κ : Cardinal.{0}}

def atPairs (k c : Name A) : A :=
  value ⟨![k,c],fun _ => k⟩ (exactPairs_m (.bound 0) (.bound 1))

theorem holds (h : IterationConclusion κ A) :
    atPairs (A := A) (ordName (ℵ₁ : Cardinal).ord) (ordName κ.ord) = ⊤ := by
  refine top_unique (le_of_points fun U _ => ?_)
  rw [atPairs,← U.truth,exactPairs_sat_l U.pairs U.extensional]
  exact translate U.models_zfc ((readAt (ordName (ℵ₁ : Cardinal).ord) (ordName κ.ord) U).mp
    (U.mono U.top h.2.1.symm.le))

open Cubical

theorem iteration [OrderBot (Stage κ)] (m : MeasureAt κ) (T : System.{0} (WithTop (Stage κ)))
    (h : CS.Iterates T (@Chip (Stage κ) _)) :
    Nontrivial (T.BA ⊤) ∧
      atPairs (A := T.BA ⊤) (ordName (ℵ₁ : Cardinal).ord) (ordName κ.ord) = ⊤ :=
  ⟨(iteration_result m T h).1,holds (iteration_result m T h)⟩

end Unordered

end InfinitaryCombinatorics.Formalizations.CHBracket.Object

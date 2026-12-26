import StrongGuessLocal
import StrongGuessSingular
import YesMetaZFC.SetTheory.InnerModel.GCH.Model

/-! # Ostaszewski square, object-theoretic conclusions

The local theorem uses ordinary ZFC and the two hypotheses at
κ alone. In ZF + V=L the power-set equality and the ranked square
come from the constructible universe. Relativizing the whole
sentence gives the theorem about L over ZF.
-/

noncomputable section
namespace InfinitaryCombinatorics.Jensen.StrongGuessing
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Ideal
open InfinitaryCombinatorics.Jensen.Square
open Thinning InfinitaryCombinatorics.Jensen.System Width

universe u
variable {M : Structure.{u}}
variable {ω κ θ α β γ δ ξ η ζ ι τ σ μ ν ρ a b c d e f g h i j k l m n o p q r s t u v w x y z
  A B C D E F G H I J K L N P Q R S T U V W X Y Z' a' b' c' d' e' f' g' h' i' j' k' x' y' z' : M.Domain}
variable {Z : M.Models ZF}


theoremₛ of_square (ctx : Context Z ω κ θ)
    (pow : M.IsPowerSetOf P κ) (ch : M.Equinumerous (pairs Z) P θ)
    (sq : Oc_card_square_d (pairs Z) κ θ F) : Exists_d (pairs Z) κ θ := by
  obtain ⟨_,_,_,p⟩ := split_square ctx sq
  obtain ⟨_,_,book⟩ := book_exists ctx pow ch
  obtain ⟨_,slots⟩ := ctx.slots
  exact p.assemble ctx.choice (fun _ _ cap => localize ctx p.rows book slots cap)

theoremₛ localStatement_models (choice : M.Models ZFC) : M.SatisfiesSentence localStatement := by
  let Z := ZFC.models_zf_l choice
  apply (localStatement_iff Z).mpr
  rintro ω κ θ P hw ⟨kc,wk⟩ ht pow ch ⟨_,sq⟩
  exact of_square ⟨choice,hw,kc,wk,ht⟩ pow ch sq

/-- ZFC proves that 2^κ = κ⁺ and □κ imply Ostaszewski square at
every uncountable κ, including singular κ. -/
theoremₛ localStatement_derives : Derives ZFC localStatement :=
  of_models (.zf .extensionality) fun _ => localStatement_models

theoremₛ statement_models (h : M.Models ZFL) : M.SatisfiesSentence statement := by
  have Z : M.Models ZF := ⟨h.1,fun _ hs => h.2 _ (.zf hs)⟩
  have vl := h.2 _ .constructible
  apply (statement_iff Z).mpr
  intro ω κ θ hw unc ht
  have ctx : Context Z ω κ θ := ⟨js_zfc_l Z vl,hw,unc.1,unc.2,ht⟩
  obtain ⟨P,pow⟩ := ZF.exists_powerSet Z κ
  have ch := js_gch_l Z vl ω κ P θ hw ctx.inf pow ht
  obtain ⟨F,sq⟩ := (holds_iff_ranked Z ctx.kc.1 ht.1).mp
    (Square.constructible Z vl hw ctx.inf ht)
  exact of_square ctx pow ch sq

/-- ZF + V=L proves Ostaszewski square at all uncountable cardinals. -/
theoremₛ statement_derives : Derives ZFL statement :=
  of_models (.zf .extensionality) fun _ => statement_models

/-- In ZF all quantifiers here range over L, including those over
cardinals, sequence graphs, unbounded targets and clubs. -/
theoremₛ statement_in_L_derives : Derives ZF (Thinning.inL statement) :=
  Square.in_L _ fun _ => statement_models

end InfinitaryCombinatorics.Jensen.StrongGuessing

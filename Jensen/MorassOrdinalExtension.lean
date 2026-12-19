import MorassPairMaps

/-! # Extending a diagram that realizes two-point comparisons

The set R of ordinal charts is constructed before quantifying over
diagrams. Retention and realization on a particular narrow diagram
are explicit hypotheses of the terminal extension.
-/

noncomputable section
namespace InfinitaryCombinatorics.Jensen.Morass
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Ideal
open Thinning InfinitaryCombinatorics.Jensen.System Width
open InfinitaryCombinatorics.Jensen.Square InfinitaryCombinatorics.Jensen.Fine

universe u
variable {M : Structure.{u}}
variable {ω κ θ α β γ δ ξ η ζ ι τ σ μ ν a b c d e f g h i j k l m n o p q r s t u v w x y z
  A B C D E F G H I J K L N P Q R S T U V W X Y Z' a' b' c' d' e' f' g' h' i' j' k' x' y' z' : M.Domain}
variable {Z : M.Models ZF}

theoremₛ OrdinalFamily_d.extend (r : OrdinalFamily_d κ θ R)
    (base : Base Z ω κ) (ht : M.IsHartogsNumber (pairs Z) θ κ)
    (d : Diagram_d D κ) (width : NarrowLevels_d D κ κ)
    (keep : Retains_d κ θ R Q) (p : PairMaps_d κ θ D Q) :
    ∃ E A, Append_d D κ E θ A ∧ Simplified_d (pairs Z) κ θ E := by
  have a := r.localCharts keep p base ht.1 d
  have ctx : Limit Z D κ := ⟨⟨base.ord,d⟩,base.lim⟩
  apply (a.directed ctx ⟨κ,(base.next ht).1⟩).complete base ht d width
  exact fun h => KP.mem_irrefl_d (ZF.modelsKP Z) θ ((ht.2 θ ht.1).mpr h)

variable (I : kpair_convention_l.Interpretation M) in
set_predicate OrdinalExtension_d / ordinalExtension_m () in M using I :=
  ⟪∀ ω κ θ, Formula.satisfies_isOmega_iff(ω) → ω ∈ κ →
    Formula.satisfies_isRegularCardinal_iff(κ) → hartogs_sat_l(θ,κ) →
    ∃ R, OrdinalFamily_d(κ,θ,R) ∧
      ∀ D Q, Diagram_d(D,κ) → NarrowLevels_d(D,κ,κ) →
        Retains_d(κ,θ,R,Q) → PairMaps_d(κ,θ,D,Q) →
        ∃ E A, Append_d(D,κ,E,θ,A) ∧ Simplified_d(κ,θ,E)⟫

def ordinalExtension : Sentence := ⟨ordinalExtension_m,ordinalExtension_m_freeClosed⟩

theoremₛ ordinalExtension_models (H : M.Models ZFL) :
    M.SatisfiesSentence ordinalExtension := by
  let Z := lZF H
  rw [Structure.satisfiesSentence_iff]
  intro f
  let ρ : Env M 0 := ⟨Fin.elim0,f⟩
  have rows := (ordinalRows_sat_l (pairs Z) Z.1 ρ).mp
    ((Structure.satisfiesSentence_iff _ _).mp (ordinalRows_models H) f)
  apply (ordinalExtension_sat_l (pairs Z) Z.1 ρ).mpr
  intro ω κ θ hw wk reg ht
  obtain ⟨R,r⟩ := rows ω κ θ hw wk reg ht
  have base : Base Z ω κ := ⟨js_zfc_l Z (H.2 _ .constructible),hw,wk,reg⟩
  exact ⟨R,r,fun _ _ => r.extend base ht⟩

theoremₛ ordinalExtension_derives : Derives ZFL ordinalExtension :=
  of_models (.zf .extensionality) fun _ => ordinalExtension_models

theoremₛ ordinalExtension_in_L_derives : Derives ZF (inL ordinalExtension) :=
  in_L _ fun _ => ordinalExtension_models

end InfinitaryCombinatorics.Jensen.Morass

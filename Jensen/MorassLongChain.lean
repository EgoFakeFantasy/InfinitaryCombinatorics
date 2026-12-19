import MorassBuffer

/-! # A sufficient condition using only a chain through the lower diagram

At κ the path family supplied to the construction need not be closed,
well ordered, enumerated, or equipped with an independent room witness.
Straightening is a property of the lower diagram.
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

theoremₛ Line.room (ctx : Line Z D κ P)
    (base : Base Z ω κ) (ht : M.IsHartogsNumber (pairs Z) θ κ)
    (width : NarrowLevels_d D κ κ) (big : ¬ M.CardinalLessOrEqual (pairs Z) P κ)
    (straight : Straighten_d D κ) : Room_d D κ P := by
  intro p mp i x ix
  have hp := ctx.path mp
  have ik := hp.idx ix
  obtain ⟨u,A,c⟩ := ctx.cell ik
  obtain ⟨F,q,j,z,b,ij,t⟩ := ctx.window base ht width big mp ik (width i ik _ _ c)
  obtain ⟨g,m,xz,s⟩ := straight j t.jk i x z (hp.edge ij ix t.start.entry)
  exact ⟨j,t.jk,q,t.mq,b,z,g,t.finish,t.start,m,xz,fun _ _ e => t.bound c m s e⟩

theoremₛ Chain_d.complete (chain : Chain_d D κ Q)
    (base : Base Z ω κ) (ht : M.IsHartogsNumber (pairs Z) θ κ)
    (d : Diagram_d D κ) (width : NarrowLevels_d D κ κ)
    (straight : Straighten_d D κ) (big : ¬ M.CardinalLessOrEqual (pairs Z) Q κ) :
    ∃ E A, Append_d D κ E θ A ∧ Simplified_d (pairs Z) κ θ E := by
  obtain ⟨P,c⟩ := closure_ex Z D κ Q
  have ctx := c.line chain d base
  have size : ¬ M.CardinalLessOrEqual (pairs Z) P κ := fun h =>
    big (smaller Z (ZF.exists_inclusionInjection Z (pairs Z) (c.sub chain)) h)
  exact ctx.complete base ht width (ctx.room base ht width size straight) size

variable (I : kpair_convention_l.Interpretation M) in
set_predicate LongChain_d / longChain_m () in M using I :=
  ⟪∀ ω κ θ D Q, Formula.satisfies_isOmega_iff(ω) → ω ∈ κ →
    Formula.satisfies_isRegularCardinal_iff(κ) → hartogs_sat_l(θ,κ) →
    Diagram_d(D,κ) → NarrowLevels_d(D,κ,κ) → Straighten_d(D,κ) →
    Chain_d(D,κ,Q) → ¬ Formula.satisfies_cardinalLessOrEqual_iff(Q,κ) →
    ∃ E A, Append_d(D,κ,E,θ,A) ∧ Simplified_d(κ,θ,E)⟫

def longChain : Sentence := ⟨longChain_m,longChain_m_freeClosed⟩

theoremₛ longChain_models (H : M.Models ZFC) : M.SatisfiesSentence longChain := by
  let Z := ZFC.models_zf_l H
  rw [Structure.satisfiesSentence_iff]
  intro f
  apply (longChain_sat_l (pairs Z) Z.1 (⟨Fin.elim0,f⟩ : Env M 0)).mpr
  intro ω κ θ D Q hw wk reg ht d width straight chain big
  exact chain.complete ⟨H,hw,wk,reg⟩ ht d width straight big

theoremₛ longChain_derives : Derives ZFC longChain :=
  of_models (.zf .extensionality) fun _ => longChain_models

theoremₛ longChain_in_L_derives : Derives ZF (inL longChain) :=
  in_L _ fun _ h => longChain_models (js_zfc_l (lZF h) (h.2 _ .constructible))

end InfinitaryCombinatorics.Jensen.Morass

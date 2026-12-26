import MorassTwoRightGraph

/-! # A right branch for any prescribed lower entrance

There is no upper embedding among the hypotheses. Both the extended
lower diagram and the embedding are constructed from a single arrow
of the old diagram. The new diagram stays small and agrees exactly
with the old one through a.
-/

noncomputable section
namespace InfinitaryCombinatorics.Jensen.MorassTwo
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Ideal
open Thinning InfinitaryCombinatorics.Jensen.System Width
open InfinitaryCombinatorics.Jensen.Square
open InfinitaryCombinatorics.Jensen.Fine (Same_d)
open InfinitaryCombinatorics.Jensen.Morass

universe u
variable {M : Structure.{u}}
variable {ω κ θ α β γ δ ξ η ζ ι τ σ μ ν a b c d e f g h i j k l m n o p q r s t u v w x y z
  A B C D E F G H I J K L N P Q R S T U V W X Y Z' a' b' c' d' e' f' g' h' i' j' k' x' y' z' : M.Domain}
variable {Z : M.Models ZF}


section
variable (I : kpair_convention_l.Interpretation M)

set_predicate RightExtension_d / morassTwoRightExtension_m (κ D H i a t b K E m) in M using I :=
  ⟪a ∈ b ∧ b ∈ κ ∧ Formula.satisfies_isSuccessor_iff(K,b) ∧
    Formula.satisfies_isOrdinal_iff(K) ∧ Diagram_d(E,K) ∧ Copies_d(H,D,E) ∧
    NarrowLevels_d(E,K,κ) ∧ (∀ j ∈ K, Light_d(κ,E,j)) ∧
    Embedding_d(E,a,b,m) ∧ Right_d(E,a,b,i,m) ∧ First_d(E,i,t,m)⟫

set_predicate RightExtensionLaw_d / morassTwoRightExtensionLaw_m () in M using I :=
  ⟪∀ ω κ D H i a t, Formula.satisfies_isOmega_iff(ω) → ω ∈ κ →
    Formula.satisfies_isRegularCardinal_iff(κ) → a ∈ κ →
    Formula.satisfies_isSuccessor_iff(H,a) → Diagram_d(D,H) →
    NarrowLevels_d(D,H,κ) → Map_d(D,i,a,t) →
    ∃ b K E m, RightExtension_d(κ,D,H,i,a,t,b,K,E,m)⟫

end

theoremₛ right_extension (base : Base Z ω κ) (ak : M.mem a κ)
    (ha : M.SuccessorOf H a) (d : Diagram_d D H) (n : NarrowLevels_d D H κ)
    (leg : Map_d D i a t) :
    ∃ b K E m, RightExtension_d (pairs Z) κ D H i a t b K E m := by
  have ord := KP.successor_isOrdinal (ZF.modelsKP Z) (base.ord.mem ak) ha
  obtain ⟨V,A,c⟩ := d.1.cell ha.predecessor_mem
  have ins : Insertion Z D H i a t V := ⟨⟨ord,d⟩,ha.predecessor_mem,leg,A,c⟩
  obtain ⟨b,K,τ,plan⟩ := ins.plan base ak ha n
  obtain ⟨E,spec⟩ := plan.build
  have ctx : TailTable Z κ D H K i a t V b τ E := ⟨plan,spec⟩
  obtain ⟨W,L,bound⟩ := space Z E K
  obtain ⟨m,_,r⟩ := ctx.graph bound
  have sub : M.MemberSubset K κ :=
    fun _ jk => ((Le_d.pred Z ctx.idx.right).mp jk).inside base.ord ctx.bk
  have st := ctx.stage
  exact ⟨b,K,E,m,ctx.idx.ab,ctx.bk,ctx.idx.right,st.ord,st.diag,ctx.copy,ctx.size,
    fun _ jk => st.diag.light_on base st.ord st.ord (fun _ e => e) sub ctx.size jk,
    ctx.embedding r,ctx.right r,ctx.first r⟩

def rightExtension : Sentence :=
  ⟨morassTwoRightExtensionLaw_m,morassTwoRightExtensionLaw_m_freeClosed⟩

theoremₛ rightExtension_models (h : M.Models ZFC) : M.SatisfiesSentence rightExtension := by
  let Z := ZFC.models_zf_l h
  rw [Structure.satisfiesSentence_iff]
  intro f
  apply (morassTwoRightExtensionLaw_sat_l (pairs Z) Z.1 (⟨Fin.elim0,f⟩ : Env M 0)).mpr
  intro ω κ D H i a t hw wk reg ak ha d n leg
  exact right_extension (show Base Z ω κ from ⟨h,hw,wk,reg⟩) ak ha d n leg

theoremₛ rightExtension_derives : Derives ZFC rightExtension :=
  of_models (.zf .extensionality) fun _ => rightExtension_models

theoremₛ rightExtension_in_L_derives : Derives ZF (inL rightExtension) :=
  in_L _ fun _ h => rightExtension_models (js_zfc_l (lZF h) (h.2 _ .constructible))

end InfinitaryCombinatorics.Jensen.MorassTwo

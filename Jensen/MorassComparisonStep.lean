import MorassOrdinaryRow

/-! # One comparison step with all incoming maps realized

The comparison and interval hypotheses refer only to the supplied
table and earlier rows. The extension, placement of the new row,
full lifts and bounds on the gaps are conclusions.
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

theoremₛ RowBase.step (row : RowBase Z ω κ G D h S)
    (p : M.SuccessorOf r h) (s : M.SuccessorOf j r) (t : M.SuccessorOf n j)
    (zk : M.mem z κ) (ordinary : OrdinaryRow_d G h z) :
    ∃ E H w, Stage Z E n ∧ NarrowLevels_d E n κ ∧ Straighten_d E n ∧
      PlacedRow_d G D E h S r j z H w :=
  row.place p s t zk (ordinary.demand Z row.ord row.law row.prep.2.1)

variable (I : kpair_convention_l.Interpretation M) in
set_predicate ComparisonStep_d / comparisonStep_m () in M using I :=
  ⟪∀ ω κ G D h S r j n z,
    Formula.satisfies_isOmega_iff(ω) → ω ∈ κ → Formula.satisfies_isRegularCardinal_iff(κ) →
    Formula.satisfies_isLimitOrdinal_iff(h) → h ∈ κ → Diagram_d(D,h) →
    NarrowLevels_d(D,h,κ) → Straighten_d(D,h) → Prepared_d(G,D,h,S) →
    NodeLaws_d(G,h) → NodeAgreement_d(G,h) → SplitSites_d(G,D,h,S) →
    RigidSites_d(G,D,h,S) → ComparisonGaps_d(G,D,h,S) → StallBelow_d(G,D,h,S) →
    Formula.satisfies_isSuccessor_iff(r,h) → Formula.satisfies_isSuccessor_iff(j,r) →
    Formula.satisfies_isSuccessor_iff(n,j) → z ∈ κ → OrdinaryRow_d(G,h,z) →
    ∃ E H w, Diagram_d(E,n) ∧ NarrowLevels_d(E,n,κ) ∧ Straighten_d(E,n) ∧
      PlacedRow_d(G,D,E,h,S,r,j,z,H,w)⟫

def comparisonStep : Sentence := ⟨comparisonStep_m,comparisonStep_m_freeClosed⟩

theoremₛ comparisonStep_models (H : M.Models ZFC) : M.SatisfiesSentence comparisonStep := by
  let Z := ZFC.models_zf_l H
  rw [Structure.satisfiesSentence_iff]
  intro f
  apply (comparisonStep_sat_l (pairs Z) Z.1 (⟨Fin.elim0,f⟩ : Env M 0)).mpr
  intro ω κ G D h S r j n z hw wk reg lim hk diag width st prep law agree sites rigid
    gaps old p s t zk ordinary
  have row : RowBase Z ω κ G D h S :=
    ⟨⟨⟨lim.1,diag⟩,lim⟩,⟨H,hw,wk,reg⟩,hk,width,st,prep,law,agree,sites,rigid,gaps,old⟩
  obtain ⟨E,H',w,stage,e⟩ := row.step p s t zk ordinary
  exact ⟨E,H',w,stage.diag,e⟩

theoremₛ comparisonStep_derives : Derives ZFC comparisonStep :=
  of_models (.zf .extensionality) fun _ => comparisonStep_models

theoremₛ comparisonStep_in_L_derives : Derives ZF (inL comparisonStep) :=
  in_L _ fun _ h => comparisonStep_models (js_zfc_l (lZF h) (h.2 _ .constructible))

end InfinitaryCombinatorics.Jensen.Morass

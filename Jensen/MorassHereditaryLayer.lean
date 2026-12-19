import MorassSmallCarriers

/-! # The micro layer at a regular uncountable cardinal in L

Identify the layer with the hereditarily small sets using transitive
containers. In particular all subsets of any one member already lie
in the layer, including arbitrary relations on smaller ordinals.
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

open YesMetaZFC.SetTheory.Internal

variable (I : kpair_convention_l.Interpretation M) in

set_predicate HereditaryLayer_d / hereditaryLayerMorass_m (κ U) in M using I :=
  ⟪∀ x, x ∈ U ↔ ∃ T, Formula.satisfies_isTransitive_iff(T) ∧ Few_d(κ,T) ∧ x ∈ T⟫

theoremₛ hereditary_layer (base : Base Z ω κ) (all : ∀ x : M.Domain, L_d x)
    (l : Layer_d (pairs Z) ω κ U L) : HereditaryLayer_d (pairs Z) κ U := by
  intro x
  constructor
  · intro xu
    obtain ⟨γ,V,N,gk,v,xv⟩ := ((l.limit (base.hw.isOrdinal (ZF.modelsKP Z))
      base.wk base.lim).points x).mp xu
    exact ⟨V,v.tr base.hw,small_carrier base v gk,xv⟩
  rintro ⟨T,tr,small,xt⟩
  exact l.tr base.hw _ (small_transitive_in_layer base all l tr small) _ xt

theoremₛ HereditaryLayer_d.adjoin (h : HereditaryLayer_d (pairs Z) κ U)
    (base : Base Z ω κ) (tr : M.TransitiveSet T)
    (small : Few_d (pairs Z) κ T) (sub : M.MemberSubset x T) : M.mem x U := by
  obtainₛ A,one := ⟪{x}⟫
  obtainₛ B,add := ⟪T ∪ A⟫
  have sz := base.finite ((tiny_single Z base.hw x).finite (fun y m => (one _).mp m))
  refine (h _).mpr ⟨B,?_,base.union small sz add,(add _).mpr (.inr ((one _).mpr rfl))⟩
  intro y m z zy
  apply (add _).mpr
  left
  rcases (add _).mp m with yt|ya
  · exact tr _ yt _ zy
  obtain rfl := (one _).mp ya
  exact sub _ zy

theoremₛ HereditaryLayer_d.subsets (h : HereditaryLayer_d (pairs Z) κ U)
    (base : Base Z ω κ) (au : M.mem A U) (sub : M.MemberSubset x A) : M.mem x U := by
  obtain ⟨T,tr,small,m⟩ := (h _).mp au
  exact h.adjoin base tr small (sub_comp sub (tr _ m))

theoremₛ HereditaryLayer_d.relation (h : HereditaryLayer_d (pairs Z) κ U)
    (base : Base Z ω κ) (l : Layer_d (pairs Z) ω κ U L)
    (au : M.mem A U) (bu : M.mem B U)
    (rel : ∀ z, M.mem z f → ∃ x, M.mem x A ∧ ∃ y, M.mem y B ∧ KPair_d M z x y) :
    M.mem f U := by
  obtain ⟨P,pu,cart⟩ := (l.rud base.hw base.wk base.lim).exists_l
    (ZF.modelsKP Z) .prod au bu bu
  apply h.subsets base pu
  intro z m
  obtain ⟨x,xa,y,yb,k⟩ := rel _ m
  exact (cart z).mpr ⟨x,y,xa,yb,k⟩

variable (I : kpair_convention_l.Interpretation M) in

set_predicate HereditaryLaw_d / hereditaryLawMorass_m () in M using I :=
  ⟪∀ ω κ U L, Formula.satisfies_isOmega_iff(ω) → ω ∈ κ →
    Formula.satisfies_isRegularCardinal_iff(κ) → Layer_d(ω,κ,U,L) →
    HereditaryLayer_d(κ,U) ∧
      ∀ A ∈ U, ∀ x, Formula.satisfies_subset_iff(x,A) → x ∈ U⟫

def hereditaryLaw : Sentence := ⟨hereditaryLawMorass_m,hereditaryLawMorass_m_freeClosed⟩

theoremₛ hereditaryLaw_models (H : M.Models ZFL) : M.SatisfiesSentence hereditaryLaw := by
  let Z := lZF H
  have vl := H.2 _ .constructible
  rw [Structure.satisfiesSentence_iff]
  intro f
  have all := (vl_sat_l (ZF.modelsKP Z) f).mp
    ((Structure.satisfiesSentence_iff M Axioms.vl_axiom).mp vl f)
  apply (hereditaryLawMorass_sat_l (pairs Z) Z.1 (⟨Fin.elim0,f⟩ : Env M 0)).mpr
  intro ω κ U L hw wk reg l
  have base : Base Z ω κ := ⟨js_zfc_l Z vl,hw,wk,reg⟩
  have h := hereditary_layer base all l
  exact ⟨h,fun _ m _ sub => h.subsets base m sub⟩

theoremₛ hereditaryLaw_derives : Derives ZFL hereditaryLaw :=
  of_models (.zf .extensionality) fun _ => hereditaryLaw_models

theoremₛ hereditaryLaw_in_L_derives : Derives ZF (inL hereditaryLaw) :=
  in_L _ fun _ => hereditaryLaw_models

end InfinitaryCombinatorics.Jensen.Morass

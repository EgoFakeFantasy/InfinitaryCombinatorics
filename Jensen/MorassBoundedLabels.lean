import MorassRawDescent

/-! # A common bound and a coherent family of raw descents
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

variable (I : kpair_convention_l.Interpretation M) in
set_predicate BoundedLabels_d / boundedLabels_m () in M using I :=
  ⟪∀ ω κ θ, Formula.satisfies_isOmega_iff(ω) → ω ∈ κ →
    Formula.satisfies_isRegularCardinal_iff(κ) → hartogs_sat_l(θ,κ) →
    ∃ d ∈ κ, ∃ T A C, ω ∈ d ∧ Formula.satisfies_isTransitive_iff(T) ∧
      (∀ V N D R F, Level_d(A,V,N,D,R,F) ↔ Fine.Node_d(ω,T,V,N,D,R,F)) ∧
      (∀ h ∈ κ, ∃ b ∈ κ, ∀ β, RawLabel_d(ω,κ,θ,d,h,β) → β ∈ b) ∧
      Oc_club_d(θ,C) ∧ (∀ β ∈ C, RawLabel_d(ω,κ,θ,d,κ,β)) ∧
      ∀ h β i δ, RawLabel_d(ω,κ,θ,d,h,β) → d ∈ i → Descends_d(ω,A,i,δ,h,β) →
        RawLabel_d(ω,κ,θ,d,i,δ) ∧ (∀ γ, Descends_d(ω,A,i,γ,h,β) → Same_d(δ,γ)) ∧
        ∀ a ∈ i, ∀ ξ, Descends_d(ω,A,a,ξ,h,β) ↔ Descends_d(ω,A,a,ξ,i,δ)⟫

def boundedLabels : Sentence := ⟨boundedLabels_m,boundedLabels_m_freeClosed⟩

theoremₛ boundedLabels_models (H : M.Models ZFL) : M.SatisfiesSentence boundedLabels := by
  let Z := lZF H
  have vl := H.2 _ .constructible
  rw [Structure.satisfiesSentence_iff]
  intro f
  have all := (vl_sat_l (ZF.modelsKP Z) f).mp
    ((Structure.satisfiesSentence_iff M Axioms.vl_axiom).mp vl f)
  apply (boundedLabels_sat_l (pairs Z) Z.1 (⟨Fin.elim0,f⟩ : Env M 0)).mpr
  intro ω κ θ hw wk reg ht
  have base : Base Z ω κ := ⟨js_zfc_l Z vl,hw,wk,reg⟩
  obtain ⟨d,T,A,data⟩ := label_space base ht all
  obtain ⟨C,c,sm⟩ := data.club
  refine ⟨d,data.dk,T,A,C,data.wd,data.arc.tr,fun _ _ _ _ _ => data.arc.read,
    data.bounds,c,?_,?_⟩
  · exact fun _ n => raw_top base data.dk ((Square.club_iff.mpr c).1 _ n) (sm _ n)
  intro h β i δ r di v
  exact ⟨data.lands r di v,fun _ u => v.unique data.arc u,
    fun _ ai _ => v.factor data.arc r.sm (data.wh r) ai⟩

theoremₛ boundedLabels_derives : Derives ZFL boundedLabels :=
  of_models (.zf .extensionality) fun _ => boundedLabels_models

theoremₛ boundedLabels_in_L_derives : Derives ZF (inL boundedLabels) :=
  in_L _ fun _ => boundedLabels_models

end InfinitaryCombinatorics.Jensen.Morass

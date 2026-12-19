import MorassSpanComparison

/-! # The first-covering comparison theorem

One collapse works for every smaller seed. Both projections and
lifts are obtained by restricting this same map.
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
set_predicate SpanFactor_d / spanFactor_m () in M using I :=
  ⟪∀ ω T A κ β U L B W E s p i X, Formula.satisfies_isOmega_iff(ω) →
    Formula.satisfies_isTransitive_iff(T) →
    (∀ V N D R F, Level_d(A,V,N,D,R,F) ↔ Fine.Node_d(ω,T,V,N,D,R,F)) →
    FirstSpan_d(ω,A,κ,β,U,L,B,W,E,s) → Standard_d(ω,U,L,B,s,κ,p) →
    Formula.satisfies_isOrdinal_iff(β) → κ ∈ β → i ∈ κ →
    Formula.satisfies_isLimitOrdinal_iff(i) → SpanComparison_d(ω,κ,β,U,B,W,s,p,i,X) →
    ∃ V N D R F t m j δ, FirstSpan_d(ω,A,i,δ,V,N,D,R,F,t) ∧
      Standard_d(ω,V,N,D,t,i,m) ∧ Transitions.iso_sat(X,V,j) ∧
      Respects_d(j,L,N) ∧ FixedBy_d(j,i) ∧ rd_entry0_sat_l(κ,i,j) ∧
      Copies_d(j,p,m) ∧ OrdinalTrace_d(j,V,β,δ) ∧ Formula.satisfies_isOrdinal_iff(δ) ∧ i ∈ δ ∧
      ∀ a ∈ i,
        (∀ Y, SpanComparison_d(ω,κ,β,U,B,W,s,p,a,Y) →
          ∃ Q, Copies_d(j,Y,Q) ∧ SpanComparison_d(ω,i,δ,V,D,R,t,m,a,Q)) ∧
        (∀ Q, SpanComparison_d(ω,i,δ,V,D,R,t,m,a,Q) →
          ∃ Y, Copies_d(j,Y,Q) ∧ SpanComparison_d(ω,κ,β,U,B,W,s,p,a,Y))⟫

def spanFactor : Sentence := ⟨spanFactor_m,spanFactor_m_freeClosed⟩

theoremₛ spanFactor_models (Z : M.Models ZF) : M.SatisfiesSentence spanFactor := by
  rw [Structure.satisfiesSentence_iff]
  intro f
  apply (spanFactor_sat_l (pairs Z) Z.1 (⟨Fin.elim0,f⟩ : Env M 0)).mpr
  intro ω T A κ β U L B W E s p i X hw tr arr l std bo kb ik il big
  have arc : Archive Z ω T A := ⟨hw,tr,fun {_ _ _ _ _} => arr _ _ _ _ _⟩
  obtain ⟨V,N,D,R,F,t,m,j,δ,g,d,o,id',od,cc,r⟩ :=
    big.condense arc.hierarchy l std bo kb ik il
  refine ⟨V,N,D,R,F,t,m,j,δ,g,d,cc.sy.iso,r.order,cc.id,cc.mark big.2.1,cc.par,o,od,id',?_⟩
  intro a ai
  have ku := std.1.2.2.1.1
  have sub := il.1.transitive _ ai
  constructor
  · intro Y h
    obtain ⟨Q,cp⟩ := copy_ex Z cc.sy.iso (h.1.seed_mono big.1 sub)
    exact ⟨Q,cp,(big.factor cc ku o sub cp).mp h⟩
  intro Q h
  obtain ⟨Y,cp⟩ := copy_back Z cc.sy.iso h.1.1
  exact ⟨Y,cp,(big.factor cc ku o sub cp).mpr h⟩

theoremₛ spanFactor_derives : Derives ZF spanFactor :=
  of_models .extensionality fun _ => spanFactor_models

theoremₛ spanFactor_in_L_derives : Derives ZF (inL spanFactor) :=
  in_L _ fun _ h => spanFactor_models (lZF h)

end InfinitaryCombinatorics.Jensen.Morass

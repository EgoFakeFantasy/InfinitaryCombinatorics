import MorassTraceReflection

/-! # Testing the discontinuous case on the projected ordinal

At an actual reflecting height, the cofinal supply of small layers
can be tested entirely below the projection. Moving to the supremum
preserves this supply.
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

theoremₛ SmallTrace_d.supremum (s : SmallTrace_d (pairs Z) ω κ β X)
    (h : TraceSup_d β X δ) (kd : M.mem κ δ) :
    SmallLimit_d (pairs Z) ω κ δ := by
  refine ⟨kd,h.1.1,?_⟩
  intro z zd
  obtain ⟨x,xb,xx,zx⟩ := (h.2 _).mp zd
  obtain ⟨α,ab,ax,xa,a⟩ := s _ xb xx
  obtain ⟨b,bb,bx,ab',_⟩ := s _ ab ax
  exact ⟨α,(h.2 _).mpr ⟨b,bb,bx,ab'⟩,a.2.1.1.transitive _ xa _ zx,a⟩

section
variable (I : kpair_convention_l.Interpretation M)

set_predicate LocalEndpoints_d / localEndpointsMorass_m () in M using I :=
  ⟪∀ ω T A U L B W E s κ β p i X, Formula.satisfies_isOmega_iff(ω) →
    Formula.satisfies_isTransitive_iff(T) →
    (∀ V N D R F, Level_d(A,V,N,D,R,F) ↔ Fine.Node_d(ω,T,V,N,D,R,F)) →
    Location_d(ω,A,β,U,L,B,W,E,s) → Standard_d(ω,U,L,B,s,κ,p) →
    Formula.satisfies_isOrdinal_iff(β) → κ ∈ β → Formula.satisfies_isLimitOrdinal_iff(κ) →
    i ∈ κ → ω ∈ i → Formula.satisfies_isLimitOrdinal_iff(i) →
    ReflectingHull_d(ω,U,B,W,s,κ,β,p,i,X) →
    ∃ V N D R F t m j δ, Transitions.iso_sat(X,V,j) ∧ OrdinalTrace_d(j,V,β,δ) ∧
      Location_d(ω,A,δ,V,N,D,R,F,t) ∧ Standard_d(ω,V,N,D,t,i,m) ∧
      (SmallLimit_d(ω,i,δ) ↔ SmallTrace_d(ω,κ,β,X)) ∧
      (SmallLimit_d(ω,i,δ) → ¬ CofinalTrace_d(β,X) →
        CompanionLocation_d(ω,A,κ,β,i,X) ∧
          ∀ a, TraceSup_d(β,X,a) → κ ∈ a → SmallLimit_d(ω,κ,a))⟫

set_predicate SmallLimitSupply_d / smallLimitSupply_m () in M using I :=
  ⟪∀ ω κ θ, Formula.satisfies_isOmega_iff(ω) → ω ∈ κ →
    Formula.satisfies_isRegularCardinal_iff(κ) → hartogs_sat_l(θ,κ) →
    ∃ C, Oc_club_d(θ,C) ∧ ∀ β ∈ C, SmallLimit_d(ω,κ,β)⟫

end

def smallLimitSupply : Sentence := ⟨smallLimitSupply_m,smallLimitSupply_m_freeClosed⟩
def localEndpoints : Sentence := ⟨localEndpointsMorass_m,localEndpointsMorass_m_freeClosed⟩

theoremₛ smallLimitSupply_models (H : M.Models ZFL) : M.SatisfiesSentence smallLimitSupply := by
  let Z := lZF H
  have vl := H.2 _ .constructible
  rw [Structure.satisfiesSentence_iff]
  intro f
  have all := (vl_sat_l (ZF.modelsKP Z) f).mp
    ((Structure.satisfiesSentence_iff M Axioms.vl_axiom).mp vl f)
  apply (smallLimitSupply_sat_l (pairs Z) Z.1 (⟨Fin.elim0,f⟩ : Env M 0)).mpr
  intro ω κ θ hw wk reg ht
  exact small_limit_club ⟨js_zfc_l Z vl,hw,wk,reg⟩ ht all

theoremₛ smallLimitSupply_derives : Derives ZFL smallLimitSupply :=
  of_models (.zf .extensionality) fun _ => smallLimitSupply_models

theoremₛ smallLimitSupply_in_L_derives : Derives ZF (inL smallLimitSupply) :=
  in_L _ fun _ => smallLimitSupply_models

theoremₛ localEndpoints_models (Z : M.Models ZF) : M.SatisfiesSentence localEndpoints := by
  rw [Structure.satisfiesSentence_iff]
  intro f
  apply (localEndpointsMorass_sat_l (pairs Z) Z.1 (⟨Fin.elim0,f⟩ : Env M 0)).mpr
  intro ω T A U L B W E s κ β p i X hw tr arr loc std o kb kl ik wi il h
  have arc : Archive Z ω T A := ⟨hw,tr,fun {_ _ _ _ _} => arr _ _ _ _ _⟩
  obtain ⟨V,N,D,R,F,t,m,j,δ,l,d,trace,_,od,cc,a⟩ :=
    h.condense arc.hierarchy loc.1 loc.2.2.2.1 o kb ik il std
  obtain ⟨_,⟨τ,g⟩,base,_⟩ := arc.read.mp loc.1
  have cl := base.closed hw g h.1.1 h.1.2.1.2.2.2.1
  have wx := sub_comp (il.1.transitive _ wi) h.1.2.1.1
  have chart : Chart Z ω U L X V N j :=
    ⟨hw,wx,h.1.1,g.tr hw,cc.tv,g.well hw,(arc.good l.1).well,a.sy.iso,a.order,a.pull⟩
  have wk := kl.1.transitive _ ik _ wi
  have ki := cc.mark h.2.1
  have eq : SmallLimit_d (pairs Z) ω i δ ↔ SmallTrace_d (pairs Z) ω κ β X :=
    ⟨fun sm => sm.pull hw g cl chart wk ki o trace,
      fun sm => sm.project hw g cl chart wk kb ki od trace⟩
  refine ⟨V,N,D,R,F,t,m,j,δ,cc.sy.iso,trace,l,d,eq,?_⟩
  intro lim bounded
  obtain ⟨r,reach⟩ := reach_ex Z W s X
  obtain ⟨Y,ctx⟩ := h.expand arc loc std o kb ik wi il reach
  have small := eq.mp lim
  exact ⟨ctx.local_companion arc loc std kl wk bounded small,fun _ => small.supremum⟩

theoremₛ localEndpoints_derives : Derives ZF localEndpoints :=
  of_models .extensionality fun _ => localEndpoints_models

theoremₛ localEndpoints_in_L_derives : Derives ZF (inL localEndpoints) :=
  in_L _ fun _ h => localEndpoints_models (lZF h)

end InfinitaryCombinatorics.Jensen.Morass

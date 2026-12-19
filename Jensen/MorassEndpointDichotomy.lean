import MorassCompanionLocation

/-! # The endpoint dichotomy in the Jensen hierarchy

For a continuous trace the fixed-point test suffices at all
intermediate heights. For a bounded trace with the earlier injection
table available, move the endpoint to the exact supremum and recover
the entire strict trace there. The target height need only be a limit.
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

set_predicate CofinalTrace_d / cofinalTraceMorass_m (β X) in M :=
  ⟪∀ z ∈ β, ∃ b ∈ β, b ∈ X ∧ z ∈ b⟫

set_predicate TraceSup_d / traceSupMorass_m (β X δ) in M :=
  ⟪Formula.satisfies_isLimitOrdinal_iff(δ) ∧
    ∀ z, z ∈ δ ↔ ∃ b ∈ β, b ∈ X ∧ z ∈ b⟫

section
variable (I : kpair_convention_l.Interpretation M)

set_predicate CompanionLocation_d / companionLocation_m (ω A κ β i X) in M using I :=
  ⟪∃ δ ∈ β, κ ∈ δ ∧ TraceSup_d(β,X,δ) ∧
    ∃ V N D R F t m Q, Location_d(ω,A,δ,V,N,D,R,F,t) ∧
      Standard_d(ω,V,N,D,t,κ,m) ∧ ReflectingHull_d(ω,V,D,R,t,κ,δ,m,i,Q) ∧
      ∀ x, (x ∈ δ ∧ x ∈ Q) ↔ (x ∈ β ∧ x ∈ X)⟫

set_predicate EndpointDichotomy_d / endpointDichotomy_m () in M using I :=
  ⟪∀ ω T A U L B W E s κ β p i X r, Formula.satisfies_isOmega_iff(ω) →
    Formula.satisfies_isTransitive_iff(T) →
    (∀ V N D R F, Level_d(A,V,N,D,R,F) ↔ Fine.Node_d(ω,T,V,N,D,R,F)) →
    Location_d(ω,A,β,U,L,B,W,E,s) → Standard_d(ω,U,L,B,s,κ,p) →
    Formula.satisfies_isOrdinal_iff(β) → κ ∈ β → Formula.satisfies_isLimitOrdinal_iff(κ) →
    i ∈ κ → ω ∈ i → Formula.satisfies_isLimitOrdinal_iff(i) →
    ReflectingHull_d(ω,U,B,W,s,κ,β,p,i,X) → Reach_d(W,s,X,r) →
      (CofinalTrace_d(β,X) ↔ Same_d(r,s)) ∧
      (CofinalTrace_d(β,X) → ∀ j ∈ κ, i ∈ j → Fix_d(B,s,κ,p,j) →
        ReflectingHeight_d(ω,U,B,W,s,κ,β,p,j)) ∧
      (¬ CofinalTrace_d(β,X) → ∀ V ∈ X, ∀ J ∈ X, EarlierTable_d(A,κ,β,U,V,J) →
        CompanionLocation_d(ω,A,κ,β,i,X))⟫

end

def endpointDichotomy : Sentence := ⟨endpointDichotomy_m,endpointDichotomy_m_freeClosed⟩

theoremₛ ReflectingHull_d.expand (h : ReflectingHull_d (pairs Z) ω U B W s κ β p i X)
    (arc : Archive Z ω T A) (loc : Location_d (pairs Z) ω A β U L B W E s)
    (std : Standard_d (pairs Z) ω U L B s κ p)
    (o : M.IsOrdinal β) (kb : M.mem κ β) (ik : M.mem i κ)
    (wi : M.mem ω i) (il : M.IsLimitOrdinal i) (reach : Reach_d W s X r) :
    ∃ Y, Expanded Z ω U B W s κ β p i X r Y := by
  have src := (arc.good loc.1).toBasis.cut loc.2.2.2.1.1
  have c := std.1.2.2.1
  obtain ⟨Y,k⟩ := (src.cut (reach.seg src.ord).1).hull c.1 c.2.1 c.2.1
  exact ⟨Y,src,h,reach,h.openCut arc loc o kb ik wi il std reach,k,o,kb,ik,std.1.1⟩

theoremₛ Expanded.companion_of_initial (ctx : Expanded Z ω U B W s κ β p i X r Y)
    (arc : Archive Z ω T A) (loc : Location_d (pairs Z) ω A β U L B W E s)
    (std : Standard_d (pairs Z) ω U L B s κ p) (kl : M.IsLimitOrdinal κ)
    (bounded : ¬ CofinalTrace_d β X)
    (o : M.IsOrdinal δ) (read : ∀ x, M.mem x δ ↔ M.mem x β ∧ M.mem x Y) :
    CompanionLocation_d (pairs Z) ω A κ β i X := by
  have kd := (read _).mpr ⟨ctx.kb,ctx.sub _ ctx.small.2.1⟩
  have cof z (zd : M.mem z δ) :
      ∃ b, M.mem b β ∧ M.mem b X ∧ M.mem z b :=
    ctx.cofinal ((read _).mp zd).1 ((read _).mp zd).2
  have db : M.mem δ β := by
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) o ctx.bo with eq|lt|lt
    · exact (bounded fun z zb => cof z (eq.symm ▸ zb)).elim
    · exact lt
    exact (bounded fun z zb => cof z (o.transitive _ lt _ zb)).elim
  have sup' : TraceSup_d β X δ := by
    refine ⟨⟨o,⟨κ,kd⟩,?_⟩,fun z => ⟨cof z,?_⟩⟩
    · intro z zd
      obtain ⟨b,bb,bx,zb⟩ := cof _ zd
      exact ⟨b,(read _).mpr ⟨bb,ctx.sub _ bx⟩,zb⟩
    rintro ⟨b,bb,bx,zb⟩
    exact o.transitive _ ((read _).mpr ⟨bb,ctx.sub _ bx⟩) _ zb
  obtain ⟨P,N,D,R,F,t,m,_,Q,l,std',q,same,_⟩ :=
    ctx.move arc.hierarchy loc.1 loc.2.2.2.1 kl std o read
  exact ⟨δ,db,kd,sup',P,N,D,R,F,t,m,Q,l,std',q,same⟩

theoremₛ Expanded.companion (ctx : Expanded Z ω U B W s κ β p i X r Y)
    (arc : Archive Z ω T A) (loc : Location_d (pairs Z) ω A β U L B W E s)
    (std : Standard_d (pairs Z) ω U L B s κ p) (kl : M.IsLimitOrdinal κ)
    (bounded : ¬ CofinalTrace_d β X)
    (tab : EarlierTable_d (pairs Z) A κ β U V J) (vy : M.mem V Y) (jy : M.mem J Y) :
    CompanionLocation_d (pairs Z) ω A κ β i X := by
  obtain ⟨δ,o,read⟩ := tab.initial arc loc.1 ctx.bo ctx.kb ctx.wide.1
    ctx.wide.2.1.2.2.2.1 ctx.wide.2.1.1 vy jy
  exact ctx.companion_of_initial arc loc std kl bounded o read

theoremₛ endpointDichotomy_models (Z : M.Models ZF) : M.SatisfiesSentence endpointDichotomy := by
  rw [Structure.satisfiesSentence_iff]
  intro f
  apply (endpointDichotomy_sat_l (pairs Z) Z.1 (⟨Fin.elim0,f⟩ : Env M 0)).mpr
  intro ω T A U L B W E s κ β p i X r hw tr arr loc std o kb kl ik wi il h reach
  have arc : Archive Z ω T A := ⟨hw,tr,fun {_ _ _ _ _} => arr _ _ _ _ _⟩
  obtain ⟨Y,ctx⟩ := h.expand arc loc std o kb ik wi il reach
  refine ⟨⟨ctx.all_of_cofinal loc,fun e _ => ctx.cofinal_of_all std.1 loc.2.1 e⟩,?_,?_⟩
  · intro cof j jk ij fixed
    obtain rfl := ctx.all_of_cofinal loc cof
    exact ctx.intermediate ij jk fixed
  intro bounded V vx J jx tab
  exact ctx.companion arc loc std kl bounded tab (ctx.sub _ vx) (ctx.sub _ jx)

theoremₛ endpointDichotomy_derives : Derives ZF endpointDichotomy :=
  of_models .extensionality fun _ => endpointDichotomy_models

theoremₛ endpointDichotomy_in_L_derives : Derives ZF (inL endpointDichotomy) :=
  in_L _ fun _ h => endpointDichotomy_models (lZF h)

end InfinitaryCombinatorics.Jensen.Morass

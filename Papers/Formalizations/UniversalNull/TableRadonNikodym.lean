import Formalizations.UniversalNull.TableChange
import Formalizations.UniversalNull.ForceChange

/-! Algebraic Radon–Nikodym extension for the table charts. The section table and mask codes are chosen before any chart. A single substituted state handles all old events and masks, even when the base state is chosen after further forcing. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport InfinitaryCombinatorics.CountableSupport.CantorMass
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "ent" => Entry_d M
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
variable {w P Q f g h x y u v a b i j m n r s t X Y A B V T : M.Domain}
variable {R D k l p q c d A₀ N O C E F G H I J K L S U W z o : M.Domain}
variable {X₀ X₁ Y₀ Y₁ E₀ E₁ W₀ W₁ V₀ V₁ T₀ T₁ u₀ u₁ a₀ a₁ b₀ b₁ c₀ c₁ n₀ n₁ : M.Domain}
local_alias "pow" => M.IsPowerSetOf
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "prod" => M.IsCartesianProduct pairs
local_alias "fin" => Finite_d pairs w
local_alias "fn" => M.IsSetFunctionFromTo pairs
open YesMetaZFC.SetTheory.Internal
variable {μ ν ξ η α β γ δ ρ σ τ E₂ X₂ Y₂ K₀ K₁ K₂ A₁ A₂ : M.Domain}
variable {e e₀ e₁ d₀ d₁ t₀ t₁ s₀ s₁ p₀ p₁ q₀ q₁ r₀ r₁ : M.Domain}
variable (hw : M.IsOmega w) (py : pow P w)
open Forest Insertion Samples Samples.Pricing Samples.Average
open Mesh Birth RandomInput Samples.Disintegration

section
variable (L₀ : M.Models ZF)
local_alias "Q₀" => kpair_interpretation_l M (And.left L₀) (KP.exists_pair (ZF.modelsKP L₀))
set_predicate StableChanges_d / stableChanges_m (w P z B R b K H A T t W C S D V F Ψ Φ)
    in M using Q₀,L₀,L₀.1 :=
  ⟪∃ N O I J, RandomInput.full_sat_l(w,P,N,O) ∧ regular_sat_l(N,O,I,J,z) ∧ BooleanZF.cba_sat_l(I,J,z) ∧
    ∃ L k l G h g, closedBook_sat_l(w,P,L) ∧ check_sat_l(b,w,k) ∧ check_sat_l(b,L,l) ∧
      coreTable_sat_l(w,P,N,I,B,R,b,k,t,l,C,G) ∧ Formula.satisfies_isFunctionFromTo_iff(h,I,D) ∧
      (∀ a Y, entry_sat_l(a,Y,h) ↔ a ∈ I ∧ eventClosure_sat_l(C,S,G,a,Y)) ∧
      cellPrice_sat_l(w,P,N,I,J,z,g) ∧
      BooleanZF.cbh_sat_l(I,J,z,D,V,z,h) ∧
      (∀ a c x, entry_sat_l(a,x,h) → entry_sat_l(c,x,h) → Formula.satisfies_extensionalEq_iff_eq(a,c)) ∧
      positiveRect_sat_l(D,V,z,F,h) ∧
      ∃ Q X, rectRows_sat_l(K,D,V,F,h,g,Q) ∧ actualTable_sat_l(w,B,R,b,W,t,A,T,D,F,z,V,K,Q,X) ∧
      (∀ σ, charge_sat_l(w,K,H,z,σ) → ∃ u v, conditionedInput_sat_l(w,K,H,z,σ,X,N,O,P,I,J,D,V,F,h,g,u,v)) ∧
      ∃ Δ, maskBook_sat_l(w,P,N,I,Δ) ∧
      ∀ A' j, realizesChange_sat_l(w,P,A',j) →
        ∃ r χ, entry_sat_l(A',r,Ψ) ∧ inputChange_sat_l(P,D,V,z,Φ,Ψ,j,r,χ) ∧
          (∀ x y, entry_sat_l(x,y,F) → entry_sat_l(y,y,χ)) ∧
          ∀ E₀ V₀ d, cond_order_sat_l(E₀,V₀,E₀) → d ∈ E₀ →
            changePersists_sat_l(w,K,H,z,D,V,F,I,J,h,g,L,Δ,X,χ,E₀,V₀,d)⟫

set_predicate TableRadonNikodym_d / tableRadonNikodym_m () bound in M using Q₀,L₀,L₀.1 :=
  ⟪∀ w P B R b K H z A T t W C S c f D V F E k Ψ Φ I' J',
    Formula.satisfies_isOmega_iff(w) → Formula.satisfies_isPowerSet_iff(P,w) →
    booleanStage_sat_l(B,R) → randomStage_sat_l(w,P,B,R,b,K,H,z,A,T,t,W,C,S,c,f,D,V,F,E,k,Ψ,Φ) →
    positivePart_sat_l(D,V,z,I',J') → stableChanges_sat_l(w,P,z,B,R,b,K,H,A,T,t,W,C,S,D,V,F,Ψ,Φ)⟫
end

theoremₛ table_radon_nikodym (enum : Nat → M.Domain) (onto : Function.Surjective enum) :
    TableRadonNikodym_d zf := by
  intro w P B R b K H z A T t W C S c f D V F E k Ψ Φ I' J' hw py bs stage part
  have st := stage
  obtain_dep ⟨ord,_,top,base,ba,names,_,step,big,_,_,_,_,pr,coord,reg,alg,emb,_⟩ := st
  obtain_dep ⟨N,O,rand⟩ := RandomInput.full_order Z hw py
  obtain_dep ⟨I,J,z',fam,em,rel,ground⟩ := ropen_completion_l zf rand.2.2.1
  have eq := Z.1.eq_of_same_members z' z (fun i =>
    iff_of_false (em i) (base.2.1 i))
  subst z'
  have old : Forest.Regular_d M N O I J z := ⟨fam,em,rel⟩
  obtain_dep ⟨Λ,k₀,l₀,G₀,h₀,g,book,ck₀,cl₀,tab,ff₀,map₀,data,hom,mono,rect,Q,X,rows,table,cond⟩ :=
    random_conditioning Z enum onto w P N O I J z B R b K H A T t W C S D V f F E hw py rand old ground
      ord top base ba names step big reg alg pr coord emb
  obtain_dep ⟨Δ,code⟩ := mask_book Z w P N I
  refine ⟨N,O,I,J,rand,old,ground,Λ,k₀,l₀,G₀,h₀,g,book,ck₀,cl₀,tab,ff₀,map₀,data,hom,mono,rect,Q,X,rows,table,cond,Δ,code,?_⟩
  intro A' j chart
  obtain_dep ⟨r,χ,ar,change,fixed⟩ :=
    chart.2 B R b K H z A T t W C S c f D V F E k Ψ Φ I' J' bs stage part
  refine ⟨r,χ,ar,change,fixed,?_⟩
  intro E₀ V₀ d od hd
  have inc : Inclusion_d pairs I J z D V z h₀ :=
    ⟨⟨hom.function,mono⟩,hom.zero,fun _ _ _ _ x y =>
      hom.toBh_d.mono_l pairs ground.toBoolean_d alg.toBoolean_d x y,hom.neg⟩
  exact force_change Z hw py ord step big reg alg top names pr coord base emb book rand old
    ck₀ cl₀ tab ff₀ map₀ ba table ground data enum onto code inc change.1.toBh_d fixed od hd

def tableRadonNikodym : Sentence := ⟨tableRadonNikodym_m,tableRadonNikodym_m_freeClosed⟩

theoremₛ derives_tableRadonNikodym : Derives ZFC tableRadonNikodym := by
  apply Values.derive_on_countable_grounds
  intro N z enum onto η
  exact (tableRadonNikodym_sat_l (ZFC.models_zf_l z) η).mpr (table_radon_nikodym z enum onto)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation

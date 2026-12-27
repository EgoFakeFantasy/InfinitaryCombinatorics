import Formalizations.CHBracket.PoolLabels

/-!
# A single system of clauses for seed membership, preliminary tests and old edges

The seed row is X. Preliminary rows are below X, and all earlier
vertices are above X. Each clause uses a label below X.
-/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
open Set Filter Cardinal
open scoped Classical
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open YesMetaZFC.SetTheory.InnerModel
open Axiomatization Axiomatization.Inside
namespace Relative

namespace Alternating
open InfinitaryCombinatorics.CountableSupport
open YesMetaZFC.Model.Forcing.Internal
variable {S : Structure.{1}} (Z : S.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
local_alias "pairs" => kpair_interpretation_l S (And.left Z) (KP.exists_pair (ZF.modelsKP zf))

variable {κ X Y A B R C Q : S.Domain}
namespace Pool
open Characteristics.Towers
variable {w D H V U L T W F G J E K O P N I₀ I₁ α β γ δ η ν ξ ζ
  f g h c d a b p q r s t u v x y z i j k l m n o : S.Domain}
local_alias "seq" => fun F i => S.IsSetFunction pairs F ∧ S.IsDomainOf pairs i F
local_alias "func" => S.IsSetFunctionFromTo pairs
local_alias "card" => S.CardinalLessOrEqual pairs
local_alias "Inf" => S.IsInfiniteCardinal pairs w X
open Object Last
variable {M γ₀ δ₀ ν₀ ν₁ x₀ x₁ B₀ B₁ : S.Domain}
open Cuts Cuts.Reading Cuts.Reflection Palette
variable {Z₀ Z₁ C₀ C₁ F₀ F₁ G₀ G₁ Y₀ Y₁ U₀ U₁ e α₀ ξ₀ x' y' : S.Domain}

set_predicate Request_d / request_m (X E K f g F G O a b r u v i e) in S :=
  ⟪v ∈ X ∧
    ((Formula.satisfies_extensionalEq_iff_eq(u,X) ∧ Formula.satisfies_extensionalEq_iff_eq(v,r)) ∨
      ((u ∈ X ∧ rd_entry0_sat_l(u,v,O)) ∨
        (u ∈ E ∧ Formula.satisfies_extensionalEq_iff_eq(i,u) ∧ Permit_d(K,f,g,F,G,a,b,u,v,e))))⟫

set_predicate Respond_d / respond_m (X κ B V Z₀ d C K f g F G a b i t) in S :=
  ⟪∀ p ∈ B, rd_entry0_sat_l(p,t,V) →
    ∃ x ∈ B, rd_entry0_sat_l(x,p,V) ∧ ∃ r ∈ X, ∃ e ∈ d,
      Permit_d(K,f,g,F,G,a,b,i,r,e) ∧ inOpen_sat_l(B,V,Z₀,r,x) ∧ colourAt_sat_l(B,V,C,i,κ,e,x)⟫

set_predicate Preliminary_d / preliminary_m (X B V Z₀ O t) in S :=
  ⟪∀ u ∈ X, ∀ p ∈ B, rd_entry0_sat_l(p,t,V) →
    ∃ x ∈ B, rd_entry0_sat_l(x,p,V) ∧ ∃ r ∈ X,
      rd_entry0_sat_l(u,r,O) ∧ inOpen_sat_l(B,V,Z₀,r,x)⟫

def Colours (κ B V d C : S.Domain) :=
  ∀ i, S.mem i κ → ∀ p, S.mem p B → ∃ q, S.mem q B ∧ Rd_entry_d q p V ∧
    ∃ e, S.mem e d ∧ ColourAt_d (S := S) B V C i κ e q

def Clauses (N d T X E K f g F G O a b r : S.Domain) :=
  ∀ u v i e, S.mem u N → S.mem v N → S.mem i N → S.mem e d →
    (Palette.Cell_d (S := S) T u v i e ↔ Request_d (S := S) X E K f g F G O a b r u v i e)

include Z in
theoremₛ clauses (N d X E K f g F G O a b r : S.Domain) :
    ∃ T, Clauses N d T X E K f g F G O a b r := by
  obtain ⟨P,t⟩ := Palette.box_space Z N N d
  obtainₛ T, h := ⟪z ∈ P | ∃ u v i e, box_sat_l(z,u,v,i,e) ∧
    request_sat_l(X,E,K,f,g,F,G,O,a,b,r,u,v,i,e)⟫
  refine ⟨T,fun u v i e m n l k => ⟨?_,?_⟩⟩
  · rintro ⟨z,y,o⟩
    obtain ⟨_,_,_,_,_,o',s⟩ := (h z).mp y
    obtain ⟨rfl,rfl,rfl,rfl⟩ := Palette.box_injective o o'
    exact s
  intro s
  obtain ⟨x,y⟩ := (kp_pair_l kp).total u v
  obtain ⟨j,w⟩ := (kp_pair_l kp).total i e
  obtain ⟨z,g⟩ := (kp_pair_l kp).total x j
  have o := Palette.box_of g y w
  exact ⟨z,(h _).mpr ⟨(t _).mpr ⟨u,m,v,n,i,l,e,k,o⟩,u,v,i,e,o,s⟩,o⟩

theorem keep_open (pos : Poset_d (S := S) B V) (i : S.mem x B) (j : S.mem y B)
    (l : Rd_entry_d y x V) (o : InOpen_d (S := S) B V Z₀ r x) :
    InOpen_d (S := S) B V Z₀ r y := by
  obtain ⟨q,u,t,v⟩ := o
  exact ⟨q,u,t,pos.2.1 _ j _ i _ u l v⟩

theorem keep_answer (pos : Poset_d (S := S) B V) (i : S.mem x B) (j : S.mem y B)
    (l : Rd_entry_d y x V) (h : Respond_d (S := S) X κ B V Z₀ d C K f g F G a b u x) :
    Respond_d (S := S) X κ B V Z₀ d C K f g F G a b u y :=
  fun _ t m => h _ t (pos.2.1 _ t _ j _ i m l)

end Pool
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end

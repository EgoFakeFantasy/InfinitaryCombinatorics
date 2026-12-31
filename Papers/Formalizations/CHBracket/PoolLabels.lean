import Formalizations.CHBracket.PoolCoherence
import Formalizations.CHBracket.PoolRows

/-!
# Signs carried by labels and their readings at actual vertices

The two tables F and G describe which tests receive which signs from
each label. The table O lists allowed answers to the preliminary rows.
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

set_predicate Answered_d / answered_m (X J O i) in S :=
  ⟪∀ u ∈ X, ∃ r ∈ X, rd_entry0_sat_l(u,r,O) ∧ rd_entry0_sat_l(i,r,J)⟫

set_predicate Suitable_d / suitable_m (X B V Z₀ J O i) in S :=
  ⟪X ∈ i ∧ Coherent_d(X,B,V,Z₀,J,i) ∧ Answered_d(X,J,O,i)⟫

set_predicate Sign_d / poolSign_m (X J F i k) in S :=
  ⟪∃ r ∈ X, rd_entry0_sat_l(i,r,J) ∧ rd_entry0_sat_l(r,k,F)⟫

set_predicate Permit_d / permit_m (K f g F G a b i r e) in S :=
  ⟪(∃ k ∈ K, (rd_entry0_sat_l(i,k,f) ∧ rd_entry0_sat_l(r,k,G)) ∨
    (rd_entry0_sat_l(i,k,g) ∧ rd_entry0_sat_l(r,k,F))) ∨
    (Formula.satisfies_extensionalEq_iff_eq(e,a) ∨ Formula.satisfies_extensionalEq_iff_eq(e,b))⟫

structure Labels (X κ K B V Z₀ J O H F G f g : S.Domain) : Prop where
  valid : ∀ i, S.mem i H ↔ S.mem i κ ∧ Suitable_d (S := S) X B V Z₀ J O i
  yes : Table κ K f (Sign_d (S := S) X J F)
  no : Table κ K g (Sign_d (S := S) X J G)

def Separated (X K B V Z₀ F G : S.Domain) :=
  ∀ r, S.mem r X → ∀ s, S.mem s X → Together_d (S := S) B V Z₀ r s →
    ∀ k, S.mem k K → Rd_entry_d r k F → ¬ Rd_entry_d s k G

def Restriction (X K B V Z₀ F G r U : S.Domain) :=
  ∀ s, S.mem s X → Together_d (S := S) B V Z₀ r s → Fits_d (S := S) K F G s U

include Z in
theoremₛ sign_table (κ K X J F : S.Domain) : ∃ f, Table κ K f (Sign_d (S := S) X J F) := by
  obtain ⟨P,t⟩ := KP.kprod_exists_l kp κ K
  obtainₛ f, h := ⟪p ∈ P | ∃ i k, kpair0_sat_l(p,i,k) ∧ poolSign_sat_l(X,J,F,i,k)⟫
  exact ⟨f,cut_table kp t h⟩

include Z in
theoremₛ labels (X κ K B V Z₀ J O F G : S.Domain) :
    ∃ H f g, Labels X κ K B V Z₀ J O H F G f g := by
  obtainₛ H, h := ⟪i ∈ κ | suitable_sat_l(X,B,V,Z₀,J,O,i)⟫
  obtain ⟨f,m⟩ := sign_table Z κ K X J F
  obtain ⟨g,n⟩ := sign_table Z κ K X J G
  exact ⟨H,f,g,h,m,n⟩

namespace Labels
variable (lab : Labels X κ K B V Z₀ J O H F G f g)
include lab

theorem consistent (s : Separated X K B V Z₀ F G) : Consistent_d (S := S) H K f g := by
  intro i m k u a b
  obtain ⟨_,_,r,v,y,e⟩ := (lab.yes.2 _ _).mp a
  obtain ⟨_,_,t,w,z,d⟩ := (lab.no.2 _ _).mp b
  exact s _ v _ w (((lab.valid _).mp m).2.2.1 r v t w y z) k u e d

theorem fit (m : S.mem i H) (v : S.mem r X) (e : Rd_entry_d i r J)
    (s : Restriction X K B V Z₀ F G r U) : Fits_d (S := S) K f g i U := by
  have t := ((lab.valid _).mp m).2.2.1 _ v
  intro k u a
  rcases a with a|a
  · obtain ⟨_,_,x,b,y,f⟩ := (lab.yes.2 _ _).mp a
    exact s _ b (t _ b e y) k u (.inl f)
  obtain ⟨_,_,x,b,y,g⟩ := (lab.no.2 _ _).mp a
  exact s _ b (t _ b e y) k u (.inr g)

theorem compatible {I : kpair_convention_l.Interpretation S} (h : S.mem j κ)
    (v : S.mem r X) (u : Rd_entry_d j r J) (p : Permit_d (S := S) K f g F G a b i r e)
    (c' : Object.Edge_d I c i j e) : Compatible_d I K f g c a b i j := by
  rcases p with ⟨k,t,h'⟩|rfl|rfl
  · exact .inl ⟨k,t,h'.imp (And.imp_right (fun a => (lab.no.2 _ _).mpr ⟨h,t,r,v,u,a⟩))
      (And.imp_right (fun a => (lab.yes.2 _ _).mpr ⟨h,t,r,v,u,a⟩))⟩
  · exact .inr (.inl c')
  exact .inr (.inr c')

end Labels
end Pool
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end

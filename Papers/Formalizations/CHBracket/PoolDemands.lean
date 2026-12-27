import Formalizations.CHBracket.PoolOptions

/-!
# Simultaneous forcing and decoding of the three kinds of clauses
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

def Rows (X E U : S.Domain) :=
  ∀ u, S.mem u U ↔ u = X ∨ S.mem u X ∨ S.mem u E

theorem demands (pos : Poset_d (S := S) B V) (col : Colours κ B V d C)
    (k : S.mem X κ) (rows : Rows X E U) (sub : S.MemberSubset U N)
    (opt : Clauses N d T X E K f g F G O a b r)
    (h : S.mem t B) (v : S.mem r X) (state : InOpen_d (S := S) B V Z₀ r t)
    (pre : Preliminary_d (S := S) X B V Z₀ O t)
    (ans : ∀ i, S.mem i E → Respond_d (S := S) X κ B V Z₀ d C K f g F G a b i t) :
    Forces_d (S := S) B V T N d Z₀ C κ U t := by
  have z := sub _ ((rows _).mpr (.inl rfl))
  have l (x) (m : S.mem x X) := sub _ ((rows x).mpr (.inr (.inl m)))
  intro u i p j e
  have un := sub _ i
  rcases (rows _).mp i with rfl|m|m
  · obtain ⟨q,y,w,c',a',s⟩ := col _ k _ j
    exact ⟨q,y,w,r,l _ v,_,z,c',a',(opt _ _ _ _ un (l _ v) z a').mpr ⟨v,.inl ⟨rfl,rfl⟩⟩,
      keep_open pos h y (pos.2.1 _ y _ j _ h w e) state,s⟩
  · obtain ⟨x,x',px,r',r'',o,g⟩ := pre _ m _ j e
    obtain ⟨q,y,w,c',a',s⟩ := col _ k _ x'
    exact ⟨q,y,pos.2.1 _ y _ x' _ j w px,r',l _ r'',_,z,c',a',
      (opt _ _ _ _ un (l _ r'') z a').mpr ⟨r'',.inr (.inl ⟨m,o⟩)⟩,
      keep_open pos x' y w g,s⟩
  obtain ⟨x,x',px,r',r'',e',e'',y,g,c'⟩ := ans _ m _ j e
  exact ⟨x,x',px,r',l _ r'',u,un,e',e'',
    (opt _ _ _ _ un (l _ r'') un e'').mpr ⟨r'',.inr (.inr ⟨m,rfl,y⟩)⟩,g,c'⟩

variable {I : kpair_convention_l.Interpretation S}

theorem read_options (sub : S.MemberSubset U N)
    (opt : Clauses N d T X E K f g F G O a b r)
    (h : Meets_d I T N d J c j U) (u : S.Domain) (m : S.mem u U) :
    ∃ v i e, S.mem v X ∧ Rd_entry_d j v J ∧ Object.Edge_d I c i j e ∧
      ((u = X ∧ v = r) ∨ (S.mem u X ∧ Rd_entry_d u v O) ∨
        (S.mem u E ∧ i = u ∧ Permit_d (S := S) K f g F G a b u v e)) := by
  obtain ⟨v,x,i,y,e,z,p,t,n⟩ := h _ m
  obtain ⟨a',b'⟩ := (opt _ _ _ _ (sub _ m) x y z).mp p
  exact ⟨v,i,e,a',t,n,b'⟩

include Z in
theoremₛ decode (ord : S.IsOrdinal κ) (xk : S.mem X κ)
    (lab : Labels X κ K B V Z₀ J O H F G f g) (eh : S.MemberSubset E H)
    (rows : Rows X E U) (sub : S.MemberSubset U N)
    (opt : Clauses N d T X E K f g F G O a b r)
    (h : Meets_d pairs T N d J c j U) (m : S.mem j κ)
    (high : S.mem X j) (ok : Coherent_d (S := S) X B V Z₀ J j)
    (t : Restriction X K B V Z₀ F G r W) :
    S.mem j H ∧ Fits_d (S := S) K f g j W ∧
      ∀ i, S.mem i E → Compatible_d pairs K f g c a b i j := by
  have get := read_options sub opt h
  have ni := KP.mem_irrefl_d kp X
  have o i (e : S.mem i E) := (lab.valid _).mp (eh _ e)
  have dis i (e : S.mem i E) : ¬ S.mem i X :=
    fun b => ni ((ord.mem xk).transitive _ b _ (o _ e).2.1)
  have ej : S.mem j H := by
    refine (lab.valid _).mpr ⟨m,high,ok,fun i y => ?_⟩
    obtain ⟨v,_,_,u,n,_,z⟩ := get _ ((rows _).mpr (.inr (.inl y)))
    rcases z with ⟨rfl,_⟩|⟨_,l⟩|⟨e,_⟩
    · exact (ni y).elim
    · exact ⟨v,u,l,n⟩
    exact (dis _ e y).elim
  refine ⟨ej,?_,?_⟩
  · obtain ⟨v,_,_,u,n,_,z⟩ := get _ ((rows _).mpr (.inl rfl))
    rcases z with ⟨_,rfl⟩|⟨e,_⟩|⟨e,_⟩
    · exact lab.fit ej u n t
    · exact (ni e).elim
    exact (ni (o _ e).2.1).elim
  intro i e
  obtain ⟨v,l,x,u,n,b',z⟩ := get _ ((rows _).mpr (.inr (.inr e)))
  rcases z with ⟨rfl,_⟩|⟨y,_⟩|⟨_,rfl,p⟩
  · exact (ni (o _ e).2.1).elim
  · exact (dis _ e y).elim
  exact lab.compatible m u n p b'

end Pool
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end

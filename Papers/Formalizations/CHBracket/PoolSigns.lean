import Formalizations.CHBracket.PoolConstruction

/-!
# Pulling the two signs back along the increasing vertex enumeration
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

def Pull (K y f F : S.Domain) :=
  ∀ ν i, Rd_entry_d ν i y → ∀ k, S.mem k K → (Rd_entry_d ν k F ↔ Rd_entry_d i k f)

include Z

theoremₛ pull (u : func y X κ) (K f : S.Domain) : ∃ F, Pull K y f F := by
  obtain ⟨P,b⟩ := KP.kprod_exists_l kp X K
  obtainₛ F, h := ⟪v ∈ P | ∃ ν k, kpair0_sat_l(v,ν,k) ∧
    ∃ i, rd_entry0_sat_l(ν,i,y) ∧ rd_entry0_sat_l(i,k,f)⟫
  have t := cut_table kp (R := fun ν k => ∃ i, Rd_entry_d ν i y ∧ Rd_entry_d i k f) b h
  refine ⟨F,fun ν i e k r => ⟨fun s => ?_,fun s =>
    (t.2 _ _).mpr ⟨u.input_mem_of_pairMember e,r,i,e,s⟩⟩⟩
  obtain ⟨_,_,j,a,c⟩ := (t.2 _ _).mp s
  exact (u.1.2 _ _ _ a e) ▸ c

omit Z in
theorem pull_opp (r : Pull K y f F) (s : Pull K y g G)
    (m : Rd_entry_d ν i y) (n : Rd_entry_d ξ j y)
    (o : Opposite_d (S := S) K f g i j) : Opposite_d (S := S) K F G ν ξ := by
  obtain ⟨k,b',e⟩ := o
  exact ⟨k,b',e.imp (And.imp (r _ _ m _ b').mpr (s _ _ n _ b').mpr)
    (And.imp (s _ _ m _ b').mpr (r _ _ n _ b').mpr)⟩

omit Z in
theorem pull_fit (r : Pull K y f F) (s : Pull K y g G)
    (m : Rd_entry_d ν i y) (t : Fits_d (S := S) K f g i V) :
    Fits_d (S := S) K F G ν V :=
  fun _ b' h => t _ b' (h.imp (r _ _ m _ b').mp (s _ _ m _ b').mp)

theoremₛ reverse_pair (paint : Paint_d pairs d κ c) (ma : S.mem a d) (mb : S.mem b d)
    (hi : S.mem i κ) (hj : S.mem j κ) (h : Compatible_d pairs K f g c a b i j) :
    Compatible_d pairs K f g c a b j i := by
  rcases h with ⟨k,m,o⟩|e
  · exact .inl ⟨k,m,o.symm.imp And.symm And.symm⟩
  have p := (paint i hi j hj).2.1
  exact .inr (e.imp (p _ ma) (p _ mb))

theoremₛ read_vertices (o : S.IsOrdinal X)
    (r : Record pairs w X κ A Q R J H K f g T c a b F X) :
    ∃ y, S.IsSetInjectionFromTo pairs y X κ ∧
      (∀ ν i, Rd_entry_d ν i y → S.mem i H ∧
        ∃ V, Rd_entry_d ν V T ∧ Fits_d (S := S) K f g i V) ∧
      ∀ ν ξ i j, S.mem ν ξ → Rd_entry_d ν i y → Rd_entry_d ξ j y →
        S.mem i j ∧ Compatible_d pairs K f g c a b i j := by
  obtain ⟨y,p,v⟩ := vertices Z r.fn r.parts
  have l ν ξ i j (n : S.mem ν ξ) (m : Rd_entry_d ν i y) (u : Rd_entry_d ξ j y) :
      S.mem i j ∧ Compatible_d pairs K f g c a b i j := by
    obtain ⟨z,B,t,a'⟩ := (v _ _).mp m
    obtain ⟨z',C,t',b'⟩ := (v _ _).mp u
    have e := across_read (r.linked _ _ _ _ n t t') a' b'
    exact ⟨e.1,e.2.1⟩
  refine ⟨y,⟨p,?_⟩,?_,l⟩
  · intro ν ξ i m n
    rcases o.compare_eq_l Z.1 (p.input_mem_of_pairMember m) (p.input_mem_of_pairMember n)
      with h|h|h
    · exact h
    · exact (KP.mem_irrefl_d kp i (l _ _ _ _ h m n).1).elim
    exact (KP.mem_irrefl_d kp i (l _ _ _ _ h n m).1).elim
  intro ν i m
  obtain ⟨z,B,t,a'⟩ := (v _ _).mp m
  have e := row_read (r.rows _ _ t) a'
  exact ⟨e.2.1,e.2.2.1⟩

end Pool
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end

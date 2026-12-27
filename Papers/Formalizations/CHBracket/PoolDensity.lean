import Formalizations.CHBracket.PoolRows

/-!
# Each old requirement can be met without leaving the union of the pools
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

include Z

theoremₛ dense (o : S.IsOrdinal η) (gr : Graded pairs w Q R)
    (r : Record pairs w X κ A Q R J H K f g T c a b F η)
    (sub : S.MemberSubset U Q)
    (u : ∀ p, S.mem p U ↔ S.mem p A ∨
      ∃ ν z x B, Rd_entry_d ν z F ∧ KPair_d S z x B ∧ S.mem p B)
    (e : ∀ x, S.mem x E ↔ ∃ ν z B, Rd_entry_d ν z F ∧ KPair_d S z x B) :
    Dense w U R J E := by
  intro x t p m k j
  obtain ⟨ν,z,B,n,d⟩ := (e _).mp t
  obtain ⟨_,_,_,_,_,base,ok⟩ := row_read (r.rows _ _ n) d
  have refine_at (l : ∃ q, S.mem q B ∧ Triple_d (S := S) R k q p) :
      ∃ q, S.mem q U ∧ Triple_d (S := S) R k q p ∧ Rd_entry_d x q J := by
    obtain ⟨q,y,v⟩ := l
    exact ⟨q,(u _).mpr (.inr ⟨ν,z,x,B,n,d,y⟩),v,ok _ y⟩
  rcases (u _).mp m with a | ⟨ξ,y,i,C,h,f',b'⟩
  · exact refine_at (base _ a _ j)
  have stay := gr.refl _ j _ (sub _ m)
  rcases o.compare_eq_l Z.1 ((r.fn.2 ν).mpr ⟨z,n⟩) ((r.fn.2 ξ).mpr ⟨y,h⟩) with rfl | l | l
  · obtain rfl := r.fn.1.2 _ _ _ n h
    obtain ⟨rfl,rfl⟩ := kpair_injective_l _ d f'
    exact ⟨p,m,stay,ok _ b'⟩
  · exact ⟨p,m,stay,(across_read (r.linked _ _ _ _ l n h) d f').2.2.2 p b'⟩
  exact refine_at ((across_read (r.linked _ _ _ _ l h n) f' d).2.2.1 _ b' _ j)

theoremₛ collect (hw : S.IsOmega w) (firstX : S.IsHartogsNumber pairs X w)
    (gr : Graded pairs w Q R) (asub : S.MemberSubset A Q) (asz : card A X)
    (t : S.mem η X) (r : Record pairs w X κ A Q R J H K f g T c a b F η) :
    ∃ E U, S.MemberSubset E κ ∧ S.MemberSubset E H ∧ card E w ∧ S.MemberSubset U Q ∧ card U X ∧
      S.MemberSubset A U ∧ Dense w U R J E ∧
      ∀ ν z x B, Rd_entry_d ν z F → KPair_d S z x B → S.mem x E ∧ S.MemberSubset B U := by
  have c := (firstX.2 _ (firstX.1.mem t)).mp t
  obtain ⟨E,l,m,e⟩ := earlier Z hw r.fn r.parts c
  obtain ⟨U,s,k,u⟩ := past Z hw (first Z hw firstX).1 r.fn r.parts c asub asz r.small
  refine ⟨E,U,l,?_,m,s,k,fun _ v => (u _).mpr (.inl v),dense Z (firstX.1.mem t) gr r s u e,
    fun ν z x B n d => ⟨(e _).mpr ⟨ν,z,B,n,d⟩,
      fun _ y => (u _).mpr (.inr ⟨ν,z,x,B,n,d,y⟩)⟩⟩
  intro x b'
  obtain ⟨ν,z,B,n,d⟩ := (e _).mp b'
  exact (row_read (r.rows _ _ n) d).2.1

end Pool
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end

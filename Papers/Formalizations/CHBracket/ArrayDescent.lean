import Formalizations.CHBracket.ArrayChildren

/-!
# Remembering all earlier splits

The relation between levels is stated for any two depths. It records
the canonical child at the earlier depth even if later refinements
have made the inclusion strict.

Haoxuan Ye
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

namespace Cuts
variable {w κ : S.Domain}
variable {J i j p q a b c x y : S.Domain}
open Blend
variable {k B R L F D V X Y r s t u v z a' b' p' q' u' x' y' : S.Domain}
variable {M N O E H G A T W U Z₀ m n e f g h₀ l i' j' m' n' s' t' r' v' z' : S.Domain}
open Palette
open Grading
variable {π : Filtration S} {P : Run S π.k} {Δ : Grading π P F E M N}
variable {α β γ δ θ η Y₀ X₀ K H₀ Q₀ D₀ V₀ L₀ U₀ G₀ J₀ n₀ p₀ q₀ r₀ i₀ j₀ : S.Domain}
open ReadingRows
variable {C P₀ P₁ D₁ T₁ H₁ L₁ H₂ V₁ Y₁ F₁ Z₁ c₀ d₀ a₀ b₀ x₀ y₀ t₀ u₀ l₀ : S.Domain}
variable {g₀ : Grades π w}
variable {I₀ P₂ p₂ r₂ a₂ b₂ c₂ j₂ X₂ m₂ x₂ y₂ z₂ : S.Domain}

namespace Arrays
variable {τ : TailSystem π}
open Independent
variable {d Q : S.Domain}

set_predicate Beyond_d / arrayBeyond_m (k B R L M n i F x v) in S :=
  ⟪∃ u, arrayChild_sat_l(k,B,R,L,M,n,i,F,x,u) ∧ rd_entry0_sat_l(v,u,R)⟫

set_predicate Follows_d / arrayFollows_m (k B R L M n J F K G) in S :=
  ⟪(∀ r i, rd_entry0_sat_l(r,i,J) → rd_entry0_sat_l(r,i,K)) ∧
    ∃ i, rd_entry0_sat_l(n,i,K) ∧ ∀ x v, rd_entry0_sat_l(x,v,G) →
      Beyond_d(k,B,R,L,M,n,i,F,x,v)⟫

abbrev Beyond (g₀ : Grades π w) (n i F x v) :=
  Beyond_d (S := S) π.k π.B π.R π.L g₀.M n i F x v

abbrev Follows (g₀ : Grades π w) (n J F K G) :=
  Follows_d (S := S) π.k π.B π.R π.L g₀.M n J F K G

theorem child_has (ei : g₀.Active i) (c : Child g₀ n i F x u) : π.Has u := by
  obtain ⟨_,_,_,_,_,_,f,t⟩ := c
  have v := g₀.fork_spec ei f
  by_cases h : S.mem n x
  · rw [t.1 h]
    exact v.2.1
  rw [t.2 h]
  exact v.1

theorem parent (s : Schedule τ g₀ m K) (t : Sync τ Y K G)
    (d : Follows g₀ n J F K G) (v : Rd_entry_d x q G) :
    ∃ y p, Trunc_d (S := S) n x y ∧ Rd_entry_d y p F ∧ π.Le q p := by
  obtain ⟨i,u,h⟩ := d.2
  have ei : g₀.Active i := (coords π.z s.1 u).2
  obtain ⟨b,c,l⟩ := h _ _ v
  have hb := child_has ei c
  obtain ⟨y,p,_,_,e,r,f,o⟩ := c
  exact ⟨y,p,e,r,π.trans (has t v) hb f.1 l (select_le ei f o)⟩

theorem descends (s : Schedule τ g₀ m K) (h : Sync τ X J F) (t : Sync τ Y K G)
    (d : Follows g₀ n J F K G) (v : Rd_entry_d x q G)
    (u : Rd_entry_d y p F) (e : Trunc_d (S := S) n x y) : π.Le q p := by
  obtain ⟨_,_,e',u',l⟩ := parent s t d v
  obtain rfl := prefix_unique π.z e e'
  obtain rfl := fixed π.z h.1 u u'
  exact l

theorem child_prefix (nj : S.mem n m) (om : S.IsOrdinal m) (e : Trunc_d (S := S) m z x)
    (u : Child g₀ n i F x v) : Child g₀ n i F z v := by
  obtain ⟨y,p,q,r,t,a,f,c⟩ := u
  have d := trunc_on e nj
  exact ⟨y,p,q,r,trunc_comp (om.transitive.memberSubset nj) e t,a,f,
    fun h => c.1 (d.mpr h),fun h => c.2 (fun l => h (d.mp l))⟩

theorem follows_trans (om : S.IsOrdinal m) (nm : S.mem n m)
    (s : Schedule τ g₀ m K) (h : Sync τ Y K G)
    (t : Schedule τ g₀ l O) (v : Sync τ T O W)
    (a : Follows g₀ n J F K G) (b : Follows g₀ m K G O W) : Follows g₀ n J F O W := by
  obtain ⟨i,e,d⟩ := a.2
  have ei : g₀.Active i := (coords π.z s.1 e).2
  refine ⟨fun _ _ z => b.1 _ _ (a.1 _ _ z),i,b.1 _ _ e,?_⟩
  intro z p u
  obtain ⟨x,q,f,g,pq⟩ := parent t v b u
  obtain ⟨r,c,qr⟩ := d _ _ g
  exact ⟨r,child_prefix nm om f c,π.trans (has v u) (has h g) (child_has ei c) pq qr⟩

end Arrays
end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end

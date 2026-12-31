import Formalizations.CHBracket.StageChain
import Formalizations.CHBracket.StageStable

/-!
# Uniformity of protected comparisons

The exceptional sets are separated in the ground structure, even if its
natural numbers are externally ill-founded.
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
variable {C P₀ P₁ D₁ T₁ H₁ L₁ H₂ V₁ Y₁ F₁ Z₁ c₀ d₀ a₀ b₀ x₀ y₀ t₀ u₀ l₀ : S.Domain}
namespace ReadingRows
variable {g₀ : Grades π w}
variable {G₀' : S.Domain → Prop}

set_predicate Fails_d / stageFails_m (k w B R L N α F i m a n) in S :=
  ⟪∃ j ∈ w, ¬ j ∈ n ∧ ∃ l ∈ w, j ∈ l ∧ ∃ p ∈ B, ∃ q ∈ B,
    stageLabel_sat_l(k,B,R,L,α,F,j,p,a) ∧ stageLabel_sat_l(k,B,R,L,α,F,l,q,a) ∧
      ¬ stageRetain_sat_l(k,B,R,L,N,α,a,p,q,i,m)⟫

abbrev Fails (g₀ : Grades π w) (α F i m a n) :=
  Fails_d (S := S) π.k w π.B π.R π.L g₀.N α F i m a n

theorem local_settles (h : ∀ b, Subroot π α a b → ¬ Fails g₀ α F i m b n) :
    Settles g₀ α F i m a n := by
  intro b _ ab j hj jn l hl jl p hp q hq t u
  by_contra d
  exact h b ab ⟨j,hj,jn,l,hl,jl,p,hp,q,hq,t,u,d⟩

namespace RootFilter
variable (f₀ : RootFilter π α G₀')
include f₀

theorem no_failure (ei : g₀.Active i) (ia : ¬ S.mem i α) (hm : S.mem m w)
    (d : Final g₀ α G₀' F i m n) (ha : G₀' a) : ¬ Fails g₀ α F i m a n := by
  rintro ⟨j,hj,jn,l,hl,jl,p,hp,q,_,t,u,z⟩
  have h := d _ hj jn _ hl jl _ _ ⟨a,ha,t⟩ ⟨a,ha,u⟩
  obtain ⟨b,r,_,ab,o,l',c⟩ := f₀.restrict_preserved ha hp ei ia hm h
  exact z ⟨b,ab.1.1,ab,r,(π.rebase_le o.1).1,o,l',c⟩

theorem uniform_final (ei : g₀.Active i) (ia : ¬ S.mem i α) (hm : S.mem m w)
    (d : Final g₀ α G₀' F i m n) :
    ∃ a, G₀' a ∧ Settles g₀ α F i m a n := by
  have zf' := ZFC.models_zf_l π.z
  let k := π.k
  let B := π.B
  let R := π.R
  let L := π.L
  let N := g₀.N
  obtainₛ D,e := ⟪a ∈ B | stageFails_sat_l(k,w,B,R,L,N,α,F,i,m,a,n)⟫
  obtain ⟨a,h,v⟩ := f₀.avoid (D := D) (fun _ g e' =>
    f₀.no_failure ei ia hm d g ((e _).mp e').2)
  exact ⟨a,h,local_settles (fun _ t u => v _ t ((e _).mpr ⟨t.1.1,u⟩))⟩

theorem uniform_initial (d : ∀ i, g₀.Active i → ¬ S.mem i α →
    ∀ m, S.mem m w → Rd_entry_d i m C → Final g₀ α G₀' F i m n) :
    ∃ a, G₀' a ∧ Steady g₀ α F C a n := by
  have zf' := ZFC.models_zf_l π.z
  let k := π.k
  let B := π.B
  let R := π.R
  let L := π.L
  let N := g₀.N
  let E := g₀.E
  obtainₛ D,e := ⟪a ∈ B | ∃ i ∈ E, ¬ i ∈ α ∧ ∃ m ∈ w, rd_entry0_sat_l(i,m,C) ∧
    stageFails_sat_l(k,w,B,R,L,N,α,F,i,m,a,n)⟫
  obtain ⟨a,h,v⟩ := f₀.avoid (D := D) (by
    intro b u l
    obtain ⟨_,i,ei,ia,m,hm,t,x⟩ := (e _).mp l
    exact f₀.no_failure ei ia hm (d _ ei ia _ hm t) u x)
  refine ⟨a,h,?_⟩
  intro i ei ia m hm t
  exact local_settles (fun _ l u => v _ l ((e _).mpr ⟨l.1.1,i,ei,ia,m,hm,t,u⟩))

end RootFilter
end ReadingRows
end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end

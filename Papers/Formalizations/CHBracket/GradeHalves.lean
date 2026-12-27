import Formalizations.CHBracket.MixedGradePatch

/-!
# Separating the grades before and after a cut

The local hypotheses refer only to the tail grades. The amalgamated
condition also retains every prescribed grade on the root.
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

namespace Grades
variable (g₀ : Grades π w)

theorem halves (ak : S.mem α π.k) (h : g₀.Mask X) :
    ∃ A T, g₀.Mask A ∧ g₀.Mask T ∧ S.MemberSubset A X ∧ S.MemberSubset T X ∧
      g₀.FrontOf α A ∧ g₀.BackOf α T ∧ ∀ p q, g₀.Save A p q → g₀.Save T p q → g₀.Save X p q := by
  have zf' := ZFC.models_zf_l π.z
  obtainₛ A,a := ⟪z ∈ X | ∃ i n, kpair0_sat_l(z,i,n) ∧ i ∈ α⟫
  obtainₛ T,t := ⟪z ∈ X | ∃ i n, kpair0_sat_l(z,i,n) ∧ i ∉ α⟫
  have left i n : Rd_entry_d i n A ↔ Rd_entry_d i n X ∧ S.mem i α := by
    constructor
    · rintro ⟨z,p,b⟩
      obtain ⟨v,j,m,o,u⟩ := (a _).mp b
      exact ⟨⟨z,p,v⟩,(kpair_injective_l S o p).1 ▸ u⟩
    rintro ⟨⟨z,p,b⟩,u⟩
    exact ⟨z,p,(a _).mpr ⟨b,i,n,p,u⟩⟩
  have right i n : Rd_entry_d i n T ↔ Rd_entry_d i n X ∧ ¬ S.mem i α := by
    constructor
    · rintro ⟨z,p,b⟩
      obtain ⟨v,j,m,o,u⟩ := (t _).mp b
      exact ⟨⟨z,p,v⟩,(kpair_injective_l S o p).1 ▸ u⟩
    rintro ⟨⟨z,p,b⟩,u⟩
    exact ⟨z,p,(t _).mpr ⟨b,i,n,p,u⟩⟩
  have s : S.MemberSubset A X := fun _ b => ((a _).mp b).1
  have r : S.MemberSubset T X := fun _ b => ((t _).mp b).1
  refine ⟨A,T,⟨fun _ b => h.1 _ (s _ b),?_⟩,⟨fun _ b => h.1 _ (r _ b),?_⟩,
    s,r,fun _ _ _ _ e => ((left _ _).mp e).2,?_,?_⟩
  · intro i ei n hn e m mn y ym
    obtain ⟨l,k₀⟩ := (left _ _).mp e
    exact (left _ _).mpr ⟨h.2 _ ei _ hn l _ mn _ ym,k₀⟩
  · intro i ei n hn e m mn y ym
    obtain ⟨l,k₀⟩ := (right _ _).mp e
    exact (right _ _).mpr ⟨h.2 _ ei _ hn l _ mn _ ym,k₀⟩
  · intro i ei n _ e
    rcases π.ord.compare_eq_l π.z.1 ak (g₀.below ei) with d|d|d
    · exact .inl d
    · exact .inr d
    exact (((right _ _).mp e).2 d).elim
  intro p q d e
  refine ⟨d.1,d.2.1,d.2.2.1,?_⟩
  intro i ei m hm v
  by_cases l : S.mem i α
  · exact d.2.2.2 _ ei _ hm ((left _ _).mpr ⟨v,l⟩)
  exact e.2.2.2 _ ei _ hm ((right _ _).mpr ⟨v,l⟩)

theorem patch (hw : S.IsOmega w) (comb : π.Combines) (ak : S.mem α π.k)
    (op : π.RootOpen α D) (h : g₀.Mask X) (fin : Finite_d (pairing π.z) w X)
    (hp : π.Has p)
    (choices : ∀ T, g₀.Mask T → S.MemberSubset T X → g₀.BackOf α T → g₀.RootChoice α T D p) :
    ∃ q, g₀.Save X p q ∧ π.PrefixDense α D q := by
  obtain ⟨A,T,a,t,l,r,f₀,b₀,e⟩ := g₀.halves ak h
  obtain ⟨q,_,d,g,u⟩ := g₀.patchable hw comb ak op a
    (ZF.finite_subset_l _ (ZFC.models_zf_l π.z) fin l) f₀ b₀ _ hp (choices _ t r b₀)
  exact ⟨q,e _ _ d g,u⟩

end Grades
end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end

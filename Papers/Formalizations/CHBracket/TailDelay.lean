import Formalizations.CHBracket.TailSchedule
import Formalizations.CHBracket.StageFusion

/-!
# Extending a schedule above any prescribed finite row

After adding the support of a stronger condition, all earlier requests
remain in force and no request changes in the protected initial segment.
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

namespace TailSystem
variable (τ : TailSystem π)
variable {A₀ B₀ C₀ T₀ E₀ R₀ O₀ Y₂ H₃ m₀ k₀ x₁ y₁ : S.Domain}

theorem delay (hw : S.IsOmega w) (book : π.Book w U) (h : τ.Schedule g₀ A)
    (hk : S.mem k w) (hp : π.Has p) :
    ∃ C, τ.Schedule g₀ C ∧ τ.Tracks g₀ p C ∧ Extends g₀ k A C := by
  have zf' := ZFC.models_zf_l π.z
  have kp' := ZF.modelsKP zf'
  have ow := hw.isOrdinal kp'
  let E := g₀.E
  let α := τ.α
  obtain ⟨f,d⟩ := book.total _ hp
  obtain ⟨X,x⟩ := KP.kprod_exists_l kp' w E
  obtainₛ C,c := ⟪z ∈ X | ∃ n i, kpair0_sat_l(z,n,i) ∧
    (rd_entry0_sat_l(n,i,A) ∨ (k ∈ n ∧ ¬ i ∈ α ∧ ∃ j ∈ n, rd_entry0_sat_l(j,i,f)))⟫
  have b := cut_table kp' (R := fun n i => Rd_entry_d n i A ∨
    (S.mem k n ∧ ¬ S.mem i α ∧ ∃ j, S.mem j n ∧ Rd_entry_d j i f)) x c
  refine ⟨C,⟨?_,?_,?_⟩,?_,?_,?_⟩
  · intro z m
    obtain ⟨n,hn,i,ei,v⟩ := b.1 _ m
    refine ⟨n,hn,i,ei,v,?_⟩
    rcases ((b.2 n i).mp ⟨z,v,m⟩).2.2 with a|a
    · obtain ⟨_,_,ia,y,l⟩ := τ.row_info h a
      exact ⟨ia,y,l,l⟩
    exact ⟨a.2.1,k,a.1,a.1⟩
  · intro n _ i ei a m hm nm
    refine (b.2 _ _).mpr ⟨hm,ei,?_⟩
    rcases ((b.2 _ _).mp a).2.2 with u|⟨kn,ia,j,v,l⟩
    · exact .inl (τ.later h u hm nm)
    exact .inr ⟨(ow.mem hm).transitive _ nm _ kn,ia,j,(ow.mem hm).transitive _ nm _ v,l⟩
  · intro n hn
    obtain ⟨Y,v,l⟩ := h.2.2 _ hn
    obtain ⟨Z,t,r⟩ := book.initial hw hp hn
    obtainₛ H,y := ⟪Y ∪ Z⟫
    refine ⟨H,ZF.finite_union_l _ zf' hw v t y,?_⟩
    intro i ei a
    apply (y _).mpr
    rcases ((b.2 _ _).mp a).2.2 with u|⟨_,_,j,o,e⟩
    · exact .inl (l _ ei u)
    exact .inr (r f j i d o e)
  · intro i ei ia a
    obtain ⟨j,hj,v⟩ := (book.lists _ _ d).2 _ (g₀.below ei) a
    obtain ⟨n,hn,kn,jn,_⟩ := later_three π.z hw hk hj hj
    exact ⟨n,hn,(b.2 _ _).mpr ⟨hn,ei,.inr ⟨kn,ia,j,jn,v⟩⟩⟩
  · intro z m
    obtain ⟨n,hn,i,ei,v,_⟩ := h.1 _ m
    exact (c _).mpr ⟨(x _).mpr ⟨n,hn,i,ei,v⟩,n,i,v,.inl ⟨_,v,m⟩⟩
  intro n _ nk i _ v
  exact ((b.2 _ _).mp v).2.2.resolve_right (fun l => nk l.1)

theorem schedule (hw : S.IsOmega w) (book : π.Book w U) (g₀ : Grades π w) (hp : π.Has p) :
    ∃ C, τ.Schedule g₀ C ∧ τ.Tracks g₀ p C := by
  have zf' := ZFC.models_zf_l π.z
  obtain ⟨O,e,h⟩ := hw.1.1
  have v : τ.Schedule g₀ O :=
    ⟨fun _ m => (e _ m).elim,fun _ _ _ _ ⟨_,_,m⟩ => (e _ m).elim,
      fun _ _ => ⟨O,ZF.finite_empty_l _ zf' hw e,fun _ _ ⟨_,_,m⟩ => (e _ m).elim⟩⟩
  obtain ⟨C,t,d,_⟩ := τ.delay hw book v h hp
  exact ⟨C,t,d⟩

end TailSystem
end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end

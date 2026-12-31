import Formalizations.CHBracket.FrontPrefixes
import Formalizations.CHBracket.FrontGrowth

/-!
# Constructing finite expansions from the bottom up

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

namespace TailSystem
variable (τ : TailSystem π)

theorem single (hw : S.IsOmega w) (sub : S.MemberSubset C A) (empty : ∀ x, ¬ S.mem x C)
    (m : S.mem p τ.Q) (v : S.mem p D) : τ.Growth g₀ A D C p := by
  have zf' := ZFC.models_zf_l π.z
  have kp' := ZF.modelsKP zf'
  obtain ⟨a,g,u⟩ := τ.root m
  obtain ⟨z,t⟩ := (pairing π.z).total p C
  obtain ⟨U,b⟩ := KP.exists_singleton kp' z
  obtain ⟨O,e⟩ := KP.exists_empty kp'
  have f : Finite_d (pairing π.z) w U := ZF.finite_insert_l _ zf' hw
    (ZF.finite_empty_l _ zf' hw e) (a := z) (fun x => (b x).trans (or_iff_right (e x)).symm)
  refine ⟨a,g,U,⟨f,?_,?_⟩,z,t,(b _).mpr rfl⟩
  · intro y h
    exact ⟨_,_,(b y).mp h ▸ t⟩
  rintro q H ⟨y,l,r⟩
  obtain rfl := (b _).mp r
  obtain ⟨rfl,rfl⟩ := kpair_injective_l _ l t
  exact ⟨τ.has m,u,sub,⟨fun _ h => (empty _ h).elim,fun _ _ _ _ ⟨_,_,h⟩ =>
    (empty _ h).elim⟩,fun _ => v,fun ⟨_,h,_⟩ => (empty _ h).elim⟩

theorem combine (hw : S.IsOmega w) (sub : S.MemberSubset C A) (h : g₀.Mask C)
    (back : g₀.BackOf τ.α C) (peel : g₀.Peel C H i m n) (f : g₀.Fork i p q r)
    (l : τ.Growth g₀ A D H q) (v : τ.Growth g₀ A D H r) : τ.Growth g₀ A D C p := by
  have zf' := ZFC.models_zf_l π.z
  have kp' := ZF.modelsKP zf'
  have ai := g₀.first_le (g₀.peel_first peel) τ.cut back
  obtain ⟨a,g,pa⟩ := τ.root (τ.fork_parent peel.1 ai f (τ.growth_tail l))
  obtain ⟨qa,ra⟩ := τ.fork_root peel.1 ai f pa
  obtain ⟨b,_,U,u,qh⟩ := l
  obtain ⟨c,_,V,t,rh⟩ := v
  obtain rfl := π.unique qa (u.2.2 _ _ qh).2.1
  obtain rfl := π.unique ra (t.2.2 _ _ rh).2.1
  obtain ⟨z,pz⟩ := (pairing π.z).total p C
  obtainₛ X,x := ⟪U ∪ V⟫
  obtain ⟨W,w'⟩ := KP.exists_insert kp' X z
  have su : S.MemberSubset U W := fun _ l => (w' _).mpr (.inl ((x _).mpr (.inl l)))
  have sv : S.MemberSubset V W := fun _ l => (w' _).mpr (.inl ((x _).mpr (.inr l)))
  have fin := ZF.finite_insert_l _ zf' hw (ZF.finite_union_l _ zf' hw u.1 t.1 x) w'
  refine ⟨_,g,W,⟨fin,?_,?_⟩,z,pz,(w' _).mpr (.inr rfl)⟩
  · intro y l
    rcases (w' _).mp l with s|rfl
    · exact ((x _).mp s).elim (u.2.1 _) (t.2.1 _)
    exact ⟨_,_,pz⟩
  rintro p' C' ⟨y,k,d⟩
  rcases (w' _).mp d with s|rfl
  · rcases (x _).mp s with j|j
    · exact g₀.node_mono (u.2.2 _ _ ⟨_,k,j⟩) su
    exact g₀.node_mono (t.2.2 _ _ ⟨_,k,j⟩) sv
  obtain ⟨rfl,rfl⟩ := kpair_injective_l _ k pz
  obtain ⟨z',m',_⟩ := peel.2.2.2.2.1.erase
  exact ⟨f.1,pa,sub,h,fun e => (e _ m').elim,
    fun _ => ⟨_,_,_,_,_,_,peel,f,carry su qh,carry sv rh⟩⟩

end TailSystem
end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end

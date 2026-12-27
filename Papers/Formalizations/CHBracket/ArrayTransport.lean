import Formalizations.CHBracket.ArrayPatch

/-!
# Preservation of synchronization under a single refinement

Below the first difference both new projections are read from the
prescribed condition. Above it, projection commutes with the meet
that changes the shared prefix.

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

theorem past_diff (d : Axes τ X J) (jk : S.mem j π.k) (b : Boundary_d (S := S) J i x y)
    (e : ¬ Agree_d (S := S) J j x y) : S.mem i j := by
  rcases π.ord.compare_eq_l π.z.1 (axis d b.2).1 jk with rfl|h|h
  · exact (e b.1).elim
  · exact h
  exact (e (narrow (π.ord.mem (axis d b.2).1) h b.1)).elim

theorem patch_agree (d : Axes τ X J) (jk : S.mem j π.k)
    (hu : π.Has u) (r : Patch π J F x u y v) (g : Agree_d (S := S) J j x y)
    (ua : π.Cut j u a) : π.Cut j v a := by
  rcases r with ⟨_,rfl⟩|⟨i,_,_,b,_,m,t⟩
  · exact ua
  have ik := (axis d b.2).1
  have ji : j = i ∨ S.mem j i := by
    rcases π.ord.compare_eq_l π.z.1 jk ik with e|e|e
    · exact .inl e
    · exact .inr e
    exact (cannot b.2 g e).elim
  exact π.compose (.inr ik) ji (π.rebase_le t.1).1 t.2 (π.past (.inr ik) ji hu m ua)

theorem patch_shared (d : Axes τ X J) (h : Sync τ X J F) (hu : π.Has u)
    (jk : S.mem j π.k) (r : Patch π J F x u y v) (s : Patch π J F x u z t)
    (g : Agree_d (S := S) J j y z) (va : π.Cut j v a) : π.Cut j t a := by
  by_cases e : Agree_d (S := S) J j x y
  · obtain ⟨b,ub⟩ := π.cut (.inr jk) hu
    obtain rfl := π.unique (patch_agree d jk hu r e ub) va
    exact patch_agree d jk hu s (combine e g) ub
  rcases r with ⟨rfl,_⟩|⟨i,q,c,b,m,uc,o⟩
  · exact (e (fun _ _ _ _ => Iff.rfl)).elim
  have ij := past_diff d jk b e
  have bz := move (π.ord.mem jk) ij g b
  have mz : S.mem z X := by
    rcases s with ⟨l,_⟩|⟨_,_,_,_,a,_⟩
    · exact (different bz.2 l).elim
    exact site h a
  obtain ⟨p,l⟩ := below h mz
  have r' := patch_other d h s bz l uc
  obtain ⟨b',qb⟩ := π.cut (.inr jk) (has h m)
  have w' := π.level_mono (.inr jk) (.inr ij) uc.1
  have meet := π.cut_meet (.inr jk) (has h m) w' (π.rebase_meet o.1 o.2) qb va
  exact π.restrict_meet (.inr jk) (has h l) w' (π.rebase_meet r'.1 r'.2)
    (shared h jk m l g qb) meet

theorem refine_one (d : Axes τ X J) (h : Sync τ X J F)
    (xp : Rd_entry_d x p F) (hu : S.mem u τ.Q) (l : π.Le u p) :
    ∃ G, Sync τ X J G ∧ Improves π F G ∧ Rd_entry_d x u G ∧
      ∀ y v, Rd_entry_d y v G → Patch π J F x u y v := by
  obtain ⟨G,t⟩ := patch_table τ X J F x u
  have g := t.graph (fun _ m => local_patch d h xp hu l m)
    (fun _ _ _ _ _ _ r s => canonical d h r s)
  have a : ∀ y v, Rd_entry_d y v G → Patch π J F x u y v :=
    fun y v e => ((t.2 y v).mp e).2.2
  exact ⟨G,⟨g,fun _ jk _ _ _ _ m n e _ c =>
    patch_shared d h (τ.has hu) jk (a _ _ m) (a _ _ n) e c⟩,
    fun _ _ _ e m => patch_le h xp l (a _ _ m) e,
    (t.2 _ _).mpr ⟨site h xp,hu,.inl ⟨rfl,rfl⟩⟩,a⟩

end Arrays
end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end

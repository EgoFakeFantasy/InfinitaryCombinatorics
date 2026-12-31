import Formalizations.CHBracket.TailDelay
import Formalizations.CHBracket.TailComposition

/-!
# The graded refinements of scheduled conditions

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

namespace TailSystem
variable (τ : TailSystem π)
variable {A₀ B₀ C₀ T₀ E₀ R₀ O₀ Y₂ H₃ m₀ k₀ x₁ y₁ : S.Domain}

theorem carry (e : S.MemberSubset A C) (v : Rd_entry_d n i A) : Rd_entry_d n i C := by
  obtain ⟨z,k,m⟩ := v
  exact ⟨z,k,e _ m⟩

theorem refine_refl (hp : S.mem p τ.Q) (hn : S.mem n w) (g₀ : Grades π w) (A : S.Domain) :
    τ.Refines g₀ n p A p A :=
  ⟨τ.refl hp,⟨fun _ m => m,fun _ _ _ _ _ v => v⟩,fun _ ei _ => τ.keep_refl ei hn hp⟩

theorem refine_trans (iv : g₀.Intervals) (hp : S.mem p τ.Q) (hn : S.mem n w)
    (a : τ.Schedule g₀ A) (d : τ.Refines g₀ n p A q C) (v : τ.Refines g₀ n q C r D) :
    τ.Refines g₀ n p A r D := by
  refine ⟨τ.trans hp d.1 v.1,⟨fun _ l => v.2.1.1 _ (d.2.1.1 _ l),?_⟩,?_⟩
  · intro m hm nm i ei h
    exact d.2.1.2 _ hm nm _ ei (v.2.1.2 _ hm nm _ ei h)
  intro i ei k
  exact τ.keep_trans iv ei (τ.row_info a k).2.2.1 hn hp
    (d.2.2 _ ei k) (v.2.2 _ ei (carry d.2.1.1 k))

theorem refine_lower (hw : S.IsOmega w) (hn : S.mem n w) (mn : S.mem m n)
    (a : τ.Schedule g₀ A) (d : τ.Refines g₀ n p A q C) :
    τ.Refines g₀ m p A q C := by
  have ow := hw.isOrdinal (ZF.modelsKP (ZFC.models_zf_l π.z))
  refine ⟨d.1,⟨d.2.1.1,?_⟩,?_⟩
  · intro l hl ml
    exact d.2.1.2 _ hl (fun nl => ml ((ow.mem hl).transitive _ nl _ mn))
  intro i ei k
  exact τ.keep_le ei (ow.transitive _ hn _ mn) hn ((ow.mem hn).transitive.memberSubset mn)
    (d.2.2 _ ei (τ.later a k hn mn))

theorem refine_weak (hp : S.mem q τ.Q) (l : π.Le q p)
    (t : Extends g₀ n A C) (v : ∀ i, g₀.Active i → Rd_entry_d n i A → g₀.KeepsAt i n p q) :
    τ.Refines g₀ n p A q C :=
  ⟨τ.actual hp l,t,fun _ ei k => τ.actual_keep hp l (v _ ei k)⟩

theorem refine_budget (hw : S.IsOmega w) (book : π.Book w U) (h : τ.Schedule g₀ A)
    (hn : S.mem n w) (p : S.Domain) :
    ∃ D, g₀.Budget D ∧ g₀.BackOf τ.α D ∧ ∀ q, S.mem q τ.Q → g₀.Save D p q →
      ∃ C, τ.Schedule g₀ C ∧ τ.Tracks g₀ q C ∧ τ.Refines g₀ n p A q C := by
  obtain ⟨D,f,t,u⟩ := τ.row_budget hw h hn
  refine ⟨D,f,t,?_⟩
  intro q m v
  obtain ⟨C,b,l,e⟩ := τ.delay hw book h hn v.2.1
  exact ⟨C,b,l,τ.refine_weak m v.2.2.1 e fun _ ei k =>
    v.2.2.2 _ ei _ hn ((u _ _).mpr ⟨k,.inr rfl,(τ.row_info h k).2.2.2⟩)⟩

end TailSystem
end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end

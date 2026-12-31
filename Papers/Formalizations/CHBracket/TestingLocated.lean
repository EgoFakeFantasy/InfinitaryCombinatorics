import Formalizations.CHBracket.ArrayPruning
import Formalizations.CHBracket.SelectionStages

/-!
# Reading a finite history from its image

An ordered pruning reflects equality. Thus two compatible image
nodes determine comparable input histories, even if their original
and image levels are of different lengths.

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

namespace Testing
open Arrays.Selection
variable {o L' c' d' h₁ σ σ' μ ν ξ ζ ρ β' γ' δ' X₁ X₃ E₀ E₁ Q₁ Y₃ A₁ k₀ s₀ : S.Domain}
variable {𝒰 𝒱 ℓ ϕ χ ι Δ₀ Ω₀ Ω₁ ι' θ' N₀ Q₂ N₁ Z₂ k₁ d₁ e₁ f₁ g₁ k' w' i₂ k₂ m₁ F₂ G₂ S₀ S₁ R₁ R₂ D₂ : S.Domain}

set_predicate Located_d / testingLocated_m (T J n x q) in S :=
  ⟪∃ l u, arrayImage_sat_l(J,n,x,l,u) ∧ arrayNode_sat_l(T,l,u,q)⟫

theorem schedule (t : ReadingTree τ g₀ H p K T) (u : Input (S := S) w π.k D K) :
    Schedule τ g₀ w D := by
  refine ⟨retarget π.z u.fn ?_,?_⟩
  · intro _ _ e
    obtain ⟨_,f⟩ := u.used e
    exact (coords π.z t.schedule.1 f).2
  intro _ _ e
  obtain ⟨_,f⟩ := u.used e
  exact t.schedule.2 _ _ f

theorem injective (t : ReadingTree τ g₀ H p K T) (u : Input (S := S) w π.k D K)
    (g : Pruning (S := S) π.k w D K J)
    (e : Image_d (S := S) J n x l v) (f : Image_d (S := S) J n y l v) : x = y := by
  have zf' := ZFC.models_zf_l π.z
  obtainₛ X,pw := ⟪𝒫(w)⟫
  have ax := axes_of (schedule t u) pw
  have sub := t.ordinal.transitive.memberSubset (g.valid e).1
  by_contra ne
  obtain ⟨i,a,d⟩ := Arrays.first ax ((pw _).mpr fun _ m => sub _ ((g.valid e).2.1 _ m))
    ((pw _).mpr fun _ m => sub _ ((g.valid f).2.1 _ m)) ne
  have ik := (axis ax d).1
  rcases before_or_after π.z t.ordinal u.fn d with b|b
  · exact different (before_diff (g.before e f ik a b)) rfl
  exact different (before_diff (g.before f e ik (symmetric a) b)) rfl

theorem lengths (g : Pruning (S := S) k w D K J)
    (e : Image_d (S := S) J n x l u) (f : Image_d (S := S) J m y r v)
    (nm : n = m ∨ S.mem n m) : l = r ∨ S.mem l r := by
  rcases nm with rfl|a
  · exact .inl (g.same e f)
  exact .inr (g.grows e f a).1

theorem image_prefix (Z : S.Models ZFC) (g : Pruning (S := S) k w D K J)
    (e : Image_d (S := S) J n x l u) (f : Image_d (S := S) J m y r v)
    (nm : n = m ∨ S.mem n m) (b : Trunc_d (S := S) n y x) : Trunc_d (S := S) l v u := by
  rcases nm with rfl|nm
  · obtain rfl := prefix_unique Z b (trunc_id (g.valid f).2.1)
    obtain ⟨rfl,rfl⟩ := g.unique e f
    exact trunc_id (g.valid e).2.2.2.1
  exact (g.grows e f nm).2 b

theorem comparable (t : ReadingTree τ g₀ H p K T) (i₀ : Input (S := S) w π.k D K)
    (g : Pruning (S := S) π.k w D K J)
    (a : Located_d (S := S) T J n x q) (b : Located_d (S := S) T J m y r)
    (nm : n = m ∨ S.mem n m) (hs : π.Has s) (sq : π.Le s q) (sr : π.Le s r) :
    Trunc_d (S := S) n y x := by
  obtain ⟨l,u,e,j⟩ := a
  obtain ⟨z,v,f,h⟩ := b
  have p' := t.comparable j h (lengths g e f nm) hs sq sr
  obtain ⟨x',d'⟩ := truncate π.z n y
  obtain ⟨l',u',e'⟩ := g.get (g.valid e).1 (trunc_sub d')
  obtain rfl := g.same e e'
  obtain rfl := prefix_unique π.z p' (image_prefix π.z g e' f nm d')
  obtain rfl := injective t i₀ g e e'
  exact d'

theorem descends (t : ReadingTree τ g₀ H p K T) (g : Pruning (S := S) π.k w D K J)
    (a : Located_d (S := S) T J n x q) (b : Located_d (S := S) T J m y r)
    (nm : n = m ∨ S.mem n m) (d' : Trunc_d (S := S) n y x) : π.Le r q := by
  obtain ⟨_,_,e,j⟩ := a
  obtain ⟨_,_,f,h⟩ := b
  exact t.lower j h (lengths g e f nm) (image_prefix π.z g e f nm d')

end Testing
end Arrays
end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end

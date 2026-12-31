import Formalizations.CHBracket.SelectionClocks
import Formalizations.CHBracket.SelectionChoices
import Formalizations.CHBracket.SelectionJoined

/-!
# One finite depth for all the new comparisons

Take the square of the finite range of the joined address map
internally. Bound the witnesses uniformly on this square.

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

namespace Selection
variable {o L' c' d' h₁ σ σ' μ ν ξ ζ ρ β' γ' δ' X₁ X₃ E₀ E₁ Q₁ Y₃ A₁ k₀ s₀ : S.Domain}

theorem joined_range (Z : S.Models ZFC) (hw : S.IsOmega w) (hn : S.mem n w)
    (v₀ : Labels_d (S := S) k D K α N H n₀ s n X F G) :
    ∃ Y, Finite_d (pairing Z) w Y ∧ ∀ x u, Joined_d (S := S) F G x u → S.mem u Y := by
  let ρ := ((Definable.nilEnv F).push F).push G
  let φ : BinarySchema 2 := {
    code := closedₛ selectionJoined_m (.bound 3) (.bound 2) (.bound 1) .newest }
  have read x u : φ.denote ρ x u ↔ Joined_d (S := S) F G x u :=
    readₛ selectionJoined_sat_l Z.1 ((ρ.push x).push u) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain ⟨L,R,f,h⟩ := select_graph Z φ ρ read (X := X)
    (fun _ m => joined Z v₀ ((v₀.1 _).mp m))
  obtain ⟨Y,t,_,g⟩ := history_range Z hw hn v₀.1 f
  refine ⟨Y,t,?_⟩
  intro x u j
  obtain ⟨v,_,e⟩ := f.2.1 _ ((v₀.1 _).mpr (joined_input Z v₀ j))
  obtain rfl := joined_unique Z v₀ j (h _ _ e)
  exact g _ _ e

theorem visible_level (t : ReadingTree τ g₀ H p K T) (sq : Square (S := S) τ.Q π.R W V)
    (part : Partition_d (S := S) d W V H) (c : Arrays.Represents (S := S) w τ.α H K T C)
    (hl : S.mem l w) (i a b : S.Domain) (hn : S.mem n w)
    (v₀ : Labels_d (S := S) π.k D K τ.α N H₀ n₀ s n X F G) :
    ∃ m, S.mem m w ∧ S.mem l m ∧ ∀ x y u v, Joined_d (S := S) F G x u →
      Joined_d (S := S) F G y v → Visible_d (S := S) τ.α H K T C i a b u v m := by
  have zf' := ZFC.models_zf_l π.z
  have kp' := ZF.modelsKP zf'
  obtain ⟨Y,fin,mem⟩ := joined_range π.z t.omega hn v₀
  obtain ⟨U,h⟩ := KP.kprod_exists_l kp' Y Y
  have fs := ZF.finite_product_l (pairing π.z) zf' t.omega fin fin h
  obtain ⟨P,f⟩ := KP.kprod_exists_l kp' U w
  let α := τ.α
  obtainₛ R,r := ⟪z ∈ P | ∃ e m, kpair0_sat_l(z,e,m) ∧
    ∃ u v, kpair0_sat_l(e,u,v) ∧ selectionVisible_sat_l(α,H,K,T,C,i,a,b,u,v,m)⟫
  have q : Table U w R (fun e m => ∃ u v, KPair_d S e u v ∧
      Visible_d (S := S) τ.α H K T C i a b u v m) := cut_table kp' f r
  obtain ⟨m,hm,lm,o⟩ := finite_depth π.z t.omega hl fs (R := R) (by
    intro e he
    obtain ⟨u,_,v,_,j⟩ := (h _).mp he
    obtain ⟨m,hm,g⟩ := visible t sq part c hl i a b u v
    exact ⟨m,hm,(q.2 _ _).mpr ⟨he,hm,u,v,j,g⟩⟩)
  refine ⟨m,hm,lm,?_⟩
  intro x y u v j g
  obtain ⟨e,z⟩ := (pairing π.z).total u v
  obtain ⟨r',rm,b'⟩ := o e ((h _).mpr ⟨_,mem _ _ j,_,mem _ _ g,z⟩)
  obtain ⟨_,_,_,_,s',d'⟩ := (q.2 _ _).mp b'
  obtain ⟨rfl,rfl⟩ := kpair_injective_l _ z s'
  exact visible_up t sq part hm rm d'

end Selection
end Arrays
end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end

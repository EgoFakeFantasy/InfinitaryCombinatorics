import Formalizations.CHBracket.SelectionFinite
import Formalizations.CHBracket.PoolPath

/-!
# Common choices for internal finite lists of parameters

The color at a point x may depend on an arbitrary parameter y.
A cone and a color specify one class of parameters. Every finite
subfamily of the class can be served simultaneously on any smaller
cone. No regularity of the parameter classes is used.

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

set_predicate Good_d / selectionGood_m (R F H o a y) in S :=
  ⟪∃ A ∈ F, ∀ x ∈ A, rd_entry0_sat_l(o,x,R) → Pool.triple_sat_l(H,y,x,a)⟫

set_predicate Common_d / selectionCommon_m (R F H o a Y) in S :=
  ⟪(∀ y ∈ Y, Good_d(R,F,H,o,a,y)) → ∃ A ∈ F,
    ∀ x ∈ A, rd_entry0_sat_l(o,x,R) → ∀ y ∈ Y, Pool.triple_sat_l(H,y,x,a)⟫

namespace Maximal
variable (h : Maximal (S := S) X O R F)
include h

theorem one (Z : S.Models ZFC) (hw : S.IsOmega w) (b : Cones (S := S) X O R)
    (fin : Finite_d (pairing Z) w d)
    (total : ∀ x, S.mem x X → ∃ a, S.mem a d ∧ Pool.Triple_d (S := S) H y x a) :
    ∃ o, S.mem o O ∧ ∃ a, S.mem a d ∧ Good_d (S := S) R F H o a y := by
  have zf' := ZFC.models_zf_l Z
  have kp' := ZF.modelsKP zf'
  obtain ⟨W,t⟩ := KP.kprod_exists_l kp' X d
  obtainₛ V,v := ⟪z ∈ W | ∃ x a, kpair0_sat_l(z,x,a) ∧ Pool.triple_sat_l(H,y,x,a)⟫
  have c : Table X d V (Pool.Triple_d (S := S) H y) := cut_table kp' t v
  obtain ⟨o,g⟩ := b.base
  obtain ⟨u,q,_,a,ma,A,l,r⟩ := h.finite_cover Z hw b g fin (H := V) (by
    intro x m
    obtain ⟨a,e,d'⟩ := total _ m
    exact ⟨a,e,(c.2 _ _).mpr ⟨m,e,d'⟩⟩)
  exact ⟨u,q,a,ma,A,l,fun _ i j => ((c.2 _ _).mp (r _ i j)).2.2⟩

theorem finite_list (Z : S.Models ZFC) (hw : S.IsOmega w)
    (fin : Finite_d (pairing Z) w Y) : Common_d (S := S) R F H o a Y := by
  let ρ := (((((Definable.nilEnv R).push R).push F).push H).push o).push a
  let φ : UnarySchema 5 := {
    code := closedₛ selectionCommon_m (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have read D : φ.denote ρ D ↔ Common_d (S := S) R F H o a D :=
    readₛ selectionCommon_sat_l Z.1 (ρ.push D) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  apply (read _).mp
  refine ZF.finite_ind_l (pairing Z) (ZFC.models_zf_l Z) hw φ ρ ?_ ?_ Y fin
  · intro E e
    exact (read _).mpr fun _ => ⟨X,h.basis.1,fun _ _ _ _ m => (e _ m).elim⟩
  intro D y E _ ih ins
  apply (read _).mpr
  intro all
  obtain ⟨A,f,v⟩ := (read D).mp ih fun _ m => all _ ((ins _).mpr (.inl m))
  obtain ⟨B,g,u⟩ := all _ ((ins _).mpr (.inr rfl))
  obtain ⟨C,m,p,q⟩ := h.both f g
  refine ⟨C,m,?_⟩
  intro x j t z e
  rcases (ins _).mp e with k|rfl
  · exact v _ (p _ j) t _ k
  exact u _ (q _ j) t

theorem simultaneous (Z : S.Models ZFC) (hw : S.IsOmega w)
    (fin : Finite_d (pairing Z) w Y) (g : ∀ y, S.mem y Y → Good_d (S := S) R F H o a y)
    (m : S.mem c O) (sub : Subcone_d (S := S) X R o c) :
    ∃ x, S.mem x X ∧ Rd_entry_d c x R ∧ ∀ y, S.mem y Y → Pool.Triple_d (S := S) H y x a := by
  obtain ⟨A,l,r⟩ := h.finite_list Z hw fin g
  obtain ⟨x,j,t⟩ := h.hit l m
  have b := h.sub l _ j
  exact ⟨x,b,t,r _ j (sub _ b t)⟩

end Maximal
end Selection
end Arrays
end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end

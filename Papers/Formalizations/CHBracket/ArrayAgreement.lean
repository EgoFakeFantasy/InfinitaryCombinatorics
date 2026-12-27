import Formalizations.CHBracket.FrontDensity

/-!
# The first coordinate at which two histories disagree

A bit is represented by membership. The same coordinate may occur
many times, even at nonconsecutive positions of the history.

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

set_predicate Agree_d / arrayAgree_m (J i x y) in S :=
  ⟪∀ j ∈ i, ∀ r, rd_entry0_sat_l(r,j,J) → (r ∈ x ↔ r ∈ y)⟫

set_predicate Differ_d / arrayDiffer_m (J i x y) in S :=
  ⟪∃ r, rd_entry0_sat_l(r,i,J) ∧ ¬ (r ∈ x ↔ r ∈ y)⟫

set_predicate Boundary_d / arrayBoundary_m (J i x y) in S :=
  ⟪Agree_d(J,i,x,y) ∧ Differ_d(J,i,x,y)⟫

set_predicate Axes_d / arrayAxes_m (k α X J) in S :=
  ⟪(∀ r i, rd_entry0_sat_l(r,i,J) → i ∈ k ∧ ¬ i ∈ α) ∧
    ∀ x ∈ X, ∀ y ∈ X, ¬ Formula.satisfies_extensionalEq_iff_eq(x,y) →
      ∃ i ∈ k, Differ_d(J,i,x,y)⟫

variable {τ : TailSystem π}

abbrev Axes (τ : TailSystem π) (X J) := Axes_d (S := S) π.k τ.α X J

theorem symmetric (a : Agree_d (S := S) J i x y) : Agree_d (S := S) J i y x :=
  fun _ m _ e => (a _ m _ e).symm

theorem combine (a : Agree_d (S := S) J i x y) (b : Agree_d (S := S) J i y z) :
    Agree_d (S := S) J i x z := fun _ m _ e => (a _ m _ e).trans (b _ m _ e)

theorem narrow (o : S.IsOrdinal j) (h : S.mem i j) (a : Agree_d (S := S) J j x y) :
    Agree_d (S := S) J i x y := fun _ m => a _ (o.transitive _ h _ m)

theorem different (e : Differ_d (S := S) J i x y) : x ≠ y := by
  rintro rfl
  obtain ⟨_,_,ne⟩ := e
  exact ne Iff.rfl

theorem cannot (b : Differ_d (S := S) J i x y) (a : Agree_d (S := S) J j x y) :
    ¬ S.mem i j := by
  obtain ⟨r,e,t⟩ := b
  exact fun ij => t (a i ij r e)

theorem move (o : S.IsOrdinal j) (h : S.mem i j) (a : Agree_d (S := S) J j y z)
    (b : Boundary_d (S := S) J i x y) : Boundary_d (S := S) J i x z := by
  obtain ⟨v,r,e,t⟩ := b
  exact ⟨combine v (narrow o h a),r,e,fun d => t (d.trans (a _ h _ e).symm)⟩

theorem axis (d : Axes τ X J) (e : Differ_d (S := S) J i x y) :
    S.mem i π.k ∧ (τ.α = i ∨ S.mem τ.α i) := by
  obtain ⟨_,b,_⟩ := e
  obtain ⟨m,n⟩ := d.1 _ _ b
  rcases π.ord.compare_eq_l π.z.1 τ.cut m with t|t|t
  · exact ⟨m,.inl t⟩
  · exact ⟨m,.inr t⟩
  exact (n t).elim

theorem unique (d : Axes τ X J) (u : Boundary_d (S := S) J i x y)
    (v : Boundary_d (S := S) J j x y) : i = j := by
  rcases π.ord.compare_eq_l π.z.1 (axis d u.2).1 (axis d v.2).1 with t|t|t
  · exact t
  · exact (cannot u.2 v.1 t).elim
  exact (cannot v.2 u.1 t).elim

theorem first (d : Axes τ X J) (mx : S.mem x X) (my : S.mem y X) (ne : x ≠ y) :
    ∃ i, Boundary_d (S := S) J i x y := by
  have zf' := ZFC.models_zf_l π.z
  let k := π.k
  obtainₛ T,t := ⟪i ∈ k | arrayDiffer_sat_l(J,i,x,y)⟫
  obtain ⟨j,m,e⟩ := d.2 _ mx _ my ne
  obtain ⟨i,hi,l⟩ := π.ord.wellOrder.least T (fun _ u => ((t _).mp u).1)
    ⟨j,(t j).mpr ⟨m,e⟩⟩
  obtain ⟨ik,b⟩ := (t _).mp hi
  refine ⟨i,?_,b⟩
  intro s si r z
  by_contra no
  have irr := KP.mem_irrefl_d (ZF.modelsKP zf') i
  rcases l s ((t _).mpr ⟨(d.1 _ _ z).1,r,z,no⟩) with eq|u
  · exact KP.mem_irrefl_d (ZF.modelsKP zf') _ ((eq _).mp si)
  exact irr ((π.ord.mem ik).transitive _ si _ u)

theorem initial (d : Axes τ X J) (e : Differ_d (S := S) J τ.α x y) :
    Boundary_d (S := S) J τ.α x y :=
  ⟨fun _ h _ v => ((d.1 _ _ v).2 h).elim,e⟩

end Arrays
end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end

import Formalizations.CHBracket.SelectionDiagonal

/-!
# A tail avoiding all the selected exclusions

The recursion follows the ordinal order of the coordinates. Each
row is a complete tail, constrained only through its own coordinate.
Limits take the value of each earlier coordinate from its row.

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

set_predicate Row_d / selectionRow_m (B D K i y) in S :=
  ⟪y ⊆ B ∧ selectionAvoids_sat_l(D,K,i,y)⟫

variable (I : kpair_convention_l.Interpretation S) in
set_predicate Next_d / selectionNext_m (B D K F y) in S using I :=
  ⟪∃ i, Formula.satisfies_isDomain_iff(i,F) ∧ Row_d(B,D,K,i,y) ∧
    ∀ j x, entry_sat_l(j,x,F) → selectionThrough_sat_l(K,j,x,y)⟫

structure Path (Z : S.Models ZFC) (B D K i F : S.Domain) : Prop where
  fn : S.IsSetFunction (pairing Z) F
  dom : S.IsDomainOf (pairing Z) i F
  row : ∀ j x, Rd_entry_d j x F → Row_d (S := S) B D K j x
  link : ∀ j l x y, S.mem j l → Rd_entry_d j x F → Rd_entry_d l y F →
    Through_d (S := S) K j x y

theorem Path.collect (v : Path Z B D K i F) (clock : Fn0_d w k K) (oi : S.IsOrdinal i) :
    ∃ t, S.MemberSubset t B ∧ ∀ j x, Rd_entry_d j x F → Through_d (S := S) K j x t := by
  have zf' := ZFC.models_zf_l Z
  obtainₛ t,a := ⟪r ∈ B | ∃ j x, rd_entry0_sat_l(j,x,F) ∧ rd_entry0_sat_l(r,j,K) ∧ r ∈ x⟫
  have read {j x r} (e : Rd_entry_d j x F) (d : Rd_entry_d r j K) :
      S.mem r x ↔ S.mem r t := by
    refine ⟨fun m => (a _).mpr ⟨(v.row _ _ e).1 _ m,j,x,e,d,m⟩,?_⟩
    intro m
    obtain ⟨_,l,y,f,g,h⟩ := (a _).mp m
    obtain rfl := fixed Z clock d g
    obtain rfl := v.fn.2 _ _ _ e f
    exact h
  refine ⟨t,fun _ m => ((a _).mp m).1,?_⟩
  intro j x e
  refine ⟨?_,fun _ d => read e d⟩
  intro l lj r d
  have li := oi.transitive _ ((v.dom _).mpr ⟨_,e⟩) _ lj
  obtain ⟨y,g⟩ := (v.dom _).mp li
  exact ((v.link _ _ _ _ lj g e).2 _ d).symm.trans (read g d)

namespace Coordinates
variable (h : Coordinates (S := S) w k α K A B)
include h

theorem avoid_all (s : S.CardinalLessOrEqual (pairing h.z) J w)
    (e : Exclusions (S := S) K α J D) :
    ∃ y, S.MemberSubset y B ∧ ∀ i, S.mem i k → Avoids_d (S := S) D K i y := by
  let I := pairing h.z
  let ρ := (((Definable.nilEnv B).push B).push D).push K
  let φ : BinarySchema 3 := {
    code := closedₛ selectionNext_m (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have read F y : φ.denote ρ F y ↔ Next_d I B D K F y :=
    readₛ selectionNext_sat_l I h.z.1 ((ρ.push F).push y) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  have step {i F} (ik : S.mem i k) (v : Path h.z B D K i F) :
      ∃ y, Row_d (S := S) B D K i y ∧
        ∀ j x, Rd_entry_d j x F → Through_d (S := S) K j x y := by
    obtain ⟨t,u,c⟩ := v.collect h.z h.fn (h.ord.mem ik)
    obtain ⟨y,b,g,l⟩ := h.diagonal s e u i
    refine ⟨y,⟨b,l⟩,?_⟩
    intro j x f
    exact through_trans (c _ _ f) (through_earlier (h.ord.mem ik) ((v.dom _).mpr ⟨_,f⟩) g)
  obtain ⟨F,f,r,l⟩ := Characteristics.Towers.build h.z h.hw h.ord (Row_d (S := S) B D K)
    (fun i _ x y => Through_d (S := S) K i x y) φ ρ read
    (fun _ _ m b c d => step m ⟨b.1,b.2,c,d⟩)
  have v : Path h.z B D K k F := ⟨f.1,f.2,r,l⟩
  obtain ⟨y,b,g⟩ := v.collect h.z h.fn h.ord
  refine ⟨y,b,?_⟩
  intro i ik
  obtain ⟨x,a⟩ := (v.dom _).mp ik
  exact avoid_transfer (v.row _ _ a).2 (g _ _ a)

end Coordinates
end Selection
end Arrays
end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end

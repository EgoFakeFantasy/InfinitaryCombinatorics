import Formalizations.CHBracket.SelectionCodes
import Formalizations.CHBracket.ArrayLevels
import Formalizations.CHBracket.ArrayHistories

/-!
# The space of specifications and its realizations

A realization uses the same domain and finite truncations as the
specification. Its full tails must satisfy every agreement imposed
by the input schedule.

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

set_predicate AtSize_d / selectionAtSize_m (w n s) in S :=
  ⟪n ∈ w ∧ selectionShort_sat_l(n,s)⟫

theorem specifications (Z : S.Models ZFC) (hw : S.IsOmega w) :
    ∃ W, Space_d (S := S) w W ∧ S.CardinalLessOrEqual (pairing Z) W w := by
  have zf' := ZFC.models_zf_l Z
  have kp' := ZF.modelsKP zf'
  obtain ⟨_,_,_,_,_,A,b⟩ := code_space Z w
  obtainₛ W,a := ⟪s ∈ A | selectionFiniteCode_sat_l(w,s)⟫
  have v : Space_d (S := S) w W := by
    refine fun s => (a _).trans ⟨And.right,fun d => ⟨?_,d⟩⟩
    obtain ⟨m,hm,f⟩ := d
    exact b.mem ((hw.isOrdinal kp').transitive.memberSubset hm) f
  let ρ := (Definable.nilEnv w).push w
  let φ : BinarySchema 1 := {
    code := closedₛ selectionAtSize_m (.bound 2) (.bound 1) .newest }
  have read n s : φ.denote ρ n s ↔ AtSize_d (S := S) w n s :=
    readₛ selectionAtSize_sat_l Z.1 ((ρ.push n).push s) (.bound 2) (.bound 1) .newest
  refine ⟨W,v,ZFC.countable_cover_l (pairing Z) Z hw φ ρ (J := w)
    (ZF.exists_inclusionInjection zf' _ (fun _ e => e)) ?_ ?_⟩
  · intro n hn D e
    obtain ⟨_,_,_,_,_,_,h⟩ := code_space Z n
    exact ZF.finite_countable_l _ zf' hw (ZF.finite_subset_l _ zf' (h.finite hw hn)
      fun _ m => h.mem (fun _ j => j) ((read _ _).mp ((e _).mp m).2).2)
  intro s m
  obtain ⟨n,hn,t⟩ := (v _).mp m
  exact ⟨n,hn,(read _ _).mpr ⟨hn,t⟩⟩

set_predicate Aligned_d / selectionAligned_m (k D K G) in S :=
  ⟪∀ x u y v, rd_entry0_sat_l(x,u,G) → rd_entry0_sat_l(y,v,G) →
    ∀ i ∈ k, arrayAgree_sat_l(D,i,x,y) → arrayAgree_sat_l(K,i,u,v)⟫

set_predicate Realization_d / selectionRealization_m (k D K s L) in S :=
  ⟪∃ l X F G, selectionCode_sat_l(s,l,X,F) ∧ fn0_sat_l(X,L,G) ∧ Aligned_d(k,D,K,G) ∧
    ∀ x a y, rd_entry0_sat_l(x,a,F) → rd_entry0_sat_l(x,y,G) → historyTrunc_sat_l(l,y,a)⟫

structure Specifications (k w D K B W P : S.Domain) : Prop where
  codes : Space_d (S := S) w W
  realize : ∀ s L, Rd_entry_d s L P ↔ S.mem s W ∧ (∀ y, S.mem y L → S.MemberSubset y B) ∧
    Realization_d (S := S) k D K s L

theorem patterns (Z : S.Models ZFC) (hw : S.IsOmega w) (k D K B : S.Domain) :
    ∃ W P, Specifications (S := S) k w D K B W P ∧ S.CardinalLessOrEqual (pairing Z) W w := by
  have zf' := ZFC.models_zf_l Z
  have kp' := ZF.modelsKP zf'
  obtain ⟨W,a,b⟩ := specifications Z hw
  obtainₛ Y,y := ⟪𝒫(B)⟫
  obtainₛ X,x := ⟪𝒫(Y)⟫
  obtain ⟨U,u⟩ := KP.kprod_exists_l kp' W X
  obtainₛ P,r := ⟪z ∈ U | ∃ s L, kpair0_sat_l(z,s,L) ∧ selectionRealization_sat_l(k,D,K,s,L)⟫
  have t : Table W X P (Realization_d (S := S) k D K) := cut_table kp' u r
  refine ⟨W,P,⟨a,?_⟩,b⟩
  intro s L
  exact (t.2 _ _).trans ⟨fun h =>
    ⟨h.1,fun _ m => (y _).mp ((x _).mp h.2.1 _ m),h.2.2⟩,
    fun h => ⟨h.1,(x _).mpr (fun _ m => (y _).mpr (h.2.1 _ m)),h.2.2⟩⟩

theorem retarget (Z : S.Models ZFC) (f : Fn0_d X Y G)
    (b : ∀ x y, Rd_entry_d x y G → S.mem y H) : Fn0_d X H G := by
  refine ⟨?_,?_,fun _ _ _ _ _ _ a d => fixed Z f a d⟩
  · intro p hp
    obtain ⟨x,m,y,_,e⟩ := f.1 _ hp
    exact ⟨x,m,y,b _ _ ⟨_,e,hp⟩,e⟩
  intro x m
  obtain ⟨y,_,e⟩ := f.2.1 _ m
  exact ⟨y,b _ _ e,e⟩

end Selection
end Arrays
end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end

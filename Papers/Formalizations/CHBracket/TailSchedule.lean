import Formalizations.CHBracket.TailChanges
import Formalizations.CHBracket.GradePatch
import Formalizations.CHBracket.StageDemand

/-!
# Schedules of finite tail protection

A schedule is an increasing relation on natural numbers and active tail
coordinates. Its zeroth row is empty. Each later row is internally finite.
All coordinates on which the condition changes are eventually included.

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

variable (I : kpair_convention_l.Interpretation S) in
set_predicate Schedule_d / tailSchedule_m (w E α A) in S using I :=
  ⟪(∀ z ∈ A, ∃ n ∈ w, ∃ i ∈ E, kpair0_sat_l(z,n,i) ∧ ¬ i ∈ α ∧ ∃ x ∈ n, x ∈ n) ∧
    (∀ n ∈ w, ∀ i ∈ E, rd_entry0_sat_l(n,i,A) →
      ∀ m ∈ w, n ∈ m → rd_entry0_sat_l(m,i,A)) ∧
    ∀ n ∈ w, ∃ X, finite_sat_l(w,X) ∧ ∀ i ∈ E, rd_entry0_sat_l(n,i,A) → i ∈ X⟫

set_predicate Tracks_d / tailTracks_m (k w B R L E α p A) in S :=
  ⟪∀ i ∈ E, ¬ i ∈ α → changeRow_sat_l(k,B,R,L,p,i) → ∃ n ∈ w, rd_entry0_sat_l(n,i,A)⟫

set_predicate Extends_d / tailExtends_m (w E n A C) in S :=
  ⟪A ⊆ C ∧ ∀ m ∈ w, ¬ n ∈ m → ∀ i ∈ E, rd_entry0_sat_l(m,i,C) → rd_entry0_sat_l(m,i,A)⟫

set_predicate Refines_d / tailRefines_m (k w B R L E N α G n p A q C) in S :=
  ⟪tailLe_sat_l(k,B,R,L,α,G,p,q) ∧ Extends_d(w,E,n,A,C) ∧
    ∀ i ∈ E, rd_entry0_sat_l(n,i,A) → tailKeep_sat_l(k,B,R,L,N,α,G,i,n,p,q)⟫

abbrev Schedule (g₀ : Grades π w) (A) :=
  Schedule_d (pairing π.z) w g₀.E τ.α A
abbrev Tracks (g₀ : Grades π w) (p A) :=
  Tracks_d (S := S) π.k w π.B π.R π.L g₀.E τ.α p A
abbrev Extends (g₀ : Grades π w) (n A C) := Extends_d (S := S) w g₀.E n A C
abbrev Refines (g₀ : Grades π w) (n p A q C) :=
  Refines_d (S := S) π.k w π.B π.R π.L g₀.E g₀.N τ.α τ.G n p A q C

theorem row_info (h : τ.Schedule g₀ A) (e : Rd_entry_d n i A) :
    S.mem n w ∧ g₀.Active i ∧ ¬ S.mem i τ.α ∧ ∃ x, S.mem x n := by
  obtain ⟨z,k,hz⟩ := e
  obtain ⟨m,u,j,v,l,t,x,mx,_⟩ := h.1 _ hz
  obtain ⟨rfl,rfl⟩ := kpair_injective_l _ k l
  exact ⟨u,v,t,x,mx⟩

theorem later (h : τ.Schedule g₀ A) (e : Rd_entry_d n i A) (hm : S.mem m w)
    (nm : S.mem n m) : Rd_entry_d m i A :=
  h.2.1 _ (τ.row_info h e).1 _ (τ.row_info h e).2.1 e _ hm nm

theorem row (h : τ.Schedule g₀ A) (hn : S.mem n w) :
    ∃ X, Finite_d (pairing π.z) w X ∧ ∀ i, S.mem i X ↔ Rd_entry_d n i A := by
  have zf' := ZFC.models_zf_l π.z
  obtain ⟨Y,f,t⟩ := h.2.2 _ hn
  obtainₛ X,x := ⟪i ∈ Y | rd_entry0_sat_l(n,i,A)⟫
  exact ⟨X,ZF.finite_subset_l _ zf' f (fun _ m => ((x _).mp m).1),
    fun i => (x _).trans ⟨And.right,fun e => ⟨t _ (τ.row_info h e).2.1 e,e⟩⟩⟩

theorem row_budget (hw : S.IsOmega w) (h : τ.Schedule g₀ A) (hn : S.mem n w) :
    ∃ C, g₀.Budget C ∧ g₀.BackOf τ.α C ∧ ∀ i m, Rd_entry_d i m C ↔
      Rd_entry_d n i A ∧ (S.mem m n ∨ m = n) ∧ ∃ x, S.mem x m := by
  obtain ⟨X,f,b⟩ := τ.row h hn
  obtain ⟨C,u,v,l⟩ := g₀.rectangle hw hn f
  refine ⟨C,⟨u,v⟩,fun _ ei _ _ k => τ.above ei
    (τ.row_info h ((b _).mp ((l _ _).mp k).2.1)).2.2.1,?_⟩
  intro i m
  exact (l _ _).trans ⟨fun t => ⟨(b _).mp t.2.1,t.2.2⟩,
    fun t => ⟨(τ.row_info h t.1).2.1,(b _).mpr t.1,t.2⟩⟩

end TailSystem
end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end

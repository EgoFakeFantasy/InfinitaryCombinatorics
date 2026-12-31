import Formalizations.CHBracket.SelectionComparisons
import Formalizations.CHBracket.ArrayBackward
import Formalizations.CHBracket.SelectionMovement
import Formalizations.CHBracket.SelectionVisibility

/-!
# Finite stages of the two-color pruning

A stage stores both graphs and a common output depth. A link to
each previous stage requires the corresponding output prefixes to
be preserved.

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

structure Input (w k D K : S.Domain) : Prop where
  fn : Fn0_d w k D
  used : ∀ {n i}, Rd_entry_d n i D → ∃ r, Rd_entry_d r i K

set_predicate Stage_d / selectionStage_m (w k α H K T D N H₀ n₀ s a b n z) in S :=
  ⟪∃ l ∈ w, ∃ X F G, selectionCode_sat_l(z,l,F,G) ∧
    (Formula.satisfies_extensionalEq_iff_eq(n,l) ∨ n ∈ l) ∧ n₀ ⊆ l ∧
    selectionLabels_sat_l(k,D,K,α,N,H₀,n₀,s,n,X,F,G) ∧
    selectionCompared_sat_l(k,D,K,α,H,T,a,b,l,F,G)⟫

set_predicate Preserved_d / selectionPreserved_m (n l F G J L) in S :=
  ⟪∀ x y u v, historyTrunc_sat_l(n,y,x) → selectionJoined_sat_l(F,G,x,u) →
    selectionJoined_sat_l(J,L,y,v) → selectionNear_sat_l(l,u,v)⟫

set_predicate Connect_d / selectionConnect_m (n m z t) in S :=
  ⟪n ∈ m ∧ ∀ l F G r J L, selectionCode_sat_l(z,l,F,G) → selectionCode_sat_l(t,r,J,L) →
    l ∈ r ∧ Preserved_d(n,l,F,G,J,L)⟫

theorem preserved_trans (Z : S.Models ZFC) (sm : S.MemberSubset j n) (sub : S.MemberSubset r l)
    (f : Labels_d (S := S) k D K α N H₀ n₀ s n X F G)
    (p : Preserved_d (S := S) j r U V F G) (q : Preserved_d (S := S) n l F G J L) :
    Preserved_d (S := S) j r U V J L := by
  intro x y u v t b c
  obtain ⟨z,e⟩ := truncate Z n y
  obtain ⟨w',h⟩ := joined Z f (trunc_sub e)
  exact near_trans (p _ _ _ _ (trunc_between sm e t) b h)
    (fun _ m => q _ _ _ _ e h c _ (sub _ m))

theorem move_stage (t : ReadingTree τ g₀ H p K T)
    (input : Input (S := S) w π.k D K) (pw : S.IsPowerSetOf N A)
    (r : RichSplits π.z w π.k τ.α D K A B C H₀ n₀ s a b)
    (hn : S.mem n w) (hl : S.mem l w) (sm : S.MemberSubset n₀ l)
    (f : Labels_d (S := S) π.k D K τ.α N H₀ n₀ s n X F G)
    (e : Rd_entry_d n i D) (m : S.Domain) :
    ∃ Y J L, Labels_d (S := S) π.k D K τ.α N H₀ n₀ s m Y J L ∧
      Movement (S := S) D K τ.α C a b n l i F G J L := by
  obtain ⟨r',u⟩ := input.used e
  have act := (coords π.z t.schedule.1 u).2
  rcases π.ord.compare_eq_l π.z.1 τ.cut (g₀.below act) with eq|ai|ia
  · subst i
    exact first_movement π.z pw r hn hl sm f e m
  · obtain ⟨j,jk,sc,_⟩ := g₀.next act
    exact tail_movement π.z pw r hn hl f e ai u jk sc m
  exact (t.schedule.2 _ _ u ia).elim

theorem advance_stage (t : ReadingTree τ g₀ H p K T) (sq : Square (S := S) τ.Q π.R W V)
    (part : Partition_d (S := S) d W V H) (c : Arrays.Represents (S := S) w τ.α H K T C)
    (input : Input (S := S) w π.k D K) (pw : S.IsPowerSetOf N A)
    (r : RichSplits π.z w π.k τ.α D K A B C H₀ n₀ s a b)
    (hm : S.mem m w) (sc : S.SuccessorOf m n)
    (f : Stage_d (S := S) w π.k τ.α H K T D N H₀ n₀ s a b n z) :
    ∃ y, Stage_d (S := S) w π.k τ.α H K T D N H₀ n₀ s a b m y ∧ Connect_d (S := S) n m z y := by
  obtain ⟨l,hl,X,F,G,u,nl,sm,v,h⟩ := f
  have hn := t.ordinal.transitive _ hm _ sc.predecessor_mem
  obtain ⟨i,_,e⟩ := input.fn.2.1 _ hn
  obtain ⟨Y,J,L,g,st⟩ := move_stage t input pw r hn hl sm v e m
  obtain ⟨l',hl',ll,see⟩ := visible_level t sq part c hl i a b hm g
  have h' := advance_compared t sq part hn sc hl' ll input.fn e v g st h see
  obtain ⟨y,q⟩ := code π.z l' J L
  have o := (t.ordinal.mem hl').transitive
  have nl' : S.mem n l' := nl.elim (fun j => j.symm ▸ ll) (fun j => o _ ll _ j)
  refine ⟨y,⟨l',hl',Y,J,L,q,next_below π.z t.ordinal hl' hm nl' sc,
    fun _ j => o _ ll _ (sm _ j),g,h'⟩,sc.predecessor_mem,?_⟩
  intro _ _ _ _ _ _ a' b'
  obtain ⟨rfl,rfl,rfl⟩ := code_unique u a'
  obtain ⟨rfl,rfl,rfl⟩ := code_unique q b'
  exact ⟨ll,fun _ _ _ _ t' e' h'' => st.close t' e' h''⟩

end Selection
end Arrays
end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end

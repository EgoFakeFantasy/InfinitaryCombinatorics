import Formalizations.CHBracket.ArraySeries

/-!
# Continuing a finite reading tree

At most one ticket applies at the next bit position. Choose its
coordinate before the finite product decisions at the new level.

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

namespace Series
variable (v₀ : Series τ g₀ H p U D m T)
include v₀

theorem choose_axis (ea : g₀.Active τ.α) (book : π.Book w U)
    (fair : Fair (S := S) w D) (n : S.Domain) :
    ∃ i, g₀.Active i ∧ ¬ S.mem i τ.α ∧ ∀ j J F, At_d (S := S) T j J F →
      S.mem j n → Work τ g₀ U D j J F n i := by
  by_cases c : ∃ j J F x k, At_d (S := S) T j J F ∧ S.mem j n ∧ Ticket_d (S := S) D j x k n
  · obtain ⟨j,J,F,x,k,a,_,b⟩ := c
    obtain ⟨i,ei,ia,h⟩ := fulfill ea book (v₀.layer a) x k
    refine ⟨i,ei,ia,?_⟩
    intro j' K G a' _ y l b'
    obtain ⟨rfl,rfl,rfl⟩ := fair.unique b b'
    obtain ⟨rfl,rfl⟩ := v₀.eq a a'
    exact h
  exact ⟨_,ea,KP.mem_irrefl_d (ZF.modelsKP (ZFC.models_zf_l π.z)) _,
    fun _ _ _ a l _ _ t => (c ⟨_,_,_,_,_,a,l,t⟩).elim⟩

theorem advance (hw : S.IsOmega w) (sq : Square (S := S) τ.Q π.R B V)
    (e : Partition_d (S := S) d B V H) (ea : g₀.Active τ.α) (book : π.Book w U)
    (fair : Fair (S := S) w D) (hm : S.mem m w) (sc : S.SuccessorOf m n) :
    ∃ y, Row τ g₀ H p m y ∧ ∀ j z, Rd_entry_d j z T → Link τ g₀ U D j m z y := by
  have kp' := ZF.modelsKP (ZFC.models_zf_l π.z)
  have on' := ((hw.isOrdinal kp').mem hm).mem sc.predecessor_mem
  obtain ⟨K,G,b⟩ := v₀.get sc.predecessor_mem
  obtain ⟨i,ei,ia,job⟩ := v₀.choose_axis ea book fair n
  have t := v₀.layer b
  obtain ⟨O,W,o,a,r⟩ := grow hw sq e t hm sc ei ia
  obtain ⟨y,u⟩ := (pairing π.z).total O W
  refine ⟨y,⟨O,W,u,o,fun emp => (emp _ sc.predecessor_mem).elim⟩,?_⟩
  intro j z l J F O' W' z' y'
  obtain ⟨rfl,rfl⟩ := kpair_injective_l _ u y'
  have v : At_d (S := S) T j J F := ⟨_,l,z'⟩
  rcases succ_mem π.z sc (v₀.index v) with jn|rfl
  · obtain ⟨s,g⟩ := v₀.between v b jn
    obtain ⟨_,_,tg⟩ := t.2.2
    obtain ⟨_,_,ow⟩ := o.2.2
    exact ⟨follows_trans on' jn t.1 tg o.1 ow s r,route_extend t.1 a g (job _ _ _ v)⟩
  obtain ⟨rfl,rfl⟩ := v₀.eq v b
  refine ⟨r,route_extend t.1 a ?_ (job _ _ _ v)⟩
  intro u un nu
  exact (KP.mem_irrefl_d kp' _ (on'.transitive _ un _ nu)).elim

theorem next (hw : S.IsOmega w) (sq : Square (S := S) τ.Q π.R B V)
    (e : Partition_d (S := S) d B V H) (ea : g₀.Active τ.α) (book : π.Book w U)
    (fair : Fair (S := S) w D) (hp : S.mem p τ.Q) (hm : S.mem m w) :
    ∃ y, Row τ g₀ H p m y ∧ ∀ j z, Rd_entry_d j z T → Link τ g₀ U D j m z y := by
  by_cases ne : ∃ j, S.mem j m
  · obtain ⟨n,_,sc⟩ := hw.exists_predecessor_of_mem_of_nonempty
      (ZFC.models_zf_l π.z) hm ne
    exact v₀.advance hw sq e ea book fair hm sc
  have o : ∀ z, ¬ S.mem z m := fun _ h => ne ⟨_,h⟩
  obtain ⟨F,h,u⟩ := start g₀ H hp o
  obtain ⟨y,l⟩ := (pairing π.z).total m F
  exact ⟨y,⟨m,F,l,h,fun _ => u⟩,fun _ _ b => (o _ ((v₀.dom _).mpr ⟨_,b⟩)).elim⟩

end Series
end Arrays
end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end

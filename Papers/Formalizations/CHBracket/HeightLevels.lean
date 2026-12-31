import Formalizations.CHBracket.MixedEscape
import Formalizations.CHBracket.ArrayStability

/-!
# Eventual height of all nodes in a reading tree

An internal induction counts visits to the first coordinate.
The offspring rule compares an arbitrary later level directly
to the level of that visit.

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

open Heights
variable {H₃ : S.Domain}

namespace ReadingTree
variable (v₀ : ReadingTree τ g₀ H p K T)
include v₀

set_predicate Reaches_d / arrayReaches_m (k w B R L T Y i j n) in S :=
  ⟪∃ l ∈ w, ∀ m ∈ w, l ∈ m → ∀ x q, arrayNode_sat_l(T,m,x,q) → ∀ t ∈ B,
    restrict_sat_l(k,B,R,L,j,q,t) → cell_sat_l(Y,i,n,t,t)⟫

abbrev Reaches (π : Filtration S) (w T Y i j n) :=
  Reaches_d (S := S) π.k w π.B π.R π.L T Y i j n

theorem reaches_zero (h₃ : Control τ g₀ j H₃)
    (emp : ∀ z, ¬ S.mem z n) : Reaches π w T H₃ τ.α j n := by
  obtain ⟨o,eo,ho⟩ := v₀.omega.1.1
  obtain rfl := empty_eq π.z emp eo
  obtain ⟨_,_,_,e⟩ := v₀.first _ ho
  exact ⟨_,ho,fun _ _ _ _ _ _ _ ht _ =>
    (h₃.rules _ (v₀.active e) _ ho _ ht).1 (fun a _ => emp a)⟩

theorem reaches_next (h₃ : Control τ g₀ j H₃) (hn : S.mem n w)
    (h : Reaches π w T H₃ τ.α j n) (sc : S.SuccessorOf n' n) :
    Reaches π w T H₃ τ.α j n' := by
  obtain ⟨l,hl,a⟩ := h
  obtain ⟨r,hr,lr,e⟩ := v₀.first _ hl
  obtain ⟨F,f⟩ := v₀.get hr
  have hn' := succ_nat π.z v₀.omega hn sc
  refine ⟨r,hr,?_⟩
  intro m _ rm x q node t ht qt
  obtain ⟨G,g,qx⟩ := node
  obtain ⟨z,⟨y,s,u,v,_,ys,hf,c⟩,qz⟩ := v₀.offspring f g rm e _ _ qx
  obtain ⟨b,d,a',sb,ud,va,pair,mu,mv⟩ := g₀.read_fork hf h₃.succ
  apply ((h₃.rules _ (v₀.active e) _ hn' _ ht).2 _ hn
    ((next_index π.z.1 (v₀.ordinal.mem hn')).mpr sc)).mpr
  refine ⟨b,sb.1.1,a _ hr lr y s ⟨F,f,ys⟩ _ sb.1.1 sb,d,ud.1.1,a',va.1.1,pair,?_⟩
  have hq := v₀.condition (n := m) (x := x) (q := q) ⟨G,g,qx⟩
  by_cases hx : S.mem r x
  · exact .inr (π.mono hq mv.1 (c.1 hx ▸ qz) qt va)
  exact .inl (π.mono hq mu.1 (c.2 hx ▸ qz) qt ud)


theorem reaches (h₃ : Control τ g₀ j H₃) (hn : S.mem n w) :
    Reaches π w T H₃ τ.α j n := by
  have zf' := ZFC.models_zf_l π.z
  let k := π.k
  let B := π.B
  let R := π.R
  let L := π.L
  let i := τ.α
  obtainₛ X,h := ⟪n ∈ w | arrayReaches_sat_l(k,w,B,R,L,T,H₃,i,j,n)⟫
  exact v₀.omega.induction (Reaches π w T H₃ τ.α j) ⟨_,h⟩ (fun _ e => v₀.reaches_zero h₃ e)
    (fun _ m e _ s => v₀.reaches_next h₃ m e s) _ hn

theorem avoid_node (h₃ : Control τ g₀ j H₃) (hq : S.mem q τ.Q) :
    ∃ l, S.mem l w ∧ ∀ m, S.mem m w → S.mem l m →
      ∀ x r, Node_d (S := S) T m x r → ∃ s, S.mem s τ.Q ∧ π.Le s q ∧ π.Apart s r := by
  obtain ⟨n,hn,avoid⟩ := h₃.escape _ hq
  obtain ⟨l,hl,a⟩ := v₀.reaches h₃ hn
  refine ⟨l,hl,?_⟩
  intro m hm lm x r node
  have hr := v₀.condition node
  obtain ⟨t,rt⟩ := π.cut (.inr h₃.index) hr
  obtain ⟨s,hs,sq,ap⟩ := avoid _ rt.1 (a _ hm lm _ _ node _ rt.1.1 rt)
  exact ⟨s,hs,sq,fun _ hy ys yr => ap _ hy ys (π.trans hy hr rt.1.1 yr rt.2.1)⟩

end ReadingTree
end Arrays
end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end

import Formalizations.CHBracket.ArrayCylinders

/-!
# One depth for finitely many decisions

All bounds are internal naturals. The witnesses need not have been
given as a function of the parameters.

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

set_predicate Below_d / selectionBelow_m (w n R Y D) in S :=
  ⟪D ⊆ Y → ∃ m ∈ w, n ∈ m ∧ ∀ y ∈ D, ∃ r ∈ m, rd_entry0_sat_l(y,r,R)⟫

theorem finite_depth (Z : S.Models ZFC) (hw : S.IsOmega w) (hn : S.mem n w)
    (fin : Finite_d (pairing Z) w Y) (h : ∀ y, S.mem y Y → ∃ r, S.mem r w ∧ Rd_entry_d y r R) :
    ∃ m, S.mem m w ∧ S.mem n m ∧ ∀ y, S.mem y Y → ∃ r, S.mem r m ∧ Rd_entry_d y r R := by
  let ρ := ((((Definable.nilEnv w).push w).push n).push R).push Y
  let φ : UnarySchema 4 := {
    code := closedₛ selectionBelow_m (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have read D : φ.denote ρ D ↔ Below_d (S := S) w n R Y D :=
    readₛ selectionBelow_sat_l Z.1 (ρ.push D) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  suffices u : φ.denote ρ Y from (read _).mp u (fun _ e => e)
  refine ZF.finite_ind_l (pairing Z) (ZFC.models_zf_l Z) hw φ ρ ?_ ?_ Y fin
  · intro E emp
    obtain ⟨m,s,b⟩ := hw.1.2 _ hn
    exact (read _).mpr fun _ => ⟨m,b,s.predecessor_mem,fun _ e => (emp _ e).elim⟩
  intro D y E _ ih add
  apply (read _).mpr
  intro sub
  obtain ⟨m,hm,_,c⟩ := (read D).mp ih fun _ b => sub _ ((add _).mpr (.inl b))
  obtain ⟨r,hr,v⟩ := h y (sub _ ((add _).mpr (.inr rfl)))
  obtain ⟨l,hl,nl,ml,rl⟩ := later_three Z hw hn hm hr
  refine ⟨l,hl,nl,?_⟩
  intro x hx
  rcases (add _).mp hx with d|rfl
  · obtain ⟨s,t,u⟩ := c _ d
    exact ⟨s,((hw.isOrdinal (ZF.modelsKP (ZFC.models_zf_l Z))).mem hl).transitive _ ml _ t,u⟩
  exact ⟨r,rl,v⟩

set_predicate AtColor_d / selectionAtColor_m (α H K T n x y a) in S :=
  ⟪∃ u v, historyTrunc_sat_l(n,x,u) ∧ historyTrunc_sat_l(n,y,v) ∧
    arrayDecision_sat_l(α,H,K,T,n,u,v,a)⟫

theorem extend_decision (t : ReadingTree τ g₀ H p K T) (sq : Square (S := S) τ.Q π.R B V)
    (part : Partition_d (S := S) d B V H) (hm : S.mem m w) (nm : S.mem n m)
    (e : AtColor_d (S := S) τ.α H K T n x y a) :
    AtColor_d (S := S) τ.α H K T m x y a := by
  obtain ⟨s,u,b,c,g⟩ := e
  obtain ⟨v,v'⟩ := truncate π.z m x
  obtain ⟨r,r'⟩ := truncate π.z m y
  obtain ⟨q,f⟩ := t.node hm (trunc_sub v')
  obtain ⟨z,l⟩ := t.node hm (trunc_sub r')
  have sub := (t.ordinal.mem hm).transitive.memberSubset nm
  have j := trunc_between sub v' b
  have i := trunc_between sub r' c
  exact ⟨v,r,v',r',diff_up j i g.1,q,z,f,l,t.subrectangle sq part g f l (.inr nm) (.inr nm) j i⟩

end Selection
end Arrays
end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end

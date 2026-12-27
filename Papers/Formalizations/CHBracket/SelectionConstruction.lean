import Formalizations.CHBracket.SelectionStages

/-!
# The internal sequence of address graphs

Build over the model's own natural numbers, using the internal
tower recursion. Each link records all the earlier prefix data.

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

theorem connect_trans (Z : S.Models ZFC) (o : S.IsOrdinal w)
    (f : Stage_d (S := S) w k α H K T D N H₀ n₀ s a b n z)
    (g : Stage_d (S := S) w k α H K T D N H₀ n₀ s a b m y)
    (jm : S.mem j m) (p : Connect_d (S := S) j n x z) (q : Connect_d (S := S) n m z y)
    (hn : S.mem n w) : Connect_d (S := S) j m x y := by
  obtain ⟨l,hl,X,F,G,u,_,_,f',_⟩ := f
  obtain ⟨r,hr,_,_,_,v,_⟩ := g
  refine ⟨jm,?_⟩
  intro t U V r' J L b' h
  obtain ⟨rfl,rfl,rfl⟩ := code_unique v h
  obtain ⟨tl,p'⟩ := p.2 _ _ _ _ _ _ b' u
  obtain ⟨lr,q'⟩ := q.2 _ _ _ _ _ _ u h
  exact ⟨(o.mem hr).transitive _ lr _ tl,preserved_trans Z ((o.mem hn).transitive.memberSubset p.1)
    ((o.mem hl).transitive.memberSubset tl) f' p' q'⟩

variable (I : kpair_convention_l.Interpretation S) in
set_predicate More_d / selectionMore_m (w k α H K T D N H₀ n₀ s a b R y) in S using I :=
  ⟪∃ m, Formula.satisfies_isDomain_iff(m,R) ∧
    selectionStage_sat_l(w,k,α,H,K,T,D,N,H₀,n₀,s,a,b,m,y) ∧
    ∀ n z, entry_sat_l(n,z,R) → selectionConnect_sat_l(n,m,z,y)⟫

structure Construction (Z : S.Models ZFC) (w k α H K T D N H₀ n₀ s a b m R : S.Domain) : Prop where
  fn : S.IsSetFunction (pairing Z) R
  dom : S.IsDomainOf (pairing Z) m R
  stage : ∀ n z, Rd_entry_d n z R → Stage_d (S := S) w k α H K T D N H₀ n₀ s a b n z
  link : ∀ n j z y, S.mem n j → Rd_entry_d n z R → Rd_entry_d j y R → Connect_d (S := S) n j z y

theorem Construction.next (t : ReadingTree τ g₀ H p K T) (sq : Square (S := S) τ.Q π.R W V)
    (part : Partition_d (S := S) d W V H) (c : Arrays.Represents (S := S) w τ.α H K T C)
    (input : Input (S := S) w π.k D K) (pw : S.IsPowerSetOf N A)
    (r : RichSplits π.z w π.k τ.α D K A B C H₀ n₀ s a b)
    (v₀ : Construction π.z w π.k τ.α H K T D N H₀ n₀ s a b m R) (hm : S.mem m w) :
    ∃ y, Stage_d (S := S) w π.k τ.α H K T D N H₀ n₀ s a b m y ∧
      ∀ j z, Rd_entry_d j z R → Connect_d (S := S) j m z y := by
  by_cases ne : ∃ j, S.mem j m
  · obtain ⟨n,hn,sc⟩ := t.omega.exists_predecessor_of_mem_of_nonempty
      (ZFC.models_zf_l π.z) hm ne
    obtain ⟨z,e⟩ := (v₀.dom _).mp sc.predecessor_mem
    have f := v₀.stage _ _ e
    obtain ⟨y,g,q⟩ := advance_stage t sq part c input pw r hm sc f
    refine ⟨y,g,?_⟩
    intro j x h
    have jm := (v₀.dom _).mpr ⟨x,h⟩
    rcases succ_mem π.z sc jm with jn|rfl
    · exact connect_trans π.z t.ordinal f g jm (v₀.link _ _ _ _ jn h e) q hn
    obtain rfl := v₀.fn.2 _ _ _ h e
    exact q
  have o : ∀ z, ¬ S.mem z m := fun _ h => ne ⟨_,h⟩
  obtain ⟨X,F,G,f⟩ := initial_labels π.z pw r m
  obtain ⟨y,u⟩ := code π.z n₀ F G
  have le : m = n₀ ∨ S.mem m n₀ := by
    rcases t.ordinal.compare_eq_l π.z.1 hm r.depth with v|v|v
    · exact .inl v
    · exact .inr v
    exact (o _ v).elim
  exact ⟨y,⟨n₀,r.depth,X,F,G,u,le,fun _ h => h,f,empty_compared π.z o f H T a b n₀⟩,
    fun _ _ e => (o _ ((v₀.dom _).mpr ⟨_,e⟩)).elim⟩

theorem construct (t : ReadingTree τ g₀ H p K T) (sq : Square (S := S) τ.Q π.R W V)
    (part : Partition_d (S := S) d W V H) (c : Arrays.Represents (S := S) w τ.α H K T C)
    (input : Input (S := S) w π.k D K) (pw : S.IsPowerSetOf N A)
    (r : RichSplits π.z w π.k τ.α D K A B C H₀ n₀ s a b) :
    ∃ R, Construction π.z w π.k τ.α H K T D N H₀ n₀ s a b w R := by
  let I₀ := pairing π.z
  let k := π.k
  let α := τ.α
  let ρ := (((((((((((((Definable.nilEnv w).push w).push k).push α).push H).push K).push T).push D).push N).push H₀).push n₀).push s).push a).push b
  let φ : BinarySchema 13 := {
    code := closedₛ selectionMore_m (.bound 14) (.bound 13) (.bound 12) (.bound 11) (.bound 10) (.bound 9) (.bound 8) (.bound 7) (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have read R y : φ.denote ρ R y ↔ More_d I₀ w k α H K T D N H₀ n₀ s a b R y :=
    readₛ selectionMore_sat_l I₀ π.z.1 ((ρ.push R).push y) (.bound 14) (.bound 13) (.bound 12) (.bound 11) (.bound 10) (.bound 9) (.bound 8) (.bound 7) (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain ⟨R,u,h,f⟩ := Characteristics.Towers.build π.z t.omega t.ordinal
    (Stage_d (S := S) w π.k τ.α H K T D N H₀ n₀ s a b) (Connect_d (S := S)) φ ρ read
    (fun _ _ hm v x y => Construction.next t sq part c input pw r ⟨v.1,v.2,x,y⟩ hm)
  exact ⟨R,u.1,u.2,h,f⟩

end Selection
end Arrays
end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end

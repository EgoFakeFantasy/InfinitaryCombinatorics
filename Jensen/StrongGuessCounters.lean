import StrongGuessTrial

/-! # A simultaneous choice of alleged counterexamples

Under the negation of the local conclusion, choose a target for
each capacity j, stage t and possible remaining set K. The graph
W is an internal set. Its index is the triple (j,t,K), so its
value remains fixed when reading earlier stages of the run.
-/

noncomputable section
namespace InfinitaryCombinatorics.Jensen.StrongGuessing
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Ideal
open InfinitaryCombinatorics.Jensen.Square
open Thinning InfinitaryCombinatorics.Jensen.System Width

universe u
variable {M : Structure.{u}}
variable {ω κ θ α β γ δ ξ η ζ ι τ σ μ ν ρ a b c d e f g h i j k l m n o p q r s t u v w x y z
  A B C D E F G H I J K L N P Q R S T U V W X Y Z' a' b' c' d' e' f' g' h' i' j' k' x' y' z' : M.Domain}
variable {Z : M.Models ZF}


variable (I : kpair_convention_l.Interpretation M) in
set_predicate Response_d / responseGuess_m (κ F H δ P T D) in M using I :=
  ⟪∃ z C A, rd_entry0_sat_l(z,δ,H) ∧ rd_entry0_sat_l(z,C,F) ∧ C ⊆ D ∧
    Mark_d(P,C,A) ∧ Oc_acc_d(A,z) ∧ Long_d(δ,A) ∧ Good_d(κ,P,C,T)⟫

variable (I : kpair_convention_l.Interpretation M) in
set_predicate Failed_d / failedGuess_m (κ θ F H δ V Q j t K T D) in M using I :=
  ⟪Target_d(κ,θ,T,D) ∧ ∃ P, Trial_d(κ,θ,V,Q,j,t,K,P) ∧ ¬ Response_d(κ,F,H,δ,P,T,D)⟫

variable (I : kpair_convention_l.Interpretation M) in
set_predicate FailurePair_d / failurePairGuess_m (κ θ F H δ V Q a b) in M using I :=
  ⟪∃ j t K T D, rd_triple0_sat_l(a,j,t,K) ∧ kpair0_sat_l(b,T,D) ∧
    Failed_d(κ,θ,F,H,δ,V,Q,j,t,K,T,D)⟫

set_predicate Test_d / testGuess_m (W j t K T D) in M :=
  ⟪∃ a b, rd_triple0_sat_l(a,j,t,K) ∧ kpair0_sat_l(b,T,D) ∧ rd_entry0_sat_l(a,b,W)⟫

structure Counters (Z : M.Models ZF) (κ θ F H δ V Q U W : M.Domain) : Prop where
  get : ∀ j t K, M.mem j κ → M.mem t κ → M.MemberSubset K U → ∃ T D, Test_d W j t K T D
  unique : ∀ {j t K T D X Y}, Test_d W j t K T D → Test_d W j t K X Y → T = X ∧ D = Y
  fail : ∀ {j t K T D}, Test_d W j t K T D → Failed_d (pairs Z) κ θ F H δ V Q j t K T D

theoremₛ counterexamples (ctx : Context Z ω κ θ) (V Q U : M.Domain)
    (no : ¬ ∃ P, Solves_d (pairs Z) κ θ F H δ P) :
    ∃ W, Counters Z κ θ F H δ V Q U W := by
  let I := pairs Z
  obtainₛ Y, pow := ⟪𝒫(U)⟫
  obtain ⟨X,box⟩ := box_exists Z κ κ Y
  let φ : BinarySchema 7 := {code := closedₛ failurePairGuess_m (.bound 8) (.bound 7) (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest}
  let ρ : Env M 7 := (⟨fun _ => κ,fun _ => κ⟩ : Env M 1)
    |>.push θ |>.push F |>.push H |>.push δ |>.push V |>.push Q
  have read a b : φ.denote ρ a b ↔ FailurePair_d I κ θ F H δ V Q a b :=
    readₛ failurePairGuess_sat_l I Z.1 ..
  have total (a) (m : M.mem a X) : ∃ b, φ.denote ρ a b := by
    obtain ⟨j,_,t,_,K,_,p⟩ := (box _).mp m
    obtain ⟨P,trial⟩ := trial_exists Z κ θ V Q j t K
    apply Classical.byContradiction
    intro n
    refine no ⟨P,?_⟩
    intro T D goal
    obtain ⟨b,k⟩ := I.total T D
    apply Classical.byContradiction
    intro bad
    exact n ⟨b,(read a b).mpr ⟨j,t,K,T,D,p,k,goal,P,trial,bad⟩⟩
  obtain ⟨_,W,g,pick⟩ := ZFC.collect_choice_l I ctx.choice φ ρ X total
  have data {a b} (e : Rd_entry_d a b W) := (read a b).mp (pick a b e)
  refine ⟨W,?_,?_,?_⟩
  · intro j t K jk tk ku
    obtain ⟨a,p⟩ := triple Z j t K
    obtain ⟨b,_,e⟩ := g.2.2 a ((box _).mpr ⟨j,jk,t,tk,K,(pow _).mpr ku,p⟩)
    obtain ⟨_,_,_,T,D,_,k,_⟩ := data e
    exact ⟨T,D,a,b,p,k,e⟩
  · rintro j t K T D A B ⟨a,b,p,k,e⟩ ⟨v,w,q,l,h⟩
    obtain rfl := pn_triple_unique_l Z.1 p q
    obtain rfl := g.1.2 _ _ _ e h
    exact kpair_injective_l M k l
  rintro j t K T D ⟨a,b,p,k,e⟩
  obtain ⟨_,_,_,_,_,q,l,h⟩ := data e
  obtain ⟨rfl,rfl,rfl⟩ := pc_triple_inj_l p q
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M k l
  exact h

end InfinitaryCombinatorics.Jensen.StrongGuessing

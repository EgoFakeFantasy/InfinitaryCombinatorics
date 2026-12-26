import StrongGuessCounters

/-! # One internal exclusion run for each capacity

The graph G will contain a full table F of remaining sets for
each j < κ. Its t-th row K is the intersection of all earlier
correctness tests at this j. Every test reads the counterexample
indexed by the remaining set at its own stage.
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


set_predicate Rule_d / ruleGuess_m (κ θ U Q W j R) in M :=
  ⟪∀ t ∈ κ, ∀ K, K ⊆ U → ∀ T D, Test_d(W,j,t,K,T,D) → ∀ a ∈ U,
    (Keep_d(R,t,K,a) ↔ Correct_d(κ,θ,Q,j,t,T,a))⟫

set_predicate Diagonal_d / diagonalGuess_m (κ θ U Q W j F) in M :=
  ⟪(∀ i ∈ κ, ∃ A, rd_entry0_sat_l(i,A,F)) ∧
    (∀ i A, rd_entry0_sat_l(i,A,F) → i ∈ κ) ∧
    (∀ i A B, rd_entry0_sat_l(i,A,F) → rd_entry0_sat_l(i,B,F) →
      Formula.satisfies_extensionalEq_iff_eq(A,B)) ∧
    ∃ R, Rule_d(κ,θ,U,Q,W,j,R) ∧ ∀ i A, rd_entry0_sat_l(i,A,F) → ∀ a,
      (a ∈ A ↔ a ∈ U ∧ ∀ t K, t ∈ i → rd_entry0_sat_l(t,K,F) → Keep_d(R,t,K,a))⟫

theoremₛ Counters.rule (counter : Counters Z κ θ F H δ V Q U W) (j : M.Domain) :
    ∃ R, Rule_d κ θ U Q W j R := by
  let I := pairs Z
  obtainₛ Y, pow := ⟪𝒫(U)⟫
  obtainₛ X, x := ⟪κ × Y⟫ using I
  obtainₛ B, b := ⟪X × U⟫ using I
  obtainₛ R, read := ⟪p ∈ B | ∃ q a t K T D, kpair0_sat_l(p,q,a) ∧
    kpair0_sat_l(q,t,K) ∧ Test_d(W,j,t,K,T,D) ∧ Correct_d(κ,θ,Q,j,t,T,a)⟫
  refine ⟨R,?_⟩
  intro t tk K ku T D test a au
  constructor
  · rintro ⟨q,k,p,h,m⟩
    obtain ⟨_,_,_,_,_,_,_,d,e,u,v⟩ := (read p).mp m
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M h d
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M k e
    obtain ⟨rfl,rfl⟩ := counter.unique test u
    exact v
  intro v
  obtain ⟨q,k⟩ := I.total t K
  obtain ⟨p,h⟩ := I.total q a
  have qx := (x q).mpr ⟨t,tk,K,(pow _).mpr ku,k⟩
  exact ⟨q,k,p,h,(read p).mpr ⟨(b p).mpr ⟨q,qx,a,au,h⟩,q,a,t,K,T,D,h,k,test,v⟩⟩

structure Program (Z : M.Models ZF) (κ θ U Q W G : M.Domain) : Prop extends Table κ G where
  read : ∀ {j F}, Rd_entry_d j F G → ∃ R, Rule_d κ θ U Q W j R ∧ Run Z κ U R F

theoremₛ program (ctx : Context Z ω κ θ) (counter : Counters Z κ θ F H δ V Q U W) :
    ∃ G, Program Z κ θ U Q W G := by
  let I := pairs Z
  let φ : BinarySchema 5 := {code := closedₛ diagonalGuess_m (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest}
  let ρ : Env M 5 := (⟨fun _ => κ,fun _ => κ⟩ : Env M 1) |>.push θ |>.push U |>.push Q |>.push W
  have read j Y : φ.denote ρ j Y ↔ Diagonal_d κ θ U Q W j Y := readₛ diagonalGuess_sat_l Z.1 ..
  have total (j) (_ : M.mem j κ) : ∃ Y, φ.denote ρ j Y := by
    obtain ⟨R,r⟩ := counter.rule j
    obtain ⟨Y,run⟩ := run_exists Z ctx.choice ctx.kc.1 U R
    exact ⟨Y,(read _ _).mpr ⟨run.get,fun _ _ e => run.key e,fun _ _ _ e h => run.unique e h,
      R,r,fun _ _ e => run.read e⟩⟩
  obtain ⟨_,G,g,pick⟩ := ZFC.collect_choice_l I ctx.choice φ ρ κ total
  refine ⟨G,table_of_function Z g,?_⟩
  intro j Y e
  obtain ⟨a,b,c,R,r,k⟩ := (read _ _).mp (pick j Y e)
  exact ⟨R,r,⟨a,fun h => b _ _ h,fun h l => c _ _ _ h l⟩,fun h => k _ _ h⟩

set_predicate Scheduled_d / scheduledGuess_m (W G j t T D) in M :=
  ⟪∃ Y K, rd_entry0_sat_l(j,Y,G) ∧ rd_entry0_sat_l(t,K,Y) ∧ Test_d(W,j,t,K,T,D)⟫

theoremₛ Program.test (pr : Program Z κ θ U Q W G)
    (counter : Counters Z κ θ F H δ V Q U W) (jk : M.mem j κ) (tk : M.mem t κ) :
    ∃ T D, Scheduled_d W G j t T D := by
  obtain ⟨Y,e⟩ := pr.get j jk
  obtain ⟨_,_,run⟩ := pr.read e
  obtain ⟨K,k⟩ := run.get t tk
  obtain ⟨T,D,b⟩ := counter.get j t K jk tk (run.sub k)
  exact ⟨T,D,Y,K,e,k,b⟩

theoremₛ Program.fixed (pr : Program Z κ θ U Q W G)
    (counter : Counters Z κ θ F H δ V Q U W)
    (s : Scheduled_d W G j t T D) (u : Scheduled_d W G j t X Y) : T = X ∧ D = Y := by
  obtain ⟨A,B,e,k,a⟩ := s
  obtain ⟨C,E,f,h,b⟩ := u
  obtain rfl := pr.unique e f
  obtain ⟨_,_,run⟩ := pr.read e
  obtain rfl := run.unique k h
  exact counter.unique a b

theoremₛ Counters.target (counter : Counters Z κ θ F H δ V Q U W)
    (s : Scheduled_d W G j t T D) : Target_d κ θ T D := by
  obtain ⟨_,_,_,_,b⟩ := s
  exact (counter.fail b).1

end InfinitaryCombinatorics.Jensen.StrongGuessing

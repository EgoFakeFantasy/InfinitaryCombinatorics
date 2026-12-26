import StrongGuessAssemble
import MorassSelect

/-! # Successive exclusions inside the model

A test on a stage and a set is an arbitrary internal relation.
Recursion forms intersections of earlier tests inside U. Choosing
a point removed at every stage would inject κ into the small set.
Nothing requires external well-foundedness of κ.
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


open InfinitaryCombinatorics.Jensen.Morass (Few_d select_sequence)

set_predicate Keep_d / keepGuess_m (R i B x) in M :=
  ⟪∃ p, kpair0_sat_l(p,i,B) ∧ rd_entry0_sat_l(p,x,R)⟫

set_predicate Meet_d / meetGuess_m (U R H A) in M :=
  ⟪∀ x, x ∈ A ↔ x ∈ U ∧ ∀ i B, rd_entry0_sat_l(i,B,H) → Keep_d(R,i,B,x)⟫

set_predicate Drop_d / dropGuess_m (R F i x) in M :=
  ⟪∃ B, rd_entry0_sat_l(i,B,F) ∧ x ∈ B ∧ ¬ Keep_d(R,i,B,x)⟫

structure Run (Z : M.Models ZF) (κ U R F : M.Domain) : Prop extends Table κ F where
  read : ∀ {i A}, Rd_entry_d i A F → ∀ x, M.mem x A ↔ M.mem x U ∧
    ∀ j B, M.mem j i → Rd_entry_d j B F → Keep_d R j B x

theoremₛ run_exists (Z : M.Models ZF) (choice : M.Models ZFC)
    (o : M.IsOrdinal κ) (U R : M.Domain) : ∃ F, Run Z κ U R F := by
  let I := pairs Z
  obtainₛ V, pow := ⟪𝒫(U)⟫
  let φ : BinarySchema 2 := {code := closedₛ meetGuess_m (.bound 2) (.bound 3) (.bound 1) .newest}
  let ρ : Env M 2 := ⟨Fin.cases U (fun _ => R),fun _ => U⟩
  have read H A : φ.denote ρ H A ↔ Meet_d U R H A := readₛ meetGuess_sat_l Z.1 ..
  have total (H) : ∃ A, M.mem A V ∧ φ.denote ρ H A := by
    obtainₛ A, r := ⟪x ∈ U | ∀ i B, rd_entry0_sat_l(i,B,H) → Keep_d(R,i,B,x)⟫
    exact ⟨A,(pow _).mpr (fun x m => ((r x).mp m).1),(read _ _).mpr r⟩
  obtain ⟨F,fn,step⟩ := select_sequence Z choice φ ρ o total
  refine ⟨F,table_of_function Z fn,?_⟩
  intro i A e x
  obtain ⟨H,g,k⟩ := step i A e
  exact ((read H A).mp k x).trans ⟨fun ⟨m,h⟩ =>
    ⟨m,fun j B l a => h j B ((g.2 j B).mpr ⟨l,a⟩)⟩,fun ⟨m,h⟩ =>
    ⟨m,fun j B d => h j B ((g.2 j B).mp d).1 ((g.2 j B).mp d).2⟩⟩

theoremₛ Run.sub (p : Run Z κ U R F) (e : Rd_entry_d i A F) :
    M.MemberSubset A U := fun x k => ((p.read e x).mp k).1

theoremₛ Run.stable (p : Run Z κ U R F) (choice : M.Models ZFC)
    (kc : M.IsCardinal (pairs Z) κ) (small : Few_d (pairs Z) κ C) :
    ∃ i B, Rd_entry_d i B F ∧ ∀ x, M.mem x C → M.mem x B → Keep_d R i B x := by
  let I := pairs Z
  let φ : BinarySchema 2 := {code := closedₛ dropGuess_m (.bound 2) (.bound 3) (.bound 1) .newest}
  let ρ : Env M 2 := ⟨Fin.cases R (fun _ => F),fun _ => R⟩
  have read i x : φ.denote ρ i x ↔ Drop_d R F i x := readₛ dropGuess_sat_l Z.1 ..
  apply Classical.byContradiction
  intro fail
  have total (i) (m : M.mem i κ) : ∃ x, M.mem x C ∧ φ.denote ρ i x := by
    obtain ⟨B,e⟩ := p.get i m
    apply Classical.byContradiction
    intro n
    exact fail ⟨i,B,e,fun x a b => Classical.byContradiction fun h =>
      n ⟨x,a,(read _ _).mpr ⟨B,e,b,h⟩⟩⟩
  obtain ⟨G,fn,sel⟩ := ZFC.uniformize_formula_l I choice φ ρ total
  have diff {i j x} (l : M.mem i j) (e : Rd_entry_d i x G) (g : Rd_entry_d j x G) : False := by
    obtain ⟨A,a,_,h⟩ := (read _ _).mp (sel _ _ e)
    obtain ⟨B,b,m,_⟩ := (read _ _).mp (sel _ _ g)
    exact h (((p.read b x).mp m).2 _ _ l a)
  apply small.strict kc
  refine ⟨G,fn,?_⟩
  intro i j x e g
  rcases kc.1.compare_eq_l Z.1 (fn.input_mem_of_pairMember e) (fn.input_mem_of_pairMember g)
    with a|l|l
  · exact a
  · exact (diff l e g).elim
  exact (diff l g e).elim

end InfinitaryCombinatorics.Jensen.StrongGuessing

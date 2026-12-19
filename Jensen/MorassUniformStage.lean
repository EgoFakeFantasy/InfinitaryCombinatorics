import MorassGreatestSource
import MorassHullClub

/-! # Small families of stage requirements

A family indexed by a set of size less than κ has a common stage
for every upward-closed requirement which is eventually met.
All the choices, including the range of their graph, are internal.
-/

noncomputable section
namespace InfinitaryCombinatorics.Jensen.Morass
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Ideal
open Thinning InfinitaryCombinatorics.Jensen.System Width
open InfinitaryCombinatorics.Jensen.Square InfinitaryCombinatorics.Jensen.Fine

universe u
variable {M : Structure.{u}}
variable {ω κ θ α β γ δ ξ η ζ ι τ σ μ ν a b c d e f g h i j k l m n o p q r s t u v w x y z
  A B C D E F G H I J K L N P Q R S T U V W X Y Z' a' b' c' d' e' f' g' h' i' j' k' x' y' z' : M.Domain}
variable {Z : M.Models ZF}

theoremₛ Base.common_stage (base : Base Z ω κ) {n : Nat} (φ : BinarySchema n) (ρ : Env M n)
    {Q : M.Domain → M.Domain → Prop} (read : ∀ x i, φ.denote ρ x i ↔ Q x i)
    (small : Few_d (pairs Z) κ A)
    (each : ∀ x, M.mem x A → ∃ i, M.mem i κ ∧ Q x i)
    (mono : ∀ x, M.mem x A → ∀ i, M.mem i κ → ∀ j, M.mem j κ → M.mem i j → Q x i → Q x j) :
    ∃ j, M.mem j κ ∧ ∀ x, M.mem x A → Q x j := by
  let I := pairs Z
  obtain ⟨F,f,spec⟩ := ZFC.uniformize_formula_l I base.choice φ ρ (X := A) (Y := κ)
    (fun x m => (each x m).imp fun i h => ⟨h.1,(read x i).mpr h.2⟩)
  obtainₛ R, ran := ⟪ranₛ(F)⟫ using I
  have fn : M.IsSetFunctionFromTo I F A R := ⟨f.1,f.2.1,fun x m =>
    (f.2.2 _ m).imp fun _ p => ⟨(ran _).mpr ⟨x,p.2⟩,p.2⟩⟩
  have onto : M.IsSetSurjectiveOnto I F A R := fun _ m =>
    ((ran _).mp m).imp fun _ e => ⟨f.input_mem_of_pairMember e,e⟩
  obtain ⟨j,jk,b⟩ := base.bounded (small.subsize (ZFC.surjection_bound_l I base.choice fn onto))
  refine ⟨j,jk,?_⟩
  intro x m
  obtain ⟨i,ik,e⟩ := f.2.2 _ m
  exact mono x m i ik j jk (b i ik ((ran _).mpr ⟨x,e⟩)) ((read x i).mp (spec x i e))

theoremₛ ReflectedBounds_d.full (Z : M.Models ZF) (ord : Order W s)
    (lim : M.IsLimitOrdinal β) (bu : M.MemberSubset β U)
    (ne : ∃ e, M.mem e s) (prior : Prior_d (pairs Z) ω U B W s β) :
    ReflectedBounds_d (pairs Z) ω B W s β U := by
  intro q fq qu z zb _ r req
  have old : Earlier_d W s r := by
    rcases req with a|⟨e,es,_,h⟩
    · obtain ⟨e,es⟩ := ne
      exact ⟨⟨fun t m => (a t m).elim,fun t m => (a t m).elim⟩,e,es,a e⟩
    exact h.earlier ord es
  obtain ⟨a,ab,za⟩ := lim.2.2 z zb
  obtain ⟨b,bb,sub,g⟩ := prior r old q fq qu a ab
  exact ⟨b,bb,sub _ za,bu _ bb,g⟩

theoremₛ Base.stage_of_table (base : Base Z ω κ)
    {Q : M.Domain → M.Domain → Prop} (un : M.IsUnionOfTwo T A κ)
    (read : ∀ x i, Rd_entry_d x i R ↔ M.mem x T ∧ M.mem i T ∧ Q x i)
    (small : Few_d (pairs Z) κ A)
    (each : ∀ x, M.mem x A → ∃ i, M.mem i κ ∧ Q x i)
    (mono : ∀ x, M.mem x A → ∀ i, M.mem i κ → ∀ j, M.mem j κ → M.mem i j → Q x i → Q x j) :
    ∃ j, M.mem j κ ∧ ∀ x, M.mem x A → Q x j := by
  let ρ : Env M 1 := ⟨fun _ => R,fun _ => R⟩
  let φ : BinarySchema 1 := {code :=
    closedₛ (rd_entry0_m (.bound 1) .newest (.bound 2))}
  have val x i : φ.denote ρ x i ↔ Rd_entry_d x i R := readₛ rd_entry0_sat_l Z.1 ..
  have put {x i} (m : M.mem x A) (k : M.mem i κ) (q : Q x i) :=
    (read x i).mpr ⟨(un _).mpr (.inl m),(un _).mpr (.inr k),q⟩
  obtain ⟨j,jk,h⟩ := base.common_stage φ ρ val small
    (fun x m => (each x m).imp fun _ v => ⟨v.1,put m v.1 v.2⟩)
    (fun x m i k j l ij a => put m l (mono x m i k j l ij ((read _ _).mp a).2.2))
  exact ⟨j,jk,fun x m => ((read _ _).mp (h x m)).2.2⟩

end InfinitaryCombinatorics.Jensen.Morass

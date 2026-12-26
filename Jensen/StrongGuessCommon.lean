import StrongGuessRuns

/-! # Common club of the scheduled counterexamples

There are only κ stages at each of κ capacities. Intersect their
club parts in two steps, each using the internal intersection
theorem at the regular height θ.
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


set_predicate Common_d / commonGuess_m (κ θ W G j E) in M :=
  ⟪Oc_club_d(θ,E) ∧ ∀ t ∈ κ, ∀ T D, Scheduled_d(W,G,j,t,T,D) → E ⊆ D⟫

theoremₛ Program.common_at (pr : Program Z κ θ U Q W G)
    (ctx : Context Z ω κ θ) (counter : Counters Z κ θ F H δ V Q U W)
    (m : M.mem j κ) : ∃ E, Common_d κ θ W G j E := by
  let I := pairs Z
  obtainₛ Y, pow := ⟪𝒫(θ)⟫
  obtainₛ (point) R, fn, read := ⟪t ∈ κ ↦ D ∈ Y | ∃ T, Scheduled_d(W,G,j,t,T,D)⟫ using I
  case value =>
    intro t k
    obtain ⟨T,D,s⟩ := pr.test counter m k
    exact ⟨D,(pow _).mpr (counter.target s).2.2.1.1,⟨T,s⟩,fun _ ⟨_,p⟩ => (pr.fixed counter s p).2⟩
  obtain ⟨E,e,u⟩ := ctx.inter ctx.kt fn (fun t D b => by
    obtain ⟨_,s⟩ := ((read t D).mp b).2
    exact (counter.target s).2.2)
  exact ⟨E,e,fun t k T D s x h => ((u x).mp h).2 t D ((read _ _).mpr ⟨k,T,s⟩)⟩

theoremₛ Program.common (pr : Program Z κ θ U Q W G)
    (ctx : Context Z ω κ θ) (counter : Counters Z κ θ F H δ V Q U W) :
    ∃ E, Oc_club_d θ E ∧ ∀ j t T D, M.mem j κ → M.mem t κ →
      Scheduled_d W G j t T D → M.MemberSubset E D := by
  let I := pairs Z
  let φ : BinarySchema 4 := {code := closedₛ commonGuess_m (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest}
  let ρ : Env M 4 := (⟨fun _ => κ,fun _ => κ⟩ : Env M 1) |>.push θ |>.push W |>.push G
  have read j B : φ.denote ρ j B ↔ Common_d κ θ W G j B := readₛ commonGuess_sat_l Z.1 ..
  obtain ⟨_,R,fn,h⟩ := ZFC.collect_choice_l I ctx.choice φ ρ κ (fun j k =>
    (pr.common_at ctx counter k).imp fun _ t => (read _ _).mpr t)
  have get {j B} (e : Rd_entry_d j B R) := (read _ _).mp (h _ _ e)
  obtain ⟨E,e,u⟩ := ctx.inter ctx.kt fn (fun _ _ b => (get b).1)
  refine ⟨E,e,?_⟩
  intro j t T D m k s x l
  obtain ⟨_,_,a⟩ := fn.2.2 _ m
  exact (get a).2 _ k _ _ s x (((u _).mp l).2 _ _ a)

end InfinitaryCombinatorics.Jensen.StrongGuessing

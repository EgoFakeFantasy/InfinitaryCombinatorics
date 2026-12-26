import StrongGuessPieces

/-! # Combining all local solutions

The internal collection and choice axioms select a trial on every
piece. The table is fixed before the target is supplied. Refining
the whole square leaves the single graph used by the conclusion.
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
set_predicate Legal_d / legalGuess_m (κ θ F H i P) in M using I :=
  ⟪Captures_d(κ,θ,F,H,i) → Solves_d(κ,θ,F,H,i,P)⟫

theoremₛ choose_trials (Z : M.Models ZF) (choice : M.Models ZFC)
    (localize : ∀ i, M.mem i κ → Captures_d (pairs Z) κ θ F H i →
      ∃ P, Solves_d (pairs Z) κ θ F H i P) :
    ∃ U R, M.IsSetFunctionFromTo (pairs Z) R κ U ∧
      ∀ i P, Rd_entry_d i P R → Legal_d (pairs Z) κ θ F H i P := by
  let I := pairs Z
  let φ : BinarySchema 4 := {code := closedₛ legalGuess_m (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 1) .newest}
  let ρ : Env M 4 := ⟨Fin.cases κ (Fin.cases θ (Fin.cases F (fun _ => H))),fun _ => κ⟩
  have read i P : φ.denote ρ i P ↔ Legal_d I κ θ F H i P :=
    readₛ legalGuess_sat_l I Z.1 ..
  have total (i) (ik : M.mem i κ) : ∃ P, φ.denote ρ i P := by
    by_cases h : Captures_d I κ θ F H i
    · obtain ⟨P,p⟩ := localize i ik h
      exact ⟨P,(read _ _).mpr (fun _ => p)⟩
    exact ⟨κ,(read _ _).mpr (fun v => (h v).elim)⟩
  obtain ⟨U,R,fn,k⟩ := ZFC.collect_choice_l I choice φ ρ κ total
  exact ⟨U,R,fn,fun i P e => (read i P).mp (k i P e)⟩

theoremₛ Split.assemble (p : Split Z κ θ S F H) (choice : M.Models ZFC)
    (localize : ∀ i, M.mem i κ → Captures_d (pairs Z) κ θ F H i →
      ∃ P, Solves_d (pairs Z) κ θ F H i P) : Exists_d (pairs Z) κ θ := by
  obtain ⟨_,_,fn,legal⟩ := choose_trials Z choice localize
  obtain ⟨_,trials,pick⟩ := stable_composition Z p.stable p.labels fn
  obtain ⟨_,marks,get⟩ := mark_table p.rows trials
  obtain ⟨_,cut,kept⟩ := trim_graph p.rows marks
  obtain ⟨_,rows,move⟩ := move_table p.rows trials marks cut kept
  apply realizes_of_long Z rows.height rows.ranked
  intro T E target δ k _
  obtain ⟨i,ik,le,h⟩ := p.cofinal _ k
  obtain ⟨P,_,a⟩ := fn.2.2 i ik
  obtain ⟨z,C,A,u,e,inc,m,co,long,good⟩ := legal i P a h T E target
  have v := pick _ _ _ u a
  have zs := p.rows.key e
  obtain ⟨B,b⟩ := marks.get z zs
  obtain rfl := m.unique Z (get _ _ _ _ e v b)
  obtain ⟨D,d⟩ := kept.get z zs
  obtain ⟨V,t⟩ := rows.get z zs
  have r := cut.read e b d
  obtain ⟨τ,s,rank,hits,short⟩ := (move _ _ _ _ _ e v d t).hits Z
    (p.rows.ord e) (p.rows.club e).1.1 (kept.club d) (kept.short d) p.rows.index
    m r co good inc
  have sub : M.MemberSubset A z := fun _ x => (p.rows.club e).1.1 _ (marks.sub e b _ x)
  exact ⟨z,V,τ,s,p.rows.bound e,p.rows.lim e,t,rank,hits,
    fun _ x => long.le (p.rows.ord e) sub rank.1 short _ (le _ x)⟩

end InfinitaryCombinatorics.Jensen.StrongGuessing

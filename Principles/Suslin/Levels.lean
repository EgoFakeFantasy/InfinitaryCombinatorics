import Diamond
import Tree
import YesMetaZFC.SetTheory.Ideal.ClubIntersection

/-! Level i consists of the pairs (i,n) for n in omega. A row r at i
assigns to each n the set of strict predecessors of (i,n). -/

namespace InfinitaryCombinatorics.Suslin

open YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.Internal YesMetaZFC.Model.Forcing.Internal
open YesMetaZFC.SetTheory.Pmax.Prep
universe u
open YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Ideal
open InfinitaryCombinatorics.Jensen


section
variable (M : Structure.{u})

set_predicate Lev[M] / lev_m (ω x i) in M :=
  ⟪∃ n ∈ ω, kpair_sat_l(x, i, n)⟫

set_predicate Earlier[M] / earlier_m (ω i B) in M :=
  ⟪∀ x, x ∈ B ↔ ∃ j ∈ i, Lev(ω, x, j)⟫

set_predicate Extends[M] / extends_m (F x y) in M :=
  ⟪Formula.satisfies_extensionalEq_iff_eq(x, y) ∨
    ∃ i n r a, kpair_sat_l(x, i, n) ∧ entry_sat_l(i, r, F) ∧ entry_sat_l(n, a, r) ∧ y ∈ a⟫

set_predicate Hit[M] / hit_m (E D i x) in M :=
  ⟪∃ t c, entry_sat_l(i, t, D) ∧ entry_sat_l(x, c, E) ∧ c ∈ t⟫

set_predicate Required[M] / required_m (E D F i B) in M :=
  ⟪∀ p ∈ B, ∃ q ∈ B, Extends(F, q, p) ∧ Hit(E, D, i, q)⟫

set_predicate Path[M] / path_m (ω E D F i B a) in M :=
  ⟪(∀ x ∈ a, x ∈ B) ∧
    (∀ j ∈ i, ∃ x ∈ a, Lev(ω, x, j)) ∧
    (∀ x ∈ a, ∀ y ∈ a, Extends(F, x, y) ∨ Extends(F, y, x)) ∧
    (∀ x ∈ a, ∀ y ∈ B, Extends(F, x, y) → y ∈ a) ∧
    (Required(E, D, F, i, B) → (∃ p, p ∈ B) → ∃ x ∈ a, Hit(E, D, i, x))⟫

set_predicate LevelRule[M] / levelRule_m (ω E D F i B r) in M :=
  ⟪(∀ n ∈ ω, ∃ a, entry_sat_l(n, a, r) ∧ Path(ω, E, D, F, i, B, a) ∧
       (∀ b, entry_sat_l(n, b, r) → Formula.satisfies_extensionalEq_iff_eq(b, a))) ∧
    (∀ x ∈ B, ∃ m ∈ ω, ∃ n ∈ ω, ¬ Formula.satisfies_extensionalEq_iff_eq(m, n) ∧
       ∃ a b, entry_sat_l(m, a, r) ∧ entry_sat_l(n, b, r) ∧ x ∈ a ∧ x ∈ b)⟫

set_predicate Proposal[M] / proposal_m (ω κ E D F r) in M :=
  ⟪∃ i ∈ κ, (∀ j, j ∈ i ↔ ∃ t, entry_sat_l(j, t, F)) ∧
    ∃ B, Earlier(ω, i, B) ∧ LevelRule(ω, E, D, F, i, B, r)⟫

set_predicate Candidates[M] / candidates_m (ω κ E D L F A) in M :=
  ⟪∀ r, r ∈ A ↔ (r ∈ L ∧ Proposal(ω, κ, E, D, F, r))⟫

set_predicate ChooseRow[M] / chooseRow_m (ω κ E D L G F r) in M :=
  ⟪∃ A, Candidates(ω, κ, E, D, L, F, A) ∧
    ((r ∈ A ∧ entry_sat_l(A, r, G)) ∨
      ((∀ x, ¬ (x ∈ A)) ∧ Formula.satisfies_extensionalEq_iff_eq(r, A)))⟫
end

variable {M : Structure.{u}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
variable {ω κ P E D F i r B : M.Domain}
include C

theorem history (ω E D L : M.Domain) (ord : M.IsOrdinal κ) :
    ∃ F, M.IsSequenceOfLength I F κ ∧
      ∀ i, M.mem i κ → ∀ r, Entry_d M i r F →
        ∃ f, M.IsRestrictionOf I f F i ∧
          (∀ s, M.mem s L → Proposal M ω κ E D f s → Proposal M ω κ E D f r) := by
  classical
  obtain_dep ⟨G, sel⟩ := ZFC.selector_l C I L
  let ρ : Env M 6 := ⟨fun j => [ω,κ,E,D,L,G].get j, fun _ => ω⟩
  let φ : BinarySchema 6 := {
    code := closedₛ chooseRow_m (.bound 2) (.bound 3) (.bound 4) (.bound 5)
      (.bound 6) (.bound 7) (.bound 1) .newest }
  have read f r : φ.denote ρ f r ↔ ChooseRow M ω κ E D L G f r :=
    readₛ chooseRow_sat_l M C.1 ..
  have functional : M.IsClassFunctionOnTransfiniteSequences I (φ.denote ρ) := by
    intro f _
    let σ : Env M 5 := ⟨fun j => [ω,κ,E,D,f].get j, fun _ => ω⟩
    let ψ : UnarySchema 5 := {
      code := closedₛ proposal_m (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) .newest }
    obtain ⟨A, ha⟩ := ZF.separation_exists_d Z ψ σ L
    have ca : Candidates M ω κ E D L f A := fun s =>
      (ha s).trans (and_congr_right fun _ => readₛ proposal_sat_l M C.1 ..)
    have eq t (ct : Candidates M ω κ E D L f t) : t = A :=
      C.1.eq_of_same_members _ _ (fun s => (ct s).trans (ca s).symm)
    by_cases ex : ∃ s, M.mem s A
    · obtain_dep ⟨r, hr, gr, uniq⟩ := sel A (fun s hs => ((ca s).mp hs).1) ex
      refine ⟨r, (read f r).mpr ⟨A, ca, Or.inl ⟨hr, gr⟩⟩, fun s h => ?_⟩
      obtain_dep ⟨t, ct, h⟩ := (read f s).mp h
      have := eq t ct
      subst t
      exact h.elim (fun a => uniq s a.1 a.2) (fun a => False.elim (a.1 r hr))
    · have empty s (hs : M.mem s A) := ex ⟨s, hs⟩
      refine ⟨A, (read f A).mpr ⟨A, ca, Or.inr ⟨empty, rfl⟩⟩, fun s h => ?_⟩
      obtain_dep ⟨t, ct, h⟩ := (read f s).mp h
      have := eq t ct
      subst t
      exact h.elim (fun a => False.elim (empty s a.1)) And.right
  obtain_dep ⟨F, seq, rule⟩ := ZF.recursiveSequence_exists Z I ρ φ functional ord
  refine ⟨F, seq, fun i hi r hr => ?_⟩
  obtain_dep ⟨f, hf, h⟩ := rule i hi r hr
  obtain_dep ⟨A, ca, choice⟩ := (read f r).mp h
  refine ⟨f, hf, fun s hs prop => ?_⟩
  exact choice.elim (fun a => ((ca r).mp a.1).2)
    (fun a => False.elim (a.1 s ((ca s).mpr ⟨hs, prop⟩)))

end InfinitaryCombinatorics.Suslin

import InfinitaryCombinatorics.Forcing.Boolean.FiniteCover
import InfinitaryCombinatorics.Forcing.IndependentValues

/-! Finite disjoint positive and negative subfamilies determine a cell.
All notions of finiteness below use the internal omega. -/
noncomputable section
namespace InfinitaryCombinatorics.Forcing.Boolean
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
variable {B : Type} [CompleteBooleanAlgebra B]

open Cardinal Independent

section
variable (M : Structure.{1})

set_predicate Separate_d / separate_m (p q) in M :=
  ⟪∀ x ∈ p, ¬ x ∈ q⟫

set_predicate Cell_d / cell_m (w p q c) in M :=
  ⟪c ⊆ w ∧ ∀ n ∈ w, n ∈ c ↔ (∀ x ∈ p, n ∈ x) ∧ (∀ y ∈ q, ¬ n ∈ y)⟫

set_predicate GoodCell_d / goodCell_m (w p q) in M :=
  ⟪separate_sat_l(p,q) → ∃ c, cell_sat_l(w,p,q,c) ∧ large_sat_l(w,c)⟫

variable {M} (I : kpair_convention_l.Interpretation M)

set_predicate FinitePart_d / finitePart_m (w F p) in M using I :=
  ⟪p ⊆ F ∧ ∃ k ∈ w, Formula.satisfies_cardinalLessOrEqual_iff(p,k)⟫

set_predicate Free_d / free_m (w F) in M using I :=
  ⟪(∀ x ∈ F, x ⊆ w) ∧ ∀ p q, finitePart_sat_l(w,F,p) → finitePart_sat_l(w,F,q) →
    goodCell_sat_l(w,p,q)⟫

set_predicate SplitCells_d / splitCells_m (w F s) in M using I :=
  ⟪∀ p q, finitePart_sat_l(w,F,p) → finitePart_sat_l(w,F,q) → separate_sat_l(p,q) →
    ∀ c, cell_sat_l(w,p,q,c) → cuts_sat_l(w,c,s)⟫

set_predicate MaxFree_d / maxFree_m (w F) in M using I :=
  ⟪free_sat_l(w,F) ∧ ∀ s, s ⊆ w → ¬ splitCells_sat_l(w,F,s)⟫

set_predicate BelowIndep_d / belowIndep_m (w μ) in M using I :=
  ⟪∀ F, Formula.satisfies_cardinalLessOrEqual_iff(F,μ) → ¬ maxFree_sat_l(w,F)⟫

set_predicate IndepAt_d / indepAt_m (w κ) in M using I :=
  ⟪Formula.satisfies_isCardinal_iff(κ) ∧
    (∃ F, Formula.satisfies_cardinalLessOrEqual_iff(F,κ) ∧ maxFree_sat_l(w,F)) ∧
    ∀ μ ∈ κ, belowIndep_sat_l(w,μ)⟫
end

variable {J : Type}

def part (g : J → Name B) (p : Finset J) := family fun j : p => g j
def cellBits (g : J → Name B) (p q : Finset J) (n : ℕ) :=
  (⨅ i : p, bits (g i) n) ⊓ ⨅ j : q, (bits (g j) n)ᶜ

namespace Point
variable (U : Point B)

theorem part_mem (g : J → Name B) {F p : U.model.Domain}
    (sub : U.model.MemberSubset F (U.proj (family g)))
    (hp : FinitePart_d U.pairs (U.proj naturals) F p) :
    U.model.mem p (U.proj (family (part g))) := by
  obtain ⟨x,rfl⟩ := U.onto p
  have incl : U.model.MemberSubset (U.proj x) (U.proj (family g)) :=
    fun a ha => sub _ (hp.1 a ha)
  let c (y : Name B) := value (args x y)
    (Formula.cardinalLessOrEqual kpair_convention_l (.bound 0) (.bound 1))
  have read (y : Name B) : Reads (c y)
      (fun V => V.model.CardinalLessOrEqual V.pairs (V.proj x) (V.proj y)) := by
    intro V
    unfold c
    rw [← V.truth, Formula.satisfies_cardinalLessOrEqual_iff V.pairs V.extensional]
    rfl
  have bound := (Reads.someOf num (p := c)
    (R := fun V => V.model.CardinalLessOrEqual V.pairs (V.proj x)) read U).mpr hp.2
  rw [U.mem,mem_family]
  apply U.mono ((U.inf _ _).mpr ⟨(U.subset _ _).mp incl,bound⟩)
  rw [inf_iSup_eq]
  refine iSup_le fun k => le_of_points fun V hv => ?_
  rw [V.inf,← V.subset,read] at hv
  exact V.mono (V.finite_cover g x hv.1 hv.2)
    (iSup_le fun s => le_iSup (fun p => Name.eqv x (part g p)) s.val)

theorem is_part (g : J → Name B) (p : Finset J) :
    FinitePart_d U.pairs (U.proj naturals) (U.proj (family g)) (U.proj (part g p)) := by
  refine ⟨?_,_,U.num_mem p.card,U.finite_size g p le_rfl⟩
  intro a ha
  obtain ⟨j,rfl⟩ := (U.finite_mem _ _).mp ha
  exact U.in_family g j.val

theorem cell_spec (g : J → Name B) (p q : Finset J) :
    Cell_d U.model (U.proj naturals) (U.proj (part g p)) (U.proj (part g q))
      (U.proj (real (cellBits g p q))) := by
  let c := real (cellBits g p q)
  let test (x : Name B) := (⨅ i : p, Name.mem x (g i)) ⊓ ⨅ j : q, (Name.mem x (g j))ᶜ
  let R := fun (V : Point B) x =>
    (∀ a, V.model.mem a (V.proj (part g p)) → V.model.mem x a) ∧
    ∀ a, V.model.mem a (V.proj (part g q)) → ¬ V.model.mem x a
  have r (x : Name B) : Reads (test x) (fun V => R V (V.proj x)) :=
    (Reads.allOf (fun i : p => g i) (p := Name.mem x)
      (R := fun V => V.model.mem (V.proj x)) (Reads.mem x)).conj
      (Reads.allOf (fun j : q => g j) (p := fun y => (Name.mem x y)ᶜ)
        (R := fun V y => ¬ V.model.mem (V.proj x) y) (fun y => (Reads.mem x y).neg))
  refine ⟨U.real_subset _,?_⟩
  apply (Reads.allOf num (p := fun x =>
    (Name.mem x c ⇨ test x) ⊓ (test x ⇨ Name.mem x c))
    (R := fun V x => V.model.mem x (V.proj c) ↔ R V x) (by
      intro x V
      rw [V.inf,V.imp,V.imp,r,← V.mem]
      exact iff_iff_implies_and_implies.symm) U).mp
  refine U.mono U.top (le_iInf fun n => ?_)
  have e : Name.mem (num n) c = test (num n) := congrFun (bits_real (cellBits g p q)) n
  simp [e]

theorem cell_unique {p q c d : U.model.Domain}
    (hc : Cell_d U.model (U.proj naturals) p q c)
    (hd : Cell_d U.model (U.proj naturals) p q d) : c = d := by
  apply U.extensional.eq_of_same_members
  intro a
  exact ⟨fun h => (hd.2 a (hc.1 a h)).mpr ((hc.2 a (hc.1 a h)).mp h),
    fun h => (hc.2 a (hd.1 a h)).mpr ((hd.2 a (hd.1 a h)).mp h)⟩

end Point
end InfinitaryCombinatorics.Forcing.Boolean

import Formalizations.CHBracket.InternalMatrix
import Formalizations.CHBracket.FirstFactor

/-!
# The ordered product of the model measure

Read first the inner index j and then the outer index i. The two
Łoś inductions use the original filter in this precise order.
-/

noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
open Set Filter Cardinal
open scoped Classical
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project

variable {κ : Cardinal.{0}}

namespace InternalPower.Source
variable (S : Source κ) (g : S.Listed) {n : ℕ}

abbrev arrays := ArrayRep S.W κ

def book (a : S.arrays) : S.T :=
  ⟨fun i => ⟨_,(a.row i).graph⟩,a.book⟩

/-- Evaluate each row at the first seed. This is an internal graph in M₁. -/
def rows (a : S.arrays) : Rep S.world κ where
  f i := S.out (a.row i)
  graph := by
    let p : Test 4 := .ex (.both (.edge 3 2 0) (.edge 0 4 1))
    refine World.indexed S.xbase (x := idx) (fun _ => entries) p ![S.j (S.book a).code,K κ]
      (by intro i;fin_cases i <;> [exact S.maps a.book;exact S.xbase])
      _ (fun i => S.hit (a.row i)) ?_
    intro i y hy
    change (∃ t ∈ S.world.U, (idx i).pair t ∈ S.j (S.book a).code ∧ (K κ).pair y ∈ t) ↔
      S.collapse (a.row i) = y
    rw [← S.seed_value _ hy]
    constructor
    · rintro ⟨t,u,e,h⟩
      have d : S.j (a.row i).code = t := (S.old_value (S.book a) i u).mp e
      rwa [d]
    intro h
    exact ⟨_,S.maps (a.row i).graph,(S.old_value (S.book a) i (S.maps (a.row i).graph)).mpr rfl,h⟩

def twice (a : S.arrays) : Z := (S.second g).collapse (S.rows a)

theorem twice_mem (a b : S.arrays) :
    S.twice g a ∈ S.twice g b ↔
      ∀ᶠ i in S.U, ∀ᶠ j in S.U, (a.cell i j).val ∈ (b.cell i j).val := by
  refine ((S.second g).collapse_mem (S.rows a) (S.rows b)).trans ?_
  exact eventually_congr (Eventually.of_forall fun i => S.collapse_mem (a.row i) (b.row i))

theorem twice_eq (a b : S.arrays) :
    S.twice g a = S.twice g b ↔ ∀ᶠ i in S.U, ∀ᶠ j in S.U, a.cell i j = b.cell i j := by
  constructor
  · intro e
    have h := (S.second g).identify (S.rows a) (S.rows b) e
    exact h.mono fun i t => S.identify _ _ (congrArg Subtype.val t)
  intro h
  exact (S.second g).congruent (h.mono fun i e => Subtype.ext (S.congruent e))

/-- Łoś for the full membership language on the original arrays. -/
theorem product_los (φ : Formula 1 n) (b : Fin n → S.arrays) (f : ℕ → S.arrays) :
    ∀ᶠ i in S.U, ∀ᶠ j in S.U,
      Formula.satisfies ((S.second g).target (S.rows ∘ b) (S.rows ∘ f)) φ ↔
      Formula.satisfies (S.source (fun t => (b t).row i) (fun t => (f t).row i) j) φ := by
  refine ((S.second g).los φ (S.rows ∘ b) (S.rows ∘ f)).mono fun i hi => ?_
  exact (S.los φ (fun t => (b t).row i) (fun t => (f t).row i)).mono
    fun j hj => hi.trans hj

def vertical (a : S.T) : S.arrays :=
  ⟨fun _ => a,(S.const ⟨a.code,a.graph⟩).graph⟩

def horizontal (a : S.T) : S.arrays :=
  ArrayRep.tabulate S.k (.edge 3 2 0) ![a.code] (by intro t;fin_cases t;exact a.graph)
    (fun i _ => a.f i) (fun _ _ _ _ => graphOn_iff)

theorem on_first (a : S.T) : S.twice g (S.horizontal a) = (S.kMap g).j (S.collapse a) := by
  change _ = S.factor g (S.collapse a)
  rw [S.factor_at]
  apply (S.second g).congruent
  exact Eventually.of_forall fun i => Subtype.ext (S.j_val (a.f i)).symm

theorem on_second (a : S.T) : S.twice g (S.vertical a) = (S.sigmaMap g).j (S.collapse a) :=
  ((S.second g).j_val (S.out a)).symm

end InternalPower.Source
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end

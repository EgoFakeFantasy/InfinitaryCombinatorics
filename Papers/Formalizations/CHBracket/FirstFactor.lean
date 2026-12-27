import Formalizations.CHBracket.MeasureAgain

/-!
# The two elementary maps from the first ultrapower

For k, take the image of a representative and restrict it to κ.
For σ, use a constant representative in the second ultrapower.
On a two-variable array these are the first and second coordinates,
respectively. We prove elementarity with arbitrary parameter assignments.
-/

noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
open Set Filter Cardinal
open scoped Classical
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project

variable {κ : Cardinal.{0}}

namespace InternalPower.Source
variable (S : Source κ) (g : S.Listed)

/-- A representative over the first ultrapower with values j(f(i)). -/
def left (a : S.T) : Rep S.world κ where
  f i := ⟨_,S.maps (a.f i).property⟩
  graph := World.indexed S.xbase (x := idx) (fun _ => entries)
    (.edge 2 1 0) ![S.j a.code] (by intro i;fin_cases i;exact S.maps a.graph)
    (fun i => S.j (a.f i).val) (fun _ => S.maps (a.f _).property) (fun i _ => S.old_value a i)

def representative (x : Z) : S.T :=
  if h : x ∈ S.world.U then (S.elems.mp h).choose else S.diag

theorem represents {x : Z} (h : x ∈ S.world.U) : S.collapse (S.representative x) = x := by
  rw [representative,dite_eq_left h]
  exact (S.elems.mp h).choose_spec

def factor (x : Z) : Z := (S.second g).collapse (S.left (S.representative x))

theorem factor_at (a : S.T) :
    S.factor g (S.collapse a) = (S.second g).collapse (S.left a) := by
  apply (S.second g).congruent
  have h := S.identify _ _ (S.represents (S.hit a))
  exact h.mono fun i b => Subtype.ext (congrArg S.j (congrArg Subtype.val b))

theorem factor_maps (x : Z) : S.factor g x ∈ (S.second g).world.U := (S.second g).hit _

theorem factor_transfer {n : ℕ} (φ : Formula 1 n) (a : Fin n → S.T) (b : ℕ → S.T) :
    Formula.satisfies (S.target a b) φ ↔
      Formula.satisfies ((S.second g).target (S.left ∘ a) (S.left ∘ b)) φ := by
  obtain ⟨i,p,q⟩ := ((S.los φ a b).and
    ((S.second g).los φ (S.left ∘ a) (S.left ∘ b))).exists
  exact p.trans ((S.embedding.transfer φ (S.source a b i)).trans q.symm)

def kMap : Elementary S.world (S.second g).world where
  j := S.factor g
  maps _ := S.factor_maps g _
  transfer {n} φ ρ := by
    let a := fun i => S.representative (ρ.bound i).val
    let b := fun i => S.representative (ρ.free i).val
    have h : S.target a b = ρ :=
      congrArg₂ (@Env.mk S.world.M n)
        (funext fun i => Subtype.ext (S.represents (ρ.bound i).property))
        (funext fun i => Subtype.ext (S.represents (ρ.free i).property))
    exact (iff_of_eq (congrArg (fun η => Formula.satisfies η φ) h.symm)).trans
      (S.factor_transfer g φ a b)

abbrev sigmaMap := (S.second g).embedding

theorem commute {x : Z} (h : x ∈ S.W.U) :
    (S.kMap g).j (S.j x) = (S.sigmaMap g).j (S.j x) := by
  change S.factor g (S.j x) = (S.second g).j (S.j x)
  have a := S.j_val ⟨x,h⟩
  have b := (S.second g).j_val ⟨S.j x,S.maps h⟩
  refine (congrArg (S.factor g) a).trans ((S.factor_at g _).trans ?_)
  exact b.symm

theorem first_seed : S.factor g (K κ) = K κ := by
  have a := S.factor_at g S.diag
  rw [S.diagonal] at a
  refine a.trans ((congrArg (S.second g).collapse ?_).trans (S.second g).diagonal)
  have f : (S.left S.diag).f = (S.second g).diag.f := by
    funext i
    exact Subtype.ext (S.fixed i)
  exact (show ∀ a b : Rep S.world κ, a.f = b.f → a = b from
    by rintro ⟨_,_⟩ ⟨_,_⟩ e;cases e;rfl) _ _ f

end InternalPower.Source
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end

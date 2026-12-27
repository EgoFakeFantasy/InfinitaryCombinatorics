import Formalizations.CHBracket.CommonGround
import Formalizations.CHBracket.CountableWorld

/-!
# Set forcing over a transitive ground

The carrier and its ordering relation are elements of the ground. The
generic filter meets each dense subset in the ground. Both the names
and the valuation are defined from actual Kuratowski pairs of sets.
-/

noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.CountableModels
open Set Filter
open scoped Classical
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open Cubical.Ramsey

namespace SetForcing

structure Poset (G : TransitiveModel) where
  P : 𝕍
  R : 𝕍
  internal : P ∈ G.V ∧ R ∈ G.V
  nonempty : ∃ x, x ∈ P
  pairs : ∀ z ∈ R, ∃ x ∈ P, ∃ y ∈ P, z = ZFSet.pair x y
  refl : ∀ x ∈ P, ZFSet.pair x x ∈ R
  trans : ∀ x y z, ZFSet.pair x y ∈ R → ZFSet.pair y z ∈ R → ZFSet.pair x z ∈ R
  antisymm : ∀ x y, ZFSet.pair x y ∈ R → ZFSet.pair y x ∈ R → x = y

variable {G : TransitiveModel}

def Dense (Q : Poset G) (D : 𝕍) : Prop :=
  D ⊆ Q.P ∧ ∀ x ∈ Q.P, ∃ y ∈ D, ZFSet.pair y x ∈ Q.R

structure IsGeneric (Q : Poset G) (g : 𝕍) : Prop where
  subset : g ⊆ Q.P
  nonempty : ∃ x, x ∈ g
  upward : ∀ x ∈ g, ∀ y, ZFSet.pair x y ∈ Q.R → y ∈ g
  directed : ∀ x ∈ g, ∀ y ∈ g, ∃ z ∈ g, ZFSet.pair z x ∈ Q.R ∧ ZFSet.pair z y ∈ Q.R
  meets : ∀ D ∈ G.V, Dense Q D → ∃ x ∈ g, x ∈ D

inductive IsName (P : 𝕍) : 𝕍 → Prop
  | intro (x : 𝕍) (labels : ∀ t ∈ x, ∃ y, ∃ p ∈ P, t = ZFSet.pair y p)
      (children : ∀ y p, ZFSet.pair y p ∈ x → IsName P y) : IsName P x

def Child (x y : 𝕍) := ∃ p, ZFSet.pair x p ∈ y

theorem wf : WellFounded Child := by
  refine Subrelation.wf (r := InvImage (· < ·) ZFSet.rank) ?_ (InvImage.wf _ wellFounded_lt)
  rintro y x ⟨p,h⟩
  obtain ⟨a,t,b⟩ := ZFSet.mem_sUnion.mp (World.projections h).1
  obtain ⟨z,u,v⟩ := ZFSet.mem_sUnion.mp t
  exact (ZFSet.rank_lt_of_mem b).trans
    ((ZFSet.rank_lt_of_mem v).trans (ZFSet.rank_lt_of_mem u))

abbrev Active (g x : 𝕍) :=
  {y : ↥x.sUnion.sUnion // ∃ p ∈ g, ZFSet.pair y.val p ∈ x}

def read (g x : 𝕍) (r : ∀ y, Child y x → 𝕍) : 𝕍 :=
  ZFSet.range fun z : Active g x =>
    r z.val.val ⟨z.property.choose,z.property.choose_spec.2⟩

def value (g : 𝕍) : 𝕍 → 𝕍 := wf.fix (C := fun _ => 𝕍) (read g)

theorem value_iff (g x t : 𝕍) : t ∈ value g x ↔
    ∃ y p, ZFSet.pair y p ∈ x ∧ p ∈ g ∧ value g y = t := by
  have e : value g x = read g x (fun y _ => value g y) := wf.fix_eq _ _
  rw [e,read,ZFSet.mem_range]
  constructor
  · rintro ⟨z,h⟩
    obtain ⟨p,m,k⟩ := z.property
    exact ⟨_,p,k,m,h⟩
  rintro ⟨y,p,k,m,h⟩
  exact ⟨⟨⟨y,(World.projections k).1⟩,p,m,k⟩,h⟩

/-- Equality with the collection of valuations of all ground names. -/
def Extends (G N : TransitiveModel) : Prop :=
  ∃ (Q : Poset G) (g : 𝕍), IsGeneric Q g ∧ g ∈ N.V ∧
    ∀ x : 𝕍, x ∈ N.V ↔ ∃ t ∈ G.V, IsName Q.P t ∧ value g t = x

end SetForcing
end InfinitaryCombinatorics.Formalizations.CHBracket.CountableModels
end

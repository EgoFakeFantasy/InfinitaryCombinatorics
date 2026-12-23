import Formalizations.UniversalNull.ConeCompression
import Formalizations.UniversalNull.DiagonalOldDensity

/-! Lift an action fixing the common base to the actual tile forcing.
The left projection of a tile includes the restriction by the right mask. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
open MeasureTheory Filter Set SamplerState InfinitaryCombinatorics.Forcing
open scoped ENNReal Topology
universe u
open KeyFiltration DiagonalDensity

open Relative
variable {D A W : Type u} [CompleteBooleanAlgebra D] [CompleteBooleanAlgebra A]
    [CompleteBooleanAlgebra W] {f : CompleteLatticeHom D A} {j : CompleteLatticeHom D W}
    (c : Columns f j) (α : Dynamics A)

theorem fixed_project (fix : ∀ g t, α.map g (f t) = f t) (g : Move) (x : A) :
    project f (α.map g x) = project f x := by
  apply le_antisymm
  · exact (project_le f).mpr (((α.map g).monotone (le_map_project f x)).trans_eq (fix _ _))
  apply (project_le f).mpr
  apply (α.map g).le_iff_le.mp
  rw [fix]
  exact le_map_project f _

include c in
theorem product_dynamics (fix : ∀ g t, α.map g (f t) = f t) :
    ∃ β : Dynamics (ProductBA f j),
      (∀ g x, β.map g (c.left x) = c.left (α.map g x)) ∧
      (∀ g w, β.map g (c.right w) = c.right w) := by
  have eq (g x) : foot f j (α.map g x) = foot f j x := congrArg j (fixed_project α fix g x)
  let e := tileMove (foot f j) α.map eq
  obtain ⟨β,hβ⟩ := cone_dynamics e
    (fun p => Subtype.ext (Prod.ext (α.one _) rfl))
    (fun g h p => Subtype.ext (Prod.ext (α.mul _ _ _) rfl))
  refine ⟨β,?_,?_⟩
  · intro g x
    have test (p : ProductOrder f j) :
        cone (e g p) ≤ β.map g (c.left x) ↔ cone (e g p) ≤ c.left (α.map g x) := by
      conv_lhs => rw [← hβ,(β.map g).le_iff_le]
      rw [← project_le,← project_le,c.projL,c.projL]
      change p.val.1 ⊓ f (project j p.val.2) ≤ x ↔
        α.map g p.val.1 ⊓ f (project j p.val.2) ≤ α.map g x
      exact (α.map g).le_iff_le.symm.trans (by rw [InfHomClass.map_inf,fix])
    apply le_antisymm
    · apply (cone_span _).2
      rintro _ ⟨le,p,rfl⟩
      obtain ⟨r,rfl⟩ := (e g).surjective p
      exact (test r).mp le
    apply (cone_span _).2
    rintro _ ⟨le,p,rfl⟩
    obtain ⟨r,rfl⟩ := (e g).surjective p
    exact (test r).mpr le
  intro g w
  rw [c.right_eq]
  exact right_fixed _ _ eq β.map hβ w g

def productStages (β : Dynamics (ProductBA f j))
    (comm : ∀ g x, β.map g (c.left x) = c.left (α.map g x))
    (fix : ∀ g w, β.map g (c.right w) = c.right w) :
    Stages (fun _ : Unit => A) (ProductBA f j) where
  act := β
  early _ := α
  emb _ := c.left
  inj _ := c.injL
  commute _ := comm
  nested _ _ _ := ⟨CompleteLatticeHom.id _,by apply CompleteLatticeHom.ext; intro; rfl⟩
  masks := range c.right
  stable := by rintro _ ⟨w,rfl⟩ g; exact fix g w
  meet := by rintro _ ⟨u,rfl⟩ _ ⟨v,rfl⟩; exact ⟨_,InfHomClass.map_inf _ u v⟩

variable (b : Measure Bool) [IsProbabilityMeasure b] (a : Measure ℕ) [IsProbabilityMeasure a]
    (hb : ∀ i, 0 < b {i}) (ha : ∀ i, 0 < a {i})

variable {ι : Type} [Fintype ι]

theorem finite_product_density (β : Dynamics (ProductBA f j))
    (comm : ∀ g x, β.map g (c.left x) = c.left (α.map g x))
    (fix : ∀ g w, β.map g (c.right w) = c.right w)
    (baseFix : ∀ g t, α.map g (f t) = f t) (comp : Compresses (law b a) α)
    (p : Extension (inputs b a ι) (ProductBA f j)) (np : p ≠ ⊥)
    (inv : ∀ g, (β.append (tupleMotion b a hb ha ι)).map g p = p) :
    ∃ z : Extension (inputs b a ι) A, ∃ w : W,
      (∀ g, (α.append (tupleMotion b a hb ha ι)).map g z = z) ∧
      rebase _ c.left z ⊓ extend _ _ (c.right w) ≠ ⊥ ∧
      rebase _ c.left z ⊓ extend _ _ (c.right w) ≤ p := by
  let F := productStages c α β comm fix
  have h := compression_product _ c α β (fun g x => (comm g x).symm) fix baseFix comp
  have dense (v) (ne : v ≠ ⊥) : ∃ z, F.Old z ∧ z ≠ ⊥ ∧ z ≤ v := by
    obtain ⟨x,w,n,l⟩ := c.dense v ne
    exact ⟨_,⟨(),x,_,⟨w,rfl⟩,rfl⟩,n,l⟩
  obtain ⟨_,z,_,⟨w,rfl⟩,hz,n,l⟩ := finite_fixed_rectangles b a hb ha F h dense p np inv
  exact ⟨z,w,hz,n,l⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn

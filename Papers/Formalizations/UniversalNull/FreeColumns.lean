import Formalizations.UniversalNull.BooleanState
import Formalizations.UniversalNull.ProductReading
import InfinitaryCombinatorics.Forcing.ProductProjection

/-! Two independent complete columns with dense meets. A single Boolean
state can correlate them in any target. It need not be complete. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
open MeasureTheory Filter Set SamplerState InfinitaryCombinatorics.Forcing
open scoped ENNReal Topology
universe u
open KeyFiltration DiagonalDensity

open scoped InfinitaryCombinatorics.Forcing
variable {Y T A M : Type u} [CompleteBooleanAlgebra Y] [CompleteBooleanAlgebra T]
    [CompleteBooleanAlgebra A] [CompleteBooleanAlgebra M]
    {l : CompleteLatticeHom Y A} {r : CompleteLatticeHom T A}

structure FreeColumns (l : CompleteLatticeHom Y A) (r : CompleteLatticeHom T A) : Prop where
  injL : Function.Injective l
  injR : Function.Injective r
  independent : ∀ y t, y ≠ ⊥ → t ≠ ⊥ → l y ⊓ r t ≠ ⊥
  dense : ∀ p : A, p ≠ ⊥ → ∃ y t, l y ⊓ r t ≠ ⊥ ∧ l y ⊓ r t ≤ p

theorem product_free (P Q : Type u) [Preorder P] [Preorder Q] [Nonempty P] [Nonempty Q] :
    FreeColumns (Product.fst P Q).embed (Product.snd P Q).embed := by
  refine ⟨(Product.fst P Q).injective,(Product.snd P Q).injective,
    fun _ _ => Product.independent,?_⟩
  intro a ha
  obtain ⟨_,⟨⟨p,q⟩,rfl⟩,le⟩ := cone_dense.2 _ ha
  exact ⟨cone p,cone q,by rw [Product.rectangle]; exact cone_pos _,by rwa [Product.rectangle]⟩

variable (h : FreeColumns l r)

include h in
theorem FreeColumns.zero (y : Y) (t : T) :
    l y ⊓ r t = ⊥ ↔ y = ⊥ ∨ t = ⊥ := by
  refine ⟨fun z => or_iff_not_imp_left.mpr fun ny => by
    by_contra nt
    exact h.independent y t ny nt z,?_⟩
  rintro (rfl|rfl) <;> simp

include h in
theorem FreeColumns.ext (f g : CompleteLatticeHom A M)
    (a : ∀ y, f (l y) = g (l y)) (b : ∀ t, f (r t) = g (r t)) : f = g := by
  apply complete_ext (fun p : Y × T => l p.1 ⊓ r p.2)
  · apply span_of_dense
    intro p np
    obtain ⟨y,t,n,z⟩ := h.dense p np
    exact ⟨(y,t),n,z⟩
  intro p
  rw [InfHomClass.map_inf,InfHomClass.map_inf,a,b]

theorem dominate_eq {S : Type*} [BooleanAlgebra S] (f g : BoundedLatticeHom S M)
    (le : ∀ x, g x ≤ f x) (x : S) : f x = g x := by
  have h := le xᶜ
  rw [map_compl', map_compl',compl_le_compl_iff_le] at h
  exact le_antisymm h (le x)

include h in
theorem FreeColumns.sampler (u : BoundedLatticeHom Y M) (v : BoundedLatticeHom T M) :
    ∃ θ : BoundedLatticeHom A M, (∀ y, θ (l y) = u y) ∧ (∀ t, θ (r t) = v t) := by
  obtain ⟨θ,s⟩ := extend_demands (fun p : Y × T => l p.1 ⊓ r p.2)
    (fun p => u p.1 ⊓ v p.2) ⟨(⊤,⊤),by simp⟩ (by
      rintro ⟨y,t⟩ e
      rcases (h.zero y t).mp e with (rfl|rfl) <;> simp) (by
      rintro ⟨y,t⟩ ⟨z,w⟩
      refine ⟨(y ⊓ z,t ⊓ w),?_,?_⟩ <;>
        simp only [InfHomClass.map_inf] <;> exact le_of_eq (by ac_rfl))
  refine ⟨θ,dominate_eq (θ.comp l.toBoundedLatticeHom) u ?_,
    dominate_eq (θ.comp r.toBoundedLatticeHom) v ?_⟩
  · intro y
    simpa using s (y,⊤)
  intro t
  simpa using s (⊤,t)

include h in
theorem FreeColumns.independent_input {Ω : Type} [MeasurableSpace Ω]
    [MeasurableSpace.CountablyGenerated Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (z : Extension μ Y) (t : T) :
    rebase μ l z ⊓ extend μ A (r t) = ⊥ ↔ z = ⊥ ∨ t = ⊥ := by
  rw [inf_comm,← project_inf_eq_bot,project_rebase,inf_comm,h.zero]
  have e : project (extend μ Y) z = ⊥ ↔ z = ⊥ := by
    rw [← le_bot_iff,project_le,BotHomClass.map_bot,le_bot_iff]
  rw [e]

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn

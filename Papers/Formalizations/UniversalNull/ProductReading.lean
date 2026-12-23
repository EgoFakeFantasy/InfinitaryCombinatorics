import Formalizations.UniversalNull.FixedFunctor

/-! Canonical comparison of two presentations of the same fixed
algebra. In a relative product the two column equations determine
the entire map. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
open MeasureTheory Filter Set SamplerState InfinitaryCombinatorics.Forcing
open scoped ENNReal Topology
universe u
open KeyFiltration DiagonalDensity

open Relative
variable {A B C : Type u} [CompleteBooleanAlgebra A] [CompleteBooleanAlgebra B]
    [CompleteBooleanAlgebra C]

theorem same_image (i : CompleteLatticeHom A C) (j : CompleteLatticeHom B C)
    (hi : Function.Injective i) (hj : Function.Injective j) (eq : range i = range j) :
    ∃! e : A ≃o B, ∀ x, j (e x) = i x := by
  have sub (x) : i x ∈ range j := eq ▸ mem_range_self x
  let f := factorColumn i j hj sub
  have inj : Function.Injective f := factor_inj i j hj sub hi
  have onto : Function.Surjective f := by
    intro y
    obtain ⟨x,h⟩ := (show j y ∈ range i from eq.symm ▸ mem_range_self y)
    exact ⟨x,hj ((factor_comm i j hj sub x).trans h)⟩
  let e : A ↪o B := ⟨⟨f,inj⟩,by
    intro x y
    change f x ≤ f y ↔ x ≤ y
    rw [← inf_eq_left,← InfHomClass.map_inf,inj.eq_iff,inf_eq_left]⟩
  have rep (x) : j (OrderIso.ofSurjective e onto x) = i x := factor_comm i j hj sub x
  exact ⟨OrderIso.ofSurjective e onto,rep,fun r h =>
    OrderIso.ext <| funext fun x => hj ((h x).trans (rep x).symm)⟩

theorem image_fixed (α : Dynamics B) (i : CompleteLatticeHom A B)
    (inj : Function.Injective i) (fixed : ∀ p, p ∈ range i ↔ ∀ g, α.map g p = p) :
    ∃! e : A ≃o FixedBA α, ∀ x, fixedIn α (e x) = i x := by
  apply same_image i (fixedIn α) inj (fixedIn_inj _)
  exact Set.ext fun p => (fixed p).trans (fixedIn_range α p).symm

theorem complete_ext {X : Type*} (t : X → A) (d : ∀ a, spanned t a)
    (f g : CompleteLatticeHom A B) (eq : ∀ x, f (t x) = g (t x)) : f = g := by
  apply CompleteLatticeHom.ext
  intro a
  have h : a = ⨆ x, ⨆ _ : t x ≤ a, t x := by
    apply le_antisymm
    · apply (d a).2
      rintro _ ⟨le,x,rfl⟩
      exact le_iSup₂_of_le x le le_rfl
    exact iSup₂_le fun _ l => l
  rw [h]
  simp only [_root_.map_iSup,eq]

variable {D S W : Type u} [CompleteBooleanAlgebra D] [CompleteBooleanAlgebra S]
    [CompleteBooleanAlgebra W] {k : CompleteLatticeHom D S} {j : CompleteLatticeHom D W}
    (d : Columns k j)

theorem rectangle_ext (f g : CompleteLatticeHom (ProductBA k j) B)
    (l : ∀ z, f (d.left z) = g (d.left z))
    (r : ∀ w, f (d.right w) = g (d.right w)) : f = g := by
  apply complete_ext cone cone_span
  intro p
  rw [← tile_rectangle k j d.left d.right d.projL d.projR,
    InfHomClass.map_inf,InfHomClass.map_inf,l,r]

variable {f : CompleteLatticeHom D A} (c : Columns f j) (α : Dynamics A)
    (β : Dynamics (ProductBA f j)) {ι : Type} [Fintype ι]
variable (b : Measure Bool) [IsProbabilityMeasure b] (a : Measure ℕ) [IsProbabilityMeasure a]
    (hb : ∀ i, 0 < b {i}) (ha : ∀ i, 0 < a {i})


theorem product_reading
    (comm : ∀ g x, β.map g (c.left x) = c.left (α.map g x))
    (fix : ∀ g w, β.map g (c.right w) = c.right w)
    (baseFix : ∀ g t, α.map g (f t) = f t) (comp : Compresses (law b a) α)
    (u : CompleteLatticeHom S (Extension (inputs b a ι) A)) (inj : Function.Injective u)
    (fixed : ∀ p, p ∈ range u ↔ ∀ g, (α.append (tupleMotion b a hb ha ι)).map g p = p)
    (overBase : ∀ x, u (k x) = extend _ A (f x)) :
    let δ := β.append (tupleMotion b a hb ha ι)
    ∃! R : ProductBA k j ≃o FixedBA δ,
      (∀ z, fixedIn δ (R (d.left z)) = rebase _ c.left (u z)) ∧
      (∀ w, fixedIn δ (R (d.right w)) = extend _ _ (c.right w)) := by
  intro δ
  obtain ⟨U,iu,l,r,ran⟩ := fixed_product_inputs c α d β b a hb ha
    comm fix baseFix comp u inj fixed overBase
  obtain ⟨R,e,un⟩ := image_fixed δ U iu ran
  refine ⟨R,⟨fun z => (e _).trans (l z),fun w => (e _).trans (r w)⟩,?_⟩
  rintro v ⟨vl,vr⟩
  apply un
  have h := rectangle_ext d ((fixedIn δ).comp
    (CompleteLatticeHom.OrderIso.toCompleteLatticeHom v)) U
    (fun z => (vl z).trans (l z).symm) (fun w => (vr w).trans (r w).symm)
  exact fun x => DFunLike.congr_fun h x

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn

import Formalizations.UniversalNull.DiagonalOldDensity
import Formalizations.UniversalNull.LimitIdentity

/-! Fixed algebras of directed limits. The density assumption refers
only to the base union, before adjoining the extra finite tuple. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
open MeasureTheory Filter Set SamplerState InfinitaryCombinatorics.Forcing
open scoped ENNReal Topology
universe u
open KeyFiltration DiagonalDensity

open MeasurableSpace
universe v
variable {κ : Type v} [Preorder κ] [IsDirectedOrder κ]
    {B : κ → Type u} [∀ i, CompleteBooleanAlgebra (B i)]
    {A : Type u} [CompleteBooleanAlgebra A]
variable {ι ρ : Type} [Fintype ι] [Fintype ρ]
variable (b : Measure Bool) [IsProbabilityMeasure b] (a : Measure ℕ) [IsProbabilityMeasure a]
    (hb : ∀ i, 0 < b {i}) (ha : ∀ i, 0 < a {i})


structure DenseUnion {κ : Type v} [Preorder κ] {B : κ → Type u}
    [∀ i, CompleteBooleanAlgebra (B i)] {A : Type u} [CompleteBooleanAlgebra A]
    (e : ∀ j, CompleteLatticeHom (B j) A) (β : ∀ j, Dynamics (B j)) (α : Dynamics A) : Prop where
  inj : ∀ j, Function.Injective (e j)
  comm : ∀ j g y, e j ((β j).map g y) = α.map g (e j y)
  nested : ∀ i j, i ≤ j → ∃ f : CompleteLatticeHom (B i) (B j), (e j).comp f = e i
  dense : ∀ p : A, p ≠ ⊥ → ∃ j q, q ≠ ⊥ ∧ e j q ≤ p

variable {e : ∀ j, CompleteLatticeHom (B j) A} {β : ∀ j, Dynamics (B j)}
    {α : Dynamics A} (h : DenseUnion e β α)

def DenseUnion.stages : Stages B A where
  act := α
  early := β
  emb := e
  inj := h.inj
  commute j g p := (h.comm j g p).symm
  nested := h.nested
  masks := {⊤}
  stable := by intro w h g; change w = ⊤ at h; rw [h,TopHomClass.map_top]
  meet := by intro w h t k; change w = ⊤ at h; change t = ⊤ at k; simp [h,k]

include h
theorem finite_limit_density (comp : ∀ j, Compresses (law b a) (β j))
    (p : Extension (inputs b a ι) A) (np : p ≠ ⊥)
    (inv : ∀ g, (α.append (tupleMotion b a hb ha ι)).map g p = p) :
    ∃ j, ∃ z : Extension (inputs b a ι) (B j),
      (∀ g, ((β j).append (tupleMotion b a hb ha ι)).map g z = z) ∧
      rebase _ (e j) z ≠ ⊥ ∧ rebase _ (e j) z ≤ p := by
  have co := compression_limit _ β α e h.inj h.comm h.dense comp
  have d (v) (ne : v ≠ ⊥) : ∃ z, h.stages.Old z ∧ z ≠ ⊥ ∧ z ≤ v := by
    obtain ⟨j,q,n,l⟩ := h.dense v ne
    exact ⟨e j q,⟨j,q,⊤,rfl,(inf_top_eq _).symm⟩,
      fun k => n (h.inj j (k.trans (BotHomClass.map_bot _).symm)),l⟩
  obtain ⟨j,z,w,hw,hz,n,l⟩ := finite_fixed_rectangles b a hb ha h.stages co d p np inv
  change w = ⊤ at hw
  rw [hw,TopHomClass.map_top,inf_top_eq] at n l
  exact ⟨j,z,hz,n,l⟩

variable {S : κ → Type u} [∀ i, CompleteBooleanAlgebra (S i)]
    {W : Type u} [CompleteBooleanAlgebra W]
    (w : ∀ j, CompleteLatticeHom (S j) W)
    (u : ∀ j, CompleteLatticeHom (S j) (Extension (inputs b a ι) (B j)))
    (U : CompleteLatticeHom W (Extension (inputs b a ι) A))
    (inj : Function.Injective U)
    (early : ∀ j p, p ∈ range (u j) ↔
      ∀ g, ((β j).append (tupleMotion b a hb ha ι)).map g p = p)
    (fixed : ∀ p, p ∈ range U ↔ ∀ g, (α.append (tupleMotion b a hb ha ι)).map g p = p)
    (ul : ∀ j z, U (w j z) = rebase (inputs b a ι) (e j) (u j z))

include inj early fixed ul in
theorem fixed_limit_dense (comp : ∀ j, Compresses (law b a) (β j))
    (p : W) (np : p ≠ ⊥) : ∃ j d, w j d ≠ ⊥ ∧ w j d ≤ p := by
  have nz : U p ≠ ⊥ := fun k => np (inj (k.trans (BotHomClass.map_bot _).symm))
  obtain ⟨j,z,hz,n,l⟩ := finite_limit_density b a hb ha h comp _ nz
    ((fixed _).mp ⟨p,rfl⟩)
  obtain ⟨d,rfl⟩ := (early j _).mpr hz
  rw [← ul] at n l
  exact ⟨j,d,fun k => n (by rw [k,BotHomClass.map_bot]),
    inf_eq_left.mp (inj ((InfHomClass.map_inf U _ _).trans (inf_eq_left.mpr l)))⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn

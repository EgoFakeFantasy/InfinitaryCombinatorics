import Formalizations.UniversalNull.DataBoth
import Formalizations.UniversalNull.SamplerArrow

/-! Move the new diagonal input past a block of pinned positions. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
open MeasureTheory Filter Set SamplerState InfinitaryCombinatorics.Forcing
open scoped ENNReal Topology
universe u
open KeyFiltration DiagonalDensity

open Birth
open scoped InfinitaryCombinatorics.Forcing
variable {Z : Type u} [TopologicalSpace Z] {I J K : Type}

open MassOp
variable {b : Measure Bool} [IsProbabilityMeasure b] {a : Measure ℕ} [IsProbabilityMeasure a]
    {hb : ∀ i, 0 < b {i}} {ha : ∀ i, 0 < a {i}}
    {Y : Type u} [CompleteBooleanAlgebra Y]
    {A U : ∀ F : Type, [PinSet F] → Type u}
    [∀ F [PinSet F], CompleteBooleanAlgebra (A F)]
    [∀ F [PinSet F], CompleteBooleanAlgebra (U F)]
variable (S : SamplerFrame b a hb ha Y A U)

variable {F G H : Type} [PinSet F] [PinSet G] [PinSet H]
    [PinSet I] [PinSet J] [PinSet K]

def swapHead (I F J : Type) : I ⊕ (F ⊕ J) ≃ F ⊕ (I ⊕ J) :=
  (Equiv.sumAssoc I F J).symm.trans
    ((Equiv.sumCongr (Equiv.sumComm I F) (Equiv.refl J)).trans (Equiv.sumAssoc F I J))

abbrev shiftRow (I : Type) (f : F ↪ G) :=
  (Function.Embedding.refl I).sumMap f

theorem SamplerFrame.row_surj (e : I ≃ J) : Function.Surjective (S.row e.toEmbedding) := by
  intro x
  have h : e.symm.toEmbedding.trans e.toEmbedding = Function.Embedding.refl J := by
    apply Function.Embedding.ext
    exact e.apply_symm_apply
  exact ⟨S.row e.symm.toEmbedding x,by rw [← S.row_comp,h,S.row_id]⟩

theorem SamplerFrame.row_pre_range (e : I ≃ J)
    {M : Type u} [CompleteBooleanAlgebra M] (j : CompleteLatticeHom (U J) M) :
    range (j.comp (S.row e.toEmbedding)) = range j := by
  ext z
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨_,rfl⟩
  rintro ⟨y,rfl⟩
  obtain ⟨x,rfl⟩ := S.row_surj e y
  exact ⟨x,rfl⟩

theorem SamplerFrame.row_right (f : F ↪ G) (d : I ↪ J) (v : U I) :
    S.row (f.sumMap d) (S.row (inRight F I) v) = S.row (inRight G J) (S.row d v) := by
  rw [← S.row_comp,← S.row_comp]
  have e : (inRight F I).trans (f.sumMap d) = d.trans (inRight G J) := by
    apply Function.Embedding.ext; intro x; rfl
  rw [e]

theorem SamplerFrame.row_swap (f : F ↪ G) (d : I ↪ J) (v : U (F ⊕ I)) :
    S.row (Equiv.sumComm G J).toEmbedding (S.row (f.sumMap d) v) =
      S.row (d.sumMap f) (S.row (Equiv.sumComm F I).toEmbedding v) := by
  rw [← S.row_comp,← S.row_comp]
  have e : (f.sumMap d).trans (Equiv.sumComm G J).toEmbedding =
      (Equiv.sumComm F I).toEmbedding.trans (d.sumMap f) := by
    apply Function.Embedding.ext; intro x; cases x <;> rfl
  rw [e]

theorem SamplerFrame.swap_natural (d : I ↪ J) (f : F ↪ G) (h : H ↪ K)
    (v : U (I ⊕ (F ⊕ H))) :
    S.row (swapHead J G K).toEmbedding (S.row (d.sumMap (f.sumMap h)) v) =
      S.row (f.sumMap (d.sumMap h)) (S.row (swapHead I F H).toEmbedding v) := by
  rw [← S.row_comp,← S.row_comp]
  have e : (d.sumMap (f.sumMap h)).trans (swapHead J G K).toEmbedding =
      (swapHead I F H).toEmbedding.trans (f.sumMap (d.sumMap h)) := by
    apply Function.Embedding.ext
    rintro (x|x|x) <;> rfl
  rw [e]

theorem SamplerFrame.swap_pin (J : Type) [PinSet J] (v : U (I ⊕ F)) :
    S.row (swapHead I F J).toEmbedding (S.row (shiftRow I (inLeft F J)) v) =
      S.row (shiftRow F (inLeft I J)) (S.row (Equiv.sumComm I F).toEmbedding v) := by
  rw [← S.row_comp,← S.row_comp]
  have e : (shiftRow I (inLeft F J)).trans (swapHead I F J).toEmbedding =
      (Equiv.sumComm I F).toEmbedding.trans (shiftRow F (inLeft I J)) := by
    apply Function.Embedding.ext; intro x; cases x <;> rfl
  rw [e]

theorem SamplerFrame.swap_extra (F : Type) [PinSet F] (v : U (I ⊕ J)) :
    S.row (swapHead I F J).toEmbedding (S.row (shiftRow I (inRight F J)) v) =
      S.row (inRight F (I ⊕ J)) v := by
  rw [← S.row_comp]
  have e : (shiftRow I (inRight F J)).trans (swapHead I F J).toEmbedding =
      inRight F (I ⊕ J) := by
    apply Function.Embedding.ext; intro x; cases x <;> rfl
  rw [e]

theorem SamplerFrame.swap_old (I : Type) [PinSet I] (v : U (F ⊕ J)) :
    S.row (swapHead I F J).toEmbedding (S.row (inRight I (F ⊕ J)) v) =
      S.row (shiftRow F (inRight I J)) v := by
  rw [← S.row_comp]
  have e : (inRight I (F ⊕ J)).trans (swapHead I F J).toEmbedding =
      shiftRow F (inRight I J) := by
    apply Function.Embedding.ext; intro x; cases x <;> rfl
  rw [e]

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn

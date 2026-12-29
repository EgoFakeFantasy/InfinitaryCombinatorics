import Formalizations.KatetovMaximalMADSplitting.Steps
import Formalizations.KatetovMaximalMADSplitting.HighReadAdapters

namespace InfinitaryCombinatorics.Formalizations.KatetovMaximalMADSplitting
open Set Cardinal MADTheory SetIdeal Invariants

variable {E : SIndex → Set ℕ}

theorem highSingleChoice_exists (hbs : boundingNumber = R0.splittingNumber)
    (hE : WholeBlockBank E) (a : Stage E) (ha : a.Small)
    (X : Set ℕ) (hX : ¬ InIdeal a.family X) :
    Nonempty (SingleChoice a X) := by
  obtain ⟨b,hb⟩ := Stage.highRawBranchRead_exists a hbs hE ha X hX
  exact singleChoice_from_read a hbs.ge X b hb

theorem highRowRead_exists (hbs : boundingNumber = R0.splittingNumber)
    (hE : WholeBlockBank E) (a : Stage E) (ha : a.Small)
    (X : ℕ → Set ℕ) (hX : ∀ n, ¬ InIdeal a.family (X n)) :
    Nonempty (RowRead a X) := by
  have escape : ∀ Y, ¬ InIdeal a.family Y →
      ∃ B ⊆ Y, B.Infinite ∧ B ∈ Orthogonal a.family := by
    intro Y hY
    obtain ⟨s⟩ := highSingleChoice_exists hbs hE a ha Y hY
    exact ⟨range s.f,s.subset,infinite_range_of_injective s.mono.injective,s.orthogonal⟩
  have hInf : {n | ¬ InIdeal a.family (X n)}.Infinite := infinite_univ.mono (fun n _ => hX n)
  obtain ⟨b,idx,hidx,hsub⟩ := Stage.highRowBranchRead_exists a hbs hE ha escape X hInf
  exact ⟨⟨b,idx,hidx,hsub⟩⟩

theorem highStepInterface (hbs : boundingNumber = R0.splittingNumber)
    (hE : WholeBlockBank E) :
    StepInterface E (fun b a => b.CardAddedLT a R0.splittingNumber) :=
  smallStepInterface hbs.ge (hbs ▸ boundingNumber_regular) aleph0_lt_splittingNumber
    (highSingleChoice_exists hbs hE) (highRowRead_exists hbs hE)

theorem highStepInterface_LE (hbs : boundingNumber = R0.splittingNumber)
    (hE : WholeBlockBank E) :
    StepInterface E (fun b a => b.CardAddedLE a R0.splittingNumber) :=
  smallStepInterface_LE hbs.ge (hbs ▸ boundingNumber_regular) aleph0_lt_splittingNumber
    (highSingleChoice_exists hbs hE) (highRowRead_exists hbs hE)

end InfinitaryCombinatorics.Formalizations.KatetovMaximalMADSplitting

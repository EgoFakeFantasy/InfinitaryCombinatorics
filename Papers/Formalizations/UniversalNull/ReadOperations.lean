import Formalizations.UniversalNull.JointReading

/-! Boolean calculations with local readings, including quantifiers
over arbitrary fixed index types. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
open MeasureTheory Filter Set SamplerState InfinitaryCombinatorics.Forcing
open scoped ENNReal Topology
universe u
open KeyFiltration DiagonalDensity

open Relative
open scoped InfinitaryCombinatorics.Forcing

open Cardinal
variable {I : Type u} {s : CutLaw} {Q Q' Q'' R W : Type u}
    [CompleteBooleanAlgebra Q] [CompleteBooleanAlgebra Q'] [CompleteBooleanAlgebra Q'']
    [CompleteBooleanAlgebra R] [CompleteBooleanAlgebra W]

variable {G : Routes I} {D : Diagram s G Q} {D' : Diagram s G Q'} {D'' : Diagram s G Q''}

variable {Ω : Type u} [LinearOrder Ω]
variable {J : Type u} {F : Routes J}

variable {S T U : MarkSupport Ω}

variable {p q r : Prep s Ω}

variable {B C : Completion (Joint s Ω)}

variable {a b : p.Q}

theorem Prep.cell_sup (p : Prep s Ω) (a b : p.Q) :
    p.cell (a ⊔ b) = p.cell a ⊔ p.cell b := by
  simpa only [iSup_bool_eq,if_true,if_false,Bool.false_eq_true,↓reduceIte] using
    p.cell_iSup (fun t : Bool => if t then a else b)

theorem Prep.cell_compl (p : Prep s Ω) (a : p.Q) :
    p.cell aᶜ = p.zone ⊓ (p.cell a)ᶜ := by
  have d : p.cell aᶜ ≤ (p.cell a)ᶜ := by
    rw [le_compl_iff_disjoint_right,disjoint_iff,← p.cell_inf,compl_inf_eq_bot,p.cell_bot]
  have j : p.cell a ⊔ p.cell aᶜ = p.zone := by
    rw [← p.cell_sup,sup_compl_eq_top,p.cell_top]
  rw [← j,inf_sup_right,inf_compl_eq_bot,bot_sup_eq,inf_eq_left.mpr d]

theorem Prep.Read.unique (f : p.Read B a) (g : p.Read B b) : a = b :=
  p.cell_inj (f.symm.trans g)

theorem Prep.read_cell (p : Prep s Ω) (a : p.Q) : p.Read (p.cell a) a :=
  inf_eq_right.mpr (p.cell_zone a)

theorem Prep.read_top (p : Prep s Ω) : p.Read ⊤ ⊤ :=
  (inf_top_eq _).trans p.cell_top.symm

theorem Prep.read_bot (p : Prep s Ω) : p.Read ⊥ ⊥ :=
  (inf_bot_eq _).trans p.cell_bot.symm

theorem Prep.Read.inf (f : p.Read B a) (g : p.Read C b) : p.Read (B ⊓ C) (a ⊓ b) := by
  unfold Read at *
  rw [p.cell_inf,← f,← g,inf_inf_inf_comm,inf_idem]

theorem Prep.Read.sup (f : p.Read B a) (g : p.Read C b) : p.Read (B ⊔ C) (a ⊔ b) := by
  unfold Read at *
  rw [inf_sup_left,f,g,p.cell_sup]

theorem Prep.Read.compl (f : p.Read B a) : p.Read Bᶜ aᶜ := by
  unfold Read at *
  rw [p.cell_compl,← f,compl_inf,inf_sup_left,inf_compl_eq_bot,bot_sup_eq]

theorem Prep.read_iSup {ι : Type*} {y : ι → Completion (Joint s Ω)} {x : ι → p.Q}
    (f : ∀ i, p.Read (y i) (x i)) : p.Read (⨆ i, y i) (⨆ i, x i) := by
  unfold Read at *
  rw [p.cell_iSup,inf_iSup_eq]
  exact iSup_congr f

theorem Prep.read_iInf {ι : Type*} {y : ι → Completion (Joint s Ω)} {x : ι → p.Q}
    (f : ∀ i, p.Read (y i) (x i)) : p.Read (⨅ i, y i) (⨅ i, x i) := by
  simpa only [compl_iSup,compl_compl] using (Prep.read_iSup fun i => (f i).compl).compl

theorem Prep.Read.mono (f : p.Read B a) (g : p.Read C b) (l : B ≤ C) : a ≤ b :=
  (Prep.cell_le_iff a b).mp (f.ge.trans ((inf_le_inf_left _ l).trans g.le))

theorem Prep.Read.nonzero (f : p.Read B a) (h : a ≠ ⊥) : B ≠ ⊥ := by
  rintro rfl
  exact h (f.unique p.read_bot)


end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn

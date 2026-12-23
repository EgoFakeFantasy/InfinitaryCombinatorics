import Formalizations.UniversalNull.HistoryChoice

/-! Strategic distributivity of the preparation. The requirements
need only be dense, with no closure assumption. -/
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

theorem HistoryStage.Link.le {κ : Type u} [LinearOrder κ] {t v : κ} {h : t < v}
    {x : HistoryStage s Ω t} {y : HistoryStage s Ω v} (l : x.Link y h) :
    y.now ≤ x.now := by
  obtain ⟨a,_⟩ := l
  exact ⟨a⟩

theorem Prep.play [LinearOrder I] [WellFoundedLT I] (n : #I ≤ 𝔠) (room : Room Ω)
    {U : I → Prep s Ω → Prep s Ω → Prop} (enough : ∀ j p, ∃ q ≤ p, U j p q)
    (p : Prep s Ω) :
    ∃ X : WithTop I → Prep s Ω, Antitone X ∧ (∀ i, X i ≤ p) ∧
      ∀ j : I, ∃ v, (j : WithTop I) < v ∧ (∀ w, (j : WithTop I) < w → v ≤ w) ∧
        U j (X j) (X v) := by
  let W : WithTop I → Prep s Ω → Prep s Ω → Prop := WithTop.recTopCoe (fun _ _ => True) U
  have d : ∀ j p, ∃ q ≤ p, W j p q := by
    intro j a
    induction j using WithTop.recTopCoe with
    | top => exact ⟨a,le_rfl,trivial⟩
    | coe i => exact enough i a
  obtain ⟨o,_,om⟩ := wellFounded_lt.has_min (Set.univ : Set (WithTop I)) ⟨⊤,trivial⟩
  have m (j : WithTop I) : o ≤ j := le_of_not_gt (om j trivial)
  obtain ⟨X,e,h,k⟩ := History.thread (show #(WithTop I) ≤ 𝔠 from small_option n)
    room d o m p
  have down : Antitone (fun i => (X i).now) := by
    intro i j ij
    rcases ij.eq_or_lt with a|a
    · subst i; exact le_rfl
    exact (k i j a).le
  refine ⟨_,down,fun i => e ▸ down (m i),fun j => ?_⟩
  obtain ⟨v,a,b⟩ := wellFounded_lt.has_min (Set.Ioi (j : WithTop I))
    ⟨⊤,WithTop.coe_lt_top _⟩
  have req := (h v).2 j a (fun i l => le_of_not_gt fun z => b i z l)
  rw [(k j v a).choose_spec.1] at req
  exact ⟨v,a,fun w z => le_of_not_gt (b w z),req⟩

theorem Prep.meet (n : #I ≤ 𝔠) (room : Room Ω) {U : I → Prep s Ω → Prop}
    (enough : ∀ j p, ∃ q ≤ p, U j q) (p : Prep s Ω) :
    ∃ r ≤ p, ∀ j, ∃ q, r ≤ q ∧ U j q := by
  obtain ⟨lo,wf⟩ := exists_wellFoundedLT I
  obtain ⟨X,d,h,k⟩ := Prep.play n room (U := fun j _ q => U j q) enough p
  refine ⟨X ⊤,h _,fun j => ?_⟩
  obtain ⟨v,_,_,a⟩ := k j
  exact ⟨X v,d le_top,a⟩


end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn

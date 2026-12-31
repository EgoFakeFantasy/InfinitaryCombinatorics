import Formalizations.UniversalNull.ArrivalAgreement
import Formalizations.UniversalNull.TagPair

/-! Installation keeps the common tags. Each is read in the
original lower cut. Its reading still belongs to every earlier
lower cut required by its ordinal position. -/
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

variable {J : Type u} {F : Routes J} (E : Diagram s (F.stack G) Q)
    {i : I} (h : G.First i)

variable (g : E.Good)

variable {Ω : Type u} [LinearOrder Ω] {a : J → Ω} {x y : I → Ω}
    {l r : TagBook Ω Q}

theorem small_option (u : #I ≤ 𝔠) : #(Option I) ≤ 𝔠 := by
  let f : Option I → I ⊕ ULift.{u} Unit
    | none => .inr ⟨()⟩
    | some i => .inl i
  exact (mk_le_of_injective (show Function.Injective f from by
    rintro (⟨⟩|i) (⟨⟩|j) h <;> simp_all [f])).trans
      (small_sum u ((mk_le_aleph0_iff.mpr inferInstance).trans aleph0_le_continuum))

theorem Diagram.gap_low (j) (p : F.main j) {z}
    (t : (E.later.firstBase h).start.map z ∈ E.Low (.inl j) p) :
    z ∈ (E.gap i).Low j p := by
  obtain ⟨y,e⟩ := t
  refine ⟨y,(E.later.firstBase h).start.inj ?_⟩
  exact (congrArg (fun v => v.map (((E.gap i).cut j).lower y))
    (E.gap_main j p h)).trans e

theorem Diagram.birth_tags (room : Room Ω) (u : #I ≤ 𝔠) (v : #J ≤ 𝔠)
    (p : l.Sound E (Sum.elim a x)) (S : Set Ω)
    (sub : S ⊆ l.dom) (small : ∀ t ∈ S, t < x i) (δ : Ω) :
    ∃ d : TagBook Ω (E.later.bud h (g.pull Sum.inr)).Y,
      d.Full ∧ d.Sound (E.birth h g) (Sum.elim a (fun _ => δ)) ∧
      ∀ t ∈ S, t ∈ d.dom ∧ ∃ z, l.val t = (E.later.firstBase h).start.map z ∧
        d.val t = (E.commonBirth h g).map z := by
  classical
  have k (t) (e : t ∈ S) : ∃ z, (E.later.firstBase h).start.map z = l.val t :=
    p t (sub e) (.inr i) h.main (small t e)
  let z (t) := if e : t ∈ S then (k t e).choose else ⊥
  have eq (t) (e : t ∈ S) : (E.later.firstBase h).start.map (z t) = l.val t := by
    rw [show z t = (k t e).choose from dif_pos e]
    exact (k t e).choose_spec
  let b : TagBook Ω (E.later.bud h (g.pull Sum.inr)).Y :=
    ⟨S,(E.commonBirth h g).map ∘ z,(mk_le_mk_of_subset sub).trans l.small⟩
  have s : b.Sound (E.birth h g) (Sum.elim a (fun _ => δ)) := by
    rintro t e (j|(⟨⟩|j)) m q
    · have r := p t (sub e) (.inl j) m q
      rw [← eq t e] at r
      obtain ⟨y,u⟩ := E.gap_low h j m r
      exact ⟨y,congrArg (E.commonBirth h g).map u⟩
    · exact ⟨(E.later.cut i).lower (z t),rfl⟩
    exact False.elim m
  obtain ⟨d,f,t,j⟩ := s.fill room (small_sum v (small_option u)) (E.birth_good h g).size
  exact ⟨d,f,t,fun w e => ⟨(j w e).1,z w,(eq w e).symm,(j w e).2⟩⟩


end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn

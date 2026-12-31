import Formalizations.UniversalNull.ThinRegion
import Formalizations.UniversalNull.BirthForward
import Formalizations.UniversalNull.RekeyDensity

/-! Forward possible positivity with the original quantifier order.
The table and state family are fixed before the positive event,
the requested region and the mesh bound are supplied. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
open MeasureTheory Filter Set SamplerState InfinitaryCombinatorics.Forcing
open scoped ENNReal Topology
universe u
open KeyFiltration DiagonalDensity

structure Table where
  n : ℕ
  c : Fin n → Cell
  pos : 0 < n
  apart : Apart c

def Table.fits (D : Table) (ν : Measure Input) (L : Set Input) (ε : ℝ≥0∞) : Prop :=
  support D.c ⊆ L ∧ ν (L \ support D.c) < ε ∧ ∀ i, ν (cyl (D.c i)) < ε

def ForwardPossible {B : Type*} [BooleanAlgebra B] (ν : Measure Input)
    (hit : Table → B → Prop) : Prop :=
  ∀ v : B, v ≠ ⊥ → ∀ L, Region L → ∀ ε, 0 < ε → ∃ D, D.fits ν L ε ∧ hit D v

variable (b : Measure Bool) [IsProbabilityMeasure b] (a : Measure ℕ) [IsProbabilityMeasure a]
    (hb : ∀ i, 0 < b {i}) (ha : ∀ i, 0 < a {i})

include hb in
theorem birth_possible {Z : Type*} [TopologicalSpace Z] [CompactSpace Z] [Nonempty Z]
    (F : ∀ n (c : Fin n → Cell), Apart c → Birth.Installed Z (law b a) c) :
    ForwardPossible (law b a) (fun D v => (F D.n D.c D.apart).state v ≠ ⊥) := by
  rintro v hv _ ⟨ne,_,r,rfl⟩ ε pos
  obtain ⟨n,c,hc,hn,eq,mesh,hit⟩ := Birth.forward_hit b a hb F r ne v hv pos
  exact ⟨⟨n,c,hn,hc⟩,⟨eq.le,by simpa only [eq,sdiff_self,measure_empty] using pos,mesh⟩,hit⟩

theorem fits_trans {ν : Measure Input} {L K : Set Input} {ε : ℝ≥0∞}
    (sub : K ⊆ L) (small : ν (L \ K) < ε / 2) {D : Table} (fit : D.fits ν K (ε / 2)) :
    D.fits ν L ε := by
  have half : ε / 2 ≤ ε := (show ε / 2 ≤ ε / 2 + ε / 2 from le_self_add).trans_eq
    (ENNReal.add_halves _)
  refine ⟨fit.1.trans sub,?_,fun i => (fit.2.2 i).trans_le half⟩
  have le : L \ support D.c ⊆ (L \ K) ∪ (K \ support D.c) := by
    intro y hy
    by_cases h : y ∈ K
    · exact Or.inr ⟨h,hy.2⟩
    exact Or.inl ⟨hy.1,h⟩
  exact (measure_mono le).trans_lt ((measure_union_le _ _).trans_lt
    ((ENNReal.add_lt_add small fit.2.1).trans_eq (ENNReal.add_halves _)))

variable {A : Type u} [CompleteBooleanAlgebra A]

include hb ha in
theorem forward_step (Q : Law (law b a) A)
    {old : Table → A → Prop} (ho : ForwardPossible (law b a) old)
    (new : Table → Rand (law b a) A → Prop)
    (transfer : ∀ D q, old D q → ∀ E (m : MeasurableSet E) J, J ⊆ (support D.c)ᶜ →
      ∀ r : ℝ≥0∞, 0 < r → (∀ᶠ y in residual (Point A), y q → r ≤ law b a (fibre E y ∩ J)) →
        new D (event _ E m)) : ForwardPossible (law b a) new := by
  intro v ne L reg ε pos
  have half := ENNReal.half_pos pos.ne'
  obtain ⟨K,hK,sub,err,off⟩ := thin_region b a hb ha v ne reg half
  obtain ⟨E,m,rfl⟩ := event_rep _ v
  obtain ⟨q,nq,r,pr,lb⟩ := event_piece Q m hK.meas.compl off
  obtain ⟨D,hD,hit⟩ := ho q nq K hK _ half
  exact ⟨D,fits_trans sub err hD,transfer D q hit E m _ (compl_subset_compl.mpr hD.1) r pr lb⟩

theorem retained_ac {ν : Measure Input} (D : Table) (k : Input → Input) (mk : Measurable k)
    (back : ∀ S, MeasurableSet S → ν (k ⁻¹' S) = 0 → ν ((support D.c)ᶜ ∩ S) = 0)
    {J : Set Input} (sub : J ⊆ (support D.c)ᶜ) : ν.restrict J ≪ ν.map k := by
  intro S ns
  let T := toMeasurable (ν.map k) S
  have mT : MeasurableSet T := measurableSet_toMeasurable _ _
  have nt : ν.map k T = 0 := (measure_toMeasurable _).trans ns
  rw [Measure.map_apply mk mT] at nt
  apply measure_mono_null (subset_toMeasurable _ S)
  rw [Measure.restrict_apply mT,inter_comm]
  exact measure_mono_null (show J ∩ T ⊆ (support D.c)ᶜ ∩ T from
    fun _ h => ⟨sub h.1,h.2⟩) (back T mT nt)


variable {M W : Table → Type u} [∀ D, CompleteBooleanAlgebra (M D)]
    [∀ D, CompleteBooleanAlgebra (W D)] {p : ∀ D, Point (M D) → A → ℝ≥0∞}
    {r : ∀ D, A → M D}

include hb ha in
theorem rekey_family (Q : Law (law b a) A)
    (e : ∀ D, W D ≃o Rand (law b a) (M D))
    (I : ∀ D, NameIntegral (p D)) (h : ∀ D, StrictName (r D) (p D))
    (old : ForwardPossible (law b a) (fun D q => r D q ≠ ⊥))
    {k : Table → Input → Input} (mk : ∀ D, Measurable (k D))
    (hk : ∀ D, QuasiMeasurePreserving (k D) (law b a) (law b a))
    (back : ∀ D S, MeasurableSet S → law b a (k D ⁻¹' S) = 0 →
      law b a ((support D.c)ᶜ ∩ S) = 0) :
    ForwardPossible (law b a) (fun D v =>
      nextSupport (mk D) (hk D) (e D) (I D) Q v ≠ ⊥) := by
  apply forward_step b a hb ha Q old
  intro D q hq E m J sub t pt lo
  exact rekey_positive (mk D) (hk D) (e D) (I D) Q (h D) m J
    (retained_ac D _ (mk D) (back D) sub) hq pt lo

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn

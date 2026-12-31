import Formalizations.UniversalNull.RandomRecurrence
import Formalizations.UniversalNull.InputMotion

/-! Preservation for recomputed random extensions. The moving section
may be any joint Borel event. On a positive reserved part of the new
factor, all the local moves used for recurrence act trivially. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
open MeasureTheory Filter Set SamplerState InfinitaryCombinatorics.Forcing
open scoped ENNReal Topology
universe u
open KeyFiltration DiagonalDensity

open MeasurableSpace
variable {Ω : Type} [MeasurableSpace Ω] [CountablyGenerated Ω]
    {A : Type u} [CompleteBooleanAlgebra A] {γ : Measure Ω} [IsProbabilityMeasure γ]

def Dynamics.append (α : Dynamics A) (s : Motion Move Ω γ) :
    Dynamics (Extension γ A) where
  map g := ((present γ A).trans (s.iso α.map α.one α.mul g)).trans (present γ A).symm
  one := s.action_one α.map α.one
  mul := s.action_mul α.map α.mul

theorem Dynamics.append_read (α : Dynamics A) (s : Motion Move Ω γ)
    (g : Move) (v : Extension γ A) :
    present γ A ((α.append s).map g v) = s.action α.map g (present γ A v) := rfl

variable (μ : Measure Input) [IsProbabilityMeasure μ]

theorem compression_step (α : Dynamics A) (s : Motion Move Ω γ)
    (h : Compresses μ α)
    (reservePart : ∀ L, Region L → ∀ ε : ℝ, 0 < ε → ∀ v : Rand γ A, v ≠ ⊥ →
      ∃ K, Region K ∧ K ⊆ L ∧ μ.real (L \ K) < ε ∧
        ∃ J, MeasurableSet J ∧ v ⊓ test γ A J ≠ ⊥ ∧ ∀ g, Inside K g → ∀ w ∈ J, s.k g w = w) :
    Compresses μ (α.append s) := by
  intro L reg v nv ε pos
  have ne : present γ A v ≠ ⊥ := fun e => nv ((present γ A).injective
    (e.trans (BotHomClass.map_bot _).symm))
  obtain ⟨K,hK,le,small,J,mJ,nJ,fix⟩ := reservePart L reg _ (half_pos pos) _ ne
  obtain ⟨E,m,rep⟩ := event_rep _ (present γ A v)
  rw [← rep] at nJ
  obtain ⟨q,nq,δ,dpos,lbound⟩ := event_piece (distribution γ A) m mJ nJ
  obtain ⟨n,c,hc,sub,loss,ok⟩ := h K hK q nq _ (half_pos pos)
  refine ⟨n,c,hc,sub.trans le,?_,?_⟩
  · have inc : L \ support c ⊆ (L \ K) ∪ (K \ support c) := by
      intro y u
      by_cases hy : y ∈ K
      · exact Or.inr ⟨hy,u.2⟩
      exact Or.inl ⟨u.1,hy⟩
    refine lt_of_le_of_lt ((measureReal_mono inc).trans (measureReal_union_le _ _)) ?_
    linarith
  intro no
  let T := fun g => s.transform α.map g ⁻¹' E
  have val (g) : present γ A ((α.append s).map g v) = event _ (T g) (s.action_meas α.map g m) := by
    rw [Dynamics.append_read,← rep,s.action_eq]
  have bad := recurrence_null γ μ _ _ T _ val _ _ no
  have mass (g : Move) : ∀ᶠ x in residual (Point A), Inside K g → x (α.map g q) →
      δ ≤ γ (fibre (T g) x) := by
    let i := (α.map g).toCompleteLatticeHom
    filter_upwards [(residual_pull i.toBoundedLatticeHom _ (Relative.proj_gc i)).eventually
      lbound] with x hx
    intro inside xq
    refine (hx xq).trans (measure_mono ?_)
    intro w hw
    change (stonePull (BoundedLatticeHom.ofClass (α.map g)) x,s.k g w) ∈ E
    rw [fix g inside w hw.2]
    exact hw.1
  apply ok
  apply bot_unique
  apply (event_le _ (hs := returns_meas α q K c) (ht := MeasurableSet.empty)).mpr
  apply eventually_curry_iff.mpr
  filter_upwards [bad,eventually_countable_forall.mpr mass] with x hx all
  filter_upwards [hx] with y hy
  intro u
  exfalso
  apply positive_recurrence γ (fun g => fibre (T g) x)
    (fun g => measurable_prodMk_left (s.action_meas α.map g m))
    (fun d g => Sends L c d y g) dpos _ hy
  apply Frequently.mono u
  rintro d ⟨g,k,a⟩
  exact ⟨g,⟨k.1.mono le,k.2⟩,all g k.1 a⟩

theorem compression_fixed (α : Dynamics A) (h : Compresses μ α)
    (γ : Measure Ω) [IsProbabilityMeasure γ] :
    Compresses μ (α.append (fixedMotion Move γ)) := by
  apply compression_step μ α _ h
  intro L reg ε pos v ne
  refine ⟨L,reg,Subset.rfl,by simpa using pos,univ,MeasurableSet.univ,?_,fun _ _ _ _ => rfl⟩
  have e : test γ A univ = ⊤ := by rw [test_eq _ _ MeasurableSet.univ]; rfl
  rwa [e,inf_top_eq]

variable (b : Measure Bool) [IsProbabilityMeasure b] (a : Measure ℕ) [IsProbabilityMeasure a]
    (hb : ∀ i, 0 < b {i}) (ha : ∀ i, 0 < a {i})


theorem compression_diagonal (α : Dynamics A) (h : Compresses (law b a) α) :
    Compresses (law b a) (α.append (inputMotion b a hb ha)) := by
  apply compression_step _ α _ h
  intro L reg ε pos v ne
  obtain ⟨K,hK,le,loss,n⟩ := thin_region b a hb ha v ne reg (ENNReal.ofReal_pos.mpr pos)
  have small := ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top loss
  rw [ENNReal.toReal_ofReal pos.le] at small
  exact ⟨K,hK,le,small,Kᶜ,hK.meas.compl,n,fun g k y hy => k.inv y hy⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn

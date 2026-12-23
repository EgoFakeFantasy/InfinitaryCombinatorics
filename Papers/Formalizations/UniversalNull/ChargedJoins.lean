import Formalizations.UniversalNull.GroveProbes
import InfinitaryCombinatorics.Forcing.ChainCondition

/-! A global strictly positive charge extends across a relative
probability name. Countable support for joins uses finite additivity
and strict positivity only. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
open MeasureTheory Filter Set SamplerState InfinitaryCombinatorics.Forcing
open scoped ENNReal Topology
universe u
open KeyFiltration DiagonalDensity

open scoped InfinitaryCombinatorics.Forcing
open TopologicalSpace

variable {M N : Type u} [CompleteBooleanAlgebra M] [CompleteBooleanAlgebra N]

open Cardinal

def Charged (M : Type u) [CompleteBooleanAlgebra M] :=
  ∃ p : M → ℝ≥0∞, Charge p ∧ ∀ v, v ≠ ⊥ → 0 < p v

theorem Charged.restrict (h : Charged N) (i : CompleteLatticeHom M N)
    (hi : Function.Injective i) : Charged M := by
  obtain ⟨p,hp,a⟩ := h
  refine ⟨_,hp.pull i.toBoundedLatticeHom,fun x n => a (i x) ?_⟩
  rwa [ne_eq,← BotHomClass.map_bot i,hi.eq_iff]

theorem Charged.extend (h : Charged M) {i : CompleteLatticeHom M N} (q : Over i) :
    Charged N := by
  obtain ⟨p,hp,a⟩ := h
  obtain ⟨I,unit,hom,read⟩ := hp.integral
  obtain ⟨z,hz,c,_⟩ := q.property.realize
  refine ⟨_,average_charge I unit z hz.charge,?_⟩
  intro v n
  have ne : project i v ≠ ⊥ := by
    rw [ne_eq,← le_bot_iff,project_le,BotHomClass.map_bot,le_bot_iff]
    exact n
  obtain ⟨d,nd,_,r,hr,fin,lb⟩ := positive_piece (c v) (hz.support v) _ ne le_rfl
  apply (ENNReal.mul_pos hr.ne' (a d nd).ne').trans_le
  rw [← read,← hom r fin]
  apply RandomState.mono
  intro y
  by_cases hy : y d
  · simp only [indicator_of_mem (show y ∈ traceSet d from hy),mul_one]
    exact lb y hy
  simp [indicator_of_notMem (show y ∉ traceSet d from hy)]

variable {ι : Type u}

theorem Charged.countable_join (h : Charged M) (a : ι → M) :
    ∃ w : ℕ → Finset ι, (⨆ n, (w n).sup a) = ⨆ i, a i := by
  classical
  obtain ⟨p,hp,pos⟩ := h
  let r (s : Finset ι) := p (s.sup a)
  obtain ⟨u,_,t,k⟩ := exists_seq_tendsto_sSup (range_nonempty r) (OrderTop.bddAbove _)
  choose w ew using k
  let d := ⨆ n, (w n).sup a
  have lim : Tendsto (fun n => p ((w n).sup a)) atTop (𝓝 (sSup (range r))) := by
    rwa [show (fun n => p ((w n).sup a)) = u from funext ew]
  have fin : sSup (range r) ≠ ∞ := by
    refine ne_top_of_le_ne_top ENNReal.one_ne_top (sSup_le ?_)
    rintro _ ⟨s,rfl⟩
    exact (hp.mono le_top).trans_eq hp.2.1
  refine ⟨w,le_antisymm (iSup_le fun n => Finset.sup_le fun i _ => le_iSup a i)
    (iSup_le fun i => ?_)⟩
  change a i ≤ d
  rw [← disjoint_compl_right_iff,disjoint_iff]
  by_contra no
  let b := a i ⊓ dᶜ
  have add (n) : p ((w n).sup a) + p b ≤ sSup (range r) := by
    have z : (w n).sup a ⊓ b = ⊥ :=
      disjoint_iff.mp (disjoint_compl_right.mono (le_iSup (fun n => (w n).sup a) n) inf_le_right)
    rw [← hp.2.2 _ _ z]
    apply le_trans _ (le_sSup (mem_range_self (f := r) (insert i (w n))))
    apply hp.mono
    rw [Finset.sup_insert,sup_comm]
    exact sup_le_sup inf_le_left le_rfl
  have ub := le_of_tendsto (lim.add (tendsto_const_nhds (x := p b))) (Eventually.of_forall add)
  exact not_le_of_gt (by
    simpa only [add_zero] using (ENNReal.add_lt_add_iff_left fin).mpr (pos b no)) ub

theorem Charged.ccc (h : Charged M) : ChainCondition ℵ₁ M := by
  classical
  intro A pos pair
  obtain ⟨w,e⟩ := h.countable_join (fun a : A => a.val)
  have cov : (⋃ n, (w n : Set A)) = Set.univ := by
    apply eq_univ_of_forall
    intro v
    by_contra no
    apply pos _ v.property
    have le : v.val ≤ ⨆ n, (w n).sup (fun a : A => a.val) := by
      rw [e]; exact le_iSup (fun a : A => a.val) v
    have d : (⨆ n, (w n).sup (fun a : A => a.val)) ≤ v.valᶜ := by
      refine iSup_le fun n => Finset.sup_le fun j hj => ?_
      rw [le_compl_iff_disjoint_right,disjoint_iff]
      apply pair j.property v.property
      intro eq
      exact no (mem_iUnion.mpr ⟨n,Subtype.ext eq ▸ hj⟩)
    exact bot_unique ((le_inf le_rfl (le.trans d)).trans inf_compl_eq_bot.le)
  rw [lt_aleph_one_iff,mk_le_aleph0_iff,← Set.countable_univ_iff,← cov]
  exact countable_iUnion fun n => (w n).countable_toSet

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn

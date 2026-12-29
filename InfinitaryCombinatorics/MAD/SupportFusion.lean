import Mathlib.Topology.GDelta.Basic
import Mathlib.Topology.Compactness.Lindelof
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.Metrizable.Real
import Mathlib.Topology.MetricSpace.Polish
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Localizing a finite-valued support map

Assume the union of the supports is uncountable and each individual
hit is Gδ. On a Gδ restriction, remove a fixed finite set of labels.
The remaining labels still have uncountable union, but each co-occurs
with only countably many others. Otherwise nested neighborhoods force a
single parameter to realize infinitely many labels.
-/

namespace InfinitaryCombinatorics.MADTheory
open Set Filter TopologicalSpace Metric
open scoped Topology

namespace SupportFusion

variable {P E : Type} {S : P → Set E}

private def region (S : P → Set E) (F : Set E) (U : Set P) : Set P :=
  {p ∈ U | F ⊆ S p}

private theorem region_isGδ [TopologicalSpace P] (hh : ∀ e, IsGδ {p | e ∈ S p})
    {U : Set P} (ho : IsOpen U) {F : Set E} (hf : F.Finite) :
    IsGδ (region S F U) := by
  have : Countable F := hf.countable.to_subtype
  have eq : region S F U = U ∩ ⋂ e : F, {p | e.val ∈ S p} := by
    ext p
    exact and_congr_right fun _ => ⟨fun h => mem_iInter.mpr fun e => h e.property,
      fun h e he => mem_iInter.mp h ⟨e,he⟩⟩
  rw [eq]
  exact ho.isGδ.inter (IsGδ.iInter fun e => hh e.val)

private theorem shrink [MetricSpace P] [SecondCountableTopology P]
    (S : P → Set E) {W V : Set P} {F : Set E} (ho : IsOpen V) (sub : W ⊆ V)
    (many : ¬ (⋃ p ∈ W, S p \ F).Countable) {ε : ℝ} (pos : 0 < ε) :
    ∃ U : Set P, IsOpen U ∧ closure U ⊆ V ∧ Bornology.IsBounded U ∧ diam U ≤ ε ∧
      ¬ (⋃ p ∈ W ∩ U, S p \ F).Countable := by
  have localBall (p : W) : ∃ r : ℝ, 0 < r ∧ closedBall p.val r ⊆ V ∧ 2*r ≤ ε := by
    obtain ⟨r,hr,ins⟩ := nhds_basis_closedBall.mem_iff.mp (ho.mem_nhds (sub p.property))
    exact ⟨min r (ε/2),lt_min hr (half_pos pos),
      (closedBall_subset_closedBall (min_le_left _ _)).trans ins,
      (mul_le_mul_of_nonneg_left (min_le_right _ _) (zero_le_two : (0:ℝ) ≤ 2)).trans_eq
        (mul_div_cancel₀ _ two_ne_zero)⟩
  choose r rp inc size using localBall
  let B (p : W) := ball p.val (r p)
  have cov : W ⊆ ⋃ p, B p := fun x hx => mem_iUnion.mpr
    ⟨⟨x,hx⟩,mem_ball_self (rp ⟨x,hx⟩)⟩
  obtain ⟨D,dc,cover⟩ := (IsLindelof.of_coe (s := W)).elim_countable_subcover B
    (fun _ => isOpen_ball) cov
  by_contra no
  have small (q : W) : (⋃ p ∈ W ∩ B q, S p \ F).Countable := by
    by_contra bad
    exact no ⟨B q,isOpen_ball,closure_ball_subset_closedBall.trans (inc q),isBounded_ball,
      (diam_ball (rp q).le).trans (size q),bad⟩
  apply many
  apply (dc.biUnion fun q _ => small q).mono
  intro e he
  obtain ⟨p,hp,l⟩ := mem_iUnion₂.mp he
  obtain ⟨q,hq,b⟩ := mem_iUnion₂.mp (cover hp)
  exact mem_iUnion₂.mpr ⟨q,hq,mem_iUnion₂.mpr ⟨p,⟨hp,b⟩,l⟩⟩

private structure Stage [TopologicalSpace P] (S : P → Set E) where
  core : Set E
  window : Set P
  fin : core.Finite
  op : IsOpen window
  many : ¬ (⋃ p ∈ region S core window, S p \ core).Countable

private theorem Stage.nonempty [TopologicalSpace P] (s : Stage S) : s.window.Nonempty := by
  by_contra h
  apply s.many
  exact (countable_empty (α := E)).mono fun e he => by
    obtain ⟨p,hp,_⟩ := mem_iUnion₂.mp he
    exact (h ⟨p,hp.1⟩).elim

private def Meets (O : E → ℕ → Set P) (n : ℕ) (F : Set E) :=
  ⋂ e ∈ F, ⋂ i ∈ Iic n, O e i

private def Extends [MetricSpace P] (O : E → ℕ → Set P) (n : ℕ) (s t : Stage S) : Prop :=
  s.core ⊂ t.core ∧ closure t.window ⊆ s.window ∩ Meets O n t.core ∧
    Bornology.IsBounded t.window ∧ diam t.window ≤ 1 / ((n : ℝ) + 1)

private theorem extend [MetricSpace P] [SecondCountableTopology P]
    (O : E → ℕ → Set P) (op : ∀ e i, IsOpen (O e i))
    (eq : ∀ e, {p | e ∈ S p} = ⋂ i, O e i)
    (n : ℕ) (s : Stage S)
    (bad : ∃ e, ¬ (⋃ p ∈ {p ∈ region S s.core s.window | e ∈ S p \ s.core},
      S p \ s.core).Countable) :
    ∃ t : Stage S, Extends O n s t := by
  obtain ⟨e,he⟩ := bad
  let F := insert e s.core
  have fin := s.fin.insert e
  let W := region S F s.window
  have fresh : e ∉ s.core := by
    intro m
    apply he
    apply (countable_empty (α := E)).mono
    intro y hy
    obtain ⟨p,hp,_⟩ := mem_iUnion₂.mp hy
    exact (hp.2.2 m).elim
  have many : ¬ (⋃ p ∈ W, S p \ F).Countable := by
    intro h
    apply he
    apply (h.insert e).mono
    intro y hy
    obtain ⟨p,hp,m⟩ := mem_iUnion₂.mp hy
    by_cases same : y = e
    · exact Or.inl same
    exact Or.inr (mem_iUnion₂.mpr ⟨p,⟨hp.1.1,insert_subset hp.2.1 hp.1.2⟩,
      m.1,fun k => k.elim same m.2⟩)
  have sub : W ⊆ s.window ∩ Meets O n F := by
    intro p hp
    refine ⟨hp.1,mem_iInter₂.mpr fun x hx => mem_iInter₂.mpr fun i _ => ?_⟩
    have h : p ∈ {q | x ∈ S q} := hp.2 hx
    rw [eq] at h
    exact mem_iInter.mp h i
  have ho : IsOpen (s.window ∩ Meets O n F) :=
    s.op.inter (fin.isOpen_biInter fun x _ => (finite_Iic n).isOpen_biInter fun i _ => op x i)
  have pos : 0 < 1 / ((n : ℝ) + 1) := one_div_pos.mpr (by positivity)
  obtain ⟨U,uo,small,bdd,d,h⟩ := shrink S ho sub many pos
  have live : ¬ (⋃ p ∈ region S F U, S p \ F).Countable := by
    intro h'
    apply h
    apply h'.mono
    intro y hy
    obtain ⟨p,hp,m⟩ := mem_iUnion₂.mp hy
    exact mem_iUnion₂.mpr ⟨p,⟨hp.2,hp.1.2⟩,m⟩
  exact ⟨⟨F,U,fin,uo,live⟩,ssubset_insert fresh,small,bdd,d⟩

private theorem limit [MetricSpace P] [CompleteSpace P] {O : E → ℕ → Set P}
    (eq : ∀ e, {p | e ∈ S p} = ⋂ i, O e i) (s : ℕ → Stage S)
    (step : ∀ n, Extends O n (s n) (s (n+1))) :
    ∃ p, (S p).Infinite := by
  let C (n : ℕ) := closure (s (n+1)).window
  have co : Antitone C := antitone_nat_of_succ_le fun n =>
    (step (n+1)).2.1.trans (inter_subset_left.trans subset_closure)
  have ne (N : ℕ) : (⋂ n ≤ N, C n).Nonempty := by
    obtain ⟨p,hp⟩ := (s (N+1)).nonempty
    exact ⟨p,mem_iInter₂.mpr fun _ h => co h (subset_closure hp)⟩
  have tend : Tendsto (fun n => diam (C n)) atTop (𝓝 0) := by
    apply squeeze_zero (fun n => diam_nonneg) _ (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    intro n
    simpa only [C,diam_closure] using (step n).2.2.2
  obtain ⟨p,hp⟩ := Metric.nonempty_iInter_of_nonempty_biInter (s := C)
    (fun _ => isClosed_closure) (fun n => (step n).2.2.1.closure) ne tend
  have mono : StrictMono (fun n => (s n).core) :=
    strictMono_nat_of_lt_succ fun n => (step n).1
  have sub (n : ℕ) : (s n).core ⊆ S p := by
    intro e he
    change p ∈ {x | e ∈ S x}
    rw [eq e]
    refine mem_iInter.mpr fun i => ?_
    let k := max n i
    have mem := ((step k).2.1 (mem_iInter.mp hp k)).2
    have he' : e ∈ (s (k+1)).core :=
      mono.monotone ((le_max_left n i).trans (Nat.le_succ k)) he
    exact mem_iInter₂.mp (mem_iInter₂.mp mem e he') i (le_max_right n i)
  refine ⟨p,fun hf => ?_⟩
  exact (infinite_range_of_injective mono.injective)
    (hf.powerset.subset (range_subset_iff.mpr fun n => sub n))

end SupportFusion
open SupportFusion

theorem support_local {P E : Type} [TopologicalSpace P] [PolishSpace P]
    (S : P → Set E) (hfin : ∀ p, (S p).Finite) (hh : ∀ e, IsGδ {p | e ∈ S p})
    (hu : ¬ (⋃ p, S p).Countable) :
    ∃ (F : Set E) (T : Set P), F.Finite ∧ IsGδ T ∧
      ¬ (⋃ p ∈ T, S p \ F).Countable ∧
      ∀ e, (⋃ p ∈ {p ∈ T | e ∈ S p \ F}, S p \ F).Countable := by
  let := TopologicalSpace.upgradeIsCompletelyMetrizable P
  choose O op eq using fun e => (hh e).eq_iInter_nat
  have init : ¬ (⋃ p ∈ region S ∅ univ, S p \ ∅).Countable := by
    simpa [region] using hu
  let first : Stage S := ⟨∅,univ,finite_empty,isOpen_univ,init⟩
  by_contra no
  have next (n : ℕ) (s : Stage S) : ∃ t : Stage S, Extends O n s t := by
    apply SupportFusion.extend O op eq n s
    by_contra! stop
    exact no ⟨s.core,_,s.fin,region_isGδ hh s.op s.fin,s.many,stop⟩
  choose f hf using next
  let s : ℕ → Stage S := Nat.rec first f
  obtain ⟨p,hp⟩ := SupportFusion.limit eq s (fun n => hf n (s n))
  exact hp (hfin p)

end InfinitaryCombinatorics.MADTheory

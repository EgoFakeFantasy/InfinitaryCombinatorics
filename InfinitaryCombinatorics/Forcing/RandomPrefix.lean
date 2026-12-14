import InfinitaryCombinatorics.Forcing.RandomNoP
import InfinitaryCombinatorics.MAD.SacksTrace
import InfinitaryCombinatorics.Invariants.Null
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.MeasureTheory.Measure.Regular

/-!
# Finite prefix tests modulo summable errors

Brendle–Yatabe, Theorem 2.4.9. At the nth strictly increasing
level of the binary tree we read the nth measurable event with
summable errors. One null exceptional set suffices for *all* old
sets of indices. No independence of the events is assumed.
-/

namespace InfinitaryCombinatorics.Forcing.Random.Prefix
open Set Filter MeasureTheory Invariants.Cichon
open scoped ENNReal

abbrev Word := List Bool

theorem finite_level (n : ℕ) : {s : Word | s.length = n}.Finite := by
  induction n with
  | zero =>
    exact (finite_singleton ([] : Word)).subset fun _ h => List.length_eq_zero_iff.mp h
  | succ n ih =>
    apply ((finite_univ (α := Bool)).prod ih |>.image (fun t => t.1 :: t.2)).subset
    rintro (_|⟨x,xs⟩) h
    · exact (Nat.succ_ne_zero _ (Eq.symm h)).elim
    exact ⟨(x,xs),⟨mem_univ _,Nat.succ.inj h⟩,rfl⟩

def puff (F : Set Sacks.Space) (d : ℕ) := {x : Sacks.Space | ∃ y ∈ F, PiNat.res x d = PiNat.res y d}

theorem squeeze {F U : Set Sacks.Space} (cl : IsClosed F) (op : IsOpen U) (sub : F ⊆ U) :
    ∃ k : ℕ, ∀ d ≥ k, puff F d ⊆ U := by
  classical
  choose r hr using fun x : F => cylinder_inside op (sub x.property)
  obtain ⟨T,cover⟩ := cl.isCompact.elim_finite_subcover (fun x : F => PiNat.cylinder x.val (r x))
    (fun _ => PiNat.isOpen_cylinder _ _ _) (fun x h =>
      mem_iUnion.mpr ⟨⟨x,h⟩,PiNat.self_mem_cylinder _ _⟩)
  refine ⟨T.sup r,?_⟩
  rintro d hd x ⟨y,hy,e⟩
  obtain ⟨i,m,l⟩ := mem_iUnion₂.mp (cover hy)
  apply hr i
  have v : x ∈ PiNat.cylinder y d := by rwa [PiNat.cylinder_eq_res]
  have w := PiNat.cylinder_anti y ((Finset.le_sup (f := r) m).trans hd) v
  rw [PiNat.cylinder_eq_res] at l w ⊢
  exact Eq.trans w l

theorem sandwich {E : Set Sacks.Space} (h : MeasurableSet E) {ε : ℝ≥0∞} (pos : ε ≠ 0) :
    ∃ F : Set Sacks.Space, ∃ k : ℕ, ∃ G : Set Sacks.Space, law G ≤ ε+ε ∧
      ∀ d ≥ k, ∀ x ∉ G, (x ∈ puff F d ↔ x ∈ E) := by
  obtain ⟨U,subU,op,_,mU⟩ := h.exists_isOpen_diff_lt (measure_ne_top law E) pos
  obtain ⟨F,subF,cl,mF⟩ := h.exists_isClosed_diff_lt (measure_ne_top law E) pos
  obtain ⟨k,hk⟩ := squeeze cl op (subF.trans subU)
  refine ⟨F,k,(U \ E) ∪ (E \ F),(measure_union_le _ _).trans (add_le_add mU.le mF.le),
    fun d hd x hG => ⟨?_,?_⟩⟩
  · exact fun hp => Classical.byContradiction fun hE => hG (Or.inl ⟨hk d hd hp,hE⟩)
  intro hE
  have hF : x ∈ F := Classical.byContradiction fun u => hG (Or.inr ⟨hE,u⟩)
  exact ⟨x,hF,rfl⟩

theorem levels (k : ℕ → ℕ) : ∃ d : ℕ → ℕ, StrictMono d ∧ ∀ n, k n ≤ d n := by
  let d : ℕ → ℕ := Nat.rec (k 0) (fun n a => max (k (n+1)) (a+1))
  refine ⟨d,strictMono_nat_of_lt_succ fun n => lt_of_lt_of_le (Nat.lt_succ_self (d n))
    (le_max_right _ _),?_⟩
  rintro (_|n)
  · exact le_rfl
  exact le_max_left _ _

theorem approximate {E : ℕ → Set Sacks.Space} (m : ∀ i, MeasurableSet (E i)) :
    ∃ F : ℕ → Set Sacks.Space, ∃ d : ℕ → ℕ, StrictMono d ∧
      ∃ Z : Set Sacks.Space, law Z = 0 ∧ ∀ x ∉ Z, ∃ n : ℕ, ∀ i ≥ n,
        (x ∈ puff (F i) (d i) ↔ x ∈ E i) := by
  obtain ⟨ε,pos,small⟩ := ENNReal.exists_pos_sum_of_countable'
    (ε := 1) one_ne_zero ℕ
  choose F k G bound ok using fun i => sandwich (m i) (pos i).ne'
  obtain ⟨d,hd,ge⟩ := levels k
  refine ⟨F,d,hd,⋂ n : ℕ, ⋃ i ≥ n, G i,?_,?_⟩
  · rw [show (⋂ n : ℕ, ⋃ i ≥ n, G i) = limsup G atTop from
      limsup_eq_iInf_iSup_of_nat.symm]
    apply measure_limsup_atTop_eq_zero
    have t := small.trans ENNReal.one_lt_top
    have h := ENNReal.tsum_le_tsum bound
    rw [ENNReal.tsum_add] at h
    exact (h.trans_lt (ENNReal.add_lt_top.mpr ⟨t,t⟩)).ne
  intro x hx
  simp only [mem_iInter,mem_iUnion,not_forall] at hx
  obtain ⟨n,hn⟩ := hx
  refine ⟨n,fun i hi => ok i _ (ge i) x (fun h => hn ⟨i,hi,h⟩)⟩

end InfinitaryCombinatorics.Forcing.Random.Prefix

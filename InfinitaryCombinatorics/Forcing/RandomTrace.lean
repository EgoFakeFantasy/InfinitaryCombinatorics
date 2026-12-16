import InfinitaryCombinatorics.Forcing.RandomRows
import InfinitaryCombinatorics.MAD.Katetov

/-!
# Single random indestructibility and the trace of the null ideal

Brendle–Yatabe, *Forcing indestructibility of MAD families*,
Theorem 2.4.9 (i)–(iii). Unlike the Cohen trace, test every
positive domain and use finite-to-one maps, not just injections.
-/
namespace InfinitaryCombinatorics.Forcing.Random
open Set SetIdeal MeasureTheory Invariants.Cichon MADTheory
open Prefix

def trace : SetIdeal Word where
  Small W := law (Sacks.visits {w | W w}) = 0
  empty_small := by
    apply measure_mono_null _ (measure_empty (μ := law))
    intro x hx
    obtain ⟨_,_,h⟩ := hx 0
    exact h
  subset_small := by
    intro W U h l
    apply measure_mono_null _ h
    intro x hx m
    obtain ⟨n,r,hn⟩ := hx m
    exact ⟨n,r,l _ hn⟩
  union_small := by
    intro W U h l
    apply measure_mono_null _ (measure_union_null h l)
    intro x hx
    by_cases a : x ∈ Sacks.visits {t | W t}
    · exact Or.inl a
    change ¬ ∀ m : ℕ, ∃ n ≥ m, W (PiNat.res x n) at a
    push Not at a
    obtain ⟨M,hM⟩ := a
    refine Or.inr fun m => ?_
    obtain ⟨n,r,hn⟩ := hx (max m M)
    exact ⟨n,(le_max_left _ _).trans r,Or.resolve_left hn (hM n ((le_max_right _ _).trans r))⟩

theorem trace_small {W : Set Word} : trace.Small (· ∈ W) ↔ law (Sacks.visits W) = 0 := Iff.rfl

theorem trace_admissible : Admissible trace := by
  constructor
  · have eq : Sacks.visits univ = univ :=
      eq_univ_of_forall fun x n => ⟨n,le_rfl,mem_univ _⟩
    intro h
    apply null_proper
    change law univ = 0
    rw [← eq]
    exact trace_small.mp h
  intro s
  apply measure_mono_null _ (measure_empty (μ := law))
  intro x hx
  obtain ⟨n,r,h⟩ := hx (s.length+1)
  have e := congrArg List.length (show PiNat.res x n = s from h)
  rw [PiNat.res_length] at e
  exact (Nat.not_succ_le_self _ (r.trans_eq e)).elim

namespace Read
variable {W : Set Word} (f : W → ℕ)
def patch (i : ℕ) := {x : Sacks.Space | ∃ n, ∃ h : PiNat.res x n ∈ W, f ⟨_,h⟩ = i}

theorem open_patch (i) : IsOpen (patch f i) := by
  apply isOpen_iff_forall_mem_open.mpr
  rintro x ⟨n,h,rfl⟩
  refine ⟨PiNat.cylinder x n,?_,PiNat.isOpen_cylinder _ _ _,PiNat.self_mem_cylinder _ _⟩
  intro y m
  rw [PiNat.cylinder_eq_res] at m
  exact ⟨n,m.symm ▸ h,congrArg f (Subtype.ext m)⟩

theorem recur_visits (a : Set ℕ) :
    Hits.recur (patch f) a ⊆ Sacks.visits (Subtype.val '' (f ⁻¹' a)) := by
  intro x h n
  let T := {m : ℕ | m < n ∧ PiNat.res x m ∈ W}
  have fin : T.Finite := (finite_lt_nat n).subset fun _ l => l.1
  let g := fun m : T => f ⟨_,m.property.2⟩
  haveI := fin.fintype
  obtain ⟨b,l⟩ := (finite_range g).bddAbove
  obtain ⟨i,⟨inA,k⟩,m,p,e⟩ := mem_iUnion₂.mp (mem_iInter.mp h (b+1))
  refine ⟨m,le_of_not_gt fun small => k ?_,⟨_,p⟩,show f ⟨_,p⟩ ∈ a from e.symm ▸ inA,rfl⟩
  exact Nat.lt_succ_of_le (l ⟨⟨m,small,p⟩,e⟩)

theorem visits_recur :
    Sacks.visits W ⊆ Hits.recur (patch f) univ ∪
      ⋃ i, Sacks.visits (Subtype.val '' (f ⁻¹' {i})) := by
  intro x hx
  by_cases e : x ∈ ⋃ i, Sacks.visits (Subtype.val '' (f ⁻¹' {i}))
  · exact Or.inr e
  refine Or.inl (mem_iInter.mpr fun n => ?_)
  have h (i : ℕ) : ∃ m : ℕ, ∀ j ≥ m,
      PiNat.res x j ∉ Subtype.val '' (f ⁻¹' {i}) := by
    by_contra! bad
    exact e (mem_iUnion.mpr ⟨i,bad⟩)
  choose m hm using h
  obtain ⟨j,l,d⟩ := hx ((Finset.range n).sup m)
  let w : W := ⟨_,d⟩
  refine mem_iUnion₂.mpr ⟨f w,⟨mem_univ _,?_⟩,j,d,rfl⟩
  intro k
  exact hm (f w) j ((Finset.le_sup (f := m) (Finset.mem_range.mpr k)).trans l)
    ⟨w,rfl,rfl⟩

end Read

abbrev Single := Completion (Poset law)

def Indestructible (J : SetIdeal ℕ) : Prop :=
  ∀ p : Single, ∀ v : ℕ → Single, p ≤ infiniteValue v →
    (∀ a : Set ℕ, J.Small (· ∈ a) → p ≤ finiteOn v a) → p = ⊥

variable {J : SetIdeal ℕ}

theorem universal_hit (v : ℕ → Single) : meetValue v univ = infiniteValue v := by
  unfold meetValue
  refine congrArg infiniteValue ?_
  funext i
  simp only [Pi.inf_apply,checkSubset,Set.mem_univ,if_true]
  exact inf_top_eq _

theorem hit_test (h : Indestructible J) (hj : Admissible J)
    (W : Set Word) (pos : Positive trace W) (f : W → ℕ) :
    ∃ a : Set ℕ, J.Small (· ∈ a) ∧ Positive trace (Subtype.val '' (f ⁻¹' a)) := by
  by_contra! bad
  have small (s) (m : J.Small (· ∈ s)) : law (Sacks.visits (Subtype.val '' (f ⁻¹' s))) = 0 :=
    trace_small.mp (not_not.mp (bad s m))
  let E := Read.patch f
  have m (i) : MeasurableSet (E i) := (Read.open_patch _ _).measurableSet
  let v i := value law (E i)
  have read (s : Set ℕ) : value law (Hits.recur E s) = meetValue v s :=
    (Hits.value_recur law m (v := v) (p := ⊤)
      (fun _ => (top_inf_eq _).symm) s).trans (top_inf_eq _)
  have l : infiniteValue v = ⊥ := by
    apply h _ v le_rfl
    intro a ha
    have z := measure_mono_null (Read.recur_visits f a) (small a ha)
    rw [finiteOn_eq,← read,(value_bot (Hits.measurable_recur m _)).mpr z,compl_bot]
    exact le_top
  have z := (value_bot (μ := law) (Hits.measurable_recur m univ)).mp
    ((read _).trans ((universal_hit v).trans l))
  exact pos (trace_small.mpr (measure_mono_null (Read.visits_recur f)
    (measure_union_null z (measure_iUnion_null fun i => small _ (hj.2 i)))))

theorem of_finite_rows (h : ∀ W : Set Word, Positive trace W → ∀ f : W → ℕ,
    FiniteToOne f → ∃ a : Set ℕ, J.Small (· ∈ a) ∧ Positive trace (Subtype.val '' (f ⁻¹' a))) :
    Indestructible J := by
  intro p v inf miss
  by_contra nz
  choose E m ve using fun i => representative (p ⊓ v i)
  obtain ⟨W,f,fin,t⟩ := presentation m
  have eq (s : Set ℕ) : trace.Small (· ∈ Subtype.val '' (f ⁻¹' s)) ↔
      p ⊓ meetValue v s = ⊥ := by
    rw [trace_small,t,← value_bot (Hits.measurable_recur m _),Hits.value_recur law m ve]
  have pos : Positive trace W := by
    intro u
    apply nz
    rw [← inf_of_le_left inf,← universal_hit v]
    apply (eq univ).mp
    exact trace.subset_small u (by rintro _ ⟨w,_,rfl⟩;exact w.property)
  obtain ⟨a,m,l⟩ := h W pos f fin
  exact l ((eq a).mpr (bot_unique ((inf_le_inf_right _ ((miss a m).trans_eq
    (finiteOn_eq v a))).trans compl_inf_eq_bot.le)))

theorem iff_rows (hj : Admissible J) : Indestructible J ↔
    ∀ W : Set Word, Positive trace W → ∀ f : W → ℕ,
    ∃ a : Set ℕ, J.Small (· ∈ a) ∧ Positive trace (Subtype.val '' (f ⁻¹' a)) :=
  ⟨fun h => hit_test h hj,fun h => of_finite_rows fun W p f _ => h W p f⟩

theorem iff_finite_rows (hj : Admissible J) : Indestructible J ↔
    ∀ W : Set Word, Positive trace W → ∀ f : W → ℕ, FiniteToOne f →
    ∃ a : Set ℕ, J.Small (· ∈ a) ∧ Positive trace (Subtype.val '' (f ⁻¹' a)) :=
  ⟨fun h W p f _ => hit_test h hj W p f, of_finite_rows⟩

theorem mad_iff {A : Set (Set ℕ)} :
    (∀ p : Single, ∀ v : ℕ → Single, p ≤ infiniteValue v →
      (∀ a ∈ A, p ≤ finiteOn v a) → p = ⊥) ↔ Indestructible (generatedIdeal A) := by
  constructor
  · exact fun h p v e m => h p v e fun _ l => m _ (inIdeal_of_mem l)
  exact fun h p v e m => h p v e fun _ l => finiteOn_ideal l m

theorem mad_iff_finite_rows {A : Set (Set ℕ)} (ad : R0.AlmostDisjoint A) :
    (∀ p : Single, ∀ v : ℕ → Single, p ≤ infiniteValue v →
      (∀ a ∈ A, p ≤ finiteOn v a) → p = ⊥) ↔
    ∀ W : Set Word, Positive trace W → ∀ f : W → ℕ, FiniteToOne f →
      ∃ a : Set ℕ, InIdeal A a ∧ Positive trace (Subtype.val '' (f ⁻¹' a)) :=
  mad_iff.trans (iff_finite_rows (generated_admissible ad))

end InfinitaryCombinatorics.Forcing.Random

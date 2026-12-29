import InfinitaryCombinatorics.MAD.SupportSpread
import Mathlib.Topology.MetricSpace.CantorScheme
import Mathlib.Topology.MetricSpace.Perfect
import Mathlib.Topology.Metrizable.Real

/-!
# Separating finite-support codes by arbitrary colors

A coloring of a Polish space with uncountably many colors admits a continuous
Cantor parametrization on which all finite-support codes have different colors.
The chosen representatives need not form a closed set. Each node carries one
representative into its zero child, so every eventually zero branch converges
to an actual representative.
-/

namespace InfinitaryCombinatorics.MADTheory
open Set Filter TopologicalSpace Cardinal
open scoped ENNReal Topology

namespace SupportColors

variable {P : Type*} [MetricSpace P] {K : Set P}

private structure Cell (K : Set P) where
  center : P
  mem : center ∈ K
  region : Set P
  op : IsOpen region
  inside : center ∈ region

private theorem fork (h : Preperfect K) (C : Cell K) {ε : ℝ≥0∞} (he : 0 < ε) :
    ∃ child : Bool → Cell K, (child false).center = C.center ∧
      (∀ b, closure (child b).region ⊆ closure C.region) ∧
      (∀ b, Metric.ediam (closure (child b).region) ≤ ε) ∧
      Disjoint (closure (child false).region) (closure (child true).region) := by
  obtain ⟨y,⟨hy,hyk⟩,ne⟩ :=
    preperfect_iff_nhds.mp h C.center C.mem _ (C.op.mem_nhds C.inside)
  obtain ⟨L,hL,oL,R,hR,oR,sep⟩ := exists_open_nhds_disjoint_closure ne.symm
  have shrink (x : P) (U : Set P) :
      Metric.ediam (closure (Metric.eball x (ε / 2) ∩ (U ∩ C.region))) ≤ ε := by
    rw [Metric.ediam_closure]
    apply le_trans (Metric.ediam_mono inter_subset_left)
    convert Metric.ediam_eball_le (x := x)
    rw [mul_comm, ENNReal.div_mul_cancel] <;> simp
  let left : Cell K := ⟨C.center,C.mem,Metric.eball C.center (ε / 2) ∩ (L ∩ C.region),
    Metric.isOpen_eball.inter (oL.inter C.op),Metric.mem_eball_self (ENNReal.half_pos he.ne'),
    hL,C.inside⟩
  let right : Cell K := ⟨y,hyk,Metric.eball y (ε / 2) ∩ (R ∩ C.region),
    Metric.isOpen_eball.inter (oR.inter C.op),Metric.mem_eball_self (ENNReal.half_pos he.ne'),
    hR,hy⟩
  refine ⟨fun b => if b then right else left,rfl,?_,?_,?_⟩
  · intro b
    cases b <;> exact closure_mono (inter_subset_right.trans inter_subset_right)
  · intro b
    cases b
    · exact shrink C.center L
    · exact shrink y R
  exact sep.mono (closure_mono (inter_subset_right.trans inter_subset_left))
    (closure_mono (inter_subset_right.trans inter_subset_left))

/-- The tree keeps a chosen point on each zero successor, so every
eventually zero branch lands in the original preperfect set. -/
theorem tree [CompleteSpace P] (h : Preperfect K) (hne : K.Nonempty) :
    ∃ d : (ℕ → Bool) → P, Continuous d ∧ Function.Injective d ∧
      ∀ x, {n | x n = true}.Finite → d x ∈ K := by
  obtain ⟨x₀,hx₀⟩ := hne
  obtain ⟨u, -, hu, lim⟩ := exists_seq_strictAnti_tendsto' (zero_lt_one' ℝ≥0∞)
  choose child keep down bound sep using fun (n : ℕ) (C : Cell K) => fork h C (hu n).1
  let root : Cell K := ⟨x₀,hx₀,Set.univ,isOpen_univ,mem_univ _⟩
  let T : List Bool → Cell K :=
    List.rec (motive := fun _ => Cell K) root (fun b l c => child (l.length + 1) c b)
  let D (l : List Bool) := closure (T l).region
  have ant : CantorScheme.ClosureAntitone D := by
    refine CantorScheme.Antitone.closureAntitone ?_ (fun _ => isClosed_closure)
    exact fun l b => down (l.length + 1) (T l) b
  have diam : CantorScheme.VanishingDiam D := by
    intro x
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds lim
    · simp
    rw [eventually_atTop]
    refine ⟨1, fun m (hm : 1 ≤ m) => ?_⟩
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hm)
    have step (l : List Bool) (b : Bool) :
        Metric.ediam (D (b :: l)) ≤ u (l.length + 1) := bound (l.length + 1) (T l) b
    have a := step (PiNat.res x n) (x n)
    rw [PiNat.res_length] at a
    exact a
  have dis : CantorScheme.Disjoint D := by
    rintro l (_ | _) (_ | _) ne <;> try contradiction
    · exact sep (l.length + 1) (T l)
    exact (sep (l.length + 1) (T l)).symm
  have center (l : List Bool) : (T l).center ∈ D l := subset_closure (T l).inside
  have dom (x : ℕ → Bool) : x ∈ (CantorScheme.inducedMap D).1 := by
    rw [ant.map_of_vanishingDiam diam fun l => ⟨_,center l⟩]
    exact mem_univ _
  let d (x : ℕ → Bool) := (CantorScheme.inducedMap D).2 ⟨x,dom x⟩
  refine ⟨d,?_,?_,?_⟩
  · apply diam.map_continuous.comp
    fun_prop
  · intro x y eq
    have e : (⟨x,dom x⟩ : (CantorScheme.inducedMap D).1) = ⟨y,dom y⟩ := dis.map_injective eq
    exact congrArg Subtype.val e
  intro x hx
  obtain ⟨k,hk⟩ := hx.bddAbove
  have keepZero (l : List Bool) : (T (false :: l)).center = (T l).center :=
    keep (l.length + 1) (T l)
  have stable (m : ℕ) (hm : k + 1 ≤ m) :
      (T (PiNat.res x m)).center = (T (PiNat.res x (k + 1))).center := by
    induction m, hm using Nat.le_induction with
    | base => rfl
    | succ n hn ih =>
      have bit : x n = false := by
        cases e : x n
        · rfl
        exact (Nat.not_succ_le_self k (hn.trans (hk (show n ∈ {i | x i = true} from e)))).elim
      rw [PiNat.res_succ,bit,keepZero,ih]
  suffices eq : d x = (T (PiNat.res x (k + 1))).center by
    rw [eq]
    exact (T (PiNat.res x (k + 1))).mem
  by_contra ne
  have ev := (tendsto_order.mp (diam x)).2 _ (edist_pos.mpr ne)
  obtain ⟨m,hm,lt⟩ := ((eventually_ge_atTop (k + 1)).and ev).exists
  have a : d x ∈ D (PiNat.res x m) := CantorScheme.map_mem (A := D) ⟨x,dom x⟩ m
  have b := center (PiNat.res x m)
  rw [stable m hm] at b
  exact lt.not_ge (Metric.edist_le_ediam_of_mem a b)

end SupportColors

/-- No measurability or continuity of the coloring is assumed. -/
theorem exists_continuous_injOn_finite_codes {P I : Type} [TopologicalSpace P]
    [PolishSpace P] (q : P → I) (hq : ¬ (range q).Countable) :
    ∃ d : (ℕ → Bool) → P, Continuous d ∧ Function.Injective d ∧
      InjOn (q ∘ d) {x : ℕ → Bool | {n | x n = true}.Finite} := by
  let := TopologicalSpace.upgradeIsCompletelyMetrizable P
  obtain ⟨S,eq,inj⟩ := Set.exists_image_eq_injOn_of_subset_range (f := q)
    (Subset.rfl : range q ⊆ range q)
  have hs : ¬ S.Countable := fun c => hq (eq ▸ c.image q)
  obtain ⟨B,hB,_,hb⟩ := exists_countable_basis P
  obtain ⟨K,sub,ne,h⟩ := exists_preperfect_subset_of_small_basis hb le_rfl hB.le_aleph0
    (lt_of_not_ge fun c => hs (le_aleph0_iff_set_countable.mp c))
  obtain ⟨d,hd,one,into⟩ := SupportColors.tree h ne
  exact ⟨d,hd,one,fun x hx y hy e => one (inj (sub (into x hx)) (sub (into y hy)) e)⟩

end InfinitaryCombinatorics.MADTheory

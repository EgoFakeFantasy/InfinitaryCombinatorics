import InfinitaryCombinatorics.MAD.EDCantor
import Mathlib.Topology.MetricSpace.Perfect
import InfinitaryCombinatorics.Forcing.EDAgreement
import InfinitaryCombinatorics.Forcing.SacksReal

/-!
# A real-adding forcing destroys old analytic maximal ED families

Fischer–Switzer, *Tight eventually different families*, Theorems 3.3
and 3.4(1). We compute concrete Boolean values, avoiding a blanket
absoluteness assumption. The crucial test is that infinite agreement
with one old graph determines a unique old input to the continuous
injection. No nonzero lower bound for a countable descent is used.
-/

namespace InfinitaryCombinatorics.Forcing.EDNames
open Set Cardinal MADTheory Invariants MeasureTheory

variable {B : Type} [CompleteBooleanAlgebra B] {F : Set (ℕ → ℕ)} {p : B}

/-- Below p, the real named by v is different from every ground real. -/
def Fresh {α : Type} (p : B) (v : ℕ → α → B) :=
  ∀ x : ℕ → α, p ⊓ (⨅ n, v n (x n)) = ⊥

namespace ContinuousReading

variable {α : Type} {v : ℕ → α → B} {q : B} {f : (ℕ → α) → ℕ → ℕ}

/-- Coordinatewise compatibility only. We never infer that the
infinite conjunction of these coordinates is nonzero. -/
def Fits (v : ℕ → α → B) (q : B) (x : ℕ → α) :=
  ∀ n, q ⊓ v n (x n) ≠ ⊥

def Fixed (v : ℕ → α → B) (f : (ℕ → α) → ℕ → ℕ) (n m : ℕ) (q : B) :=
  ∀ x, Fits v q x → f x n = m

noncomputable def read (v : ℕ → α → B) (f : (ℕ → α) → ℕ → ℕ) (n m : ℕ) : B :=
  ⨆ q : B, ⨆ _ : Fixed v f n m q, q

private theorem refine_read {n m : ℕ} (ne : q ⊓ read v f n m ≠ ⊥) :
    ∃ r ≤ q, r ≠ ⊥ ∧ Fixed v f n m r := by
  rw [read, inf_iSup_eq] at ne
  obtain ⟨u, nz⟩ := positive_join ne
  rw [inf_iSup_eq] at nz
  obtain ⟨fix, pos⟩ := positive_join nz
  refine ⟨_, inf_le_left, pos, fun x hx => fix x (fun k hk => hx k ?_)⟩
  exact bot_unique ((inf_le_inf_right _ inf_le_right).trans hk.le)

/-- Meet countably many dense tasks while deciding progressively longer
prefixes. The limit object is a ground *real*, not a Boolean condition. -/
private theorem specialize (hv : PartitionName v) (hp : p ≠ ⊥) (P : ℕ → B → Prop)
    (dense : ∀ k, ∀ q ≤ p, q ≠ ⊥ → ∃ r ≤ q, r ≠ ⊥ ∧ P k r) :
    ∃ x, Fits v p x ∧ ∀ k, ∃ r ≤ p, r ≠ ⊥ ∧ P k r ∧ Fits v r x ∧
      ∀ i < k, r ≤ v i (x i) := by
  classical
  let A := {q : B // q ≤ p ∧ q ≠ ⊥}
  have step (n : ℕ) (q : A) : ∃ r : A, r.val ≤ q.val ∧ P n r.val ∧
      ∃ a, r.val ≤ v n a := by
    obtain ⟨a, nz⟩ := hv.possible q.property.2 n
    obtain ⟨r, le, pos, prop⟩ := dense n _ (inf_le_left.trans q.property.1) nz
    exact ⟨⟨r, le.trans (inf_le_left.trans q.property.1), pos⟩,
      le.trans inf_le_left, prop, a, le.trans inf_le_right⟩
  choose nextStep le prop dec using step
  let seq (k : ℕ) : A := Nat.rec ⟨p, le_rfl, hp⟩ nextStep k
  have mono : Antitone (fun k => (seq k).val) := antitone_nat_of_succ_le
    (fun k => le k (seq k))
  choose x hx using fun k => dec k (seq k)
  have good (k) : Fits v (seq k).val x := by
    intro i eq
    let j := max k (i+1)
    exact (seq j).property.2 (bot_unique ((le_inf (mono (le_max_left _ _))
      ((mono (le_max_right _ _)).trans (hx i))).trans eq.le))
  refine ⟨x, good 0, fun k => ⟨_, (seq (k+1)).property.1, (seq (k+1)).property.2,
    prop k (seq k), good (k+1), ?_⟩⟩
  exact fun i hi => (mono (by omega : i+1 ≤ k+1)).trans (hx i)

private theorem determined (hv : PartitionName v) {a b : α} {n : ℕ}
    (qa : q ≤ v n a) (qb : q ⊓ v n b ≠ ⊥) : a = b := by
  by_contra ne
  exact qb (bot_unique ((inf_le_inf_right _ qa).trans (hv.2 n a b ne).le))

variable [TopologicalSpace α] [DiscreteTopology α]

theorem read_partition (hv : PartitionName v) (hf : Continuous f) :
    PartitionName (read v f) := by
  constructor
  · intro n
    by_contra ne
    let u := ⨆ a, read v f n a
    have pos : uᶜ ≠ ⊥ := fun eq => ne (compl_eq_bot.mp eq)
    obtain ⟨x, _, run⟩ := specialize hv pos (fun _ _ => True)
      (fun _ q _ nz => ⟨q, le_rfl, nz, trivial⟩)
    have co : Continuous (fun y => f y n) := (continuous_apply n).comp hf
    obtain ⟨k, sub⟩ := EDCantor.inside
      ((isOpen_discrete {f x n}).preimage co) (show f x n ∈ ({f x n} : Set ℕ) from rfl)
    obtain ⟨r, lo, nz, _, _, dec⟩ := run k
    have fix : Fixed v f n (f x n) r := by
      intro y hy
      apply sub
      exact fun i hi => (determined hv (dec i hi) (hy i)).symm
    have mem : r ≤ u := le_iSup_of_le (f x n)
      (le_iSup_of_le r (le_iSup_of_le fix le_rfl))
    exact nz (bot_unique ((le_inf mem lo).trans inf_compl_eq_bot.le))
  · intro n a b ne
    by_contra nz
    obtain ⟨q, l, hq, fx⟩ := refine_read nz
    obtain ⟨r, lr, hr, fy⟩ := refine_read (show q ⊓ read v f n a ≠ ⊥ by
      rwa [inf_eq_left.mpr l])
    choose x hx using hv.possible hr
    have good : Fits v q x := fun i bad => hx i
      (bot_unique ((inf_le_inf_right _ lr).trans bad.le))
    exact ne ((fy x hx).symm.trans (fx x good))

omit [TopologicalSpace α] [DiscreteTopology α] in
private theorem witness (hv : PartitionName v) {g : ℕ → ℕ}
    (hp : p ≠ ⊥) (hit : p ≤ agree (read v f) g) :
    ∃ x, Fits v p x ∧ {n | f x n = g n}.Infinite := by
  let P (k : ℕ) (q : B) := ∃ n ≥ k, Fixed v f n (g n) q
  have dense : ∀ k, ∀ q ≤ p, q ≠ ⊥ → ∃ r ≤ q, r ≠ ⊥ ∧ P k r := by
    intro k q le nz
    obtain ⟨n,hn⟩ := compatible_piece nz ((le.trans hit).trans (iInf_le _ k))
    rw [inf_iSup_eq] at hn
    obtain ⟨large, eq⟩ := positive_join hn
    obtain ⟨r, lr, nr, hr⟩ := refine_read eq
    exact ⟨r, lr, nr, n, large, hr⟩
  obtain ⟨x, ok, run⟩ := specialize hv hp P dense
  refine ⟨x, ok, infinite_of_forall_exists_gt (fun k => ?_)⟩
  obtain ⟨r, _, _, ⟨n, le, fix⟩, good, _⟩ := run (k+1)
  exact ⟨n, fix x good, le⟩

omit [TopologicalSpace α] [DiscreteTopology α] in
theorem ground_agreement (hv : PartitionName v) (inj : Function.Injective f)
    (ad : F.Pairwise ED) (sub : range f ⊆ F) {g} (hg : g ∈ F)
    (pos : p ≠ ⊥) (hit : p ≤ agree (read v f) g) :
    ∃ x, f x = g ∧ p ≤ ⨅ n, v n (x n) := by
  obtain ⟨x, _, hi⟩ := witness hv pos hit
  have eq : f x = g := Classical.byContradiction fun ne => hi (ad (sub (mem_range_self x)) hg ne)
  refine ⟨x, eq, le_iInf fun n => ?_⟩
  calc
    p = p ⊓ ⨆ a, v n a := by rw [hv.1, inf_top_eq]
    _ ≤ v n (x n) := by
      rw [inf_iSup_eq]
      refine iSup_le fun a => ?_
      by_cases nz : p ⊓ v n a = ⊥
      · exact nz.le.trans bot_le
      obtain ⟨y, hy, inf⟩ := witness hv nz (inf_le_left.trans hit)
      have eq' : f y = g := Classical.byContradiction fun ne => inf (ad (sub (mem_range_self y)) hg ne)
      have same : y = x := inj (eq'.trans eq.symm)
      have val := determined hv inf_le_right (hy n)
      rw [same] at val
      rw [val]
      exact inf_le_right

omit [TopologicalSpace α] [DiscreteTopology α] in
theorem no_agreement (hv : PartitionName v) (fresh : Fresh p v)
    (inj : Function.Injective f) (ad : F.Pairwise ED) (sub : range f ⊆ F) :
    ∀ g ∈ F, p ≤ tailValue different (checkName B g) (read v f) := by
  intro g hg
  rw [different_eq, le_compl_iff_disjoint_right, disjoint_iff]
  by_contra nz
  obtain ⟨x, _, lo⟩ := ground_agreement hv inj ad sub hg nz inf_le_right
  exact nz (bot_unique ((le_inf inf_le_left lo).trans (fresh x).le))

end ContinuousReading

theorem analytic_escapes {K : Set (ℕ → ℕ)} (ad : F.Pairwise ED) (sub : K ⊆ F)
    (an : AnalyticSet K) (big : ¬ K.Countable)
    {v : ℕ → Bool → B} (hv : PartitionName v) (fresh : Fresh p v) :
    ∃ w, PartitionName w ∧ ∀ g ∈ F, p ≤ tailValue different (checkName B g) w := by
  obtain ⟨f, hf, inj, inc⟩ := EDCantor.analytic_injection an big
  exact ⟨_, ContinuousReading.read_partition hv hf, ContinuousReading.no_agreement hv fresh inj ad (inc.trans sub)⟩

/-- Theorem 3.4(1), contrapositive. No definability of F is needed.
A ground perfect subset must be nonempty. -/
theorem perfect_escapes {K : Set (ℕ → ℕ)} (ad : F.Pairwise ED) (sub : K ⊆ F)
    (perf : Perfect K) (ne : K.Nonempty)
    {v : ℕ → Bool → B} (hv : PartitionName v) (fresh : Fresh p v) :
    ∃ w, PartitionName w ∧ ∀ g ∈ F, p ≤ tailValue different (checkName B g) w := by
  letI := TopologicalSpace.upgradeIsCompletelyMetrizable (ℕ → ℕ)
  obtain ⟨f, inc, hf, inj⟩ := perf.exists_nat_bool_injection ne
  exact ⟨_, ContinuousReading.read_partition hv hf, ContinuousReading.no_agreement hv fresh inj ad (inc.trans sub)⟩

theorem analytic_destroyed (h : MaximalED F) (an : AnalyticSet F)
    {v : ℕ → Bool → B} (hv : PartitionName v) (fresh : Fresh p v) :
    ∃ w, PartitionName w ∧ ∀ g ∈ F, p ≤ tailValue different (checkName B g) w := by
  have big : ¬ F.Countable := fun sm =>
    (aleph0_lt_boundingNumber.trans_le (ed_bounds.1.trans (minimumSize_le h))).not_ge
      (le_aleph0_iff_set_countable.mpr sm)
  exact analytic_escapes h.1 (Subset.refl _) an big hv fresh

theorem analytic_destroyed_baire (h : MaximalED F) (an : AnalyticSet F)
    {v : ℕ → ℕ → B} (hv : PartitionName v) (fresh : Fresh p v) :
    ∃ w, PartitionName w ∧ ∀ g ∈ F, p ≤ tailValue different (checkName B g) w := by
  have big : ¬ F.Countable := fun sm =>
    (aleph0_lt_boundingNumber.trans_le (ed_bounds.1.trans (minimumSize_le h))).not_ge
      (le_aleph0_iff_set_countable.mpr sm)
  obtain ⟨f, hf, inj, inc⟩ := EDCantor.analytic_baire_injection an big
  exact ⟨_, ContinuousReading.read_partition hv hf, ContinuousReading.no_agreement hv fresh inj h.1 inc⟩

theorem analytic_destroyed_sacks (h : MaximalED F) (an : AnalyticSet F) :
    ∃ w : ℕ → ℕ → Sacks.Algebra, PartitionName w ∧
      ∀ g ∈ F, tailValue different (checkName Sacks.Algebra g) w = ⊤ := by
  have fresh : Fresh ⊤ Sacks.digit := fun x => by simp [Sacks.new_real]
  obtain ⟨w, hw, miss⟩ := analytic_destroyed h an Sacks.branch fresh
  exact ⟨w, hw, fun g hg => top_unique (miss g hg)⟩

end InfinitaryCombinatorics.Forcing.EDNames

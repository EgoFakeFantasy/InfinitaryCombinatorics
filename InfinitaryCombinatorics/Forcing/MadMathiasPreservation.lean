import InfinitaryCombinatorics.Forcing.MadMathiasBlocks

/-!
# Hurewicz ideals and almost bounding Mathias forcing

Chodounský–Repovš–Zdomskyy, arXiv:1401.2283, Lemma 1.3 and
Theorem 1.4, for the Mathias–Prikry poset of the dual filter of
a proper generated ideal. Only the application to Shelah–Steprāns
families assumes almost disjointness.

The comparison uses the complete Boolean algebra of regular lower
sets; function names are total disjoint partitions, not just a list
of names with a chosen reading procedure.
-/

namespace InfinitaryCombinatorics.Forcing.MadMathias
open Set SetIdeal Invariants

variable {A : Set (Set ℕ)} {v : ℕ → ℕ → Completion (Poset A univ)}

/-- Preserve every ground unbounded family: not even a nonzero part
of the completion can add a bound for the whole old family. -/
def PreservesUnbounded (A : Set (Set ℕ)) : Prop :=
  ∀ F : Set (ℕ → ℕ), Relational.Unbounded EventuallyLE F →
    ∀ v : ℕ → ℕ → Completion (Poset A univ), PartitionName v →
      (⨅ x ∈ F, leStar (checkName _ x) v) = ⊥

/-- Extend a restricted comparison by zero on the omitted coordinates. -/
noncomputable def restrictZero (g : ℕ → ℕ) (D : Set ℕ) : ℕ → ℕ := by
  classical
  exact fun n => if n ∈ D then g n else 0

/-- The ground function is chosen *before* the infinite set of rows.
Writing the restricted function as zero off D does not impose any
conditions on the other coordinates of a natural-number name. -/
def AlmostBounding (A : Set (Set ℕ)) : Prop :=
  ∀ v : ℕ → ℕ → Completion (Poset A univ), PartitionName v →
    ∀ p : Poset A univ, ∃ g, ∀ D : Set ℕ, D.Infinite → ∃ q ≤ p,
      cone q ≤ (leStar (checkName _ (restrictZero g D)) v)ᶜ

theorem check_mono {f g : ℕ → ℕ} (hf : f ≤ g) (hv : PartitionName v) :
    leStar (checkName _ g) v ≤ leStar (checkName _ f) v := by
  rw [leStar_ground _ hv,leStar_ground _ hv]
  refine iSup_mono fun k => iInf_mono fun n => ?_
  exact iSup_mono fun a => iSup_le fun h =>
    le_iSup_of_le (show eventualTest k f n a from fun hn => (hf n).trans (h hn)) le_rfl

/-- In this case the witness even works below every condition. -/
theorem almost_bounding (proper : ¬ InIdeal A univ)
    (h : FinHurewicz (generatedIdeal A)) : AlmostBounding A := by
  classical
  intro v hv p
  obtain ⟨g,hg⟩ := ground_bound proper h hv
  refine ⟨fun n => g n + 1,fun D hD => ⟨p,le_rfl,?_⟩⟩
  suffices e : leStar (checkName _ (restrictZero (fun n => g n + 1) D)) v = ⊥ by
    rw [e,compl_bot]
    exact le_top
  by_contra ne
  obtain ⟨k,hk⟩ := hg _ ne
  obtain ⟨n,hn,kn⟩ := hD.exists_gt k
  exact (Nat.not_succ_le_self (g n)) (by simpa [restrictZero,hn] using hk n kn.le)

/-- The implication of Lemma 1.3 that only needs the definition. -/
theorem AlmostBounding.preserves (h : AlmostBounding A) : PreservesUnbounded A := by
  classical
  intro F hu v hv
  apply cone_dense.detect
  rintro _ ⟨p,rfl⟩ hp
  obtain ⟨g,hg⟩ := h v hv p
  obtain ⟨x,hx,hxg⟩ : ∃ x ∈ F, ¬ EventuallyLE x g := by
    by_contra! he
    exact hu ⟨g,he⟩
  let D := {n | g n < x n}
  have hd : D.Infinite := by
    intro hf
    obtain ⟨k,hk⟩ := hf.bddAbove
    exact hxg ⟨k+1,fun n hn => le_of_not_gt fun en => Nat.not_succ_le_self _
      (hn.trans (hk (show n ∈ D from en)))⟩
  have le : restrictZero g D ≤ x := by
    intro n
    by_cases hn : n ∈ D
    · simpa [restrictZero,hn] using (show g n < x n from hn).le
    simp [restrictZero,hn]
  obtain ⟨q,hqp,hq⟩ := hg D hd
  have hi : cone q ≤ leStar (checkName _ (restrictZero g D)) v :=
    ((cone_mono hqp).trans (hp.trans ((iInf_le _ x).trans (iInf_le _ hx)))).trans
      (check_mono le hv)
  exact cone_pos q (bot_unique ((le_inf hi hq).trans_eq inf_compl_eq_bot))

/-- One bad sequence of block families yields a ground family of first
endpoints bounded by the same Mathias name. Preservation therefore
turns that sequence into a finite Hurewicz selection. -/
theorem PreservesUnbounded.selection (h : PreservesUnbounded A) :
    FinHurewicz (generatedIdeal A) := by
  apply finHurewicz_iff.mpr
  intro X hx
  let F := firstEndpoint X '' {b | InIdeal A b}
  have bd : ∃ g, ∀ x ∈ F, EventuallyLE x g := by
    by_contra hu
    have zero := h F hu _ (block_partition hx)
    have one : (⨅ x ∈ F, leStar (checkName _ x) (blockName A X)) = ⊤ := by
      refine iInf_eq_top.mpr fun x => iInf_eq_top.mpr ?_
      rintro ⟨b,hb,rfl⟩
      exact block_dominates hx hb
    exact cone_pos (first A univ) (bot_unique (le_top.trans_eq (one.symm.trans zero)))
  obtain ⟨g,hg⟩ := bd
  refine ⟨truncations X g,finite_truncations _ _,fun b hb => ?_⟩
  obtain ⟨k,hk⟩ := hg _ ⟨b,hb,rfl⟩
  exact ⟨k,fun n hn => hits_truncation hx hb (hk n hn)⟩

theorem preserves_iff (proper : ¬ InIdeal A univ) :
    PreservesUnbounded A ↔ HurewiczCodes (generatedIdeal A) :=
  ⟨fun h => (hurewiczCodes_iff proper).mpr h.selection,
    fun h => (almost_bounding proper ((hurewiczCodes_iff proper).mp h)).preserves⟩

theorem almost_bounding_iff (proper : ¬ InIdeal A univ) :
    AlmostBounding A ↔ HurewiczCodes (generatedIdeal A) :=
  ⟨fun h => (preserves_iff proper).mp h.preserves,
    fun h => almost_bounding proper ((hurewiczCodes_iff proper).mp h)⟩

/-- For every ground unbounded family and every name a *single member*
escapes with value top. Ordinary preservation would allow different
escaping members below different conditions. -/
theorem escape (proper : ¬ InIdeal A univ) (h : PreservesUnbounded A)
    {F : Set (ℕ → ℕ)} (hu : Relational.Unbounded EventuallyLE F)
    (hv : PartitionName v) : ∃ x ∈ F, leStar (checkName _ x) v = ⊥ := by
  obtain ⟨g,hg⟩ := ground_bound proper h.selection hv
  by_contra! e
  exact hu ⟨g,fun x hx => hg x (e x hx)⟩

/-- The very same σ-centered poset preserves old unbounded families
but destroys the old MAD family. No extra cardinal assumptions. -/
theorem ss_preserves_and_destroys (ha : R0.AlmostDisjoint A) (h : SS A) :
    SigmaCentered (Poset A univ) ∧ AlmostBounding A ∧ PreservesUnbounded A ∧
      InfiniteName (value A univ) ∧ (⨅ a : A, finiteOn (value A univ) a.val) = ⊤ := by
  have ab := almost_bounding (ideal_proper_of_infinite_ad ha) (h.finHurewicz ha.2)
  exact ⟨sigmaCentered A univ,ab,ab.preserves,destroys (h.mad ha)⟩

end InfinitaryCombinatorics.Forcing.MadMathias

import InfinitaryCombinatorics.Forcing.GroundValues

/-! Bounding and preservation of ground domination. Witnesses are local
below a stronger condition. No countable chain condition is required. -/
namespace InfinitaryCombinatorics.Forcing
open Invariants Invariants.Relational Set Cardinal
universe u

variable {B : Type} [CompleteBooleanAlgebra B] {v : ℕ → ℕ → B}

/-- The Boolean value of being below a ground function at one coordinate. -/
noncomputable def belowAt (v : ℕ → ℕ → B) (n m : ℕ) := event (v n) (· ≤ m)

theorem belowAt_mono {n a b : ℕ} (l : a ≤ b) : belowAt v n a ≤ belowAt v n b :=
  iSup_le fun i => iSup_le fun h => le_iSup_of_le i (le_iSup_of_le (h.trans l) le_rfl)

theorem leStar_ground_right (hv : PartitionName v) (f : ℕ → ℕ) :
    leStar v (checkName B f) = ⨆ k : ℕ, ⨅ n ≥ k, belowAt v n (f n) := by
  refine iSup_congr fun _ => iInf_congr fun n => iInf_congr fun _ => le_antisymm ?_ ?_
  · let p := relationValue (· ≤ ·) (v n) (checkName B f n)
    calc
      p = p ⊓ (⨆ a, v n a) := by rw [hv.1,inf_top_eq]
      _ ≤ _ := by
        rw [inf_iSup_eq]
        refine iSup_le fun a => ?_
        by_cases nz : p ⊓ v n a = ⊥
        · exact nz.le.trans bot_le
        have l : a ≤ f n := relationValue.decide (v := v n) (w := checkName B f n)
          (R := (· ≤ ·)) nz inf_le_right (by simp [checkName]) inf_le_left
        exact le_iSup_of_le a (le_iSup_of_le l inf_le_right)
  refine le_iInf fun a => le_iInf fun b => le_iInf fun bad => ?_
  by_cases eq : f n = b
  · subst b
    refine le_compl_iff_disjoint_right.mpr (disjoint_iff.mpr ?_)
    by_contra nz
    have pos : belowAt v n (f n) ⊓ v n a ≠ ⊥ :=
      fun h => nz (bot_unique ((inf_le_inf_left _ inf_le_left).trans_eq h))
    exact bad (event_of_compatible (T := (· ≤ f n)) hv pos le_rfl)
  simp [checkName,eq]

def OmegaBounding (B : Type) [CompleteBooleanAlgebra B] :=
  ∀ v : ℕ → ℕ → B, PartitionName v → ∀ p : B, p ≠ ⊥ →
    ∃ q ≤ p, q ≠ ⊥ ∧ ∃ f : ℕ → ℕ, ∀ n, q ≤ belowAt v n (f n)

def PreservesDom (B : Type) [CompleteBooleanAlgebra B] (F : Set (ℕ → ℕ)) :=
  ∀ v : ℕ → ℕ → B, PartitionName v → (⨆ f ∈ F, leStar v (checkName B f)) = ⊤

theorem OmegaBounding.dominating (h : OmegaBounding B) {F : Set (ℕ → ℕ)}
    (dom : Dominates EventuallyLE F) : PreservesDom B F := by
  intro v hv
  by_contra n
  let p := ⨆ f ∈ F, leStar v (checkName B f)
  have nz : pᶜ ≠ ⊥ := by simpa [p] using n
  obtain ⟨q,l,pos,f,hf⟩ := h v hv _ nz
  obtain ⟨g,hg,k,hk⟩ := dom f
  have u : q ≤ p := by
    refine le_iSup_of_le g (le_iSup_of_le hg ?_)
    rw [leStar_ground_right hv]
    exact le_iSup_of_le k (le_iInf fun i => le_iInf fun hi =>
      (hf i).trans (belowAt_mono (hk i hi)))
  exact pos (bot_unique ((le_inf u l).trans inf_compl_eq_bot.le))

private theorem bound_prefix (hv : PartitionName v) (k : ℕ) {p : B} (hp : p ≠ ⊥) :
    ∃ q ≤ p, q ≠ ⊥ ∧ ∃ f : ℕ → ℕ, ∀ n < k, q ≤ belowAt v n (f n) := by
  induction k generalizing p with
  | zero => exact ⟨p,le_rfl,hp,fun _ => 0,fun _ h => (Nat.not_lt_zero _ h).elim⟩
  | succ k ih =>
    obtain ⟨q,l,nz,f,hf⟩ := ih hp
    obtain ⟨a,ha⟩ := hv.possible nz k
    refine ⟨_,inf_le_left.trans l,ha,fun n => max (f n) a,fun n hn => ?_⟩
    rcases (Nat.lt_succ_iff.mp hn).eq_or_lt with rfl | lt
    · exact le_iSup_of_le a (le_iSup_of_le (le_max_right _ _) inf_le_right)
    exact inf_le_left.trans ((hf _ lt).trans (belowAt_mono (le_max_left _ _)))

/-- Even one family of ground functions which remains dominating suffices. -/
theorem PreservesDom.bounding {F : Set (ℕ → ℕ)} (h : PreservesDom B F) :
    OmegaBounding B := by
  intro v hv p hp
  obtain ⟨f,pos⟩ := compatible_piece hp (le_top.trans (h v hv).ge)
  rw [inf_iSup_eq] at pos
  obtain ⟨_,pos⟩ := positive_join pos
  rw [leStar_ground_right hv,inf_iSup_eq] at pos
  obtain ⟨k,nz⟩ := positive_join pos
  obtain ⟨q,l,nq,g,hg⟩ := bound_prefix hv k nz
  refine ⟨q,l.trans inf_le_left,nq,fun n => max (g n) (f n),fun n => ?_⟩
  rcases lt_or_ge n k with lt | ge
  · exact (hg n lt).trans (belowAt_mono (le_max_left _ _))
  exact (l.trans inf_le_right).trans ((iInf_le _ n).trans
    ((iInf_le _ ge).trans (belowAt_mono (le_max_right _ _))))

theorem bounding_iff (B : Type) [CompleteBooleanAlgebra B] :
    OmegaBounding B ↔ ∀ F, Dominates EventuallyLE F → PreservesDom B F :=
  ⟨fun h _ => h.dominating,fun h =>
    (h univ (fun x => ⟨x,mem_univ x,0,fun _ _ => le_rfl⟩)).bounding⟩

/-- The escaping member can depend on the condition. -/
theorem OmegaBounding.unbounded (h : OmegaBounding B) {F : Set (ℕ → ℕ)}
    (hu : Relational.Unbounded EventuallyLE F) (hv : PartitionName v) :
    (⨅ x ∈ F, leStar (checkName B x) v) = ⊥ := by
  by_contra n
  obtain ⟨q,l,pos,f,hf⟩ := h _ hv _ n
  apply hu
  refine ⟨f,fun x hx => ?_⟩
  have le : q ≤ rowsValue eventualTest v x :=
    (l.trans ((iInf_le _ x).trans (iInf_le _ hx))).trans_eq (leStar_ground x hv)
  obtain ⟨k,nz⟩ := compatible_piece (v := fun k => ⨅ i, event (v i) (eventualTest k x i))
    pos le
  refine ⟨k,fun i ki => ?_⟩
  obtain ⟨a,ha⟩ := hv.possible nz i
  have low : eventualTest k x i a := event_of_compatible hv ha
    (inf_le_right.trans (iInf_le _ i))
  exact (low ki).trans (event_of_compatible (T := (· ≤ f i)) hv ha (inf_le_left.trans (hf i)))


end InfinitaryCombinatorics.Forcing

import InfinitaryCombinatorics.Forcing.CohenED

/-!
# Tree tightness survives adding Cohen reals

Fischer–Switzer, *Tight eventually different families*, Theorem 3.1.
An arbitrary tree name is coded by one Boolean value per node. Each
nonzero test yields a ground possibility tree; positivity is proved
using actual finite exceptional sets of pairs, not a stronger condition
on stems. A common old graph diagonalizes all trees on their original
supports, even when the trees themselves are not old.
-/
namespace InfinitaryCombinatorics.Forcing
open Set MADTheory Descriptive

namespace EDNames
variable {B : Type} [CompleteBooleanAlgebra B] {F : Set (ℕ → ℕ)}
  {P : Set B} {p q : B} {v : List ℕ → B}

/-- All pairs contributed by extensions of t, including t itself.
Shorter comparable nodes add no pairs once t is present. -/
noncomputable def row (v : List ℕ → B) (t : List ℕ) (n m : ℕ) :=
  ⨆ s : {s : List ℕ // t <+: s ∧ ∃ h : n < s.length, s[n] = m}, v s.val

/-- Membership values below p. The last field says precisely that
no cone is almost covered by finitely many old graphs; every finite
exceptional subset of the plane is tested, not only initial segments. -/
structure PositiveTree (F : Set (ℕ → ℕ)) (p : B) (v : List ℕ → B) : Prop where
  closed : ∀ t a, p ⊓ v (t ++ [a]) ≤ v t
  pruned : ∀ t, p ⊓ v t ≤ ⨆ s : {s : List ℕ // t <+: s ∧ t.length < s.length}, v s.val
  escape : ∀ t, ∀ H : Set (Set (ℕ × ℕ)), H.Finite → H ⊆ graph '' F →
    ∀ K : Set (ℕ × ℕ), K.Finite →
      p ⊓ v t ≤ ⨆ z : {z : ℕ × ℕ // z ∉ K ∧ z ∉ ⋃ a ∈ H, a}, row v t z.val.1 z.val.2

/-- The matching index is at least the length of t, so the witnessing
extension of t is automatically strict. -/
def DiagonalBelow (g : ℕ → ℕ) (p : B) (v : List ℕ → B) :=
  ∀ t, p ⊓ v t ≤ ⨆ n ≥ t.length, row v t n (g n)

namespace PositiveTree

def shadow (h : PositiveTree F p v) (l : q ≤ p) : tree ℕ where
  val := {t | q ⊓ v t ≠ ⊥}
  property := by
    intro t a mem eq
    apply mem
    exact bot_unique ((le_inf inf_le_left
      ((inf_le_inf_right _ l).trans (h.closed t a))).trans_eq (show q ⊓ v t = ⊥ from eq))

theorem cells_row (h : PositiveTree F p v) (l : q ≤ p) (t : List ℕ) :
    cells (row v t) q = EDTrees.edges (h.shadow l) t := by
  ext ⟨n,m⟩
  change q ⊓ row v t n m ≠ ⊥ ↔ _
  rw [row, inf_iSup_eq]
  constructor
  · intro nz
    obtain ⟨⟨s,pre,eq⟩, c⟩ := positive_join nz
    exact ⟨s,c,pre,eq⟩
  · rintro ⟨s,c,pre,eq⟩ e
    exact c (bot_unique ((le_iSup _ ⟨s,pre,eq⟩).trans_eq e))

theorem shadow_positive (h : PositiveTree F p v) (l : q ≤ p) :
    EDTrees.Positive F (h.shadow l) := by
  constructor
  · intro t ht
    obtain ⟨⟨s,pre,long⟩,c⟩ := compatible_piece
      (show q ⊓ v t ≠ ⊥ from ht) ((inf_le_inf_right _ l).trans (h.pruned t))
    exact ⟨s,fun eq => c (bot_unique ((inf_le_inf_right _ inf_le_left).trans_eq eq)),pre,long⟩
  · intro t ht
    apply avoid_graphs_iff.mpr
    intro H fin sub sm
    obtain ⟨⟨z,miss,out⟩,c⟩ := compatible_piece
      (show q ⊓ v t ≠ ⊥ from ht) ((inf_le_inf_right _ l).trans (h.escape t H fin sub _ sm))
    apply miss
    refine ⟨?_, out⟩
    rw [← h.cells_row l]
    exact fun eq => c (bot_unique ((inf_le_inf_right _ inf_le_left).trans_eq eq))

end PositiveTree

/-- Ground membership, used to check both directions of the encoding. -/
noncomputable def checkTree (B : Type) [CompleteBooleanAlgebra B] (T : tree ℕ) (t : List ℕ) :
    B := by
  classical
  exact if t ∈ T then ⊤ else ⊥

variable {T : tree ℕ} {g : ℕ → ℕ}

private theorem checkTree_yes {t : List ℕ} (ht : t ∈ T) : checkTree B T t = ⊤ := by
  simp [checkTree,ht]

private theorem checkTree_mem {t : List ℕ} (h : checkTree B T t ≠ ⊥) : t ∈ T := by
  by_contra bad
  exact h (by simp [checkTree,bad])

theorem positiveTree_check [Nontrivial B] :
    PositiveTree F (⊤ : B) (checkTree B T) ↔ EDTrees.Positive F T := by
  constructor
  · intro h
    have eq : h.shadow (q := ⊤) le_rfl = T := by
      apply Subtype.ext
      ext t
      change (⊤ : B) ⊓ checkTree B T t ≠ ⊥ ↔ t ∈ T
      rw [top_inf_eq]
      exact ⟨checkTree_mem, fun ht => by rw [checkTree_yes ht]; exact top_ne_bot⟩
    exact eq ▸ h.shadow_positive (q := ⊤) le_rfl
  · rintro ⟨pr,escape⟩
    constructor
    · intro t a
      by_cases hy : t ++ [a] ∈ T
      · rw [checkTree_yes (show t ∈ T from T.property hy)]
        exact le_top
      simp [checkTree,hy]
    · intro t
      by_cases ht : t ∈ T
      · obtain ⟨s,hs,pre,lt⟩ := pr _ ht
        exact le_iSup_of_le ⟨s,pre,lt⟩ (le_top.trans_eq (checkTree_yes hs).symm)
      simp [checkTree,ht]
    · intro t H fin sub K sm
      by_cases ht : t ∈ T
      · obtain ⟨⟨n,m⟩, ⟨⟨s,hs,pre,edge⟩,out⟩,miss⟩ :=
          ((avoid_graphs_iff.mp (escape _ ht) H fin sub).diff sm).nonempty
        exact le_iSup_of_le ⟨(n,m),miss,out⟩ (le_iSup_of_le ⟨s,pre,edge⟩
          (le_top.trans_eq (checkTree_yes hs).symm))
      simp [checkTree,ht]

theorem diagonalBelow_check [Nontrivial B] :
    DiagonalBelow g (⊤ : B) (checkTree B T) ↔ EDTrees.Diagonalizes g T := by
  constructor
  · intro h t ht
    have le := h t
    rw [checkTree_yes ht,top_inf_eq] at le
    obtain ⟨n,nz⟩ := positive_join (ne_of_eq_of_ne (top_unique le) top_ne_bot)
    obtain ⟨len,hit⟩ := positive_join nz
    obtain ⟨⟨s,pre,edge⟩,mem⟩ := positive_join hit
    exact ⟨s,checkTree_mem mem,pre,n,len,edge⟩
  · intro h t
    by_cases ht : t ∈ T
    · obtain ⟨s,hs,pre,n,hn,edge⟩ := h _ ht
      exact le_iSup_of_le n (le_iSup_of_le hn (le_iSup_of_le ⟨s,pre,edge⟩
        (le_top.trans_eq (checkTree_yes hs).symm)))
    simp [checkTree,ht]

theorem CountableTables.preserves_tight (ct : CountableTables P) (d : DenseBasis P)
    (h : TightED F) {ι : Type} [Countable ι] (w : ι → List ℕ → B)
    (pos : ∀ i, PositiveTree F p (w i)) :
    ∃ g ∈ F, ∀ i, DiagonalBelow g p (w i) := by
  have out (a : ι × List ℕ) (q) (hq : q ∈ P) (l : q ≤ p ⊓ w a.1 a.2) :
      EDTrees.TailEscapes F (cells (row (w a.1) a.2) q) := by
    have low := l.trans inf_le_left
    rw [(pos a.1).cells_row low]
    exact ((pos a.1).shadow_positive low).escapes
      (show q ⊓ w a.1 a.2 ≠ ⊥ from fun eq => d.1 _ hq
        (bot_unique ((le_inf le_rfl (l.trans inf_le_right)).trans_eq eq)))
  obtain ⟨g,hg,hit⟩ := ct.hits d h.stronglyMADED _ _ out
  exact ⟨g,hg,fun i t => (hit (i,t)).trans (iInf_le _ t.length)⟩

end EDNames

theorem Cohen.preserves_tight_ed {I : Type} {F : Set (ℕ → ℕ)}
    {p : Completion (Cohen.Poset I)} (h : TightED F)
    (w : ℕ → List ℕ → Completion (Cohen.Poset I))
    (pos : ∀ i, EDNames.PositiveTree F p (w i)) :
    ∃ g ∈ F, ∀ i, EDNames.DiagonalBelow g p (w i) :=
  Cohen.countable_tables.preserves_tight cone_dense h w pos

end InfinitaryCombinatorics.Forcing

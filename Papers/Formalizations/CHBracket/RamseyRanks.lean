import Formalizations.CHBracket.RamseyOrder

/-!
# Recognizing ranks by short sequences

Two sequences list the coordinates of the predecessors. At every
listed pair, and at the last pair, the lists must cover exactly the
earlier ranks and earlier pairs. Well-founded induction proves the
uniqueness of the reported rank.
-/

noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
open Set Filter Cardinal
open scoped Classical

variable {κ : Cardinal.{0}}

def lists (X Y : Z) (i : Stage κ) (p : Points κ) : Prop :=
  (idx i).pair (idx p.1) ∈ X ∧ (idx i).pair (idx p.2) ∈ Y

def enumerates (X Y : Z) (a : Stage κ) (p : Points κ) : Prop :=
  ∀ i q, (i = a ∧ q = p ∨ i < a ∧ lists X Y i q) →
    (∀ j, j < i → ∃ r, lists X Y j r ∧ precedes r q) ∧
    (∀ r, precedes r q → ∃ j, j < i ∧ lists X Y j r)

variable (u : ℵ₀ < κ)

theorem enumerates.unique {X Y : Z} {a : Stage κ} {p : Points κ}
    (h : enumerates X Y a p) : codec u p = a := by
  suffices g : ∀ (i : Stage κ) (q : Points κ),
      (i = a ∧ q = p ∨ i < a ∧ lists X Y i q) → codec u q = i from
    g a p (.inl ⟨rfl,rfl⟩)
  intro i
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    intro q e
    have le : i ≤ a := e.elim (fun t => t.1.le) (fun t => t.1.le)
    obtain ⟨left,right⟩ := h i q e
    apply le_antisymm
    · apply le_of_not_gt
      intro l
      have pr : precedes ((codec u).symm i) q := (codec_lt u _ _).mp (by simpa using l)
      obtain ⟨j,lt,z⟩ := right _ pr
      have f := ih j lt _ (.inr ⟨lt.trans_le le,z⟩)
      rw [Equiv.apply_symm_apply] at f
      exact lt.ne f.symm
    · apply le_of_not_gt
      intro l
      obtain ⟨r,z,t⟩ := left _ l
      have f := ih _ l _ (.inr ⟨l.trans_le le,z⟩)
      exact ((codec_lt u r q).mpr t).ne f

def RankSequences (W : World) (κ : Cardinal.{0}) :=
  ∀ (i : Stage κ) (f : Iio i → Stage κ), seq i (idx ∘ f) ∈ W.U

theorem KModel.sequences (M : KModel κ) : RankSequences M.W κ :=
  fun i f => M.closed i (idx ∘ f) fun _ => World.down M.base (entry _)

theorem RankSequences.ranks {W : World} (h : RankSequences W κ) (a : Stage κ) (p : Points κ) :
    (∃ X ∈ W.U, ∃ Y ∈ W.U, enumerates X Y a p) ↔ codec u p = a := by
  refine ⟨fun ⟨_,_,_,_,t⟩ => t.unique u,fun e => ?_⟩
  let f (i : Iio a) := idx ((codec u).symm i.val).1
  let g (i : Iio a) := idx ((codec u).symm i.val).2
  let X := seq a f
  let Y := seq a g
  have r (i : Stage κ) (l : i < a) (q : Points κ) :
      lists X Y i q ↔ codec u q = i := by
    have d : lists X Y i q ↔ (codec u).symm i = q := by
      rw [lists,show X = seq a f from rfl,show Y = seq a g from rfl,
        seq_iff (a := ⟨i,l⟩),seq_iff (a := ⟨i,l⟩)]
      exact (and_congr idx_inj.eq_iff idx_inj.eq_iff).trans Prod.ext_iff.symm
    rw [d,Equiv.symm_apply_eq,eq_comm]
  refine ⟨X,h a (fun i => ((codec u).symm i.val).1),
    Y,h a (fun i => ((codec u).symm i.val).2),?_⟩
  intro i q z
  obtain ⟨l,b⟩ : i ≤ a ∧ codec u q = i := by
    rcases z with ⟨rfl,rfl⟩|⟨t,d⟩
    · exact ⟨le_rfl,e⟩
    exact ⟨t.le,(r i t q).mp d⟩
  constructor
  · intro j t
    refine ⟨(codec u).symm j,(r j (t.trans_le l) _).mpr (Equiv.apply_symm_apply _ _),
      (codec_lt u _ _).mp ?_⟩
    rwa [Equiv.apply_symm_apply,b]
  intro v t
  have d := ((codec_lt u _ _).mpr t).trans_eq b
  exact ⟨_,d,(r _ (d.trans_le l) _).mpr rfl⟩

theorem KModel.ranks (M : KModel κ) (a : Stage κ) (p : Points κ) :
    (∃ X ∈ M.W.U, ∃ Y ∈ M.W.U, enumerates X Y a p) ↔ codec u p = a :=
  M.sequences.ranks u a p

end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end

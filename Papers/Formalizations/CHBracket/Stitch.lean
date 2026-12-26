import Formalizations.CHBracket.Paste
import Formalizations.CHBracket.Shape

/-!
# Finite trees for all protected faces

The split at k has one child per word. Unary edges between successive
protected coordinates keep arbitrary stretches of unprotected forcing
in the tree. A simultaneous realization of this tree can be joined
without losing any leaf decision.
-/

namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
open Set Filter Topology Forcing
open scoped Classical
noncomputable section
variable {Λ : Type} [LinearOrder Λ]
variable {D : Λ → Type} [∀ i, Inhabited (D i)] {s t u : WithTop Λ}

variable {L : Type} {n : ℕ} {S : Finset Λ}

abbrev Tree (D : Λ → Type) [∀ i, Inhabited (D i)] (L : Type) (s : WithTop Λ) :=
  Shape (system D) ⊤ L s

def CanJoin (p : Full D) (S : Finset Λ) (a : (Λ → Word n) → L) (s : WithTop Λ) : Prop :=
  ∃ B : Tree D L s (p.cut s),
    (B.Leaves fun i r => ∃ u, i = a u ∧ r = p.part S u) ∧
    ∀ b : L → Completion (Full D), ∀ y, B.Realizes (fun i r => cone r ≤ b i) y →
      ∃ q, Plan.Pure (S,n) p q ∧ q.cut s = y ∧ ∀ u, cone (q.part S u) ≤ b (a u)

theorem CanJoin.lower {p : Full D} {a : (Λ → Word n) → L}
    (h : CanJoin p S a t) (l : s ≤ t) : CanJoin p S a s := by
  obtain ⟨B,hB,join⟩ := h
  let F : Tree D L s (p.cut s) := Shape.split l (n := 0)
    (fun _ => p.cut t) (fun _ => p.cut_cut l) (fun _ => B)
  refine ⟨F,(fun _ => hB),fun b y e => ?_⟩
  obtain ⟨z,ez,hz⟩ := e.2 0
  obtain ⟨q,le,eq,d⟩ := join b z hz
  exact ⟨q,le,by rw [← q.cut_cut l,eq]; exact ez,d⟩

theorem word_enumeration (n : ℕ) : ∃ m : ℕ, Nonempty (Fin (m+1) ≃ Word n) := by
  refine ⟨Fintype.card (Word n) - 1,⟨(Fintype.equivFinOfCardEq ?_).symm⟩⟩
  exact (Nat.sub_add_cancel (Fintype.card_pos (α := Word n))).symm

open Plan

theorem assemble [WellFoundedLT Λ] (p : Full D) (S : Finset Λ)
    (a : (Λ → Word n) → L) (dep : ∀ u v, (∀ i ∈ S, u i = v i) → a u = a v)
    (s : WithTop Λ) (bd : ∀ i ∈ S, s ≤ i) : CanJoin p S a s := by
  induction S using Finset.induction_on_min generalizing p a s with
  | empty =>
    apply CanJoin.lower (t := ⊤) _ le_top
    let F : Tree D L ⊤ (p.cut ⊤) := Shape.leaf (S := system D) (j := ⊤) (p.cut ⊤) (a default)
    refine ⟨F,?_,fun b y e => ?_⟩
    · exact ⟨default,rfl,(cut_self p).trans (part_self p default).symm⟩
    have ly : y ≤ p := e.1.trans_eq p.cut_self
    refine ⟨y,pure_empty ly _,cut_self _,fun u => ?_⟩
    rw [part_self y u,dep u default (by simp)]
    exact e.2
  | insert k S higher ih =>
    have hk : k ∉ S := fun h => (higher _ h).false
    apply CanJoin.lower (t := k) _ (bd k (Finset.mem_insert_self _ _))
    let P (w : Word n) := p.part {k} (fun _ => w)
    let label (w : Word n) (u : Λ → Word n) := a (Function.update u k w)
    have each (w : Word n) : CanJoin (P w) S (label w) k := by
      refine ih (P w) (label w) ?_ k (fun i l => WithTop.coe_le_coe.mpr (higher i l).le)
      intro u v e
      apply dep
      intro i l
      rcases Finset.mem_insert.mp l with rfl|hi
      · simp
      simp [(higher _ hi).ne',e i hi]
    unfold CanJoin at each
    choose B leaves join using each
    obtain ⟨m,⟨e⟩⟩ := word_enumeration n
    let F : Tree D L k (p.cut k) := Shape.split (le_refl (k : WithTop Λ)) (n := m)
      (fun l => (P (e l)).cut k)
      (fun l => ((P (e l)).cut k).cut_self.trans (part_cut p k _))
      (fun l => B (e l))
    refine ⟨F,?_,fun b y h => ?_⟩
    · intro l
      refine (leaves (e l)).mono ?_
      rintro j t ⟨u,rfl,rfl⟩
      exact ⟨_,rfl,p.part_split hk u (e l)⟩
    have forks (w : Word n) : ∃ r, Pure (S,n) (P w) r ∧ r.cut k = y ∧
        ∀ u, cone (r.part S u) ≤ b (label w u) := by
      obtain ⟨l,rfl⟩ := e.surjective w
      obtain ⟨z,ez,hz⟩ := h.2 l
      have eq : z = y := (cut_self z).symm.trans ez
      exact join (e l) b y (eq ▸ hz)
    choose r hr init valid using forks
    let C : Fork p k n := ⟨r,fun w => (hr w).sub,fun w v => (init w).trans (init v).symm⟩
    refine ⟨C.join,C.join_pure hr,(C.cut_join default).trans (init _),fun u => ?_⟩
    have ok := valid (u k) u
    unfold label at ok
    rw [Function.update_eq_self] at ok
    exact (cone_mono (C.join_part u)).trans ok

end
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical

import Formalizations.CHBracket.RelativeJoin
import Formalizations.CHBracket.Stitch

/-!
# Realizing a complete protected front over the ground forcing

The tree carries continuous families at every level. At the root the
given prefix may be stronger than the original ground condition.
-/

namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
open Set Filter Topology Forcing
open scoped Classical
noncomputable section
variable {Λ : Type} [LinearOrder Λ]
open Cardinal

variable {Γ : Type} [LinearOrder Γ] {D : Λ → Type} [∀ i, Inhabited (D i)]
  {E : Γ → Type} [∀ i, Inhabited (E i)] {s t u : WithTop Γ}

namespace Family
variable {L : Type} {n : ℕ} {S : Finset Γ}

abbrev Tree (D : Λ → Type) [∀ i, Inhabited (D i)]
    (E : Γ → Type) [∀ i, Inhabited (E i)] (L : Type) (s : WithTop Γ) :=
  Shape (Family.system D E) ⊤ L s

def CanJoin (p : Family D E ⊤) (S : Finset Γ) (a : (Γ → Word n) → L) (s : WithTop Γ) : Prop :=
  ∃ B : Tree D E L s (p.cut s),
    (B.Leaves fun i r => ∃ u, i = a u ∧ r = p.part S u) ∧
    ∀ b : L → Completion (Family D E ⊤), ∀ y, B.Realizes (fun i r => cone r ≤ b i) y →
      ∃ q, Pure (S,n) p q ∧ q.cut s = y ∧ ∀ u, cone (q.part S u) ≤ b (a u)

theorem CanJoin.lower {p : Family D E ⊤} {a : (Γ → Word n) → L}
    (h : CanJoin p S a t) (l : s ≤ t) : CanJoin p S a s := by
  obtain ⟨B,hB,join⟩ := h
  let F : Tree D E L s (p.cut s) := Shape.split l (n := 0)
    (fun _ => p.cut t) (fun _ => p.cut_cut l) (fun _ => B)
  refine ⟨F,(fun _ => hB),fun b y e => ?_⟩
  obtain ⟨z,ez,hz⟩ := e.2 0
  obtain ⟨q,le,eq,d⟩ := join b z hz
  exact ⟨q,le,by rw [← q.cut_cut l,eq]; exact ez,d⟩

theorem assemble [WellFoundedLT Γ] (p : Family D E ⊤) (S : Finset Γ)
    (a : (Γ → Word n) → L) (dep : ∀ u v, (∀ i ∈ S, u i = v i) → a u = a v)
    (s : WithTop Γ) (bd : ∀ i ∈ S, s ≤ i) : CanJoin p S a s := by
  induction S using Finset.induction_on_min generalizing p a s with
  | empty =>
    apply CanJoin.lower (t := ⊤) _ le_top
    let F : Tree D E L ⊤ (p.cut ⊤) := Shape.leaf (S := Family.system D E) (j := ⊤) (p.cut ⊤) (a default)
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
    let label (w : Word n) (u : Γ → Word n) := a (Function.update u k w)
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
    let F : Tree D E L k (p.cut k) := Shape.split (le_refl (k : WithTop Γ)) (n := m)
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
    obtain ⟨q,hq,cut,part⟩ := join_fork (p := p) y r hr init
    refine ⟨q,hq,cut,fun u => ?_⟩
    have ok := valid (u k) u
    unfold label at ok
    rw [Function.update_eq_self] at ok
    exact (cone_mono (part u)).trans ok

end Family

end
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical

import Formalizations.CHBracket.BasePaste

/-!
# Deciding finitely many synchronized product faces

Running the tasks in any order works since the base and both tail
faces stay below the corresponding old faces at every step.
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
open Plan
variable {n : ℕ} {S T : Finset Γ} {g : Guard Γ} {p q r : Family D E ⊤}
  {w v : Γ → Word n} {k : Γ}

variable {U : Finset Λ} {C : Type}

def duo (p : Family D E ⊤) (a : Assignment U n) (b c : Assignment S n) : Sync D E ⊤ :=
  ⟨(p.onBase U a).face S b,(p.onBase U a).face S c,rfl⟩

theorem Both.duo_le (h : Both U S n p q) (a : Assignment U n) (b c : Assignment S n) :
    q.duo a b c ≤ p.duo a b c := ⟨h.keep a b,h.keep a c⟩

variable [OrderBot Γ]

def Resolved (V : C → Completion (Sync D E ⊤))
    (U : Finset Λ) (S : Finset Γ) (n : ℕ) (p : Family D E ⊤) : Prop :=
  ∀ (a : Assignment U n) (b c : Assignment S n), Apart b c → ∃ e, cone (p.duo a b c) ≤ V e

theorem Resolved.down {V : C → Completion (Sync D E ⊤)} (l : Both U S n p q)
    (h : Resolved V U S n p) : Resolved V U S n q := by
  intro a b c diff
  obtain ⟨e,he⟩ := h a b c diff
  exact ⟨e,(cone_mono (l.duo_le a b c)).trans he⟩

variable [OrderBot Λ] [WellFoundedLT Λ] [WellFoundedLT Γ]

theorem paste_duo (a : Assignment U n) {b c : Assignment S n} (diff : Apart b c)
    {z : Sync D E ⊤} (l : z ≤ p.duo a b c) :
    ∃ q, Both U S n p q ∧ q.duo a b c ≤ z := by
  have left : z.left ≤ (p.onBase U a).face S b := Sync.left_le l
  have right : z.right ≤ (p.onBase U a).face S c := Sync.right_le l
  have le : z.left.base ≤ Plan.face U a p.base := base_mono left
  have lp : z.left.base ≤ p.base := le.trans (p.base.part_le _ _)
  let d := p.rebase lp
  have lb : z.left ≤ d.face S b :=
    le_rebase (p := p.face S b) lp (left.trans (rebase_le (p := p.face S b) (p.base.part_le U (full a)))) le_rfl
  have lc : z.right ≤ d.face S c :=
    le_rebase (p := p.face S c) lp (right.trans (rebase_le (p := p.face S c) (p.base.part_le U (full a)))) z.same.ge
  obtain ⟨r,e,h,lr,ls⟩ := paste_pair d diff z.left z.right rfl z.same.symm lb lc
  obtain ⟨q,hq,u⟩ := paste_base a ((Pure.rebase lp).trans h) (e.le.trans le)
  exact ⟨q,hq,⟨(u.keep _).trans lr,(u.keep _).trans ls⟩⟩

theorem resolve (V : C → Completion (Sync D E ⊤)) (tot : (⨆ e, V e) = ⊤)
    (U : Finset Λ) (S : Finset Γ) (n : ℕ) (p : Family D E ⊤) :
    ∃ q, Both U S n p q ∧ Resolved V U S n q := by
  let L := Assignment U n × {x : Assignment S n × Assignment S n // Apart x.1 x.2}
  let z (x : L) (q : Family D E ⊤) := q.duo x.1 x.2.val.1 x.2.val.2
  let done (x : L) (q : Family D E ⊤) := ∃ e, cone (z x q) ≤ V e
  have tasks (H : Finset L) : ∃ q, Both U S n p q ∧ ∀ x ∈ H, done x q := by
    induction H using Finset.induction_on with
    | empty => exact ⟨p,⟨.refl _ _,.refl _⟩,by simp⟩
    | insert x H _ ih =>
      obtain ⟨q,sub,old⟩ := ih
      have k : cone (z x q) ≤ ⨆ e, V e := le_top.trans_eq tot.symm
      obtain ⟨w,l,e,ok⟩ := cone_le_iSup_iff.mp k _ le_rfl
      obtain ⟨r,u,m⟩ := paste_duo (p := q) x.1 x.2.property l
      refine ⟨r,sub.trans u,fun y hy => ?_⟩
      rcases Finset.mem_insert.mp hy with eq|a
      · subst y; exact ⟨e,(cone_mono m).trans ok⟩
      obtain ⟨i,hi⟩ := old _ a
      exact ⟨i,(cone_mono (u.duo_le _ _ _)).trans hi⟩
  let := Fintype.ofFinite L
  obtain ⟨q,l,h⟩ := tasks Finset.univ
  exact ⟨q,l,fun a b c e => h ⟨a,⟨(b,c),e⟩⟩ (Finset.mem_univ _)⟩

end Family

end
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical

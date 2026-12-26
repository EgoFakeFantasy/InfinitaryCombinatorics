import Formalizations.CHBracket.Rows

/-!
# Boolean values on rows

A row forces an indexed event exactly when the first condition forces
that the pointwise inequalities hold on the chosen indices. This uses
only finite Boolean operations on the quotient map.
-/

namespace InfinitaryCombinatorics.Formalizations.CHBracket
open Set Forcing
noncomputable section
variable {V P R : Type} [Preorder P] [Preorder R]

theorem below_compl {p : P} {a : Completion P} (bad : ¬ cone p ≤ a) :
    ∃ q ≤ p, cone q ≤ aᶜ := by
  have nz : cone p ⊓ aᶜ ≠ ⊥ := by
    intro e
    apply bad
    have h := sup_inf_inf_compl (x := cone p) (y := a)
    exact h.symm.le.trans (sup_le inf_le_right (e.le.trans bot_le))
  obtain ⟨_,⟨r,rfl⟩,l⟩ := cone_dense.2 _ nz
  obtain ⟨q,qr,qp⟩ := (cone_compat (p := r) (q := p)).mp (by
    rw [inf_eq_left.mpr (l.trans inf_le_left)]
    exact cone_pos _)
  exact ⟨q,qp,(cone_mono qr).trans (l.trans inf_le_right)⟩

theorem Holds.negate {h : Measure V P} {p : P} {s : V → Prop} (bad : ¬ Holds h p s) :
    ∃ q ≤ p, Holds h q (fun i => ¬ s i) := by
  obtain ⟨q,le,hq⟩ := below_compl bad
  refine ⟨q,le,?_⟩
  change cone q ≤ h ({i | s i}ᶜ)
  rwa [map_compl']

namespace Row
variable (h : Measure V P) (R : Type) [Preorder R]

def table : Set (Row h R × (V → Completion R)) :=
  {u | Holds h u.1.first (fun i => cone (u.1.vals i) ≤ u.2 i)}

theorem table_ok : FilterTable (table h R) := by
  constructor
  · intro p
    exact Holds.all fun _ => le_top
  · intro p hbot
    obtain ⟨i,hi⟩ := Holds.witness hbot
    exact cone_pos _ (bot_unique hi)
  · intro p q b le hb
    exact (le.2.and (Holds.down hb le.1)).mono
      fun _ e => (cone_mono e.1).trans e.2
  · intro p a b le ha
    exact Holds.mono ha fun i e => e.trans (le i)
  · intro p a b ha hb
    exact (Holds.and ha hb).mono fun _ e => le_inf e.1 e.2

theorem table_decides (p : Row h R) (b : V → Completion R)
    (bad : (p,b) ∉ table h R) : ∃ q ≤ p, (q,bᶜ) ∈ table h R := by
  obtain ⟨r,l,u⟩ := Holds.negate bad
  have ex (i) : ∃ s ≤ p.vals i, ¬ cone (p.vals i) ≤ b i → cone s ≤ (b i)ᶜ := by
    by_cases ok : cone (p.vals i) ≤ b i
    · exact ⟨p.vals i,le_rfl,fun ne => (ne ok).elim⟩
    obtain ⟨s,le,hs⟩ := below_compl ok
    exact ⟨s,le,fun _ => hs⟩
  choose s sub proof using ex
  exact ⟨⟨r,s⟩,⟨l,Holds.all sub⟩,u.mono proof⟩

theorem representation :
    ∃ f : BoundedLatticeHom (V → Completion R) (Completion (Row h R)),
      ∀ p b, cone p ≤ f b ↔ Holds h p.first (fun i => cone (p.vals i) ≤ b i) := by
  obtain ⟨f,hf⟩ := (table_ok h R).extension
  refine ⟨f,fun p b => ⟨fun le => ?_,hf p b⟩⟩
  by_contra bad
  obtain ⟨q,qp,hq⟩ := table_decides h R p b bad
  have both := le_inf ((cone_mono qp).trans le) (hf _ _ hq)
  rw [map_compl',inf_compl_eq_bot] at both
  exact cone_pos q (bot_unique both)

def eventMap := (representation h R).choose

@[simp] theorem event_iff (p : Row h R) (b : V → Completion R) :
    cone p ≤ eventMap h R b ↔ Holds h p.first (fun i => cone (p.vals i) ≤ b i) :=
  (representation h R).choose_spec p b

end Row

end
end InfinitaryCombinatorics.Formalizations.CHBracket

import Formalizations.CHBracket.ThreadFusion
import Formalizations.CHBracket.LimitOrder
import Formalizations.CHBracket.DenseLink

/-!
# Countable support limits of the complete Boolean algebras

A thread is coherent under the regular projections. At a limit of
uncountable cofinality we take the direct limit, so the thread must
eventually be given by the complete embeddings. At countable
cofinality we allow every nonzero inverse-limit thread.
-/

namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
open Set Filter Topology Forcing
open scoped Classical
noncomputable section
variable {Λ : Type} [LinearOrder Λ]
open Cardinal

variable {D : Λ → Type} [∀ i, Inhabited (D i)] {s t u : WithTop Λ}

namespace Plan

variable {n : ℕ} {S : Finset Λ} {p q r : Full D}

abbrev BA (D : Λ → Type) [∀ i, Inhabited (D i)] (s : WithTop Λ) := Completion (Plan D s)

def includeAt (D : Λ → Type) [∀ i, Inhabited (D i)] (l : s ≤ t) :
    CompleteLatticeHom (BA D s) (BA D t) := (projection l).embed

theorem at_cut (l : s ≤ t) {p : Plan D t} {b : BA D s} :
    cone p ≤ includeAt D l b ↔ cone (p.cut s) ≤ b :=
  (projection l).cone_embed

theorem include_chain (l : s ≤ t) (m : t ≤ u) (a : BA D s) :
    includeAt D m (includeAt D l a) = includeAt D (l.trans m) a :=
  (system D).incl_comp l m a

theorem include_cut (l : s ≤ t) (p : Plan D s) :
    includeAt D l (cone p) = cone (p.cut t) := by
  apply (projection (D := D) (show t ≤ ⊤ from le_top)).injective
  change includeAt D le_top (includeAt D l (cone p)) = includeAt D le_top (cone (p.cut t))
  rw [include_chain]
  exact (cone_resume p).symm.trans
    ((congrArg cone (p.grow l)).symm.trans (cone_resume (p.cut t)))

theorem project_cut (l : s ≤ t) {p : Plan D t} {b : BA D t} (e : cone p ≤ b) :
    cone (p.cut s) ≤ project (includeAt D l) b :=
  (at_cut l).mp (e.trans (le_map_project _ _))

def Approached (t : WithTop Λ) : Prop :=
  ∃ f : ℕ → Iio t, Monotone f ∧ ∀ i, ∃ n, i ≤ f n

structure LimitCut (t : WithTop Λ) : Prop where
  nonempty : Nonempty (Iio t)
  later : ∀ i : Λ, (i : WithTop Λ) < t → ∃ j : Iio t, (i : WithTop Λ) < j.val

def Coherent (v : ∀ i : Iio t, BA D i.val) : Prop :=
  (∀ i, v i ≠ ⊥) ∧ ∀ i j : Iio t, ∀ h : i ≤ j,
    project (includeAt D (show i.val ≤ j.val from h)) (v j) = v i

def ComesFrom (v : ∀ i : Iio t, BA D i.val) : Prop :=
  ∃ i : Iio t, ∀ j : Iio t, ∀ h : i ≤ j, v j = includeAt D (show i.val ≤ j.val from h) (v i)

abbrev Threads (D : Λ → Type) [∀ i, Inhabited (D i)] (t : WithTop Λ) :=
  {v : ∀ i : Iio t, BA D i.val // Coherent v ∧ (Approached t ∨ ComesFrom v)}

theorem unbounded_support (p : Plan D t) (a : LimitCut t)
    (h : ¬ ∃ j : Iio t, ∀ i ∈ p.supp, (i : WithTop Λ) < j.val) : Approached t := by
  push Not at h
  obtain ⟨i,hi,_⟩ := h a.nonempty.some
  obtain ⟨v,hv⟩ := p.small.exists_surjective ⟨i,hi⟩
  choose k hk using fun i : p.supp => a.later _ (p.bounded _ i.property)
  let f (n : ℕ) := (Finset.Iic n).sup' Finset.nonempty_Iic (k ∘ v)
  refine ⟨f,fun n m l => Finset.sup'_mono _ (Finset.Iic_subset_Iic.mpr l) _,fun j => ?_⟩
  obtain ⟨x,hx,no⟩ := h j
  obtain ⟨n,e⟩ := hv ⟨x,hx⟩
  refine ⟨n,le_trans ?_ (Finset.le_sup' (k ∘ v) (Finset.mem_Iic.mpr (le_refl n)))⟩
  rw [Function.comp_apply,e]
  exact (no.trans (hk ⟨x,hx⟩).le)

def thread (a : LimitCut t) (p : Plan D t) : Threads D t := by
  refine ⟨fun j => cone (p.cut j.val),⟨fun _ => cone_pos _,?_⟩,?_⟩
  · intro i j h
    exact ((projection (D := D) (show i.val ≤ j.val from h)).project_cone (p.cut j.val)).trans
      (congrArg cone (p.cut_cut h))
  by_cases h : ∃ j : Iio t, ∀ i ∈ p.supp, (i : WithTop Λ) < j.val
  · obtain ⟨i,e⟩ := h
    refine .inr ⟨i,fun j l => ?_⟩
    rw [include_cut]
    have u : BeforeCut i.val (p.cut ⊤) := fun x m => e x m.1
    have w := u.resume
    rw [p.cut_cut le_top] at w
    have z := congrArg (fun q : Full D => q.cut j.val) w
    simp only [cut_cut _ le_top] at z
    exact congrArg cone z.symm
  exact .inl (unbounded_support p a h)

end Plan

end
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical

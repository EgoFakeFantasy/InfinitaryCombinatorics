import Formalizations.CHBracket.CountableWitnesses

/-!
# Meeting countably many dense sets in a Boolean algebra

The descending sequence stays in a prescribed set of conditions.
Only after this recursion do we extend its filter to a Boolean point.
-/

noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.CountableModels
open Set Filter
open scoped Classical
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open Cubical.Ramsey

open InfinitaryCombinatorics.Forcing.Boolean

variable {A : Type} [CompleteBooleanAlgebra A]

theorem point_of_chain (b : ℕ → A) (dec : Antitone b) (nz : ∀ n, b n ≠ ⊥) :
    ∃ U : Point A, ∀ n, U.holds (b n) := by
  let I : Order.Ideal A := {
    carrier := {x | ∃ n, x ≤ (b n)ᶜ}
    lower' := fun _ _ le ⟨n,h⟩ => ⟨n,le.trans h⟩
    nonempty' := ⟨⊥,0,bot_le⟩
    directed' := by
      rintro x ⟨n,h⟩ y ⟨m,k⟩
      exact ⟨(b (max n m))ᶜ,⟨_,le_rfl⟩,h.trans (compl_le_compl (dec (le_max_left _ _))),
        k.trans (compl_le_compl (dec (le_max_right _ _)))⟩ }
  have p : I.IsProper := by
    apply Order.Ideal.isProper_iff_top_notMem.mpr
    rintro ⟨i,h⟩
    exact nz i (by simpa using top_unique h)
  obtain ⟨J,h,m⟩ := p.exists_le_maximal
  refine ⟨⟨J,m⟩,fun i => m.toIsProper.notMem_of_compl_mem ?_⟩
  exact h (show (b i)ᶜ ∈ I from ⟨i,le_rfl⟩)

def DenseBelow (C D : Set A) : Prop :=
  ∀ b ∈ C, b ≠ ⊥ → ∃ c ∈ C, c ≠ ⊥ ∧ c ≤ b ∧ c ∈ D

def Meets (C D : Set A) (U : Point A) : Prop :=
  ∃ c ∈ C, U.holds c ∧ c ∈ D

theorem countable_generic {C : Set A} {D : Set (Set A)} (small : D.Countable)
    (dense : ∀ d ∈ D, DenseBelow C d) {a : A} (ha : a ∈ C) (pos : a ≠ ⊥) :
    ∃ U : Point A, U.holds a ∧ ∀ d ∈ D, Meets C d U := by
  rcases D.eq_empty_or_nonempty with h|h
  · obtain ⟨U,t⟩ := Point.exists_point pos
    exact ⟨U,t,by simp [h]⟩
  obtain ⟨d,covers⟩ := small.exists_surjective h
  let P := {b : A // b ∈ C ∧ b ≠ ⊥}
  have next (n : ℕ) (b : P) : ∃ c : P, c.val ≤ b.val ∧ c.val ∈ (d n).val := by
    obtain ⟨c,k,t,r,s⟩ := dense _ (d n).property _ b.property.1 b.property.2
    exact ⟨⟨c,k,t⟩,r,s⟩
  let b : ℕ → P := Nat.rec ⟨a,ha,pos⟩ fun n x => (next n x).choose
  have step (n : ℕ) : (b (n+1)).val ≤ (b n).val ∧ (b (n+1)).val ∈ (d n).val :=
    (next n (b n)).choose_spec
  obtain ⟨U,t⟩ := point_of_chain (fun n => (b n).val)
    (antitone_nat_of_succ_le fun n => (step n).1) (fun n => (b n).property.2)
  refine ⟨U,t 0,fun y hy => ?_⟩
  obtain ⟨n,e⟩ := covers ⟨y,hy⟩
  exact ⟨_,(b (n+1)).property.1,t (n+1),by simpa only [e] using (step n).2⟩

def DenseIn (D : Set A) := ∀ b : A, b ≠ ⊥ → ∃ c ≠ ⊥, c ≤ b ∧ c ∈ D

def Generic (C : Set A) (sets : Set (Set A)) (U : Point A) : Prop :=
  ∀ d ∈ sets, DenseIn d → Meets C d U

theorem clubs.given {W : Type 1} {p : Prop} {q : Set W → Prop}
    (h : p → ∀ᶠ s in clubs W, q s) : ∀ᶠ s in clubs W, p → q s := by
  by_cases t : p
  · exact (h t).mono fun _ k _ => k
  exact Eventually.of_forall fun _ k => (t k).elim

variable {W : Type 1} (j : A ↪ W) (d : Set A ↪ W)

theorem reflect_density :
    ∀ᶠ s in clubs W, ∀ D, d D ∈ s → DenseIn D → DenseBelow (j ⁻¹' s) D := by
  apply clubs.each d
  intro D
  apply clubs.given
  intro hd
  apply clubs.each j
  intro b
  apply clubs.given
  intro nz
  obtain ⟨c,h,r,m⟩ := hd b nz
  exact (clubs.has (j c)).mono fun _ k => ⟨c,k,h,r,m⟩

theorem generic (a : A) (nz : a ≠ ⊥) :
    ∀ᶠ s in clubs W, ∃ U : Point A, U.holds a ∧ Generic (j ⁻¹' s) (d ⁻¹' s) U := by
  filter_upwards [clubs.small,clubs.has (j a),reflect_density j d] with s c p h
  let t := {D | d D ∈ s ∧ DenseIn D}
  have sm : t.Countable := (c.preimage d.injective).mono fun _ g => g.1
  obtain ⟨U,m,k⟩ := countable_generic sm (fun D hD => h D hD.1 hD.2)
    (show a ∈ j ⁻¹' s from p) nz
  exact ⟨U,m,fun D hd r => k D ⟨hd,r⟩⟩

end InfinitaryCombinatorics.Formalizations.CHBracket.CountableModels
end

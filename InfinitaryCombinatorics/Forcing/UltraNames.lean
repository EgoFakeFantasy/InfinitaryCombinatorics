import InfinitaryCombinatorics.Forcing.SplitNames

/-! Bases for nonprincipal ultrafilters in Boolean semantics.
Exact inclusion is used. The base is directed and consists of forced
infinite sets, and decides every subset name locally. -/
namespace InfinitaryCombinatorics.Forcing
open Invariants Invariants.Relational Set Cardinal
universe u

variable {B : Type} [CompleteBooleanAlgebra B]

noncomputable def subsetValue (a s : ℕ → B) := ⨅ n, (a n ⊓ (s n)ᶜ)ᶜ

theorem le_subsetValue {a s : ℕ → B} {p : B} :
    p ≤ subsetValue a s ↔ ∀ n, p ⊓ a n ≤ s n := by
  constructor
  · intro h n
    have e := le_compl_iff_disjoint_right.mp (h.trans (iInf_le _ n))
    apply compl_le_compl_iff_le.mp
    exact le_compl_iff_disjoint_right.mpr (disjoint_iff.mpr (by
      simpa only [inf_comm,inf_left_comm,inf_assoc] using e.eq_bot))
  intro h
  refine le_iInf fun n => le_compl_iff_disjoint_right.mpr (disjoint_iff.mpr ?_)
  rw [← inf_assoc]
  exact bot_unique ((inf_le_inf_right _ (h n)).trans inf_compl_eq_bot.le)

def DirectedInfinite (F : Set (ℕ → B)) :=
  F.Nonempty ∧ (∀ a ∈ F, InfiniteName a) ∧ DirectedOn (· ≥ ·) F

def UltraBase (F : Set (ℕ → B)) :=
  DirectedInfinite F ∧ ∀ s, (⨆ a ∈ F, subsetValue a s ⊔ subsetValue a sᶜ) = ⊤

variable {F : Set (ℕ → B)} {s : ℕ → B}

theorem DirectedInfinite.close (h : DirectedInfinite F) (good : ∀ a ∈ F, InfiniteName (a ⊓ s)) :
    DirectedInfinite {v | ∃ a ∈ F, a ⊓ s ≤ v} := by
  obtain ⟨b,hb⟩ := h.1
  refine ⟨⟨s,b,hb,inf_le_right⟩,?_,?_⟩
  · rintro v ⟨a,ha,l⟩
    exact infiniteValue_iff.mp (top_unique ((infiniteValue_iff.mpr (good a ha)).ge.trans
      (infiniteValue_mono l)))
  rintro v ⟨a,ha,la⟩ w ⟨d,hd,ld⟩
  obtain ⟨r,hr,ra,rd⟩ := h.2.2 _ ha _ hd
  exact ⟨_,⟨r,hr,le_rfl⟩,(inf_le_inf_right _ ra).trans la,(inf_le_inf_right _ rd).trans ld⟩

theorem extend_directedInfinite (h : DirectedInfinite F) :
    ∃ A, F ⊆ A ∧ Maximal DirectedInfinite A := by
  apply zorn_subset_nonempty {A | DirectedInfinite A} _ F h
  intro c sub chain ne
  refine ⟨⋃₀ c,?_,fun _ ha => subset_sUnion_of_mem ha⟩
  obtain ⟨a,ha⟩ := ne
  refine ⟨(sub ha : DirectedInfinite a).1.mono (subset_sUnion_of_mem ha),?_,?_⟩
  · rintro v ⟨d,hd,vd⟩
    exact (sub hd : DirectedInfinite d).2.1 _ vd
  rintro v ⟨d,hd,vd⟩ w ⟨e,he,we⟩
  obtain ⟨r,hr,dr,er⟩ := chain.directedOn _ hd _ he
  obtain ⟨x,hx,xv,xw⟩ := (sub hr : DirectedInfinite r).2.2 _ (dr vd) _ (er we)
  exact ⟨x,mem_sUnion_of_mem hx hr,xv,xw⟩

/-- On the region where the base does not already decide s, intersect
each member with s. This preserves infinitude because the base refines
every cofinite tail. Off that region the extension makes no change. -/
theorem ultraBase_of_maximal (maximal : Maximal DirectedInfinite F)
    (tails : ∀ k : ℕ, ∃ a ∈ F, ∀ n < k, a n = ⊥) : UltraBase F := by
  refine ⟨maximal.prop,fun t => ?_⟩
  let z := ⨆ a ∈ F, subsetValue a t ⊔ subsetValue a tᶜ
  let w n := t n ⊔ z
  have good (a) (ha : a ∈ F) : InfiniteName (a ⊓ w) := by
    intro k
    let r := (⨆ n ≥ k, (a ⊓ w) n)ᶜ
    have miss (n) (hn : k ≤ n) : r ⊓ a n ≤ (w n)ᶜ := by
      apply le_compl_iff_disjoint_right.mpr
      rw [disjoint_iff,inf_assoc]
      have l : a n ⊓ w n ≤ ⨆ n ≥ k, (a ⊓ w) n :=
        le_iSup_of_le n (le_iSup_of_le hn le_rfl)
      exact bot_unique ((inf_le_inf_left _ l).trans compl_inf_eq_bot.le)
    obtain ⟨d,hd,tail⟩ := tails k
    obtain ⟨b,hb,ba,bd⟩ := maximal.prop.2.2 _ ha _ hd
    have rz : r ≤ z := by
      refine le_iSup_of_le b (le_iSup_of_le hb (le_sup_of_le_right
        (le_subsetValue.mpr fun n => ?_)))
      rcases lt_or_ge n k with lt | ge
      · exact inf_le_right.trans ((bd n).trans ((tail n lt).le.trans bot_le))
      exact (inf_le_inf_left _ (ba n)).trans ((miss n ge).trans (compl_le_compl le_sup_left))
    have zero : r = ⊥ := by
      have full := maximal.prop.2.1 _ ha k
      calc
        r = r ⊓ (⨆ n ≥ k, a n) := by rw [full,inf_top_eq]
        _ = ⊥ := by
          rw [inf_iSup₂_eq]
          refine bot_unique (iSup_le fun n => iSup_le fun hn => ?_)
          exact (le_inf (inf_le_left.trans (rz.trans le_sup_right)) (miss n hn)).trans
            inf_compl_eq_bot.le
    exact compl_eq_bot.mp zero
  have ext := maximal.le_of_ge (maximal.prop.close good)
    (show F ⊆ {v | ∃ a ∈ F, a ⊓ w ≤ v} from fun a ha => ⟨a,ha,inf_le_left⟩)
  obtain ⟨d,hd⟩ := maximal.prop.1
  have hw : w ∈ F := ext ⟨d,hd,inf_le_right⟩
  have le : zᶜ ≤ z := by
    refine le_iSup_of_le w (le_iSup_of_le hw (le_sup_of_le_left
      (le_subsetValue.mpr fun n => ?_)))
    unfold w
    rw [inf_sup_left,compl_inf_eq_bot,sup_bot_eq]
    exact inf_le_right
  exact top_unique (sup_compl_eq_top.symm.le.trans (sup_le le_rfl le))

theorem exists_ultraBase (B : Type) [CompleteBooleanAlgebra B] :
    ∃ F : Set (ℕ → B), UltraBase F := by
  let t (k n : ℕ) : B := if k ≤ n then ⊤ else ⊥
  have anti : Antitone t := by
    intro i j ij n
    by_cases jn : j ≤ n
    · simp [t,jn,ij.trans jn]
    simp [t,jn]
  have h : DirectedInfinite (range t) := by
    refine ⟨range_nonempty _,?_,?_⟩
    · rintro _ ⟨i,rfl⟩ k
      exact top_unique (le_iSup_of_le (max i k)
        (le_iSup_of_le (le_max_right _ _) (by simp [t])))
    rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩
    exact ⟨_,mem_range_self (max i j),anti (le_max_left _ _),anti (le_max_right _ _)⟩
  obtain ⟨F,sub,mx⟩ := extend_directedInfinite h
  exact ⟨F,ultraBase_of_maximal mx fun k =>
    ⟨t k,sub (mem_range_self k),fun n hn => if_neg hn.not_ge⟩⟩

end InfinitaryCombinatorics.Forcing

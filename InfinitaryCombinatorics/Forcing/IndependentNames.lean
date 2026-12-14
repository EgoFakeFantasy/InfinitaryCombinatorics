import InfinitaryCombinatorics.Forcing.SplitNames
import Mathlib.Data.Finset.Max

/-! Finite Boolean combinations of subset names. Every finite
disjoint pair of index sets gives a cell. Maximality means that no
positive condition can force a new real splitting all cells. -/
namespace InfinitaryCombinatorics.Forcing
open Invariants Invariants.Relational Set Cardinal
universe u

namespace Independent
variable {B : Type} [CompleteBooleanAlgebra B]

noncomputable def combo (p q : Finset (ℕ → B)) (n : ℕ) :=
  (⨅ x ∈ p, x n) ⊓ ⨅ y ∈ q, (y n)ᶜ

def Cells (F : Set (ℕ → B)) :=
  {a | ∃ p q : Finset (ℕ → B), ↑p ⊆ F ∧ ↑q ⊆ F ∧ Disjoint p q ∧ combo p q = a}

def Free (F : Set (ℕ → B)) := ∀ a ∈ Cells F, InfiniteName a

def MaxIndependent (F : Set (ℕ → B)) :=
  Free F ∧ ∀ s, (⨅ a ∈ Cells F, splits a s) = ⊥

variable {F G : Set (ℕ → B)} {a s : ℕ → B}

theorem cells_mono (le : F ⊆ G) : Cells F ⊆ Cells G := by
  rintro _ ⟨p,q,hp,hq,d,rfl⟩
  exact ⟨p,q,hp.trans le,hq.trans le,d,rfl⟩

theorem self_cell (mem : s ∈ F) : s ∈ Cells F := by
  refine ⟨{s},∅,by simpa using mem,by simp,by simp,?_⟩
  ext n
  simp [combo]

theorem count (F : Set (ℕ → B)) : #(Cells F) ≤ max ℵ₀ #F := by
  classical
  let g (x : Finset F × Finset F) :=
    combo (x.1.image Subtype.val) (x.2.image Subtype.val)
  have sub : Cells F ⊆ range g := by
    rintro _ ⟨p,q,hp,hq,_,rfl⟩
    refine ⟨(p.subtype (· ∈ F),q.subtype (· ∈ F)),?_⟩
    have lift (t : Finset (ℕ → B)) (h : ↑t ⊆ F) :
        (t.subtype (· ∈ F)).image Subtype.val = t := by
      ext v
      constructor
      · intro hv
        obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hv
        exact Finset.mem_subtype.mp hx
      exact fun hv => Finset.mem_image.mpr ⟨⟨v,h hv⟩,Finset.mem_subtype.mpr hv,rfl⟩
    exact congrArg₂ combo (lift p hp) (lift q hq)
  have l : #(Finset F) ≤ max ℵ₀ #F := by
    by_cases fin : F.Finite
    · letI := fin.fintype
      exact (mk_lt_aleph0_iff.mpr (inferInstance : Finite (Finset F))).le.trans (le_max_left _ _)
    letI := (show F.Infinite from fin).to_subtype
    rw [mk_finset_of_infinite]
    exact le_max_right _ _
  refine (mk_le_mk_of_subset sub).trans (mk_range_le.trans ?_)
  rw [mk_prod,lift_id]
  exact (mul_le_mul' l l).trans_eq (mul_eq_self (le_max_left _ _))

theorem insert_free (h : ∀ a ∈ Cells F, splits a s = ⊤) : Free (insert s F) := by
  classical
  rintro _ ⟨p,q,hp,hq,d,rfl⟩
  have erase (t : Finset (ℕ → B)) (ht : ↑t ⊆ insert s F) : ↑(t.erase s) ⊆ F :=
    fun _ hx => (mem_insert_iff.mp (ht (Finset.mem_erase.mp hx).2)).resolve_left
      (Finset.mem_erase.mp hx).1
  let a := combo (p.erase s) (q.erase s)
  have hs : splits a s = ⊤ := h _ ⟨_,_,erase p hp,erase q hq,
    d.mono (Finset.erase_subset _ _) (Finset.erase_subset _ _),rfl⟩
  have left (x) (hx : x ∈ p) (ne : x ≠ s) (n) : a n ≤ x n :=
    inf_le_left.trans ((iInf_le _ x).trans (iInf_le _ (Finset.mem_erase.mpr ⟨ne,hx⟩)))
  have right (x) (hx : x ∈ q) (ne : x ≠ s) (n) : a n ≤ (x n)ᶜ :=
    inf_le_right.trans ((iInf_le _ x).trans (iInf_le _ (Finset.mem_erase.mpr ⟨ne,hx⟩)))
  apply infiniteValue_iff.mp
  apply top_unique
  by_cases e : s ∈ q
  · refine (hs.ge.trans inf_le_right).trans (infiniteValue_mono fun n =>
      le_inf (le_iInf fun x => le_iInf fun hx =>
        inf_le_left.trans (left x hx (fun eq => Finset.disjoint_left.mp d hx (eq.symm ▸ e)) n))
        (le_iInf fun x => le_iInf fun hx => ?_))
    by_cases eq : x = s
    · subst x; exact inf_le_right
    exact inf_le_left.trans (right x hx eq n)
  refine (hs.ge.trans inf_le_left).trans (infiniteValue_mono fun n =>
    le_inf (le_iInf fun x => le_iInf fun hx => ?_)
      (le_iInf fun x => le_iInf fun hx =>
        inf_le_left.trans (right x hx (fun eq => e (eq ▸ hx)) n)))
  by_cases eq : x = s
  · subst x; exact inf_le_right
  exact inf_le_left.trans (left x hx eq n)

end Independent

end InfinitaryCombinatorics.Forcing

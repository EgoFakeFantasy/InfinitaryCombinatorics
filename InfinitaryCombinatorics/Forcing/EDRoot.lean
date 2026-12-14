import InfinitaryCombinatorics.Forcing.UltCluster
import InfinitaryCombinatorics.Forcing.StemDigit

/-! One root coordinate of a Δ-system. The limiting requirements
are names in the earlier algebra. A finite test on them can be
realized by arbitrarily late members of the original sequence. -/
namespace InfinitaryCombinatorics.Forcing.StemIteration
open Set Cardinal Invariants Invariants.Relational

namespace Presentation
variable {I : Type} [LinearOrder I] (C : Presentation I (· ≠ ·))

private theorem avoid_iff {B : Type} [CompleteBooleanAlgebra B] {v : ℕ → ℕ → B}
    (hv : PartitionName v) (m a : ℕ) (p : B) :
    p ≤ event (v m) (fun b => b ≠ a) ↔ p ≤ (v m a)ᶜ := by
  constructor
  · intro t
    apply le_compl_iff_disjoint_right.mpr
    apply disjoint_iff.mpr
    by_contra nz
    exact event_of_compatible hv nz t rfl
  intro t
  calc
    p = p ⊓ (⨆ b, v m b) := by rw [hv.1,inf_top_eq]
    _ ≤ _ := by
      rw [inf_iSup_eq]
      refine iSup_le fun b => ?_
      by_cases e : b = a
      · subst b
        exact ((inf_le_inf_right _ t).trans compl_inf_eq_bot.le).trans bot_le
      exact le_iSup_of_le b (le_iSup_of_le e inf_le_right)

def Accum (A : Set I) (p : ℕ → Raw I) (q : Raw I) : Prop :=
  ∀ r, Ext C.rule A r q → ∀ k : ℕ, ∃ n ≥ k, ∃ t,
    Ext C.rule A t r ∧ Ext C.rule A t (p n)

theorem capture (i : I) {p : ℕ → Raw I} {q : Raw I} (h : C.Accum (Iio i) p q)
    {K : ℕ} (req : Fin K → ℕ → I) :
    ∃ F : Finset I, ∀ r, Ext C.rule (Iio i) r q → ∀ U : Finset (ℕ × ℕ),
      (∀ u ∈ U, ∀ j ∈ F, C.rule i r j u.1 u.2) →
      ∀ k : ℕ, ∃ n ≥ k, ∃ t, Ext C.rule (Iio i) t r ∧ Ext C.rule (Iio i) t (p n) ∧
        ∀ u ∈ U, ∀ a, C.rule i t (req a n) u.1 u.2 := by
  classical
  let o := C.earlier i
  let v n := cone (cond o (p n))
  have ord : ∀ x y, cond o x ≤ cond o y ↔ Ext C.rule (Iio i) x y := by
    intro x y
    change (C.earlier i).le x y ↔ _
    rw [C.earlier_eq]
  have hit : cone (cond o q) ≤ infiniteValue v := by
    refine le_iInf fun k => cone_le_iSup_iff.mpr fun r l => ?_
    obtain ⟨n,kn,t,tr,tp⟩ := h (raw r) ((ord _ _).mp l) k
    exact ⟨cond o t,(ord _ _).mpr tr,n,le_iSup_of_le kn (cone_mono ((ord _ _).mpr tp))⟩
  obtain ⟨D,hd,b,hb,bv⟩ := BooleanCluster.concentrate hit
  obtain ⟨e,sur,spec⟩ := C.interp i
  have test (r : Raw I) (j m a) : C.rule i r j m a ↔ cone (cond o r) ≤ ((e j).val m a)ᶜ :=
    (spec r j m a).trans (avoid_iff (e j).property m a _)
  have get (a : Fin K) : ∃ j : I, ∀ m z, BooleanCluster.limit D
      (fun n => (e (req a n)).val m z) ≤ (e j).val m z := by
    obtain ⟨y,hy,lim⟩ := BooleanCluster.choose_limit hd (fun n => (e (req a n)).property)
    obtain ⟨j,eq⟩ := sur ⟨y,hy⟩
    exact ⟨j,by rw [eq]; exact lim⟩
  choose f hf using get
  refine ⟨Finset.univ.image f,fun r l U ok k => ?_⟩
  let g (z : Fin K × ℕ × ℕ) (n : ℕ) := (e (req z.1 n)).val z.2.1 z.2.2
  have avoid : ∀ z ∈ (Finset.univ ×ˢ U : Finset (Fin K × ℕ × ℕ)),
      cone (cond o r) ≤ (BooleanCluster.limit D (g z))ᶜ := by
    rintro ⟨a,u⟩ hz
    have haveF := ok u (Finset.mem_product.mp hz).2 (f a)
      (Finset.mem_image_of_mem _ (Finset.mem_univ a))
    exact ((test _ _ _ _).mp haveF).trans (compl_le_compl (hf a _ _))
  obtain ⟨n,kn,w,wr,nz,wn,good⟩ := BooleanCluster.simultaneous hd (cone_pos (cond o r))
    ⟨b,hb,fun n => (inf_le_inf_right _ (cone_mono ((ord _ _).mpr l))).trans (bv n)⟩ g _ avoid k
  obtain ⟨_,⟨a,rfl⟩,aw⟩ := cone_dense.2 _ nz
  obtain ⟨d,da,dr⟩ := cone_compat.mp (fun z => cone_pos a
    (bot_unique ((le_inf le_rfl (aw.trans wr)).trans_eq z)))
  obtain ⟨t,td,tp⟩ := cone_compat.mp (fun z => cone_pos d
    (bot_unique ((le_inf le_rfl ((cone_mono da).trans (aw.trans wn))).trans_eq z)))
  exact ⟨n,kn,raw t,(ord _ _).mp (td.trans dr),(ord _ _).mp tp,fun u hu j =>
    (test _ _ _ _).mpr ((cone_mono (td.trans da)).trans (aw.trans (good (j,u)
      (Finset.mem_product.mpr ⟨Finset.mem_univ _,hu⟩))))⟩

end Presentation

end InfinitaryCombinatorics.Forcing.StemIteration

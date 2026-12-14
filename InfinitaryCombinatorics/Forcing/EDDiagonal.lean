import InfinitaryCombinatorics.Forcing.EDKnaster
import InfinitaryCombinatorics.Forcing.StemSplitting

/-! A diagonal use of the ED cluster lemma. Thin before choosing
the digits on the petals. Each selected condition can then exclude
a longer initial segment of the same cover. -/
namespace InfinitaryCombinatorics.Forcing.StemIteration
open Set Cardinal Invariants Invariants.Relational

namespace Presentation
variable {I : Type} [LinearOrder I] (C : Presentation I (· ≠ ·))

theorem diagonal {S : Set I} (size : #S = ℵ₁)
    {K : Type} [Countable K] [Nonempty K] (v : K → ℕ → C.Algebra)
    (total : ∀ k, (⨆ n, v k n) = ⊤)
    (bad : ∀ i ∈ S, ∃ (r : C.Poset) (k : K), ∀ n : ℕ, ∃ p : C.Poset,
      (∀ j, j ≠ i → (raw p).atCoord j = (raw r).atCoord j) ∧
      ∀ t < n, cone p ⊓ v k t = ⊥) : False := by
  classical
  choose! r k h using bad
  let D (i) := insert i (support (raw (r i)))
  obtain ⟨T,sub,s,sz,_,delta⟩ := regular_delta_system isRegular_aleph_one
    aleph0_lt_aleph_one size D
  let pattern (i : I) := (k i,fun j : s =>
    (((raw (r i)).atCoord j.val).1,((raw (r i)).atCoord j.val).2.card))
  have small : #(K × (s → Stem.Prefix × ℕ)) < ℵ₁ :=
    (mk_le_aleph0_iff.mpr inferInstance).trans_lt aleph0_lt_aleph_one
  obtain ⟨V,vs,card,g,eq⟩ := regular_fiber isRegular_aleph_one sz pattern small
  have inf : V.Infinite := infinite_coe_iff.mp (aleph0_le_mk_iff.mp
    (aleph0_lt_aleph_one.le.trans_eq card.symm))
  let u := (inf.diff s.finite_toSet).natEmbedding _
  let i (n) := (u n).val
  have it (n) : i n ∈ T := vs (u n).property.1
  have out (n) : i n ∉ s := (u n).property.2
  choose p same miss using fun n => h (i n) (sub (it n)) n
  have root (j) (hj : j ∈ s) (n) :=
    Prod.mk.inj (congrFun (congrArg Prod.snd ((eq (i n) (u n).property.1).trans
      (eq (i 0) (u 0).property.1).symm)) (⟨j,hj⟩ : s))
  have fixed (j) (hj : j ∈ s) (n) : ((raw (p n)).atCoord j).1 = ((raw (p 0)).atCoord j).1 ∧
      ((raw (p n)).atCoord j).2.card = ((raw (p 0)).atCoord j).2.card := by
    have ne (l) : j ≠ i l := fun e => out l (e ▸ hj)
    rw [same n j (ne n),same 0 j (ne 0)]
    exact root j hj n
  have used (n j) (nz : (raw (p n)).atCoord j ≠ blank) : j ∈ D (i n) := by
    by_cases e : j = i n
    · exact Finset.mem_insert.mpr (Or.inl e)
    exact Finset.mem_insert_of_mem (mem_support.mpr (fun z => nz ((same n j e).trans z)))
  have rare (j : I) (_ : j ∈ (univ : Set I)) (hj : j ∉ s) :
      ∃ l, ∀ n ≥ l, (raw (p n)).atCoord j = blank := by
    by_cases ex : ∃ n, (raw (p n)).atCoord j ≠ blank
    · obtain ⟨m,hm⟩ := ex
      refine ⟨m+1,fun n mn => ?_⟩
      by_contra nz
      have ne : i n ≠ i m := fun e => (Nat.ne_of_gt mn) (u.injective (Subtype.ext e))
      apply hj
      change j ∈ (s : Set I)
      rw [← delta (it n) (it m) ne]
      exact ⟨used n j nz,used m j hm⟩
    exact ⟨0,fun n _ => not_not.mp fun z => ex ⟨n,z⟩⟩
  obtain ⟨q,cl⟩ := C.accum isLowerSet_univ s (subset_univ _) (fun n => raw (p n)) fixed rare
  let a := cond C.finalOrder q
  obtain ⟨b,l,t,bt⟩ := cone_le_iSup_iff.mp
    (show cone a ≤ ⨆ t, v g.1 t from le_top.trans (total _).ge) a le_rfl
  obtain ⟨n,tn,w,wb,wp⟩ := cl (raw b) (C.ext.mp l) (t+1)
  let c := cond C.finalOrder w
  have cb : c ≤ b := C.ext.mpr wb
  have cp : c ≤ p n := C.ext.mpr wp
  have kg : k (i n) = g.1 := congrArg Prod.fst (eq _ (u n).property.1)
  have z := miss n t tn
  rw [kg] at z
  exact cone_pos c (bot_unique ((le_inf (cone_mono cp) ((cone_mono cb).trans bt)).trans_eq z))

end Presentation

end InfinitaryCombinatorics.Forcing.StemIteration

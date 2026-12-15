import InfinitaryCombinatorics.MAD.PsiRowNumbers

/-!
# The obstruction from table cofinality

Tsaban, proof of Theorem 1.2 and Theorems 1.9 and 2.4. Repeat
each table across |A| distinct row indices. There is then an
index outside the support of the *entire* finite-row selection,
also for a table which only catches infinitely many innings.
-/

namespace InfinitaryCombinatorics.TBE.PsiSpace.Stars

open Set Cardinal Invariants

variable {A : Set (Set ℕ)} {d : Test}

theorem table_repetition (big : ℵ₀ < #A) {F : Set (Table A)} (size : #F ≤ #A) :
    ∃ p : A → Table A, ∀ f ∈ F, ∀ S : Set A, S.Countable → ∃ a ∉ S, p a = f := by
  classical
  obtain ⟨e⟩ := (show Nonempty ((F × A) ↪ A) from by
    change #(F × A) ≤ #A
    rw [mk_prod,lift_id,lift_id]
    exact (mul_le_mul' size le_rfl).trans_eq (mul_eq_self big.le))
  let p := Function.extend e (fun x : F × A => x.1.val) (fun _ _ => ∅)
  refine ⟨p,fun f m S cs => ?_⟩
  have out : ∃ b : A, e (⟨f,m⟩,b) ∉ S := by
    by_contra! all
    let r (b : A) : S := ⟨_,all b⟩
    have inj : Function.Injective r := fun _ _ h =>
      congrArg Prod.snd (e.injective (congrArg Subtype.val h))
    exact big.not_ge ((mk_le_of_injective inj).trans (le_aleph0_iff_set_countable.mpr cs))
  obtain ⟨b,hb⟩ := out
  exact ⟨_,hb,e.injective.extend_apply _ _ _⟩

theorem table_cut (ha : ADFamily A) (p : A → Table A) :
    ∃ f : A → ℕ → ℕ, ∀ a n, ∀ b ∈ p a n, a ≠ b → ∀ m ∈ a.val ∩ b.val, m < f a n := by
  have step (a : A) (n : ℕ) : ∃ k, ∀ b ∈ p a n, a ≠ b → ∀ m ∈ a.val ∩ b.val, m < k := by
    have fin := ((p a n).finite_toSet.sep (fun b => a ≠ b)).biUnion
      (fun b h => ha.2 _ a.property _ b.property (fun eq => h.2 (Subtype.ext eq)))
    obtain ⟨k,hk⟩ := fin.bddAbove
    exact ⟨k+1,fun b mb ne m mm => Nat.lt_succ_of_le
      (hk (mem_iUnion₂.mpr ⟨b,⟨mb,ne⟩,mm⟩))⟩
  choose f hf using step
  exact ⟨f,hf⟩

theorem obstruction (ha : ADFamily A) (h : threshold d ≤ #A)
    (cof : supportCof A ≤ #A) : ¬ Ordinary d (PsiSpace A) := by
  have big := (threshold_bounds d).1.trans_le h
  letI : Infinite A := aleph0_le_mk_iff.mp big.le
  obtain ⟨F,hF,le⟩ := table_family d A
  obtain ⟨p,hp⟩ := table_repetition big (le.trans (max_le h cof))
  obtain ⟨f,hf⟩ := table_cut ha p
  intro ok
  obtain ⟨G,hG⟩ := ok.rows ha.1 f
  obtain ⟨r,m,b⟩ := hF G
  obtain ⟨a,out,e⟩ := hp r m _ (support_countable G)
  refine b.contra (hG a) ?_
  rintro n sub ⟨v,vm,x,hx,hy⟩
  have ne : a ≠ v := fun eq => out (mem_iUnion.mpr ⟨n,eq.symm ▸ vm⟩)
  exact (hf a n v (by rw [e]; exact sub vm) ne x ⟨hx.1,hy.1⟩).not_ge hx.2

theorem ordinary_iff_of_support (ha : ADFamily A) (cof : supportCof A ≤ #A) :
    Ordinary d (PsiSpace A) ↔ #A < threshold d :=
  ⟨fun h => lt_of_not_ge fun big => obstruction ha big cof h,
    fun l => (strong_of_small ha.1 l).ordinary⟩

theorem no_star_menger_of_table_cof (ha : ADFamily A) (hi : A.Infinite)
    (h : Order.cof (Table A) = #A) : ¬ Ordinary .menger (PsiSpace A) := by
  letI : Infinite A := hi.to_subtype
  rw [table_cof] at h
  exact obstruction ha ((le_max_left _ _).trans_eq h) ((le_max_right _ _).trans_eq h)

theorem no_star_hurewicz (ha : ADFamily A) (big : boundingNumber ≤ #A)
    (cof : supportCof A ≤ #A) : ¬ Ordinary .hurewicz (PsiSpace A) :=
  obstruction ha big cof

end InfinitaryCombinatorics.TBE.PsiSpace.Stars

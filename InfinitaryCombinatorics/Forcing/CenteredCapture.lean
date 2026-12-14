import InfinitaryCombinatorics.Forcing.LocalizerNames

/-! Centered pieces give small ground witnesses for localization.
This distinguishes σ-linked from σ-centered forcing in exactly the
width at which a localizer adds a universal slalom. -/
namespace InfinitaryCombinatorics.Forcing
open Invariants Invariants.Relational Set Cardinal
universe u

open Localization
variable {P : Type} [Preorder P] {h : ℕ → ℕ}
  {w : ∀ n, NatSlot h n → Completion P}

private def required (A : Set P) (w : ∀ n, NatSlot h n → Completion P) (n : ℕ) :=
  {a | ∃ p ∈ A, ∀ t : NatSlot h n, a ∉ t.val → cone p ≤ (w n t)ᶜ}

theorem Centered.capture {A : Set P} (c : Centered A) (hw : PartitionName w) :
    ∃ s : Slalom (fun _ => ℕ) h, ∀ p ∈ A, ∀ x : ℕ → ℕ, ∀ k : ℕ,
      (∀ n ≥ k, ∀ t : NatSlot h n, x n ∉ t.val → cone p ≤ (w n t)ᶜ) → Catches x s := by
  classical
  have bound (n : ℕ) (F : Finset ℕ) (sub : ↑F ⊆ required A w n) : F.card ≤ h n := by
    choose f mem force using fun a : F => sub a.property
    obtain ⟨q,l⟩ := c (F.attach.image f) (by
      intro r hr
      obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hr
      exact mem a)
    obtain ⟨t,pos⟩ := hw.possible (cone_pos q) n
    have sub' : F ⊆ t.val := by
      intro a ha
      by_contra miss
      have le := l _ (Finset.mem_image_of_mem f (Finset.mem_attach F ⟨a,ha⟩))
      exact pos (bot_unique ((inf_le_inf_right _ ((cone_mono le).trans
        (force ⟨a,ha⟩ t miss))).trans compl_inf_eq_bot.le))
    exact (Finset.card_le_card sub').trans t.property
  have fin (n) : (required A w n).Finite := by
    by_contra inf
    obtain ⟨F,sub,e⟩ := (show (required A w n).Infinite from inf).exists_subset_card_eq (h n + 1)
    exact Nat.not_succ_le_self _ (e.ge.trans (bound n F sub))
  let s : Slalom (fun _ => ℕ) h :=
    ⟨fun n => (fin n).toFinset,fun n => bound n _ (fin n).coe_toFinset.le⟩
  exact ⟨s,fun p hp x k all => ⟨k,fun n hn =>
    (fin n).mem_toFinset.mpr ⟨p,hp,all n hn⟩⟩⟩

theorem centered_cover_good {J : Type} [Nonempty J] {θ : Cardinal}
    (A : J → Set P) (c : ∀ j, Centered (A j)) (cover : ∀ p, ∃ j, p ∈ A j)
    (small : #J < θ) (hw : PartitionName w) :
    GoodAt (Catches (b := fun _ => ℕ) (h := h)) θ
      (fun x => tailValue (caught h) (checkName _ x) w) := by
  choose s hs using fun j => (c j).capture hw
  refine GoodAt.iff_cover.mpr ⟨range s,range_nonempty _,mk_range_le.trans_lt small,?_⟩
  intro x hv
  unfold tailValue at hv
  obtain ⟨k,pos⟩ := positive_join hv
  obtain ⟨_,⟨p,rfl⟩,l⟩ := cone_dense.2 _ pos
  obtain ⟨j,hj⟩ := cover p
  refine ⟨s j,mem_range_self j,hs j p hj x k fun n hn t miss => ?_⟩
  have e : ¬ caught h n (x n) t := miss
  refine l.trans ((iInf_le _ n).trans ((iInf_le _ hn).trans ((iInf_le _ (x n)).trans
    ((iInf_le _ t).trans ((iInf_le _ e).trans (compl_le_compl ?_))))))
  exact le_inf (by simp [checkName]) le_rfl

theorem SigmaCentered.good_catches (c : SigmaCentered P) (hw : PartitionName w) :
    GoodAt (Catches (b := fun _ => ℕ) (h := h)) ℵ₁
      (fun x => tailValue (caught h) (checkName _ x) w) := by
  obtain ⟨A,hA,all⟩ := c
  exact centered_cover_good A hA all (mk_nat.trans_lt aleph0_lt_aleph_one) hw

theorem Localizer.not_sigmaCentered (grow : Localizer.Grows h) :
    ¬ SigmaCentered (Localizer.Poset h) := by
  intro c
  obtain ⟨H,ne,small,cover⟩ := GoodAt.iff_cover.mp (c.good_catches (Localizer.partition grow))
  letI : Nonempty H := ne.to_subtype
  letI : Countable H := mk_le_aleph0_iff.mp (lt_aleph_one_iff.mp small)
  obtain ⟨s,onto⟩ := exists_surjective_nat H
  let x (n : ℕ) := ((s n.unpair.1).val.val n).sup id + 1
  obtain ⟨t,ht,k,hk⟩ := cover x (ne_of_eq_of_ne (Localizer.captures grow x) top_ne_bot)
  obtain ⟨i,hi⟩ := onto ⟨t,ht⟩
  have mem := hk (Nat.pair i k) (Nat.right_le_pair i k)
  simp only [x,Nat.unpair_pair,hi] at mem
  exact Nat.not_succ_le_self _ (Finset.le_sup (f := id) mem)

end InfinitaryCombinatorics.Forcing

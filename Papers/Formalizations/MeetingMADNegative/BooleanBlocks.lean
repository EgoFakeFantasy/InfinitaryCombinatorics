import Formalizations.MeetingMADNegative.BooleanLaver

/-!
# Convert the explicit bounded-name localization width to an arbitrary
growing width by actual finite block recoding in the Boolean algebra.
-/
namespace Formalizations.MeetingMADNegative
open InfinitaryCombinatorics.Forcing
open scoped ENNReal InfinitaryCombinatorics.Forcing
open Filter

abbrev BlockIndex (cut : ℕ → ℕ) (j : ℕ) := Fin (cut (j+1)-cut j)

abbrev BlockValue (b cut : ℕ → ℕ) (j : ℕ) :=
  (i : BlockIndex cut j) → Fin (b (cut j+i.val)+1)

noncomputable def blockName {U E k w} (b cut : ℕ → ℕ)
    (v : (j : ℕ) → Fin (b j+1) → PacketAlgebra U E k w)
    (j : ℕ) (a : BlockValue b cut j) : PacketAlgebra U E k w :=
  ⨅ i : BlockIndex cut j, v (cut j+i.val) (a i)

/-- The finite block of a bounded partition name is itself a genuine
partition name, using density of finite-prefix decisions. -/
theorem blockName_partition {U E k w}
    (b cut : ℕ → ℕ)
    (v : (j : ℕ) → Fin (b j+1) → PacketAlgebra U E k w)
    (hv : PartitionName v) : PartitionName (blockName b cut v) := by
  classical
  constructor
  · intro j
    apply top_unique
    have hcone : ∀ P : BudgetTree U E k w, cone P ≤ ⨆ a, blockName b cut v j a := by
      intro P
      apply cone_le_iSup_iff.mpr
      intro R hRP
      obtain ⟨Q,hQR,a,ha⟩ := dense_prefix_decision b v hv (cut (j+1)) R
      refine ⟨Q,hQR,fun i => a (cut j+i.val),?_⟩
      apply le_iInf
      intro i
      have hi := i.isLt
      exact ha _ (by omega)
    by_contra hn
    have hpos : (⨆ a : BlockValue b cut j, blockName b cut v j a)ᶜ ≠ ⊥ := by
      intro h
      exact hn (compl_eq_bot.mp h).ge
    obtain ⟨_,⟨P,rfl⟩,hP⟩ := cone_dense.2 _ hpos
    exact cone_pos P (bot_unique ((le_inf (hcone P) hP).trans (inf_compl_eq_bot).le))
  · intro j a a' hne
    have hdiff : ∃ i : BlockIndex cut j, a i ≠ a' i := by
      by_contra! h
      exact hne (funext h)
    obtain ⟨i,hi⟩ := hdiff
    apply bot_unique
    exact (inf_le_inf (iInf_le _ i) (iInf_le _ i)).trans (hv.2 _ _ _ hi).le

/-- Reindex the actual block tuples by a finite natural interval. -/
theorem block_finite_codes (b cut : ℕ → ℕ) :
    ∃ B : ℕ → ℕ, Nonempty (∀ j, BlockValue b cut j ≃ Fin (B j+1)) := by
  classical
  let B (j : ℕ) := Fintype.card (BlockValue b cut j)-1
  refine ⟨B,?_⟩
  constructor
  intro j
  have hnon : Nonempty (BlockValue b cut j) := ⟨fun i => ⟨0,Nat.zero_lt_succ _⟩⟩
  have hp : 0 < Fintype.card (BlockValue b cut j) := Fintype.card_pos
  exact (Fintype.equivFin (BlockValue b cut j)).trans (finCongr (by dsimp [B]; omega))

/-- A growing width is met along an actual interval partition of the
tail of the natural numbers. -/
theorem growing_block_cuts (g h : ℕ → ℕ)
    (hg : ∀ d, ∃ N : ℕ, ∀ n ≥ N, d ≤ h n) :
    ∃ cut : ℕ → ℕ, (∀ j, cut j < cut (j+1)) ∧
      ∀ j n, cut j ≤ n → g j ≤ h n := by
  choose N hN using (fun j => hg (g j))
  let cut : ℕ → ℕ := Nat.rec (N 0) (fun j t => max (t+1) (N (j+1)))
  have hs (j : ℕ) : cut (j+1) = max (cut j+1) (N (j+1)) := rfl
  have hcut (j : ℕ) : N j ≤ cut j := by
    cases j with
    | zero => rfl
    | succ j => rw [hs]; exact le_max_right _ _
  exact ⟨cut,fun j => by rw [hs]; exact (Nat.lt_succ_self _).trans_le (le_max_left _ _),
    fun j n hn => hN j n ((hcut j).trans hn)⟩

theorem block_locate (cut : ℕ → ℕ) (step : ∀ j, cut j < cut (j+1))
    (n : ℕ) (hn : cut 0 ≤ n) :
    ∃ j, ∃ i : BlockIndex cut j, cut j+i.val=n := by
  classical
  have hcof (j : ℕ) : j ≤ cut j := by
    induction j with
    | zero => exact Nat.zero_le _
    | succ j ih => have ht := step j; omega
  have h : ∃ j, n<cut (j+1) := ⟨n,by have hh := hcof (n+1); omega⟩
  let j := Nat.find h
  have hhi : n<cut (j+1) := Nat.find_spec h
  have hlo : cut j ≤ n := by
    by_cases hj : j=0
    · simpa [hj] using hn
    · have hlt : j-1<j := Nat.sub_lt (Nat.pos_of_ne_zero hj) (by decide)
      have hnot := Nat.find_min h hlt
      have he : j-1+1=j := by omega
      rw [he] at hnot
      exact Nat.le_of_not_gt hnot
  exact ⟨j,⟨n-cut j,by omega⟩,by change cut j+(n-cut j)=n; omega⟩

theorem blockName_le_at {U E k w} {b cut : ℕ → ℕ}
    (v : (j : ℕ) → Fin (b j+1) → PacketAlgebra U E k w)
    {j n : ℕ} (a : BlockValue b cut j) (i : BlockIndex cut j)
    (hi : cut j+i.val=n) :
    blockName b cut v j a ≤ v n (hi ▸ a i) := by
  subst n
  exact iInf_le _ i
/-- The genuine Laver localization theorem, at any prescribed growing
eventual width. The finite initial coordinates may have wider menus;
all sufficiently late coordinates have the requested bound. -/
theorem BudgetTree.laver_localize {U : Ultrafilter ℕ}
    (hu : (U : Filter ℕ) ≤ atTop) (hs : PairRamsey U)
    {E : Set (Set ℕ)} {k : Node → ℕ} {w : Node → ℝ≥0∞}
    (T : BudgetTree U E k w)
    (b : ℕ → ℕ) (v : (j : ℕ) → Fin (b j+1) → PacketAlgebra U E k w)
    (hv : PartitionName v) (wf : ∀ t, w t < ∞)
    (h : ℕ → ℕ) (grows : ∀ d, ∃ N : ℕ, ∀ n ≥ N, d ≤ h n) :
    ∃ S ≤ T, S.stem=T.stem ∧
      ∃ Z : ∀ j, Finset (Fin (b j+1)),
        (∃ N : ℕ, ∀ j ≥ N, (Z j).card ≤ h j) ∧
        ∀ j, cone S ≤ event (v j) (fun a => a ∈ Z j) := by
  classical
  let g (j : ℕ) := max 1 (j*2^(j+1))
  obtain ⟨cut,hstep,hcut⟩ := growing_block_cuts g h grows
  obtain ⟨B,⟨enc⟩⟩ := block_finite_codes b cut
  let vn (j : ℕ) (a : Fin (B j+1)) := blockName b cut v j ((enc j).symm a)
  have hpart := blockName_partition b cut v hv
  have hvn : PartitionName vn := by
    constructor
    · intro j
      apply top_unique
      rw [← hpart.1 j]
      apply iSup_le
      intro a
      exact le_iSup_of_le (enc j a) (by simp [vn])
    · intro j a a' hne
      exact hpart.2 j _ _ ((enc j).symm.injective.ne hne)
  obtain ⟨S,hST,hstem,Z,hwidth,hZv⟩ := T.localize_bounded hu hs B vn hvn wf
  have loc : ∀ n : ℕ, cut 0 ≤ n → ∃ j, ∃ i : BlockIndex cut j, cut j+i.val=n :=
    fun n hn => block_locate cut hstep n hn
  choose j i hi using loc
  let M (n : ℕ) : Finset (Fin (b n+1)) :=
    if hn : cut 0 ≤ n then
      (Z (j n hn)).image (fun a =>
        (hi n hn) ▸ ((enc (j n hn)).symm a) (i n hn))
    else Finset.univ
  refine ⟨S,hST,hstem,M,⟨cut 0,?_⟩,?_⟩
  · intro n hn
    have hbelow : cut (j n hn)≤n := (Nat.le_add_right _ _).trans_eq (hi n hn)
    simp only [M,dite_eq_left hn]
    exact Finset.card_image_le.trans ((hwidth _).trans (hcut _ _ hbelow))
  · intro n
    by_cases hn : cut 0 ≤ n
    · apply (hZv (j n hn)).trans
      unfold event
      apply iSup_le
      intro a
      apply iSup_le
      intro ha
      let A := (enc (j n hn)).symm a
      have hmem : ((hi n hn) ▸ A (i n hn) : Fin (b n+1)) ∈ M n := by
        simp only [M,dite_eq_left hn]
        exact Finset.mem_image.mpr ⟨a,ha,rfl⟩
      have hle : vn (j n hn) a ≤ v n ((hi n hn) ▸ A (i n hn)) :=
        blockName_le_at v A (i n hn) (hi n hn)
      exact hle.trans (le_iSup_of_le _ (le_iSup_of_le hmem le_rfl))
    · have he : event (v n) (fun a => a∈M n) = ⊤ := by
        unfold event
        simpa [M,hn] using hv.1 n
      rw [he]
      exact le_top

#print axioms blockName_partition
#print axioms BudgetTree.laver_localize

end Formalizations.MeetingMADNegative


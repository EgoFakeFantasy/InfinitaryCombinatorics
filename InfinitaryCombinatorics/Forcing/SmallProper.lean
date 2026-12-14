import InfinitaryCombinatorics.Forcing.LocalComparison
import InfinitaryCombinatorics.Forcing.SlalomTransfer
import InfinitaryCombinatorics.Forcing.TailEscape

/-! Values common to small proper forcings under ground CH. We
separate the size of a local cover from the countable diagonal
arguments and from preservation of the first uncountable cardinal. -/
namespace InfinitaryCombinatorics.Forcing
open Invariants Invariants.Relational Set Cardinal

variable {P : Type} [Preorder P] {D E : ℕ → Type} {R : ∀ n, D n → E n → Prop}

theorem ProperOnClub.continuum (proper : ProperOnClub P) (size : #P ≤ 𝔠) :
    (∀ v : ℕ → (ℕ → ℕ) → Completion P, PartitionName v → (⨅ x, ⨆ i, v i x) = ⊥) ∧
    (∀ x y : ℕ → ℕ, x ≠ y →
      (⨅ n, relationValue (· = ·) (checkName (Completion P) x n)
        (checkName (Completion P) y n)) = ⊥) ∧
    ∃ F : Set (ℕ → ℕ → Completion P), #F ≤ 𝔠 ∧ (∀ y ∈ F, PartitionName y) ∧
      ∀ x, PartitionName x → (⨆ y ∈ F, ⨅ n, relationValue (· = ·) (x n) (y n)) = ⊤ := by
  obtain ⟨F,small,valid,rep⟩ := proper.localCover size
    (fun (x : ℕ → ℕ → Completion P) (j : ℕ × ℕ) => x j.1 j.2) PartitionName
  refine ⟨fun _ hv => proper.no_collapse hv ?_,?_,F,small,valid,?_⟩
  · rw [mk_arrow,lift_id,mk_nat,aleph0_power_aleph0]
    exact aleph0_lt_continuum
  · intro x y ne
    by_contra pos
    exact ne (funext fun n => relationValue.decide (R := (· = ·))
      (v := checkName (Completion P) x n) (w := checkName (Completion P) y n)
      pos (by simp [checkName]) (by simp [checkName]) (iInf_le _ n))
  intro x hx
  apply top_unique
  apply Heyting.Regular.coe_le_coe.mp
  intro p _
  apply cone_le.mp
  refine cone_le_of_dense fun r _ => ?_
  obtain ⟨q,l,y,hy,h⟩ := rep x hx r
  refine ⟨q,l,le_iSup_of_le y (le_iSup_of_le hy (le_iInf fun n => le_iInf fun a =>
    le_iInf fun b => le_iInf fun ne => le_compl_iff_disjoint_right.mpr
      (disjoint_iff.mpr ?_)))⟩
  have eq : cone q ⊓ x n a = cone q ⊓ y n a := h (n,a)
  have low : cone q ⊓ (x n a ⊓ y n b) ≤ y n a :=
    (inf_le_inf_left _ inf_le_left).trans (eq.le.trans inf_le_right)
  exact bot_unique ((le_inf low (inf_le_right.trans inf_le_right)).trans_eq
    ((valid _ hy).2 n a b ne))

theorem ProperOnClub.tail_ch [∀ n, Countable (D n)] [∀ n, Countable (E n)]
    [∀ n, Nonempty (D n)] (proper : ProperOnClub P) (size : #P ≤ 𝔠)
    (ch : (𝔠 : Cardinal.{0}) = ℵ₁) {h : ℕ → ℕ} (fit : Fits R h)
    (grow : ∀ i, ∃ k, ∀ n ≥ k, i < h n)
    (pick : ∀ n, E n → D n) (miss : ∀ n b, ¬ R n (pick n b) b) :
    BoundingValue PartitionName PartitionName (tailValue (B := Completion P) R) ℵ₁ ∧
    DominatingValue PartitionName PartitionName (tailValue (B := Completion P) R) ℵ₁ := by
  have left := proper.localCover size (fun (v : ∀ n, D n → Completion P)
    (j : Σ n, D n) => v j.1 j.2) PartitionName
  have right := proper.localCover size (fun (v : ∀ n, E n → Completion P)
    (j : Σ n, E n) => v j.1 j.2) PartitionName
  rw [ch] at left right
  refine local_values left right ?_ (fun _ => fit.small grow)
    (fun _ => small_escape pick miss)
  intro p x x' y y' l r
  unfold tailValue
  exact AgreeOn.join fun _ => AgreeOn.meet fun n => AgreeOn.meet fun _ =>
    AgreeOn.meet fun a => AgreeOn.meet fun b => AgreeOn.meet fun _ =>
      ((l ⟨n,a⟩).inf (r ⟨n,b⟩)).compl

def TailPair (B : Type) [CompleteBooleanAlgebra B] (R : ∀ n, D n → E n → Prop)
    (κ μ : Cardinal) :=
  BoundingValue PartitionName PartitionName (tailValue (B := B) R) κ ∧
  DominatingValue PartitionName PartitionName (tailValue (B := B) R) μ

def BaireSlalomValues (B : Type) [CompleteBooleanAlgebra B] (κ : Cardinal) :=
  (BoundingValue PartitionName PartitionName (leStar (B := B)) κ ∧
   DominatingValue PartitionName PartitionName (leStar (B := B)) κ) ∧
  TailPair B different κ κ ∧
  (∀ h : ℕ → ℕ, (∀ i, ∃ k, ∀ n ≥ k, i < h n) → TailPair B (caught h) κ κ) ∧
  ∀ h : ℕ → ℕ, {n | 0 < h n}.Infinite → TailPair B (avoided h) κ κ

theorem ProperOnClub.baire_slalom_ch (proper : ProperOnClub P) (size : #P ≤ 𝔠)
    (ch : (𝔠 : Cardinal.{0}) = ℵ₁) : BaireSlalomValues (Completion P) ℵ₁ := by
  have grow : ∀ i : ℕ, ∃ k, ∀ n ≥ k, i < id n := fun i => ⟨i+1,fun _ h => h⟩
  have ed : TailPair (Completion P) different ℵ₁ ℵ₁ := by
    refine proper.tail_ch size ch ?_ grow (fun _ => id) (fun _ _ e => e rfl)
    exact fun _ F _ => ⟨F.sup id + 1,fun _ ha => (Nat.lt_succ_of_le
      (Finset.le_sup (f := id) ha)).ne⟩
  refine ⟨?_,ed,?_,fun h pos => SlalomBlocks.transfer pos ed⟩
  · refine proper.tail_ch (R := fun _ => (· ≤ ·)) (D := fun _ => ℕ) (E := fun _ => ℕ)
      size ch ?_ grow (fun _ a => a+1) (fun _ a => Nat.not_succ_le_self a)
    exact fun _ F _ => ⟨F.sup id,fun _ ha => Finset.le_sup (f := id) ha⟩
  intro h tend
  refine proper.tail_ch size ch (fun _ F l => ⟨⟨F,l⟩,fun _ ha => ha⟩) tend
    (fun _ b => b.val.sup id + 1) ?_
  exact fun _ b e => Nat.not_succ_le_self _ (Finset.le_sup (f := id) (s := b.val) e)

theorem Stem.slalom_ch (R : ℕ → ℕ → Prop) (ch : (𝔠 : Cardinal.{0}) = ℵ₁) :
    BaireSlalomValues (Completion (Stem.Poset R)) ℵ₁ :=
  (Stem.sigmaCentered R).sigmaLinked.knaster.ccc.properOnClub.baire_slalom_ch
    (Stem.size R) ch

end InfinitaryCombinatorics.Forcing

import InfinitaryCombinatorics.Forcing.MadNames

/-! The inequality 𝔟 ≤ 𝔞 for full Boolean names. Bound all the
overlap cutoffs against one countable subsequence, then pick one point
from each row above the common eventual bound. -/
namespace InfinitaryCombinatorics.Forcing
open Invariants Invariants.Relational Set Cardinal
universe u

variable {B : Type} [CompleteBooleanAlgebra B] {J : Type} {κ : Cardinal}

theorem PartitionName.bound_prefix {x : ℕ → ℕ → B} (hx : PartitionName x)
    {p : B} (pos : p ≠ ⊥) (k : ℕ) :
    ∃ q ≤ p, q ≠ ⊥ ∧ ∃ l, ∀ i < k, ∀ m ≥ l, q ⊓ x i m = ⊥ := by
  induction k with
  | zero => exact ⟨_,le_rfl,pos,0,fun _ h => (Nat.not_lt_zero _ h).elim⟩
  | succ k ih =>
    obtain ⟨q,l,nz,b,hit⟩ := ih
    obtain ⟨a,ha⟩ := hx.possible nz k
    refine ⟨_,inf_le_left.trans l,ha,max b (a+1),fun i hi m hm => ?_⟩
    rcases (Nat.le_of_lt_succ hi).eq_or_lt with rfl | lt
    · exact bot_unique ((inf_le_inf_right _ inf_le_right).trans
        (hx.2 i a m (Nat.lt_of_succ_le ((le_max_right _ _).trans hm)).ne).le)
    exact bot_unique ((inf_le_inf_right _ inf_le_left).trans
      (hit i lt m ((le_max_left _ _).trans hm)).le)

private theorem cutoff {u v : ℕ → B} (fin : infiniteValue (u ⊓ v) = ⊥) :
    (⨆ b, ⨅ m ≥ b, (u m ⊓ v m)ᶜ) = ⊤ := by
  have e := congrArg (fun x : B => xᶜ) fin
  simpa only [infiniteValue,compl_iInf,compl_iSup,Pi.inf_apply,compl_bot] using e

private theorem pick_high {f g : ℕ → ℕ → B} (hf : ∀ n, InfiniteName (f n))
    (hg : PartitionName g) :
    ∃ w : ℕ → ℕ → B, PartitionName w ∧ ∀ n m,
      w n m ≤ f n m ⊓ (⨆ _ : n ≤ m, ⨆ a ≤ m, g n a) := by
  let ok (n m) := f n m ⊓ (⨆ _ : n ≤ m, ⨆ a ≤ m, g n a)
  have all (n) : (⨆ m, ok n m) = ⊤ := by
    refine top_unique ((hg.1 n).ge.trans (iSup_le fun a => ?_))
    calc
      g n a = g n a ⊓ (⨆ m ≥ max n a, f n m) := by rw [hf n _,inf_top_eq]
      _ ≤ _ := by
        rw [inf_iSup₂_eq]
        exact iSup_le fun m => iSup_le fun hm => le_iSup_of_le m (le_inf inf_le_right
          (le_iSup_of_le ((le_max_left _ _).trans hm) (le_iSup_of_le a
            (le_iSup_of_le ((le_max_right _ _).trans hm) inf_le_left))))
  choose w l hw anti using fun n => refine_cover _ (all n)
  exact ⟨w,⟨hw,anti⟩,fun n m => l n m⟩

theorem ADNames.escape_of_bounding
    (bound : BoundingValue PartitionName PartitionName (leStar (B := B)) κ)
    (inf : Infinite J) (small : #J < κ) {f : J → ℕ → B} (ad : ADNames f) :
    ∃ v, InfiniteName v ∧ ∀ j, infiniteValue (v ⊓ f j) = ⊥ := by
  classical
  obtain ⟨e⟩ := (show Nonempty (ℕ ↪ J) from mk_nat.le.trans (aleph0_le_mk_iff.mpr inf))
  let cut (j : J) (n b : ℕ) := ⨅ _ : j ≠ e n, ⨅ m ≥ b, (f j m ⊓ f (e n) m)ᶜ
  have all (j : J) (n) : (⨆ b, cut j n b) = ⊤ := by
    by_cases ne : j ≠ e n
    · simpa [cut,ne] using cutoff (ad.2 j _ ne)
    simp [cut,ne]
  choose d le total disj using fun j n => refine_cover _ (all j n)
  obtain ⟨g,hg,major⟩ := bound.2 J small d (fun j => ⟨total j,disj j⟩)
  obtain ⟨w,hw,high⟩ := pick_high (fun n => ad.1 (e n)) hg
  let v (m) := ⨆ n, w n m
  refine ⟨v,fun k => top_unique ((hw.1 k).ge.trans (iSup_le fun m => ?_)),fun j => ?_⟩
  · by_cases km : k ≤ m
    · exact le_iSup_of_le m (le_iSup_of_le km (le_iSup (fun i => w i m) k))
    exact (high k m).trans (inf_le_right.trans (iSup_le fun h => (km h).elim))
  by_contra pos
  have top : infiniteValue (v ⊓ f j) ≤ leStar (d j) g := le_top.trans (major j).ge
  obtain ⟨k,hk⟩ := compatible_piece pos top
  obtain ⟨t,ht⟩ := ((finite_singleton j).preimage e.injective.injOn).bddAbove
  obtain ⟨q,l,nz,b,hb⟩ := hw.bound_prefix hk (max k (t+1))
  obtain ⟨m,hit⟩ := compatible_piece nz (l.trans (inf_le_left.trans (iInf_le _ b)))
  obtain ⟨bm,mp⟩ := positive_inf_join hit
  have active : q ⊓ f j m ⊓ (⨆ n, w n m) ≠ ⊥ := by
    change q ⊓ (v m ⊓ f j m) ≠ ⊥ at mp
    rwa [inf_comm (v m),← inf_assoc] at mp
  obtain ⟨n,hn⟩ := positive_inf_join active
  have kn : max k (t+1) ≤ n := le_of_not_gt fun lt =>
    hn (bot_unique ((inf_le_inf_right _ inf_le_left).trans_eq (hb _ lt _ bm)))
  have ne : j ≠ e n := fun eq => Nat.not_succ_le_self _ (((le_max_right _ _).trans kn).trans
    (ht (mem_singleton_iff.mpr eq.symm)))
  obtain ⟨_,ok⟩ := compatible_piece hn (inf_le_right.trans ((high n m).trans inf_le_right))
  obtain ⟨a,ha⟩ := positive_inf_join ok
  obtain ⟨am,pa⟩ := positive_inf_join ha
  obtain ⟨z,pz⟩ := (show PartitionName (d j) from ⟨total j,disj j⟩).possible pa n
  have test : q ≤ relationValue (· ≤ ·) (d j n) (g n) :=
    l.trans (inf_le_right.trans ((iInf_le _ n).trans (iInf_le _ ((le_max_left _ _).trans kn))))
  have za : z ≤ a := relationValue.decide (v := d j n) (w := g n) (R := (· ≤ ·))
    pz inf_le_right (inf_le_left.trans inf_le_right)
    (inf_le_left.trans (inf_le_left.trans (inf_le_left.trans (inf_le_left.trans test))))
  have avoid : d j n z ≤ (f j m ⊓ f (e n) m)ᶜ := (le j n z).trans
    ((iInf_le _ ne).trans ((iInf_le _ m).trans (iInf_le _ (za.trans am))))
  exact pz (bot_unique ((le_inf
    (inf_le_left.trans (inf_le_left.trans (le_inf (inf_le_left.trans inf_le_right)
      (inf_le_right.trans ((high n m).trans inf_le_left)))))
    (inf_le_right.trans avoid)).trans inf_compl_eq_bot.le))


end InfinitaryCombinatorics.Forcing

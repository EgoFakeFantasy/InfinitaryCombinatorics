import InfinitaryCombinatorics.Forcing.Projection
import InfinitaryCombinatorics.Forcing.BaireNames
import InfinitaryCombinatorics.Forcing.TailRelations

/-! Tail comparisons with a varying ground response alphabet. A finite
set of possible challenges must have a common response only when its
size is within the chosen coordinate capacity. -/
namespace InfinitaryCombinatorics.Forcing
open Invariants Invariants.Relational Set Cardinal
universe u

variable {B : Type} [CompleteBooleanAlgebra B] {D E : ℕ → Type}
  {R : ∀ n, D n → E n → Prop} {h : ℕ → ℕ}

def Tail (R : ∀ n, D n → E n → Prop) (x : ∀ n, D n) (y : ∀ n, E n) : Prop :=
  ∃ k : ℕ, ∀ n ≥ k, R n (x n) (y n)

noncomputable def tailValue (R : ∀ n, D n → E n → Prop) (v : ∀ n, D n → B)
    (w : ∀ n, E n → B) : B :=
  ⨆ k : ℕ, ⨅ n ≥ k, ⨅ a, ⨅ b, ⨅ _ : ¬ R n a b, (v n a ⊓ w n b)ᶜ

theorem tail_check [Nontrivial B] (x : ∀ n, D n) (y : ∀ n, E n) :
    tailValue R (checkName B x) (checkName B y) = ⊤ ↔ Tail R x y := by
  unfold tailValue
  constructor
  · intro e
    obtain ⟨k,pos⟩ := positive_join (ne_of_eq_of_ne e top_ne_bot)
    refine ⟨k,fun n hn => ?_⟩
    by_contra bad
    apply pos
    apply bot_unique
    refine (iInf_le _ n).trans ((iInf_le _ hn).trans ((iInf_le _ (x n)).trans
      ((iInf_le _ (y n)).trans ((iInf_le _ bad).trans ?_))))
    simp [checkName]
  rintro ⟨k,hk⟩
  refine top_unique (le_iSup_of_le k (le_iInf fun n => le_iInf fun hn => le_iInf fun a =>
    le_iInf fun b => le_iInf fun bad => ?_))
  by_cases ha : x n = a
  · have hb : y n ≠ b := fun e => bad (by rw [← ha,← e]; exact hk n hn)
    simp [checkName,hb]
  simp [checkName,ha]

def Fits (R : ∀ n, D n → E n → Prop) (h : ℕ → ℕ) :=
  ∀ n (F : Finset (D n)), F.card ≤ h n → ∃ b, ∀ a ∈ F, R n a b

private theorem decide_finite (v : ℕ → ∀ n, D n → B) (hv : ∀ i, PartitionName (v i))
    (n k : ℕ) {p : B} (hp : p ≠ ⊥) :
    ∃ q ≤ p, q ≠ ⊥ ∧ ∃ F : Finset (D n), F.card ≤ k ∧
      ∀ i < k, ∃ a ∈ F, q ≤ v i n a := by
  classical
  induction k generalizing p with
  | zero => exact ⟨_,le_rfl,hp,∅,le_rfl,fun _ h => (Nat.not_lt_zero _ h).elim⟩
  | succ k ih =>
    obtain ⟨a,pos⟩ := (hv k).possible hp n
    obtain ⟨q,l,nz,F,size,hit⟩ := ih pos
    refine ⟨q,l.trans inf_le_left,nz,insert a F,(Finset.card_insert_le _ _).trans
      (Nat.succ_le_succ size),fun i hi => ?_⟩
    rcases (Nat.lt_succ_iff.mp hi).eq_or_lt with rfl | lt
    · exact ⟨a,Finset.mem_insert_self _ _,l.trans inf_le_right⟩
    obtain ⟨b,hb,le⟩ := hit i lt
    exact ⟨b,Finset.mem_insert_of_mem hb,le⟩

theorem Fits.diagonal (fit : Fits R h) (grow : ∀ i, ∃ k, ∀ n ≥ k, i < h n)
    (v : ℕ → ∀ n, D n → B) (hv : ∀ i, PartitionName (v i)) :
    ∃ w, PartitionName w ∧ ∀ i, tailValue R (v i) w = ⊤ := by
  let ok (n) (b : E n) := ⨅ i < h n, ⨅ a, ⨅ _ : ¬ R n a b, (v i n a)ᶜ
  have total (n) : (⨆ b, ok n b) = ⊤ := by
    by_contra e
    have nz : (⨆ b, ok n b)ᶜ ≠ ⊥ := by simpa using e
    obtain ⟨q,l,pos,F,size,hit⟩ := decide_finite v hv n (h n) nz
    obtain ⟨b,hb⟩ := fit n F size
    have u : q ≤ ok n b := by
      refine le_iInf fun i => le_iInf fun hi => le_iInf fun a => le_iInf fun bad => ?_
      obtain ⟨c,hc,lc⟩ := hit i hi
      exact lc.trans (le_compl_iff_disjoint_right.mpr
        (disjoint_iff.mpr ((hv i).2 n c a (fun e => bad (e ▸ hb c hc)))))
    exact pos (bot_unique ((le_inf (u.trans (le_iSup _ b)) l).trans inf_compl_eq_bot.le))
  choose w le allw anti using fun n => refine_cover _ (total n)
  refine ⟨w,⟨allw,anti⟩,fun i => ?_⟩
  obtain ⟨k,hk⟩ := grow i
  refine top_unique (le_iSup_of_le k (le_iInf fun n => le_iInf fun hn => le_iInf fun a =>
    le_iInf fun b => le_iInf fun bad => ?_))
  have u : w n b ≤ (v i n a)ᶜ := (le n b).trans
    ((iInf_le _ i).trans ((iInf_le _ (hk n hn)).trans ((iInf_le _ a).trans (iInf_le _ bad))))
  rw [(le_compl_iff_disjoint_left.mp u).eq_bot,compl_bot]

theorem Fits.small {J : Type} (fit : Fits R h) (grow : ∀ i, ∃ k, ∀ n ≥ k, i < h n)
    (small : #J < ℵ₁) (v : J → ∀ n, D n → B) (hv : ∀ i, PartitionName (v i)) :
    ∃ w, PartitionName w ∧ ∀ i, tailValue R (v i) w = ⊤ := by
  haveI : Countable J := mk_le_aleph0_iff.mp (lt_aleph_one_iff.mp small)
  rcases isEmpty_or_nonempty J with hJ | hJ
  · choose f _ using fun n => fit n ∅ (Nat.zero_le _)
    exact ⟨_,check_partition f,isEmptyElim⟩
  obtain ⟨e,he⟩ := exists_surjective_nat J
  obtain ⟨w,hw,test⟩ := fit.diagonal grow (fun i => v (e i)) (fun i => hv _)
  refine ⟨w,hw,fun j => ?_⟩
  obtain ⟨i,rfl⟩ := he j
  exact test i


end InfinitaryCombinatorics.Forcing

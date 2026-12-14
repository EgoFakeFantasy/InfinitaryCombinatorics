import InfinitaryCombinatorics.Forcing.SlalomBlocks
import InfinitaryCombinatorics.Forcing.Hechler

/-! On the Baire space alphabet the equivalence holds exactly when
the width is positive at infinitely many places. The forward block
construction also applies when the support of the width is finite. -/
namespace InfinitaryCombinatorics.Forcing
open Invariants Invariants.Relational Set Cardinal
universe u

namespace SlalomBlocks
open Localization
variable {B : Type} [CompleteBooleanAlgebra B] {h : ℕ → ℕ}

private def one (h : ℕ → ℕ) (n a : ℕ) : NatSlot h n :=
  if l : 0 < h n then ⟨{a},by rw [Finset.card_singleton]; exact l⟩ else ⟨∅,Nat.zero_le _⟩

theorem ed_le_anti (B : Type) [CompleteBooleanAlgebra B]
    (big : {n | 0 < h n}.Infinite) :
    NameGT PartitionName PartitionName (tailValue (B := B) different)
      PartitionName PartitionName (tailValue (avoided h)) := by
  let e := Nat.nth (fun n => 0 < h n)
  have mono : StrictMono e := Nat.nth_strictMono big
  have good (i) : 0 < h (e i) := Nat.nth_mem_of_infinite big i
  let read (v : ℕ → ℕ → B) (n : ℕ) := v (Function.invFun e n)
  have validRead (v : ℕ → ℕ → B) (hv : PartitionName v) : PartitionName (read v) :=
    ⟨fun _ => hv.1 _,fun _ => hv.2 _⟩
  refine ⟨fun v => mapName (one h) (read v),fun w i => w (e i),
    fun v hv => (validRead v hv).map _,fun w hw => ⟨fun i => hw.1 _,fun i => hw.2 _⟩,?_⟩
  intro v _ w _
  refine iSup_mono fun k => le_iInf fun i => le_iInf fun hi => le_iInf fun a =>
    le_iInf fun b => le_iInf fun bad => ?_
  have l : k ≤ e i := hi.trans (mono.id_le _)
  have miss : ¬ avoided h (e i) (one h (e i) a) b := by
    have eq : a = b := not_not.mp bad
    simp [avoided,one,good,eq]
  have place' : v i a ≤ mapName (one h) (read v) (e i) (one h (e i) a) := by
    have eq : read v (e i) = v i := congrArg v (Function.leftInverse_invFun mono.injective i)
    exact (congrFun eq a).ge.trans (le_mapName (one h) (read v) (e i) a)
  exact (iInf_le _ (e i)).trans ((iInf_le _ l).trans ((iInf_le _ (one h (e i) a)).trans
    ((iInf_le _ b).trans ((iInf_le _ miss).trans (compl_le_compl (inf_le_inf place' le_rfl))))))

theorem finite_support (fin : {n | 0 < h n}.Finite) (v : ∀ n, NatSlot h n → B)
    (w : ℕ → ℕ → B) : tailValue (avoided h) v w = ⊤ := by
  obtain ⟨k,hk⟩ := fin.bddAbove
  refine top_unique (le_iSup_of_le (k+1) (le_iInf fun n => le_iInf fun hn =>
    le_iInf fun s => le_iInf fun b => le_iInf fun bad => ?_))
  have hit : b ∈ s.val := not_not.mp bad
  have pos : 0 < h n := (Finset.card_pos.mpr ⟨b,hit⟩).trans_le s.property
  exact (Nat.not_succ_le_self _ (hn.trans (hk pos))).elim

theorem ed_le_anti_iff (B : Type) [CompleteBooleanAlgebra B] [Nontrivial B] (h : ℕ → ℕ) :
    NameGT PartitionName PartitionName (tailValue (B := B) different)
      PartitionName PartitionName (tailValue (avoided h)) ↔ {n | 0 < h n}.Infinite := by
  refine ⟨?_,ed_le_anti B⟩
  rintro ⟨f,g,hf,hg,test⟩ fin
  let y := checkName B (fun n : ℕ => n)
  have hy : PartitionName y := check_partition _
  have hx := hg y hy
  have l := test (g y) hx y hy
  rw [finite_support fin] at l
  have pos := ne_of_eq_of_ne (top_unique l) top_ne_bot
  obtain ⟨k,nz⟩ := positive_join pos
  obtain ⟨a,ha⟩ := hx.possible nz k
  have bad : ¬ different k a a := fun e => e rfl
  exact ha (bot_unique ((le_inf (le_inf inf_le_right inf_le_right)
    (inf_le_left.trans ((iInf_le _ k).trans ((iInf_le _ (le_refl k)).trans
      ((iInf_le _ a).trans ((iInf_le _ a).trans (iInf_le _ bad))))))).trans inf_compl_eq_bot.le))

theorem transfer {κ μ : Cardinal} (big : {n | 0 < h n}.Infinite)
    (v : BoundingValue PartitionName PartitionName (tailValue (B := B) different) κ ∧
      DominatingValue PartitionName PartitionName (tailValue (B := B) different) μ) :
    BoundingValue PartitionName PartitionName (tailValue (B := B) (avoided h)) κ ∧
    DominatingValue PartitionName PartitionName (tailValue (B := B) (avoided h)) μ :=
  ⟨(ed_le_anti B big).bounding (anti_le_ed B h) v.1,
    (ed_le_anti B big).dominating (anti_le_ed B h) v.2⟩

end SlalomBlocks

end InfinitaryCombinatorics.Forcing

import InfinitaryCombinatorics.Forcing.Boolean.SlalomCode
import InfinitaryCombinatorics.Forcing.Boolean.Difference

/-! Eventual capture and eventual avoidance on an arbitrary width. -/
noncomputable section
namespace InfinitaryCombinatorics.Forcing.Boolean
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
variable {B : Type} [CompleteBooleanAlgebra B]

variable {h : ℕ → ℕ} {v : ∀ n, NatSlot h n → B}

variable {M : Structure.{1}} (I : kpair_convention_l.Interpretation M) in
set_predicate Caught_d / caught_m (w f s) in M using I :=
  ⟪¬ ∀ k ∈ w, ∃ n ∈ w, ¬ n ∈ k ∧ ∃ a ∈ w,
    Formula.satisfies_orderedPairMem_iff(n,a,f) ∧ ¬ Formula.satisfies_orderedPairMem_iff(n,a,s)⟫

theorem slot_complement (hv : PartitionName v) (n a : ℕ) :
    (slotMatrix v n a)ᶜ = ⨆ j : NatSlot h n, ⨆ _ : a ∉ j.val, v n j := by
  apply compl_unique
  · apply bot_unique
    unfold slotMatrix
    simp only [iSup_inf_eq]
    simp only [inf_iSup_eq]
    refine iSup_le fun j => iSup_le fun hj => iSup_le fun k => iSup_le fun hk => ?_
    exact (hv.2 n j k (fun e => hk (e ▸ hj))).le
  · apply top_unique
    rw [← hv.1 n]
    refine iSup_le fun j => ?_
    by_cases hj : a ∈ j.val
    · exact le_sup_of_le_left (le_iSup_of_le j (le_iSup_of_le hj le_rfl))
    · exact le_sup_of_le_right (le_iSup_of_le j (le_iSup_of_le hj le_rfl))

def caughtEvent (f s : Name B) :=
  (infiniteValue fun n => ⨆ a, rows f n a ⊓ (rows s n a)ᶜ)ᶜ

theorem caught_reads (f s : Name B) :
    Reads (caughtEvent f s) (fun V => Caught_d V.pairs (V.proj naturals) (V.proj f) (V.proj s)) := by
  let p (n : Name B) := ⨆ a : ℕ, entry n (num a) f ⊓ (entry n (num a) s)ᶜ
  let R := fun (V : Point B) n => ∃ a, V.model.mem a (V.proj naturals) ∧
    V.model.PairMember V.pairs n a (V.proj f) ∧ ¬ V.model.PairMember V.pairs n a (V.proj s)
  have read (n : Name B) : Reads (p n) (fun V => R V (V.proj n)) :=
    Reads.someOf num (p := fun a => entry n a f ⊓ (entry n a s)ᶜ)
      (R := fun V a => V.model.PairMember V.pairs (V.proj n) a (V.proj f) ∧
        ¬ V.model.PairMember V.pairs (V.proj n) a (V.proj s))
      (fun a => (entry_reads n a f).conj (entry_reads n a s).neg)
  exact (read_often (p := p) (R := R) read).neg

def caughtCode (h : ℕ → ℕ) :
    RelationCode (baireCode (B := B)) (slalomCode h) (tailValue (caught h)) where
  rel V := Caught_d V.pairs (V.proj naturals)
  event := caughtEvent
  read := caught_reads
  eval f s _ hs := by
    change caughtEvent (graph f) (graph (slotMatrix s)) = _
    simp only [caughtEvent,infiniteValue,rows_graph,slot_complement hs,inf_iSup_eq,
      compl_iInf,compl_iSup,tailValue,caught]

/-- On the matrix of a slalom and the graph of a function, absence
of common entries on a tail is precisely anti-localization. -/
def avoidedCode (h : ℕ → ℕ) :
    RelationCode (slalomCode (B := B) h) baireCode (tailValue (avoided h)) where
  rel V := Different_d V.pairs (V.proj naturals)
  event s f := tailValue different (rows s) (rows f)
  read := different_reads
  eval s f _ _ := by
    change tailValue different (rows (graph (slotMatrix s))) (rows (graph f)) = _
    rw [rows_graph,rows_graph]
    unfold tailValue
    refine iSup_congr fun k => iInf_congr fun n => iInf_congr fun _ => ?_
    simp [different,slotMatrix,iSup_inf_eq,compl_iSup,avoided]
    rw [iInf_comm]

end InfinitaryCombinatorics.Forcing.Boolean

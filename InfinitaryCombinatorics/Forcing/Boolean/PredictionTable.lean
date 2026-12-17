import InfinitaryCombinatorics.Forcing.Boolean.Words
import InfinitaryCombinatorics.Forcing.PredictorNames

/-! The table of a predictor is a function from the full word set to ω.
Both the table and its input may vary on Boolean regions. -/
noncomputable section
namespace InfinitaryCombinatorics.Forcing.Boolean
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
variable {B : Type} [CompleteBooleanAlgebra B]


abbrev Table (B : Type) := ∀ n : ℕ, (Fin n → ℕ) → ℕ → B

def draw (v : ℕ → B) : Name B := Name.mix num v
def table (t : Table B) : Name B :=
  family fun i : Word => ordered (word i.2) (draw (t i.1 i.2))

def tableRegion (x : Name B) := value ((args words naturals).push x)
  (Formula.isFunctionFromTo kpair_convention_l (.bound 0) (.bound 1) (.bound 2))

theorem table_reads (x : Name B) :
    Reads (tableRegion x) (fun V =>
      V.model.IsSetFunctionFromTo V.pairs (V.proj x) (V.proj words) (V.proj naturals)) := by
  intro V
  unfold tableRegion
  rw [← V.truth,Formula.satisfies_isFunctionFromTo_iff V.pairs V.extensional]
  rfl

def repairTable (x : Name B) : Table B := fun n s a =>
  (tableRegion x ⊓ entry (word s) (num a) x) ⊔
  ((tableRegion x)ᶜ ⊓ checkName B (fun _ : Fin n → ℕ => 0) s a)

theorem repair_table_valid (x : Name B) (n : ℕ) : PartitionName (repairTable x n) := by
  have zero : PartitionName (checkName B (fun _ : Fin n → ℕ => (0 : ℕ))) := check_partition _
  constructor
  · intro s
    refine top_unique (le_of_points fun V _ => ?_)
    by_cases p : V.holds (tableRegion x)
    · have hit := (Reads.someOf num (p := fun a => entry (word s) a x)
        (R := fun W a => W.model.PairMember W.pairs (W.proj (word s)) a (W.proj x))
        (fun a => entry_reads _ a _) V).mpr (((table_reads x V).mp p).2.2 _
          (V.in_family (fun i : Word => word i.2) ⟨n,s⟩))
      exact V.mono ((V.inf _ _).mpr ⟨p,hit⟩) (by rw [inf_iSup_eq]; exact iSup_mono fun _ => le_sup_left)
    · have hit : V.holds (⨆ a, checkName B (fun _ : Fin n → ℕ => 0) s a) := (zero.1 s).symm ▸ V.top
      exact V.mono ((V.inf _ _).mpr ⟨(V.compl _).mpr p,hit⟩)
        (by rw [inf_iSup_eq]; exact iSup_mono fun _ => le_sup_right)
  · intro s i j ne
    refine bot_unique (le_of_points fun V hv => ?_)
    simp only [repairTable,V.inf,V.sup,V.compl] at hv
    rcases hv with ⟨⟨p,a⟩|⟨p,a⟩,⟨q,b⟩|⟨q,b⟩⟩
    · exact (ne (V.num_injective (((table_reads x V).mp p).1.2 _ _ _
        ((entry_reads _ _ _ V).mp a) ((entry_reads _ _ _ V).mp b)))).elim
    · exact (q p).elim
    · exact (p q).elim
    · exact V.mono ((V.inf _ _).mpr ⟨a,b⟩) (zero.2 s i j ne).le

namespace Point
variable (U : Point B) {t : Table B}

theorem table_fn (ht : ∀ n, PartitionName (t n)) :
    U.model.IsSetFunctionFromTo U.pairs (U.proj (table t)) (U.proj words) (U.proj naturals) := by
  apply U.enumerated_function (fun i : Word => word i.2) (fun i => draw (t i.1 i.2))
    (fun V => V.word_injective)
  rintro V ⟨n,s⟩
  rw [V.mem,naturals,mem_family]
  apply V.mono V.top
  rw [← (ht n).1 s]
  refine iSup_mono fun a => ?_
  rw [Name.symm]
  exact Name.mix_eq num (t n s) ((ht n).2 s) a

theorem table_entry {n : ℕ} (s : Fin n → ℕ) (a : ℕ)
    (ht : ∀ n, PartitionName (t n)) (ha : U.holds (t n s a)) :
    U.model.PairMember U.pairs (U.proj (word s)) (U.proj (num a)) (U.proj (table t)) := by
  rw [(U.eq _ _).mpr (U.mono ha (Name.mix_eq num (t n s) ((ht n).2 s) a))]
  exact ⟨_,U.ordered_code _ _,U.in_family
    (fun i : Word => ordered (word i.2) (draw (t i.1 i.2))) ⟨n,s⟩⟩

theorem table_eq (x : Name B)
    (f : U.model.IsSetFunctionFromTo U.pairs (U.proj x) (U.proj words) (U.proj naturals)) :
    U.proj x = U.proj (table (repairTable x)) := by
  let y := table (repairTable x)
  let p (a b : Name B) := entry a b x ⇨ entry a b y
  let R := fun (V : Point B) a b =>
    V.model.PairMember V.pairs a b (V.proj x) → V.model.PairMember V.pairs a b (V.proj y)
  have r := Reads.allOf (fun i : Word => word i.2) (p := fun a => ⨅ b : ℕ, p a (num b))
    (R := fun V a => ∀ b, V.model.mem b (V.proj naturals) → R V a b) fun a =>
      Reads.allOf num (p := p a) (R := fun V b => R V (V.proj a) b)
        fun b => (entry_reads a b x).imp (entry_reads a b y)
  have h := (r U).mp (U.mono ((table_reads x U).mpr f) (le_iInf fun i => le_iInf fun a =>
    le_himp_iff.mpr (le_of_points fun V hv => (entry_reads _ _ _ V).mpr
      (V.table_entry i.2 a (repair_table_valid x) (V.mono hv le_sup_left)))))
  exact U.same_function f (U.table_fn (repair_table_valid x)) (fun a b hab =>
    h a (f.input_mem_of_pairMember hab) b (f.output_mem_of_pairMember hab) hab)

end Point

theorem entry_table {t : Table B} (ht : ∀ n, PartitionName (t n))
    {n : ℕ} (s : Fin n → ℕ) (a : ℕ) : entry (word s) (num a) (table t) = t n s a := by
  apply le_antisymm
  · rw [← inf_top_eq (entry _ _ _),← (ht n).1 s,inf_iSup_eq]
    refine iSup_le fun b => le_of_points fun V hv => ?_
    rw [V.inf,entry_reads] at hv
    have e : a = b := V.num_injective ((V.table_fn ht).1.2 _ _ _ hv.1 (V.table_entry s b ht hv.2))
    exact e.symm ▸ hv.2
  · exact le_of_points fun V hv => (entry_reads _ _ _ V).mpr (V.table_entry s a ht hv)

end InfinitaryCombinatorics.Forcing.Boolean

import InfinitaryCombinatorics.Forcing.Boolean.Graphs

/-! Reading an arbitrary internal Baire real. Outside the region on which
the given name is a function, substitute the constant zero function. -/
noncomputable section
namespace InfinitaryCombinatorics.Forcing.Boolean
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
variable {B : Type} [CompleteBooleanAlgebra B]

def functionRegion (x : Name B) : B :=
  value (args x naturals) (Formula.isFunctionFromTo kpair_convention_l
    (.bound 0) (.bound 1) (.bound 1))

theorem function_reads (x : Name B) :
    Reads (functionRegion x) (fun U =>
      U.model.IsSetFunctionFromTo U.pairs (U.proj x) (U.proj naturals) (U.proj naturals)) := by
  intro U
  unfold functionRegion
  rw [← U.truth, Formula.satisfies_isFunctionFromTo_iff U.pairs U.extensional]
  rfl

def completeRows (x : Name B) (n m : ℕ) : B :=
  (functionRegion x ⊓ rows x n m) ⊔ ((functionRegion x)ᶜ ⊓ checkName B (fun _ : ℕ => 0) n m)

theorem complete_partition (x : Name B) : PartitionName (completeRows x) := by
  have h0 : PartitionName (checkName B (fun _ : ℕ => (0 : ℕ))) := check_partition _
  constructor
  · intro n
    refine top_unique (le_of_points fun U _ => ?_)
    by_cases h : U.holds (functionRegion x)
    · have r := Reads.someOf num (p := fun y => entry (num n) y x)
        (R := fun V y => V.model.PairMember V.pairs (V.proj (num n)) y (V.proj x))
        (fun y => entry_reads _ y _)
      have hy := (r U).mpr (((function_reads _ U).mp h).2.2 _ (U.num_mem n))
      exact U.mono ((U.inf _ _).mpr ⟨h,hy⟩) (by rw [inf_iSup_eq]; exact iSup_mono fun _ => le_sup_left)
    · have hy : U.holds (⨆ m, checkName B (fun _ : ℕ => (0 : ℕ)) n m) := (h0.1 n).symm ▸ U.top
      exact U.mono ((U.inf _ _).mpr ⟨(U.compl _).mpr h,hy⟩)
        (by rw [inf_iSup_eq]; exact iSup_mono fun _ => le_sup_right)
  · intro n a b ne
    apply bot_unique
    apply le_of_points
    intro U h
    simp only [completeRows, U.inf, U.sup, U.compl] at h
    rcases h with ⟨⟨p,ha⟩|⟨p,ha⟩,⟨q,hb⟩|⟨q,hb⟩⟩
    · have f := (function_reads _ U).mp p
      exact (ne (U.num_injective (f.1.2 _ _ _
        ((entry_reads _ _ _ U).mp ha) ((entry_reads _ _ _ U).mp hb)))).elim
    · exact (q p).elim
    · exact (p q).elim
    · exact U.mono ((U.inf _ _).mpr ⟨ha,hb⟩) (h0.2 n a b ne).le

namespace Point
variable (U : Point B)

theorem function_eq (x : Name B)
    (h : U.model.IsSetFunctionFromTo U.pairs (U.proj x) (U.proj naturals) (U.proj naturals)) :
    U.proj x = U.proj (graph (completeRows x)) := by
  let y := graph (completeRows x)
  have g := U.graph_function (complete_partition x)
  let p (a b : Name B) := entry a b x ⇨ entry a b y
  let R := fun (V : Point B) a b =>
    V.model.PairMember V.pairs a b (V.proj x) → V.model.PairMember V.pairs a b (V.proj y)
  have r := Reads.allOf num (p := fun a => ⨅ m, p a (num m))
    (R := fun V a => ∀ b, V.model.mem b (V.proj naturals) → R V a b) fun a =>
      Reads.allOf num (p := p a) (R := fun V b => R V (V.proj a) b)
        fun b => (entry_reads a b x).imp (entry_reads a b y)
  have he : U.holds (⨅ n, ⨅ m, p (num n) (num m)) := by
    refine U.mono ((function_reads x U).mpr h) (le_iInf fun n => le_iInf fun m => ?_)
    change functionRegion x ≤ rows x n m ⇨ rows (graph (completeRows x)) n m
    rw [rows_graph, le_himp_iff]
    exact le_sup_left
  have incl (a b) (hab : U.model.PairMember U.pairs a b (U.proj x)) :=
    (r U).mp he a (h.input_mem_of_pairMember hab) b (h.output_mem_of_pairMember hab) hab
  apply Structure.IsSetRelation.eq_of_pairMember_iff U.extensional h.1.1 g.1.1
  intro a b
  refine ⟨incl a b,fun hab => ?_⟩
  obtain ⟨c,_,hc⟩ := h.2.2 a (g.input_mem_of_pairMember hab)
  rw [g.1.2 _ _ _ hab (incl a c hc)]
  exact hc

end Point
end InfinitaryCombinatorics.Forcing.Boolean

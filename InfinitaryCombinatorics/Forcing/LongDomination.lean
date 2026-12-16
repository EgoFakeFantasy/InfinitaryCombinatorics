import InfinitaryCombinatorics.Forcing.LongReading
import InfinitaryCombinatorics.Forcing.SmallProper

/-! A cofinal family of stagewise witnesses suffices. The order may
have singular size and its cofinality need not equal its size. -/
namespace InfinitaryCombinatorics.Forcing.LongLimit
open Set Cardinal Invariants Invariants.Relational

variable {B I : Type} [CompleteBooleanAlgebra B] [LinearOrder I]
  {S : I → Type} [∀ i, CompleteBooleanAlgebra (S i)]
  {e : ∀ i, CompleteLatticeHom (S i) B}
  {D E : ℕ → Type} [∀ n, Countable (D n)] [∀ n, Countable (E n)]

private theorem collect_rows (h : LongLimit e) (C : Set I) (cof : IsCofinal C)
    {J : Type} (small : #J < Order.cof I) (v : J → ∀ n, D n → B) :
    ∃ i : C, ∀ j n a, v j n a ∈ range (e i.val) := by
  obtain ⟨i,hi⟩ := h.collect small (fun j (x : Σ n, D n) => v j x.1 x.2)
  obtain ⟨k,hk,l⟩ := cof i
  exact ⟨⟨k,hk⟩,fun j n a => h.nested l (hi j ⟨n,a⟩)⟩

/-- Both characteristic numbers at a long limit, with no assumption
on the size of a dominating family in any intermediate stage. -/
theorem tail_pair (h : LongLimit e) (R : ∀ n, D n → E n → Prop)
    (answer : ∀ i, ∃ y : ∀ n, E n → B, PartitionName y ∧
      ∀ x, PartitionName x → (∀ n a, x n a ∈ range (e i)) → tailValue R x y = ⊤)
    (escape : ∀ i, ∃ x : ∀ n, D n → B, PartitionName x ∧
      ∀ y, PartitionName y → (∀ n a, y n a ∈ range (e i)) → tailValue R x y = ⊥) :
    TailPair B R (Order.cof I) (Order.cof I) := by
  obtain ⟨C,cof,size⟩ := Order.exists_cof_eq I
  choose x hx miss using escape
  choose y hy hit using answer
  have one := mk_nat.trans_lt h.unc
  refine ⟨⟨⟨range (fun i : C => x i.val),mk_range_le.trans_eq size,
    forall_mem_range.mpr (fun _ => hx _),?_⟩,?_⟩,
    ⟨⟨range (fun i : C => y i.val),mk_range_le.trans_eq size,
    forall_mem_range.mpr (fun _ => hy _),?_⟩,?_⟩⟩
  · intro v hv
    obtain ⟨i,u⟩ := collect_rows h C cof one (fun _ => v)
    exact bot_unique ((iInf_le_of_le (x i.val) (iInf_le _
      (mem_range_self (f := fun j : C => x j.val) i))).trans_eq (miss _ v hv (u 0)))
  · intro J small v hv
    obtain ⟨i,u⟩ := collect_rows h C cof small v
    exact ⟨_,hy i.val,fun j => hit _ _ (hv j) (u j)⟩
  · intro v hv
    obtain ⟨i,u⟩ := collect_rows h C cof one (fun _ => v)
    exact top_unique (le_iSup_of_le (y i.val) (le_iSup_of_le
      (mem_range_self (f := fun j : C => y j.val) i) (hit _ v hv (u 0)).ge))
  · intro J small v hv
    obtain ⟨i,u⟩ := collect_rows h C cof small v
    exact ⟨_,hx i.val,fun j => miss _ _ (hv j) (u j)⟩

end InfinitaryCombinatorics.Forcing.LongLimit

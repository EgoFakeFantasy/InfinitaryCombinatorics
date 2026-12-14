import InfinitaryCombinatorics.Forcing.StageReading
import InfinitaryCombinatorics.Forcing.RelativeGood

/-! Reading at a long limit without ccc. A chain condition at the
cofinality suffices. Density must be proved for the support convention
in use, in particular it is not automatic at countable cofinality. -/
namespace InfinitaryCombinatorics.Forcing
open Invariants Invariants.Relational Set Cardinal

variable {B I : Type} [CompleteBooleanAlgebra B] [LinearOrder I]
  {S : I → Type} [∀ i, CompleteBooleanAlgebra (S i)]
  {e : ∀ i, CompleteLatticeHom (S i) B}

structure LongLimit (e : ∀ i, CompleteLatticeHom (S i) B) : Prop where
  injective : ∀ i, Function.Injective (e i)
  nested : Monotone (fun i => range (e i))
  dense : DenseStages e
  cc : ChainCondition (Order.cof I) B
  unc : ℵ₀ < Order.cof I

namespace LongLimit

private theorem upper (U : Set I) (small : #U < Order.cof I) : ∃ i, ∀ j ∈ U, j < i := by
  by_contra! bad
  exact small.not_ge (Order.cof_le bad)

variable (h : LongLimit e)
include h

/-- Disjointify the pieces of b lying in individual stages. A bounded
set of stages suffices for the nonzero pieces of the refinement. -/
theorem read (b : B) : ∃ i, b ∈ range (e i) := by
  let D i := {a : S i | e i a ≤ b}
  let a i := e i (sSup (D i))
  have le (i) : a i ≤ b := by
    unfold a
    rw [map_sSup]
    exact sSup_le (forall_mem_image.mpr fun _ t => t)
  have cov : (⨆ i, bᶜ ⊔ a i) = ⊤ := by
    by_contra ne
    obtain ⟨i,t,nz,l⟩ := h.dense (⨆ i, bᶜ ⊔ a i)ᶜ (by simpa using ne)
    have u : e i t ≤ b := by
      have lo : bᶜ ≤ ⨆ i, bᶜ ⊔ a i := le_sup_left.trans (le_iSup (fun j => bᶜ ⊔ a j) i)
      exact l.trans ((compl_le_compl lo).trans_eq (compl_compl b))
    have hi : e i t ≤ a i := OrderHomClass.mono (e i) (le_sSup (show t ∈ D i from u))
    exact nz (bot_unique ((le_inf (hi.trans (le_sup_right.trans (le_iSup (fun j => bᶜ ⊔ a j) i))) l).trans
      inf_compl_eq_bot.le))
  obtain ⟨w,l,total,dis⟩ := refine_cover _ cov
  let U := {i | w i ≠ ⊥}
  have sm := h.cc.indexed (v := fun i : U => w i.val) (fun i => i.property)
    (fun i j ne => dis _ _ (fun eq => ne (Subtype.ext eq)))
  obtain ⟨j,hj⟩ := upper U sm
  refine ⟨j,⟨sSup (D j),le_antisymm (le j) ?_⟩⟩
  calc
    b = b ⊓ (⨆ i, w i) := by rw [total,inf_top_eq]
    _ ≤ _ := by
      rw [inf_iSup_eq]
      refine iSup_le fun i => ?_
      by_cases z : w i = ⊥
      · exact inf_le_right.trans (z.le.trans bot_le)
      obtain ⟨t,eq⟩ := h.nested (hj i z).le (show a i ∈ range (e i) from mem_range_self _)
      have mem : t ∈ D j := eq.le.trans (le i)
      have u : b ⊓ w i ≤ a i := by
        refine (inf_le_inf_left _ (l i)).trans ?_
        simp [inf_sup_left]
      exact u.trans (eq.ge.trans (OrderHomClass.mono (e j) (le_sSup mem)))

theorem collect {X J : Type} [Countable X] (small : #J < Order.cof I) (v : J → X → B) :
    ∃ i, ∀ j x, v j x ∈ range (e i) := by
  choose f hf using fun j x => h.read (v j x)
  choose g hg using fun j => upper (range (f j)) (mk_range_le.trans_lt
    ((mk_le_aleph0_iff.mpr inferInstance).trans_lt h.unc))
  obtain ⟨i,hi⟩ := upper (range g) (mk_range_le.trans_lt small)
  exact ⟨i,fun j x => h.nested ((hg j _ (mem_range_self x)).trans
    (hi _ (mem_range_self j))).le (hf j x)⟩

theorem reals {J : Type} (small : #J < Order.cof I) (v : J → ℕ → ℕ → B)
    (hv : ∀ j, PartitionName (v j)) :
    ∃ i, ∀ j, ∃ w, PartitionName w ∧ liftName (e i) w = v j := by
  obtain ⟨i,hi⟩ := h.collect small (fun j (t : ℕ × ℕ) => v j t.1 t.2)
  refine ⟨i,fun j => ?_⟩
  choose w hw using fun n a => hi j (n,a)
  refine ⟨w,⟨fun n => h.injective i ?_,fun n a b ne => h.injective i ?_⟩,
    funext fun n => funext fun a => hw n a⟩
  · simp only [map_iSup,hw,map_top,(hv j).1]
  rw [map_inf,hw,hw,map_bot,(hv j).2 n a b ne]

end LongLimit
end InfinitaryCombinatorics.Forcing

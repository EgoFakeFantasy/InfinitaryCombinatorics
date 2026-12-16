import InfinitaryCombinatorics.Forcing.LongPreservation

/-! Limit calculations for proper initial segments of size at most
the ground continuum under CH. Only the relevant successor property
is required for each lower bound. -/
namespace InfinitaryCombinatorics.Forcing
open Invariants Invariants.Relational Set Cardinal

variable {B : Type} [CompleteBooleanAlgebra B]

/-- Local representatives suffice for the upper bound. No enumeration
of all Boolean names is required. Both cardinals used in the calculation
are protected against collapse. -/
def LongContinuumValue (B : Type) [CompleteBooleanAlgebra B] (κ : Cardinal.{0}) :=
  (∀ X : Type, ℵ₀ < #X → ∀ v : ℕ → X → B, PartitionName v → (⨅ x, ⨆ n, v n x) = ⊥) ∧
  (∀ J X : Type, κ ≤ #X → #J < #X → ∀ v : J → X → B,
    PartitionName v → (⨅ x, ⨆ j, v j x) = ⊥) ∧
  (∃ v : κ.ord.ToType → ℕ → ℕ → B, (∀ i, PartitionName (v i)) ∧
    ∀ i j, i < j → (⨅ n, relationValue (· = ·) (v j n) (v i n)) = ⊥) ∧
  ∃ F : Set (ℕ → ℕ → B), #F ≤ κ ∧ (∀ y ∈ F, PartitionName y) ∧
    ∀ x, PartitionName x → (⨆ y ∈ F, ⨅ n, relationValue (· = ·) (x n) (y n)) = ⊤

namespace LongLimit

variable {I : Type} [LinearOrder I] {P : I → Type} [∀ i, Preorder (P i)]
  {e : ∀ i, CompleteLatticeHom (Completion (P i)) B}

variable (h : LongLimit e) (reg : Order.cof I = #I)
  (proper : ∀ i, ProperOnClub (P i)) (size : ∀ i, #(P i) ≤ 𝔠)
  (ch : (𝔠 : Cardinal.{0}) = ℵ₁)

include h reg proper size ch

/-- A matching lower bound on the dominating number supplies the
distinct reals. The upper bound uses local representatives. -/
theorem continuum_of_dominating (regular : (#I).IsRegular)
    (d : DominatingValue PartitionName PartitionName (leStar (B := B)) #I) :
    LongContinuumValue B #I := by
  have big := aleph_one_le_iff.mpr (h.unc.trans_eq reg)
  have r : (Order.cof I).IsRegular := reg.symm ▸ regular
  exact ⟨fun _ lt v hv => h.no_countable_enum r proper v hv lt,
    fun _ _ l lt _ hv => h.cc.noCollapse r (reg.le.trans l) lt hv,
    d.distinct,h.continuum_upper reg proper size (ch.le.trans big)⟩

theorem unbounded_steps (regular : (#I).IsRegular)
    (fresh : ∀ i, ∃ v : ℕ → ℕ → B, PartitionName v ∧
      ∀ w, PartitionName w → leStar v (liftName (e i) w) = ⊥) :
    DominatingValue PartitionName PartitionName (leStar (B := B)) #I ∧
    LongContinuumValue B #I := by
  have big := aleph_one_le_iff.mpr (h.unc.trans_eq reg)
  have d := h.dominating reg (fun i => by
    obtain ⟨F,s,ok,dom⟩ := ((proper i).baire_slalom_ch (size i) ch).1.2.1
    exact ⟨F,s.trans big,ok,dom⟩) fresh
  exact ⟨d,h.continuum_of_dominating reg proper size ch regular d⟩

theorem dominating_steps (regular : (#I).IsRegular)
    (dom : ∀ i, ∃ v : ℕ → ℕ → B, PartitionName v ∧
      ∀ w, PartitionName w → leStar (liftName (e i) w) v = ⊤) :
    BoundingValue PartitionName PartitionName (leStar (B := B)) #I ∧
    DominatingValue PartitionName PartitionName (leStar (B := B)) #I ∧
    LongContinuumValue B #I := by
  have fresh (i) : ∃ v : ℕ → ℕ → B, PartitionName v ∧
      ∀ w, PartitionName w → leStar v (liftName (e i) w) = ⊥ := by
    obtain ⟨v,hv,bound⟩ := dom i
    obtain ⟨u,hu,miss⟩ := small_escape (D := fun _ => ℕ) (E := fun _ => ℕ)
      (R := fun _ => (· ≤ ·)) (fun _ n => n+1) (fun _ n => Nat.not_succ_le_self n)
      (mk_nat.trans_lt aleph0_lt_aleph_one) (fun _ => v) (fun _ => hv)
    refine ⟨u,hu,fun w hw => bot_unique ?_⟩
    have l := leStar_comp (x := u) (z := v) (hw.liftName (e i))
    rw [bound w hw,inf_top_eq] at l
    exact l.trans_eq (miss 0)
  exact ⟨h.bounding reg fresh dom,h.unbounded_steps reg proper size ch regular fresh⟩

theorem unsplit_steps
    (fresh : ∀ i, ∃ v : ℕ → B, InfiniteName v ∧ ∀ w, splits v (e i ∘ w) = ⊥) :
    DominatingValue InfiniteName (fun _ => True) (splits (B := B)) #I := by
  refine h.splitting reg (fun i => ?_) fresh
  obtain ⟨F,s,_,cover⟩ := ((proper i).splitting_ch (size i) ch).2.1.1
  exact ⟨F,s.trans (aleph_one_le_iff.mpr (h.unc.trans_eq reg)),cover⟩

end LongLimit
end InfinitaryCombinatorics.Forcing

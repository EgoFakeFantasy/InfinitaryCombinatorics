import Formalizations.CHBracket.IdealTheorem

/-!
# Obtaining the slalom cover from the same quotient

If every bounded initial part of an enumeration of the slaloms misses
some real, the missed reals define a name by the quotient map. A
single ground slalom captures that name below a condition. Small
completeness brings the whole capture back to an index past the
slalom's position in the enumeration, a contradiction.
-/

namespace InfinitaryCombinatorics.Formalizations.CHBracket
open Set Cardinal Forcing
open Filter (tendsto_atTop_mono tendsto_id)
noncomputable section
variable {P V : Type} [Preorder P] {h : Measure V P}

theorem SmallComplete.partition (H : SmallComplete h) (f : V → ℕ → ℕ) :
    PartitionName (fun n k => h {i | f i n = k}) := by
  constructor
  · intro n
    apply top_unique
    refine order_on_cones fun p _ => ?_
    by_contra bad
    obtain ⟨q,_,le⟩ := below_compl bad
    have no (k) : Holds h q (fun i => f i n ≠ k) := by
      change cone q ≤ h ({i | f i n = k}ᶜ)
      rw [map_compl']
      exact le.trans (compl_le_compl (le_iSup (fun b => h {i | f i n = b}) k))
    obtain ⟨i,e⟩ := (H.countable no).witness
    exact e _ rfl
  intro n k l ne
  change h {i | f i n = k} ⊓ h {i | f i n = l} = ⊥
  rw [← InfHomClass.map_inf]
  have eq : {i | f i n = k} ⊓ {i | f i n = l} = (⊥ : Set V) :=
    eq_empty_iff_forall_notMem.mpr fun _ e => ne (e.1.symm.trans e.2)
  rw [eq,map_bot]

theorem SmallComplete.capture [Nonempty P] (H : SmallComplete h)
    (sacks : SacksAt (Completion P) Nat.succ) (f : V → ℕ → ℕ) :
    ∃ s : TestPool.Net, ∃ p, Holds h p (fun i => TestPool.Captures s (f i)) := by
  let t : P := Classical.arbitrary _
  obtain ⟨a,_,nz,s,hs⟩ := sacks _ (H.partition f) _ (cone_pos t)
  obtain ⟨_,⟨p,rfl⟩,le⟩ := cone_dense.2 _ nz
  refine ⟨s,p,H.countable (f := fun n i => f i n ∈ s.val n) (fun n => ?_)⟩
  refine (le.trans (hs n)).trans (iSup_le fun k => iSup_le fun hk => ?_)
  exact OrderHomClass.mono h (show {i | f i n = k} ≤ {i | f i n ∈ s.val n}
    from fun i e => by change f i n ∈ s.val n; rw [show f i n = k from e]; exact hk)

theorem net_size : #TestPool.Net ≤ (𝔠 : Cardinal.{0}) := by
  have small : #TestPool.Net ≤ #(ℕ → Finset ℕ) := mk_subtype_le _
  rw [mk_arrow,lift_id,lift_id,mk_nat] at small
  exact small.trans ((power_le_power_right mk_le_aleph0).trans_eq aleph0_power_aleph0)

theorem succ_size (i : OmegaTwo) : #(Iio i) ≤ ℵ₁ :=
  Order.lt_succ_iff.mp (Cardinal.lt_ord.mp (Ordinal.typein_lt_self i))

theorem initial_cover [Nonempty P] {h : Measure OmegaTwo P}
    (H : SmallComplete h) (unbd : UnboundedAt h)
    (sacks : SacksAt (Completion P) Nat.succ) (size : (𝔠 : Cardinal.{0}) ≤ Order.succ ℵ₁) :
    SmallSlalomCover := by
  obtain ⟨index⟩ := (net_size.trans (size.trans_eq size_two.symm) : #TestPool.Net ≤ #OmegaTwo)
  have bound : ∃ i : OmegaTwo, ∀ f, ∃ s : TestPool.Net,
      index s < i ∧ TestPool.Captures s f := by
    by_contra! bad
    choose f miss using bad
    obtain ⟨s,p,hp⟩ := H.capture sacks f
    obtain ⟨i,e,l⟩ := (hp.and (unbd p (index s))).witness
    exact miss i s l e
  obtain ⟨i,hit⟩ := bound
  obtain ⟨slot⟩ := ((succ_size i).trans_eq size_one.symm : #(Iio i) ≤ #OmegaOne)
  have : Nonempty TestPool.Net := ⟨⟨fun _ => ∅,fun _ => by simp⟩⟩
  let read : OmegaOne → TestPool.Net :=
    Function.invFun index ∘ Function.extend slot Subtype.val (fun _ => i)
  refine ⟨read,fun f => ?_⟩
  obtain ⟨s,l,e⟩ := hit f
  refine ⟨slot ⟨index s,l⟩,?_⟩
  unfold read
  rw [Function.comp_apply,slot.injective.extend_apply]
  exact (Function.leftInverse_invFun index.injective s).symm ▸ e

namespace Cubical
variable {Λ : Type} [LinearOrder Λ] [OrderBot Λ] [WellFoundedLT Λ] [Nontrivial Λ]
  {D : Λ → Type} [∀ i, Inhabited (D i)] {h : Measure OmegaTwo (Full D)}

/-- The quotient formulation of the counterexample, with the upper
bound on the continuum in place of a separately assumed test family. -/
theorem quotient_theorem (H : SmallComplete h) (cones : HasCones h) (unbd : UnboundedAt h)
    (upper : (𝔠 : Cardinal.{0}) ≤ Order.succ ℵ₁) :
    (𝔠 : Cardinal.{0}) = Order.succ ℵ₁ ∧ FiniteBound OmegaTwo ∧
      BracketArrow.{0} (Order.succ ℵ₁) ℵ₁ ℵ₀ ∧ ¬ Question := by
  have cap := initial_cover H unbd
    (sacks D Nat.succ Nat.succ_pos (tendsto_atTop_mono (fun n => Nat.le_succ n) tendsto_id)) upper
  have : Nonempty OmegaTwo := mk_ne_zero_iff.mp (by
    rw [size_two]; exact (aleph0_pos.trans (Order.lt_succ_of_le aleph0_lt_aleph_one.le)).ne')
  obtain ⟨big,res⟩ := ideal_theorem size_two H cones unbd cap
  exact ⟨le_antisymm upper (Order.succ_le_of_lt big),res⟩

end Cubical
end
end InfinitaryCombinatorics.Formalizations.CHBracket

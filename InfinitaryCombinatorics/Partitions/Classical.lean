import InfinitaryCombinatorics.Bridges.Atlas.Relation
import InfinitaryCombinatorics.Bridges.Atlas.SpeckerPositive
import InfinitaryCombinatorics.Bridges.Atlas.SpeckerNegative
import InfinitaryCombinatorics.Partitions.ErdosRado

/-! The Atlas relation uses exact-size subsets and includes admissibility.
Here the guards are explicit and the pair interface ignores diagonal values. -/
namespace InfinitaryCombinatorics
open Set Cardinal
universe u v

/-- Allow arbitrary cardinal exponents and targets indexed by the colours. -/
abbrev CardinalPartition := Atlas.PartitionRelation

theorem cardinalPartition_iff_finiteArrow {V K : Type u} [Nonempty K]
    {n : ℕ} {μ : Cardinal.{u}} (hn : 1 ≤ (n : Cardinal.{u})) (hm : ↑n ≤ μ) (hv : μ ≤ #V) :
    CardinalPartition #V n #K (fun _ => μ) ↔ FiniteArrow V K n μ := by
  classical
  obtain ⟨d⟩ : Nonempty (K ≃ (#K).ord.ToType) := Cardinal.eq.mp (mk_ord_toType _).symm
  rw [CardinalPartition, Atlas.partitionRelation_iff_forall_coloring (X := V) rfl d]
  let S := {s : Set V // #s = (n : Cardinal.{u})}
  have fin (s : S) : s.val.Finite := lt_aleph0_iff_set_finite.mp (s.property.trans_lt natCast_lt_aleph0)
  let t (s : S) := (fin s).toFinset
  have coe (s : S) : (↑(t s) : Set V) = s.val := (fin s).coe_toFinset
  have card (a : Finset V) : #(↑a : Set V) = (a.card : Cardinal.{u}) := mk_coe_finset
  have size (s : S) : (t s).card = n :=
    Nat.cast_injective (R := Cardinal.{u}) (by rw [← card,coe]; exact s.property)
  constructor
  · rintro ⟨_,_,h⟩ c
    obtain ⟨k,H,he,hh⟩ := h (fun s => c (t s))
    refine ⟨H,k,he,fun a ha hs => ?_⟩
    let s : S := ⟨a,(card a).trans (congrArg _ ha)⟩
    have ht : t s = a := Finset.coe_injective (coe s)
    exact (congrArg c ht.symm).trans (hh s hs)
  · intro h
    refine ⟨mk_ne_zero K,fun _ => ⟨hn,hm,hv⟩,fun c => ?_⟩
    let f (a : Finset V) : K := if h : a.card = n then c ⟨a,(card a).trans (congrArg _ h)⟩
      else Classical.arbitrary K
    obtain ⟨H,k,he,hh⟩ := h f
    refine ⟨k,H,he,fun s hs => ?_⟩
    have key := hh (t s) (size s) (by rw [coe]; exact hs)
    dsimp only [f] at key
    rw [dif_pos (size s)] at key
    exact (congrArg c (Subtype.ext (coe s).symm)).trans key

theorem arrow_iff_arrowsPairs {κ μ : Cardinal.{0}} :
    Arrow κ μ 2 ↔ Atlas.ArrowsPairs κ μ := by
  constructor
  · intro h X hx c hc
    obtain ⟨s,k,he,hm⟩ := (arrow_iff hx (show #Bool = 2 by simp)).mp h ⟨c,hc⟩
    exact ⟨s,he,k,hm⟩
  · intro h
    apply (arrow_iff (mk_out κ) (show #Bool = 2 by simp)).mpr
    intro c
    obtain ⟨s,he,k,hm⟩ := h _ (mk_out κ) c.color c.symm
    exact ⟨s,k,he,hm⟩

/-- Shelah's partition relation for sums of increasing powers, Erdős 1219. -/
theorem Arrow.shelah_sum (n : ℕ → ℕ) (hn : StrictMono n)
    (hp : StrictMono (fun k => (2 : Cardinal.{0}) ^ ℵ_ (n k)))
    (h : ℵ_ Ordinal.omega0 < (2 : Cardinal.{0}) ^ ℵ_ (n 0)) :
    Arrow (Cardinal.sum fun k => (2 : Cardinal.{0}) ^ ℵ_ (n k)) (ℵ_ Ordinal.omega0) 2 :=
  arrow_iff_arrowsPairs.mpr (Atlas.alephOmegaPartitionOfCardinalSum_holds n hn hp h)

/-- Unordered pairs and symmetric total binary functions, including diagonal values. -/
def PairColoring.sym2Equiv (V : Type u) (K : Type v) : PairColoring V K ≃ (Sym2 V → K) where
  toFun c := Sym2.lift ⟨c.color,c.symm⟩
  invFun f := ⟨fun x y => f s(x,y),fun x y => congrArg f (Sym2.eq_swap)⟩
  left_inv _ := rfl
  right_inv f := by
    funext p
    induction p with
    | _ x y => rfl

open Ordinal

/-- Colour zero has an order-type target. Each other colour has a cardinal target. -/
def MixedArrow (α β : Ordinal.{u}) (γ : Cardinal.{u}) (k : ℕ) : Prop :=
  ∀ c : PairColoring α.ToType (Fin (k+1)),
    (∃ s, c.Monochromatic s 0 ∧ typeLT s = β) ∨
    (∃ (i : Fin k) (s : Set α.ToType), c.Monochromatic s i.succ ∧ #s = γ)

theorem mixedArrow_iff (α β : Ordinal.{u}) (γ : Cardinal.{u}) (k : ℕ) :
    MixedArrow α β γ k ↔ Atlas.OrdinalMultiColorRamsey α β γ k :=
  ⟨fun h f => h ((PairColoring.sym2Equiv _ _).symm f),
   fun h c => h (PairColoring.sym2Equiv _ _ c)⟩

theorem mixedArrow_one_iff (α β : Ordinal.{u}) (γ : Cardinal.{u}) :
    MixedArrow α β γ 1 ↔ Atlas.OrdinalCardinalRamsey α β γ :=
  (mixedArrow_iff _ _ _ _).trans (Atlas.ordinalMultiColorRamsey_one_iff_ordinalCardinalRamsey _ _ _)

theorem MixedArrow.specker : MixedArrow (ω ^ 2 : Ordinal.{u}) (ω ^ 2) 3 1 :=
  (mixedArrow_one_iff _ _ _).mpr Atlas.ramseyOmega2_holds

theorem MixedArrow.specker_negative {n : ℕ} (hn : 3 ≤ n) :
    ¬ MixedArrow (ω ^ (n : Ordinal.{u})) (ω ^ (n : Ordinal.{u})) 3 1 :=
  fun h => Atlas.noRamseyOmegaN_holds hn ((mixedArrow_one_iff _ _ _).mp h)

end InfinitaryCombinatorics

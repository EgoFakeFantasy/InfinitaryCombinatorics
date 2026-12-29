import InfinitaryCombinatorics.Filters.SummableQuotient

/-!
# Eventual domination in the summable spectrum

The set below a function has a finite initial segment in each column.
Its class modulo finite sets reflects eventual domination. This also
works on the actual quotient of functions by eventual equality.
-/
namespace InfinitaryCombinatorics.SetIdeal
open Set Filter Invariants
open PcfProject.Ideal (finiteSet)

/-- The strict subgraph, using the same pairing on all columns. -/
def subgraphCode (f : ℕ → ℕ) : Set ℕ :=
  {k | (Nat.unpair k).2 < f (Nat.unpair k).1}

theorem almostSubset_subgraphCode (f g : ℕ → ℕ) :
    AlmostSubset (subgraphCode f) (subgraphCode g) ↔ EventuallyLE f g := by
  constructor
  · intro h
    obtain ⟨m,hm⟩ := (h.image fun k => (Nat.unpair k).1).bddAbove
    refine ⟨m+1,fun i hi => le_of_not_gt fun l => ?_⟩
    have mem : Nat.pair i (g i) ∈ subgraphCode f \ subgraphCode g := by
      simp [subgraphCode,l]
    exact (Nat.not_succ_le_self m) (hi.trans (hm
      ⟨_,mem,congrArg Prod.fst (Nat.unpair_pair _ _)⟩))
  · rintro ⟨m,hm⟩
    apply ((finite_lt_nat m).biUnion (fun i _ => (finite_lt_nat (f i)).image (Nat.pair i))).subset
    rintro k ⟨hk,bad⟩
    let i := (Nat.unpair k).1
    have hi : i < m := lt_of_not_ge fun e =>
      bad (lt_of_lt_of_le (show (Nat.unpair k).2 < f i from hk) (hm i e))
    exact mem_iUnion₂.mpr ⟨i,hi,(Nat.unpair k).2,hk,Nat.pair_unpair k⟩

theorem modFin_subgraphCode (f g : ℕ → ℕ) :
    classOf (finiteSet ℕ) (subgraphCode f) ≤ classOf (finiteSet ℕ) (subgraphCode g) ↔
      EventuallyLE f g :=
  (modFin_le _ _).trans (almostSubset_subgraphCode f g)

theorem modFin_compl_le (A B : Set ℕ) :
    classOf (finiteSet ℕ) Aᶜ ≤ classOf (finiteSet ℕ) Bᶜ ↔ AlmostSubset B A := by
  rw [modFin_le]
  unfold AlmostSubset
  rw [show Aᶜ \ Bᶜ = B \ A by ext; simp [and_comm]]

/-- An order embedding of the eventual domination quotient, without
selecting representatives. -/
def dominationEmbedding : Germ (atTop : Filter ℕ) ℕ ↪o ModFin := by
  let v (x : Germ (atTop : Filter ℕ) ℕ) := x.liftOn
    (fun f => classOf (finiteSet ℕ) (subgraphCode f)) (by
      intro f g eq
      obtain ⟨n,hn⟩ := eventually_atTop.mp eq
      exact le_antisymm
        ((modFin_subgraphCode _ _).mpr ⟨n,fun i hi => (hn i hi).le⟩)
        ((modFin_subgraphCode _ _).mpr ⟨n,fun i hi => (hn i hi).ge⟩))
  apply OrderEmbedding.ofMapLEIff v
  intro x y
  refine Germ.inductionOn x fun f => Germ.inductionOn y fun g => ?_
  exact (modFin_subgraphCode f g).trans eventually_atTop.symm

namespace SummableScale
variable (S : SummableScale)

/-- Katětov comparison in this subfamily is precisely eventual domination. -/
noncomputable def domination :
    RelEmbedding (α := Germ (atTop : Filter ℕ) ℕ) (β := SetIdeal ℕ) (· ≤ ·) Katetov where
  toFun x := S.quotientIdeal (dominationEmbedding x)
  inj' := S.quotientIdeal_injective.comp dominationEmbedding.injective
  map_rel_iff' := (S.quotient_katetov_iff _ _).trans dominationEmbedding.le_iff_le

end SummableScale
end InfinitaryCombinatorics.SetIdeal

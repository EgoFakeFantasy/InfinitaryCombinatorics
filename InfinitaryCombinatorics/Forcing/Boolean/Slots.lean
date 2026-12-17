import InfinitaryCombinatorics.Forcing.Boolean.FiniteCover
import InfinitaryCombinatorics.Forcing.Boolean.Relational
import InfinitaryCombinatorics.Forcing.SmallProper

/-! A slalom is a relation on ω with fibers of bounded cardinality.
The bound and the fibers are evaluated inside the quotient. -/
noncomputable section
namespace InfinitaryCombinatorics.Forcing.Boolean
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
variable {B : Type} [CompleteBooleanAlgebra B]

section
variable {M : Structure.{1}} (I : kpair_convention_l.Interpretation M)

set_predicate SlotAt_d / slotAt_m (w s n k) in M using I :=
  ⟪∃ A, A ⊆ w ∧ Formula.satisfies_cardinalLessOrEqual_iff(A,k) ∧
    ∀ a ∈ w, a ∈ A ↔ Formula.satisfies_orderedPairMem_iff(n,a,s)⟫

set_predicate Slalom_d / slalom_m (w h s) in M using I :=
  ⟪(Formula.satisfies_isRelation_iff(s) ∧
     ∀ n a, Formula.satisfies_orderedPairMem_iff(n,a,s) → n ∈ w ∧ a ∈ w) ∧
    ∀ n ∈ w, ∃ k ∈ w, Formula.satisfies_orderedPairMem_iff(n,k,h) ∧ slotAt_sat_l(w,s,n,k)⟫

end

def width (h : ℕ → ℕ) : Name B := graph (checkName B h)
def fiber (s : Name B) (n : ℕ) := real (rows s n)
def finiteSet (j : Finset ℕ) : Name B := family fun i : j => num i.val

theorem Point.width_entry (U : Point B) (h : ℕ → ℕ) (n : ℕ) :
    U.model.PairMember U.pairs (U.proj (num n)) (U.proj (num (h n))) (U.proj (width h)) := by
  apply (entry_reads _ _ _ U).mp
  change U.holds (rows (graph (checkName B h)) n (h n))
  simp [rows_graph,checkName]

theorem Point.fiber_spec (U : Point B) (s : Name B) (n : ℕ) :
    ∀ a, U.model.mem a (U.proj naturals) →
      (U.model.mem a (U.proj (fiber s n)) ↔
        U.model.PairMember U.pairs (U.proj (num n)) a (U.proj s)) := by
  let p (x : Name B) := Name.mem x (fiber s n)
  let q (x : Name B) := entry (num n) x s
  let R := fun (V : Point B) a => V.model.mem a (V.proj (fiber s n)) ↔
    V.model.PairMember V.pairs (V.proj (num n)) a (V.proj s)
  apply (Reads.allOf num (p := fun x => (p x ⇨ q x) ⊓ (q x ⇨ p x)) (R := R) (by
    intro x V
    unfold R p q
    rw [V.inf,V.imp,V.imp,← V.mem,entry_reads]
    exact iff_iff_implies_and_implies.symm) U).mp
  refine U.mono U.top (le_iInf fun i => ?_)
  have e : p (num i) = q (num i) := congrFun (bits_real (rows s n)) i
  simp [e]

theorem Point.finiteSet_mem (U : Point B) (j : Finset ℕ) (n : ℕ) :
    U.model.mem (U.proj (num n)) (U.proj (finiteSet j)) ↔ n ∈ j := by
  rw [finiteSet,U.finite_mem]
  exact ⟨fun ⟨i,e⟩ => (U.num_injective e).symm ▸ i.property,fun h => ⟨⟨n,h⟩,rfl⟩⟩

theorem Point.finiteSet_injective (U : Point B) :
    Function.Injective (fun j => U.proj (finiteSet j)) := by
  intro i j e
  change U.proj (finiteSet i) = U.proj (finiteSet j) at e
  ext n
  rw [← U.finiteSet_mem,← U.finiteSet_mem,e]

variable {h : ℕ → ℕ}
def slotEvent (h : ℕ → ℕ) (s : Name B) (n : ℕ) (j : NatSlot h n) : B :=
  Name.eqv (fiber s n) (finiteSet j.val)

theorem Point.slot_iff (U : Point B) (s : Name B) (h : ℕ → ℕ) (n : ℕ) :
    SlotAt_d U.pairs (U.proj naturals) (U.proj s) (U.proj (num n)) (U.proj (num (h n))) ↔
    U.holds (⨆ j, slotEvent h s n j) := by
  have sub := U.real_subset (rows s n)
  change U.model.MemberSubset (U.proj (fiber s n)) (U.proj naturals) at sub
  constructor
  · rintro ⟨A,incl,size,mem⟩
    have e : A = U.proj (fiber s n) := by
      apply U.extensional.eq_of_same_members
      intro a
      exact ⟨fun ha => (U.fiber_spec s n a (incl a ha)).mpr ((mem a (incl a ha)).mp ha),
        fun ha => (mem a (sub a ha)).mpr ((U.fiber_spec s n a (sub a ha)).mp ha)⟩
    rw [e] at size
    exact U.finite_cover num _ sub size
  · intro all
    refine ⟨_,sub,?_,U.fiber_spec s n⟩
    let c := value (args (fiber s n) (num (h n)))
      (Formula.cardinalLessOrEqual kpair_convention_l (.bound 0) (.bound 1))
    have read : Reads c (fun V => V.model.CardinalLessOrEqual V.pairs
        (V.proj (fiber s n)) (V.proj (num (h n)))) := by
      intro V
      unfold c
      rw [← V.truth,Formula.satisfies_cardinalLessOrEqual_iff V.pairs V.extensional]
      rfl
    apply (read U).mp
    refine U.mono all (iSup_le fun j => le_of_points fun V hv => (read V).mpr ?_)
    change V.model.CardinalLessOrEqual V.pairs (V.proj (fiber s n)) _
    rw [(V.eq _ _).mpr hv]
    exact V.finite_size num j.val j.property

def slotRegion (h : ℕ → ℕ) (s : Name B) :=
  value ((args (width h) s).push naturals) (slalom_m (.bound 0) (.bound 1) (.bound 2))

theorem slot_reads (h : ℕ → ℕ) (s : Name B) :
    Reads (slotRegion h s) (fun V => Slalom_d V.pairs (V.proj naturals)
      (V.proj (width h)) (V.proj s)) := by
  intro V
  unfold slotRegion
  rw [← V.truth,slalom_sat_l V.pairs V.extensional]
  rfl

end InfinitaryCombinatorics.Forcing.Boolean
